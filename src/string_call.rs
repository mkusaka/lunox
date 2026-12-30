//! Resolve side-effect-free calls without a temporary debug frame. Resolve
//! bindings anew on every call, including after a collector callback.
use super::{Env, Expr, Lua, Stmt, Value, Values};
use crate::numeric_loop::Control;
use std::rc::Rc;

// The loop counter excludes the current visit. Advance to the last
// visit in the batch and let Control::advance perform the final step.
// The collector supplies a positive cap and the interrupt limit is 1024.
fn transform_batch(left: i64, x: i64, delta: i64, cap: usize) -> (i64, i64, usize) {
    let extra = (left as u64).min(cap as u64 - 1);
    let remaining = (left as u64 - extra) as i64;
    let last = x.wrapping_add(delta.wrapping_mul(extra as i64));
    (remaining, last, 1 + extra as usize)
}

fn transform_needed(reverse: bool, steps: usize) -> bool {
    !reverse || steps % 2 == 1
}

impl Lua {
    pub(super) fn simple_string_call(
        &self,
        env: &Env,
        target: &Expr,
        args: &[Expr],
    ) -> Option<Values> {
        let [Expr::Var(arg)] = args else { return None };
        let input = env.locals.get(arg.as_str())?.borrow();
        if !matches!(*input, Value::Bytes(_)) {
            return None;
        }
        let op = self.string_native(env, target)?;
        // Use the standard implementation. Lua::eval still accounts for
        // string allocations and roots the adjusted result as usual.
        crate::stdlib::call(op, vec![input.clone()]).ok()
    }

    // A method can bypass lookup only when the current string metatable
    // delegates to a table and the method is present in that table itself.
    pub(super) fn raw_string_method(&self, receiver: &Value, name: &[u8]) -> Option<Value> {
        if !matches!(receiver, Value::Bytes(_)) {
            return None;
        }
        let Value::Table(id) = self.metamethod(receiver, "__index")? else {
            return None;
        };
        self.lookup_field(id, name)
    }

    fn string_native(&self, env: &Env, target: &Expr) -> Option<&'static str> {
        // A custom allocator can refuse any individual result. Neither
        // the direct call nor an in-place loop may skip that boundary.
        #[cfg(feature = "c-host")]
        if self.peer.as_ref().is_some_and(|peer| peer.custom_allocator) {
            return None;
        }
        let raw = |name: &str| {
            if let Some(slot) = env.locals.get(name) {
                return Some(slot.borrow().clone());
            }
            let Value::Table(id) = *env.locals.get("_ENV")?.borrow() else {
                return None;
            };
            // A speculative probe must not populate a whole library or
            // the global table just to reject an unrelated callee.
            self.lookup_field(id, name.as_bytes())
        };
        // Never execute an __index here. If the field isn't present the
        // ordinary path must invoke any metamethod exactly once.
        let callee = match target {
            Expr::Var(name) => raw(name)?,
            Expr::Method(receiver, key, args, _) if args.is_empty() => {
                let Expr::Var(name) = receiver.as_ref() else {
                    return None;
                };
                self.raw_string_method(&raw(name)?, key.as_bytes())?
            }
            Expr::Index(base, key) => {
                let (Expr::Var(name), Expr::Bytes(field)) = (base.as_ref(), key.as_ref()) else {
                    return None;
                };
                let Value::Table(id) = raw(name)? else {
                    return None;
                };
                self.lookup_field(id, field)?
            }
            _ => return None,
        };
        let Value::Native(op @ ("string.lower" | "string.upper" | "string.reverse" | "string.len")) =
            callee
        else {
            return None;
        };
        Some(op)
    }
}

// Keep only the syntax across a GC boundary. A finalizer can replace
// the library, mutate a captured binding or install a hook.
pub(super) struct Transform<'a> {
    arg: &'a str,
    target: &'a Expr,
}

impl<'a> Transform<'a> {
    pub(super) fn parse(index: &str, body: &'a [Stmt]) -> Option<Self> {
        let [Stmt::Assign(lhs, rhs)] = body else {
            return None;
        };
        let ([Expr::Var(dest)], [expr]) = (lhs.as_slice(), rhs.as_slice()) else {
            return None;
        };
        if let Expr::Method(receiver, _, args, _) = expr {
            let Expr::Var(arg) = receiver.as_ref() else {
                return None;
            };
            return (args.is_empty() && dest == arg && dest != index && index != "_ENV")
                .then_some(Self { arg, target: expr });
        }
        let Expr::Call(target, args, _) = expr else {
            return None;
        };
        let [Expr::Var(arg)] = args.as_slice() else {
            return None;
        };
        let callee = match target.as_ref() {
            Expr::Var(name) => name,
            Expr::Index(base, _) => {
                let Expr::Var(name) = base.as_ref() else {
                    return None;
                };
                name
            }
            _ => return None,
        };
        if dest != arg || dest == index || callee == index || index == "_ENV" {
            return None;
        }
        Some(Self { arg, target })
    }

    // Finish as many iterations as possible before the next GC checkpoint.
    // On fallback, control already points at the first unexecuted iteration.
    pub(super) fn run(
        &self,
        vm: &mut Lua,
        env: &Env,
        control: &mut Control,
    ) -> super::Result<bool> {
        if vm.budget.is_some()
            || vm.debug_state.hook_enabled
            || vm.depth >= 15
            || vm.test_heap.is_some()
            || (!vm.gc_paused && vm.collector.due())
        {
            return Ok(false);
        }
        let Some(slot) = env.locals.get(self.arg) else {
            return Ok(false);
        };
        if !matches!(*slot.borrow(), Value::Bytes(_)) {
            return Ok(false);
        }
        let native = vm.string_native(env, self.target);
        let transform: fn(&mut [u8]) = match native {
            Some("string.reverse") => <[u8]>::reverse,
            Some("string.lower") => <[u8]>::make_ascii_lowercase,
            Some("string.upper") => <[u8]>::make_ascii_uppercase,
            _ => return Ok(false),
        };
        let mut stable = false;
        loop {
            let mut value = slot.borrow_mut();
            let Value::Bytes(data) = &mut *value else {
                unreachable!()
            };
            // Shared strings include aliases, literals and table keys. Copy
            // before the first write, then reuse storage between checkpoints.
            let bytes = Rc::make_mut(data);
            // Match the storage reported by collectgarbage("count").
            if bytes.capacity() > bytes.len() {
                *bytes = bytes.as_slice().to_vec();
            }
            loop {
                vm.tick()?;
                #[cfg(feature = "c-host")]
                if vm.debug_state.hook_enabled {
                    return Ok(false);
                }
                let cost = bytes.len().saturating_add(24);
                // ASCII case conversion is idempotent and reversal is its own
                // inverse. Never cross a GC checkpoint or delay interrupt
                // polling for more than one ordinary integer-loop batch.
                let mut steps = 1;
                if let (Value::Int(left), Value::Int(x), Value::Int(delta)) =
                    (&mut control.counter, &mut control.index, &control.step)
                {
                    let cap = if vm.gc_paused {
                        1024
                    } else {
                        vm.collector.charges_until_due(cost).min(1024)
                    };
                    (*left, *x, steps) = transform_batch(*left, *x, *delta, cap);
                }
                if transform_needed(native == Some("string.reverse"), steps) {
                    transform(bytes);
                }
                vm.collector.charge(cost.saturating_mul(steps));
                if !control.advance()? {
                    return Ok(true);
                }
                if !vm.gc_paused && vm.collector.due() {
                    break;
                }
            }
            // The outer statement already rooted the environment. The
            // hidden numeric control variables add no collectible roots.
            drop(value);
            if !vm.string_loop_checkpoint(stable) {
                return Ok(false);
            }
            stable = true;
        }
    }
}

#[test]
fn string_probes_leave_global_and_module_tables_lazy() -> super::Result<()> {
    let source = br#"
        local text = "abc"
        assert(type(text) == "string")
        assert(string.upper(text) == "ABC")
    "#;
    let mut vm = Lua::new_command();
    vm.mark_final_script();
    vm.run(source)?;
    for id in [0, super::Builtin::StringLib.id()] {
        assert!(super::TableSlot::get(&vm.tables[id]).is_none());
    }
    Lua::new().run(
        br#"
        local text = "abc"
        local calls = 0
        local function check()
            local _ENV = setmetatable({}, {__index = function(_, key)
                calls = calls + 1
                if key == "convert" then return string.reverse end
            end})
            local result = convert(text)
            return result
        end
        assert(check() == "cba" and calls == 1)
        "#,
    )?;
    Ok(())
}

#[test]
fn method_loop_rechecks_primitive_index_and_preserves_lookup_effects() -> super::Result<()> {
    let source = br#"local s='a\0bc'
for i=1,1027 do s=s:reverse() end
assert(s=='cb\0a')
for i=1,1026 do s=s:reverse() end
assert(s=='cb\0a')
local old=getmetatable('')
local n=0
debug.setmetatable('', {__index=function(_,k)
    n=n+1
    return old.__index[k]
end})
for i=1,19 do s=s:reverse() end
debug.setmetatable('',old)
assert(n==19 and s=='a\0bc')
print(n)
"#;
    let p = crate::codegen::compile_chunk(source, b"=methods")?;
    crate::validate::validate(&p)?;
    let mut source_vm = Lua::new();
    source_vm.run(source)?;
    assert_eq!(source_vm.take_output(), b"19\n");
    let mut registers = Lua::new();
    registers.run_bytecode(&crate::chunk::dump(&p, false)?)?;
    assert_eq!(registers.take_output(), b"19\n");
    Ok(())
}

#[test]
fn joined_string_operands_follow_the_new_cell_on_direct_calls_and_loops() -> super::Result<()> {
    let source = br#"
        local x,y='old','abc'
        local function donor() return y end
        local function f()
            local before=x
            debug.upvaluejoin(f,1,donor,1)
            local direct=string.upper(x)
            for i=1,1025 do x=string.reverse(x) end
            return before,direct,x
        end
        local a,b,c=f()
        assert(a=='old' and b=='ABC' and c=='cba')
        assert(x=='old' and y=='cba')
    "#;
    Lua::new().run(source)?;
    let p = crate::codegen::compile_chunk(source, b"=joined-string")?;
    Lua::new().run_bytecode(&crate::chunk::dump(&p, false)?)?;
    Ok(())
}
