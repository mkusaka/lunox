//! Specialize short integer FORPREP bodies using the loaded instructions.
//! Leave the final iteration to dispatch. It sets CALL temporaries, top,
//! debug positions and the final index exactly as an ordinary last trip.
//! Never cross a checkpoint at which guest code could change an operand.
use super::{ByteFn, Frame, Instruction as I, Lua, Opcode::*, Rc, Result, Slot, Value};
use Value::Int;

// A method can bypass lookup only when the current string metatable
// delegates to a table and the method is present in that table itself.
fn raw_string_method(vm: &Lua, receiver: &Value, name: &[u8]) -> Option<Value> {
    if !matches!(receiver, Value::Bytes(_)) {
        return None;
    }
    let Value::Table(id) = vm.metamethod(receiver, "__index")? else {
        return None;
    };
    vm.lookup_field(id, name)
}

enum Update {
    AddIndex,
    Add(i64),
    Index(i64),
    Constant(i64),
}

impl Update {
    fn offset(self, n: i64) -> Option<Self> {
        Some(match self {
            Self::Add(v) => Self::Add(v.wrapping_add(n)),
            Self::Index(v) => Self::Index(v.wrapping_add(n)),
            Self::Constant(v) => Self::Constant(v.wrapping_add(n)),
            Self::AddIndex => return None,
        })
    }

    fn batch(&self, value: i64, index: i64, step: i64, n: i64) -> i64 {
        match *self {
            Self::AddIndex => {
                // The triangle fits in i64 since batches contain at most
                // 1024 steps. Reduce modulo 2^64 after dividing by two.
                let triangle = n * (n - 1) / 2;
                value
                    .wrapping_add(index.wrapping_mul(n))
                    .wrapping_add(step.wrapping_mul(triangle))
            }
            Self::Add(delta) => value.wrapping_add(n.wrapping_mul(delta)),
            Self::Index(delta) => index
                .wrapping_add(step.wrapping_mul(n - 1))
                .wrapping_add(delta),
            Self::Constant(c) => c,
        }
    }
}

enum Plan {
    Write(usize, Update, Option<(Slot, i64)>),
    Store(usize, Update),
    Text(usize, &'static str),
}

fn integer(slot: &Slot) -> Option<i64> {
    if let Int(n) = *slot.borrow() {
        Some(n)
    } else {
        None
    }
}

fn update_integer(slot: &Slot, update: impl FnOnce(i64) -> i64) -> Option<()> {
    let mut slot = slot.borrow_mut();
    let Int(value) = &mut *slot else {
        return None;
    };
    *value = update(*value);
    Some(())
}

fn publish_integer(cell: &Slot, value: i64) {
    let mut slot = cell.borrow_mut();
    if let Int(current) = &mut *slot {
        *current = value;
    } else {
        drop(slot);
        cell.replace(Int(value));
    }
}

fn leaf<'a>(vm: &'a Lua, r: &Frame, base: usize, load: I) -> Option<&'a ByteFn> {
    if load.opcode().ok()? != Move || load.b() >= base {
        return None;
    }
    let Value::Function(id) = r.read(load.b()).ok()? else {
        return None;
    };
    let f = vm.byte_functions.get(&id)?;
    (f.proto.flags & 3 == 0).then_some(f)
}

// Resolve a single string operand without invoking guest code. The
// callee must remain independent of the overwritten destination and
// the loop control registers. Only raw table hits can prove this.
fn string_plan(vm: &Lua, r: &Frame, a: usize, dst: usize, head: I, args: &[u32]) -> Option<Plan> {
    #[cfg(feature = "c-host")]
    if vm.peer.as_ref().is_some_and(|peer| peer.custom_allocator) {
        return None;
    }
    let temp = a + 3;
    let callee = if args.is_empty() && head.opcode().ok()? == SelfOp && head.b() == dst {
        let Value::Bytes(name) = r.constant(head.c()).ok()? else {
            return None;
        };
        raw_string_method(vm, &r.read(dst).ok()?, &name)?
    } else {
        let (&arg, prefix) = args.split_last()?;
        let arg = I(arg);
        if arg.opcode().ok()? != Move || arg.a() != temp + 1 || arg.b() != dst {
            return None;
        }
        match (head.opcode().ok()?, prefix) {
            (Move, []) if head.b() < a => r.read(head.b()).ok()?,
            (Getfield, []) if head.b() < a => {
                let Value::Table(lib) = r.read(head.b()).ok()? else {
                    return None;
                };
                vm.get(lib, r.constant(head.c()).ok()?)
            }
            (Gettabup, [field]) => {
                let field = I(*field);
                if field.opcode().ok()? != Getfield || field.a() != temp || field.b() != temp {
                    return None;
                }
                let env = r.function.upvalues.get(head.b())?;
                if r.regs.get(temp..)?.iter().any(|s| Rc::ptr_eq(s, env)) {
                    return None;
                }
                let Value::Table(env) = *env.borrow() else {
                    return None;
                };
                let Value::Table(lib) = vm.get(env, r.constant(head.c()).ok()?) else {
                    return None;
                };
                vm.get(lib, r.constant(field.c()).ok()?)
            }
            _ => return None,
        }
    };
    match callee {
        Value::Native(name @ ("string.reverse" | "string.lower" | "string.upper")) => {
            Some(Plan::Text(dst, name))
        }
        _ => None,
    }
}

// ADDI already encodes a signed delta, even for source subtraction.
// For constant-pool operands, retain integer wraparound (including MIN)
// and decline float constants before touching the accumulator.
fn offset_delta(f: &ByteFn, op: I, helper: I) -> Option<i64> {
    match (op.opcode().ok()?, helper.opcode().ok()?) {
        (Addi, Mmbini) => Some(op.sc()),
        (kind @ (Addk | Subk), Mmbink) => {
            let crate::chunk::Constant::Int(n) = f.proto.constants.get(op.c())? else {
                return None;
            };
            Some(if kind == Subk { n.wrapping_neg() } else { *n })
        }
        _ => None,
    }
}

// Accept one-result straight-line functions only. Bind parameters to the
// actual MOVE sources, so shadowing and duplicate names need no special case.
fn call(vm: &Lua, r: &Frame, a: usize, body: &[u32]) -> Option<Plan> {
    let temp = a + 3;
    let (&last, prefix) = body.split_last()?;
    let (&call, moves) = prefix.split_last()?;
    let (last, call) = (I(last), I(call));
    let dst = last.a();
    if last.opcode().ok()? != Move
        || last.b() != temp
        || dst >= a
        || call.opcode().ok()? != Call
        || call.a() != temp
        || call.c() != 2
    {
        return None;
    }
    let (&head, args) = moves.split_first()?;
    if I(head).a() != temp {
        return None;
    }
    if call.b() == 2 && matches!(*r.regs.get(dst)?.borrow(), Value::Bytes(_)) {
        return string_plan(vm, r, a, dst, I(head), args);
    }
    integer(r.regs.get(dst)?)?;
    let f = leaf(vm, r, a, I(head))?;
    // An open inner call can feed an outer call if both are exact
    // unary projections. No varargs, missing arguments or discarded values.
    if call.b() == 0
        && let [inner, arg, invoke] = args
    {
        let (inner, arg, invoke) = (I(*inner), I(*arg), I(*invoke));
        let g = leaf(vm, r, a, inner)?;
        if inner.a() != temp + 1
            || arg.opcode().ok()? != Move
            || arg.a() != temp + 2
            || arg.b() != a + 2
            || invoke.opcode().ok()? != Call
            || invoke.a() != temp + 1
            || invoke.b() != 2
            || invoke.c() != 0
        {
            return None;
        }
        for function in [f, g] {
            let ret = I(*function.proto.code.first()?);
            if function.proto.num_params != 1 || ret.opcode().ok()? != Return1 || ret.a() != 0 {
                return None;
            }
        }
        return Some(Plan::Write(dst, Update::Index(0), None));
    }
    if call.b() != args.len() + 1 || args.len() != usize::from(f.proto.num_params) {
        return None;
    }
    for (i, &word) in args.iter().enumerate() {
        let m = I(word);
        if m.opcode().ok()? != Move || m.a() != temp + 1 + i || !(m.b() < a || m.b() == a + 2) {
            return None;
        }
    }
    let input = |n: usize| match I(*args.get(n)?).b() {
        k if k == a + 2 => Some(Update::Index(0)),
        k if k == dst => Some(Update::Add(0)),
        k => Some(Update::Constant(integer(r.regs.get(k)?)?)),
    };
    let code = &f.proto.code;
    let ins = |n: usize| code.get(n).copied().map(I);
    let ret =
        |n: usize, reg: usize| ins(n).is_some_and(|w| w.opcode() == Ok(Return1) && w.a() == reg);
    let first = ins(0)?;
    let update = match first.opcode().ok()? {
        Return1 => input(first.a())?,
        Loadi if ret(1, first.a()) => Update::Constant(first.sbx()),
        Addi | Addk | Subk if ret(2, first.a()) => {
            input(first.b())?.offset(offset_delta(f, first, ins(1)?)?)?
        }
        Getupval => {
            let (add, set) = (ins(1)?, ins(3)?);
            let tmp = first.a();
            let delta = offset_delta(f, add, ins(2)?)?;
            if add.b() != tmp
                || add.a() != tmp
                || set.opcode().ok()? != Setupval
                || set.a() != tmp
                || set.b() != first.b()
                || !ret(4, 0)
                || tmp == 0
                || !matches!(input(0)?, Update::Index(0))
            {
                return None;
            }
            let cell = f.upvalues.get(first.b())?;
            integer(cell)?;
            // Require the counter to be a distinct live outer register.
            if !r.regs[..a]
                .iter()
                .enumerate()
                .any(|(i, s)| i != dst && Rc::ptr_eq(s, cell))
            {
                return None;
            }
            return Some(Plan::Write(
                dst,
                Update::Index(0),
                Some((cell.clone(), delta)),
            ));
        }
        _ => return None,
    };
    Some(Plan::Write(dst, update, None))
}

fn resolve(vm: &Lua, r: &Frame, a: usize, len: usize) -> Option<Plan> {
    let code = &r.function.proto.code;
    let end = r.pc.checked_add(len)?;
    let jump = I(*code.get(end)?);
    if jump.opcode().ok()? != Forloop || jump.a() != a || jump.bx() != len + 1 {
        return None;
    }
    let body = code.get(r.pc..end)?;
    let op = I(*body.first()?);
    let dst = op.a();
    if len == 1 && op.opcode().ok()? == Settable && op.b() == a + 2 && !op.k() && dst < a {
        let Value::Table(id) = r.read(dst).ok()? else {
            return None;
        };
        if vm.table_metatable(id).is_some() {
            return None;
        }
        let source = if op.c() == a + 2 {
            Update::Index(0)
        } else if op.c() < a {
            Update::Constant(integer(r.regs.get(op.c())?)?)
        } else {
            return None;
        };
        return Some(Plan::Store(id, source));
    }
    if let [_, helper] = body
        && dst < a
    {
        integer(r.regs.get(dst)?)?;
        let helper = I(*helper);
        let update = if op.opcode().ok()? == Add && helper.opcode().ok()? == Mmbin {
            let reg = if op.b() == dst {
                op.c()
            } else if op.c() == dst {
                op.b()
            } else {
                return None;
            };
            if reg == a + 2 {
                Update::AddIndex
            } else if reg < a && reg != dst {
                Update::Add(integer(r.regs.get(reg)?)?)
            } else {
                return None;
            }
        } else {
            let delta = offset_delta(&r.function, op, helper)?;
            match op.b() {
                reg if reg == dst => Update::Add(delta),
                reg if reg == a + 2 => Update::Index(delta),
                reg if reg < a => Update::Constant(integer(r.regs.get(reg)?)?.wrapping_add(delta)),
                _ => return None,
            }
        };
        return Some(Plan::Write(dst, update, None));
    }
    call(vm, r, a, body)
}

pub(super) fn accelerate(vm: &mut Lua, r: &Frame, a: usize, len: usize) -> Result<()> {
    if vm.budget.is_some()
        || vm.debug_state.hook_enabled
        || vm.collector.due()
        || vm.depth >= 16
        || vm.test_heap.is_some()
        // Both ordinary and suspendable frames now have closure owners.
        // A host can also resume thread zero. Its yield depth stays set.
        || vm.threads.current != 0
        || vm.threads.yield_depth.is_some()
        || !vm.upvalue_ids.joined.is_empty()
        || r.top.is_some()
    {
        return Ok(());
    }
    let counter = r.reg(a)?;
    let index = r.reg(a + 2)?;
    let (Some(rem), Some(step), Some(mut x)) =
        (integer(counter), integer(r.reg(a + 1)?), integer(index))
    else {
        return Ok(());
    };
    let mut count = rem as u64;
    if count < 8 {
        return Ok(());
    }
    let Some(plan) = resolve(vm, r, a, len) else {
        return Ok(());
    };
    let mut stable = false;
    while count != 0 {
        vm.tick()?;
        #[cfg(feature = "c-host")]
        if vm.debug_state.hook_enabled {
            break;
        }
        let mut n = count.min(1024) as i64;
        match &plan {
            Plan::Write(dst, op, effect) => {
                let slot = r.reg(*dst)?;
                update_integer(slot, |value| op.batch(value, x, step, n))
                    .ok_or("invalid loop accumulator")?;
                if let Some((slot, delta)) = effect {
                    update_integer(slot, |value| value.wrapping_add(n.wrapping_mul(*delta)))
                        .ok_or("invalid loop upvalue")?;
                }
            }
            Plan::Store(id, Update::Index(0)) if step == 1 => {
                vm.loop_store_run(*id, x, n as usize)?;
            }
            Plan::Store(id, source) => {
                for offset in 0..n {
                    let index = x.wrapping_add(offset.wrapping_mul(step));
                    vm.loop_store(*id, index, source.batch(0, index, 0, 1))?;
                }
            }
            Plan::Text(dst, name) => {
                let value = r.read(*dst)?;
                let Value::Bytes(data) = &value else {
                    return Err("invalid loop string".into());
                };
                // Every skipped call still allocates its result. Stop at
                // the collection that the ordinary loop would reach.
                let cost = data.len().saturating_add(24);
                if !vm.gc_paused {
                    n = n.min(vm.collector.charges_until_due(cost).min(1024) as i64);
                }
                vm.collector.charge(cost.saturating_mul(n as usize));
                // Case conversion is idempotent and two reversals cancel.
                // Execute the real native at most once per batch and leave
                // the input aliases alone.
                let needed = if *name == "string.reverse" {
                    n % 2 == 1
                } else {
                    count == rem as u64
                };
                if needed {
                    let values = crate::stdlib::call(name, vec![value])?;
                    r.write(*dst, super::at(&values, 0))?;
                }
            }
        }
        x = x.wrapping_add(step.wrapping_mul(n));
        count -= n as u64;
        publish_integer(counter, count as i64);
        publish_integer(index, x);
        if matches!(plan, Plan::Text(..)) && !vm.gc_paused && vm.collector.due() {
            // The skipped CALL overwrites its operands and kills every
            // register above them, so none may keep an object alive.
            if !stable {
                for dead in r.regs.iter().skip(a + 3) {
                    dead.replace(Value::Nil);
                }
            }
            if !vm.string_loop_checkpoint(stable) {
                break;
            }
            stable = true;
        }
    }
    Ok(())
}

#[test]
fn integer_offsets_preserve_wrapping_commutation_and_float_fallback() -> Result<()> {
    let source = br#"local n=math.maxinteger
for i=1,3099 do n=n+512 end
print(n)
for i=1,1026 do n=i+n end
print(n)
for i=1,1026 do n=n-129 end
print(n)
for i=1,1026 do n=i+32768 end
print(n)
local function f(x) return x-5000 end
for i=1,1026 do n=f(n) end
print(n)
local t=0
for i=1,1030 do t=t+1000.5 end
print(t,math.type(t))
local a=1
for i=1,9 do a=a+a end
print(a)
"#;
    let p = crate::codegen::compile_chunk(source, b"=offsets")?;
    crate::validate::validate(&p)?;
    let mut vm = Lua::new();
    vm.run_bytecode(&crate::chunk::dump(&p, true)?)?;
    let expected = b"-9223372036853189121\n-9223372036852662270\n-9223372036852794624\n33794\n-5096206\n1030515.0\tfloat\n512\n";
    assert_eq!(vm.take_output(), expected);
    Ok(())
}

#[test]
fn string_loop_resolves_local_aliases_without_skipping_proxy_callbacks() -> Result<()> {
    let source = br#"local lib=string
local rev=string.reverse
local s='aB\0c\255'
local alias=s
for i=1,1029 do s=rev(s) end
for i=1,2048 do s=lib.upper(s) end
assert(s=='\255C\0BA' and alias=='aB\0c\255')
for i=1,1026 do s=s:lower() end
assert(s=='\255c\0ba')
for i=1,1033 do s=string.reverse(s) end
assert(s=='ab\0c\255')
local calls=0
local proxy=setmetatable({},{__index=function(t,k) calls=calls+1 return lib[k] end})
for i=1,19 do s=proxy.reverse(s) end
assert(calls==19 and s=='\255c\0ba')
print(calls)
"#;
    let p = crate::codegen::compile_chunk(source, b"=transforms")?;
    crate::validate::validate(&p)?;
    let mut vm = Lua::new();
    vm.run_bytecode(&crate::chunk::dump(&p, true)?)?;
    assert_eq!(vm.take_output(), b"19\n");
    Ok(())
}

#[test]
fn closed_form_matches_every_partial_batch_length() {
    for (x, step, initial) in [
        (1_i64, 1_i64, 0_i64),
        (i64::MIN, 7, i64::MAX),
        (i64::MAX, -3, i64::MIN),
        (17, i64::MIN, 123),
        (-11, i64::MAX, -555),
    ] {
        let (mut sum, mut index) = (initial, x);
        for n in 1..=1024 {
            sum = sum.wrapping_add(index);
            assert_eq!(Update::AddIndex.batch(initial, x, step, n), sum);
            assert_eq!(Update::Index(0).batch(initial, x, step, n), index);
            index = index.wrapping_add(step);
        }
    }
}

// Check the concrete full-batch path with arbitrary 64-bit inputs against
// a widened sum. The scalar coefficients are sum(0..1024) and 1024,
// so both products and the final sum fit in i128.
#[cfg(kani)]
#[kani::proof]
fn complete_batch_matches_widened_sum() {
    let x: i64 = kani::any();
    let delta: i64 = kani::any();
    let value: i64 = kani::any();
    let expected = i128::from(value) + 1024 * i128::from(x) + 523776 * i128::from(delta);
    assert_eq!(
        Update::AddIndex.batch(value, x, delta, 1024),
        expected as i64
    );
    let last = i128::from(x) + 1023 * i128::from(delta);
    assert_eq!(Update::Index(0).batch(value, x, delta, 1024), last as i64);
}

#[test]
fn owned_main_frame_batches_only_after_resuming_ordinary_dispatch() -> Result<()> {
    let source = b"local n=0; for i=1,17 do n=n+1 end; return n";
    let p = crate::codegen::compile_chunk(source, b"=owned")?;
    let pc = p
        .code
        .iter()
        .position(|word| I(*word).opcode() == Ok(Forprep))
        .unwrap();
    let prep = I(p.code[pc]);
    let a = prep.a();
    let mut vm = Lua::new();
    let function = Rc::new(ByteFn::loaded(p, Value::Table(0)));
    let mut r = Frame::new(function.clone(), vec![])?;
    let id = vm.alloc_function();
    vm.byte_functions.insert(id, function);
    r.owner = Some(id);
    r.pc = pc + 1;
    r.write(0, Int(0))?;
    r.write(a, Int(16))?;
    r.write(a + 1, Int(1))?;
    r.write(a + 2, Int(1))?;
    vm.threads.current = 1;
    accelerate(&mut vm, &r, a, prep.bx())?;
    vm.threads.current = 0;
    vm.threads.yield_depth = Some(1);
    accelerate(&mut vm, &r, a, prep.bx())?;
    vm.threads.yield_depth = None;
    vm.debug_state.hook_enabled = true;
    accelerate(&mut vm, &r, a, prep.bx())?;
    vm.debug_state.hook_enabled = false;
    vm.set_budget(Some(100));
    accelerate(&mut vm, &r, a, prep.bx())?;
    vm.set_budget(None);
    vm.upvalue_ids
        .joined
        .insert(id, r.function.upvalues.clone());
    accelerate(&mut vm, &r, a, prep.bx())?;
    vm.upvalue_ids.joined.remove(&id);
    assert_eq!(r.read(0)?, Int(0));
    accelerate(&mut vm, &r, a, prep.bx())?;
    assert_eq!(r.read(0)?, Int(16));
    assert_eq!(r.read(a)?, Int(0));
    assert_eq!(r.read(a + 2)?, Int(17));
    Ok(())
}

#[test]
fn projection_preserves_captured_argument_snapshots_and_destination_aliases() -> Result<()> {
    let source = br#"local n,c=0,2
local function nextval(x) c=c+7 return x*3 end
for i=4099,1,-2 do n=nextval(i) end
print(n,c)
local function capture(x) c=c+1 return x end
for i=1,2050 do n=capture(c) end
print(n,c)
local function alias(x) n=n+2 return x+1 end
for i=1,1030 do n=alias(n) end
print(n,c)
local function sub(x) return x-200 end
for i=1,1024 do n=sub(i) end
print(n)
"#;
    let mut vm = Lua::new();
    vm.run(source)?;
    assert_eq!(
        vm.take_output(),
        b"3\t14352\n16401\t16402\n17431\t16402\n824\n"
    );
    Ok(())
}

#[test]
fn commuted_accumulators_preserve_wrapping_and_decline_reversed_subtraction() -> Result<()> {
    let source = br#"local n=math.maxinteger
for i=8193,1,-2 do n=i+n end
print(n)
for i=1,1030 do n=i-n end
print(n)
local a=1
for i=1,9 do a=a+a end
print(a)
local b=13
for i=1,2049 do b=i~b end
print(b)
local c=7
for i=1,1025 do c=3*c end
print(c)
"#;
    let mut vm = Lua::new();
    vm.run(source)?;
    assert_eq!(
        vm.take_output(),
        b"-9223372036837990400\n-9223372036837989885\n512\n12\n-1260677205412802539\n"
    );
    Ok(())
}

#[test]
fn string_probes_leave_global_and_module_tables_lazy() -> Result<()> {
    let source = br#"
        local text = "abc"
        assert(type(text) == "string")
        assert(string.upper(text) == "ABC")
    "#;
    let mut vm = Lua::new_command();
    vm.mark_final_script();
    vm.run(source)?;
    for id in [0, crate::vm::Builtin::StringLib.id()] {
        assert!(crate::vm::TableSlot::get(&vm.tables[id]).is_none());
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
fn method_loop_rechecks_primitive_index_and_preserves_lookup_effects() -> Result<()> {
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
fn joined_string_operands_follow_the_new_cell_on_direct_calls_and_loops() -> Result<()> {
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
