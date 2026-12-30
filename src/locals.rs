//! View lexical bindings without copying their values. Numeric levels count
//! down from the active native debug call, just like the Lua stack API.
use super::{Env, Key, Lua, Rc, RefCell, Result, Slot, Value, Values, Varargs, at, bytes};
use crate::stdlib::integer;

pub(super) type Bindings = Rc<Vec<(Rc<str>, Slot)>>;
pub(super) type Extra = Rc<RefCell<Values>>;

// An empty list has no entry that a debugger could replace. Keep that
// case allocation-free while retaining shared cells for nonempty lists.
pub(super) fn shared_extra(values: Values) -> Option<Extra> {
    (!values.is_empty()).then(|| Rc::new(RefCell::new(values)))
}

pub(super) fn with_extra<T>(extra: Option<&Extra>, read: impl FnOnce(&[Value]) -> T) -> T {
    match extra {
        Some(values) => read(&values.borrow()),
        None => read(&[]),
    }
}

pub(super) fn extra_field(extra: Option<&Extra>, key: Option<Key>) -> Value {
    with_extra(extra, |values| match key {
        Some(Key::Int(i)) if i > 0 => usize::try_from(i - 1)
            .ok()
            .map_or(Value::Nil, |n| at(values, n)),
        Some(Key::Bytes(name)) if name.as_slice() == b"n" => Value::Int(values.len() as i64),
        _ => Value::Nil,
    })
}

struct RegisterView {
    function: Rc<super::bytevm::ByteFn>,
    pc: usize,
    regs: Rc<Vec<Slot>>,
    limit: usize,
}

#[derive(Default)]
pub(super) struct Locals {
    pub(super) redirects: u8,
    pub(super) tail_call: bool,
    pub(super) transfer: (usize, usize),
    pub(super) bindings: Bindings,
    extra: Option<Extra>,
    view: Option<RegisterView>,
}

impl Locals {
    pub(super) fn empty(bindings: Bindings) -> Self {
        Self {
            redirects: 0,
            tail_call: false,
            transfer: (0, 0),
            bindings,
            extra: None,
            view: None,
        }
    }

    pub(super) fn source(&mut self, env: &Env) {
        self.view = None;
        self.bindings = env.bindings.clone();
        self.extra = match &env.varargs {
            Varargs::Hidden(args) => args.clone(),
            _ => None,
        };
    }

    // Store a shared view of the slots. The common CALL path neither
    // scans the local table nor allocates strings for the debugger.
    pub(super) fn registers(
        &mut self,
        function: &Rc<super::bytevm::ByteFn>,
        pc: usize,
        regs: &Rc<Vec<Slot>>,
        extra: Option<&Extra>,
        limit: usize,
    ) {
        self.extra = extra.filter(|_| function.proto.flags & 1 != 0).cloned();
        self.view = Some(RegisterView {
            function: function.clone(),
            pc,
            regs: regs.clone(),
            limit,
        });
    }

    // Return hooks run after the activation's ordinary roots have gone
    // away. Trace the live slots themselves so debug.setlocal remains safe
    // across multiple collections inside the same hook.
    pub(super) fn root_for_hook(&self, roots: &mut super::gc::Roots) {
        for (_, slot) in self.bindings.iter() {
            roots.slot(slot);
        }
        if let Some(values) = &self.extra {
            roots.extra(values);
        }
    }

    pub(super) fn materialize(&mut self) {
        let Some(RegisterView {
            function,
            pc,
            regs,
            limit,
        }) = self.view.take()
        else {
            return;
        };
        let proto = &function.proto;
        let bindings = Rc::make_mut(&mut self.bindings);
        bindings.clear();
        let active = proto
            .debug
            .locals
            .iter()
            .filter(|v| (v.start_pc..v.end_pc).contains(&(pc as u32)));
        for (local, slot) in active.zip(regs.iter()) {
            let label = local.name.as_deref().unwrap_or(b"(temporary)");
            bindings.push((
                Rc::from(String::from_utf8_lossy(label).as_ref()),
                slot.clone(),
            ));
        }
        let visible = limit.min(regs.len());
        if visible > bindings.len() {
            let label: Rc<str> = Rc::from("(temporary)");
            bindings.extend(
                regs[bindings.len()..visible]
                    .iter()
                    .map(|slot| (label.clone(), slot.clone())),
            );
        }
    }
}

impl Lua {
    pub(super) fn debug_local(&mut self, write: bool, args: &[Value]) -> Result<Values> {
        let (thread, args) = match args {
            [Value::Thread(id), tail @ ..] => (Some(*id), tail),
            _ => (None, args),
        };
        let target = at(args, 0);
        let n = integer(&at(args, 1))?;
        let index = usize::try_from(n.wrapping_sub(1)).unwrap_or(usize::MAX);
        if !write {
            if let Value::Function(id) = target {
                let label = if let Some(f) = self.byte_functions.get(&id) {
                    f.proto
                        .debug
                        .locals
                        .iter()
                        .take(usize::from(f.proto.num_params))
                        .nth(index)
                        .and_then(|v| v.name.clone())
                        .map(Value::bytes)
                } else {
                    self.functions[id]
                        .as_ref()
                        .and_then(|f| f.params.get(index))
                        .map(|s| bytes(s))
                };
                return Ok(vec![label.unwrap_or(Value::Nil)]);
            }
            if matches!(target, Value::Native(_)) {
                return Ok(vec![Value::Nil]);
            }
        }
        let level = usize::try_from(integer(&target)?).map_err(|_| "level out of range")?;
        let replacement = if write {
            Some(args.get(2).ok_or("value expected")?.clone())
        } else {
            None
        };
        #[cfg(feature = "c-host")]
        if level == 0
            && let Some(id) = thread
            && self.threads.visible_callback(id)
        {
            let Some(slot) = self.host_slots(id).get_mut(index) else {
                return Ok(vec![Value::Nil]);
            };
            let name = bytes("(C temporary)");
            if let Some(value) = replacement {
                *slot = value;
                return Ok(vec![name]);
            }
            return Ok(vec![name, slot.clone()]);
        }
        if level == 0 && thread.is_none() && !write {
            return Ok(match args.get(index) {
                Some(v) => vec![bytes("(C temporary)"), v.clone()],
                None => vec![Value::Nil],
            });
        }
        let state = if let Some(thread) = thread {
            self.threads.debug_for(thread, &mut self.debug_state)
        } else {
            &mut self.debug_state
        };
        let frame = state
            .locals
            .iter_mut()
            .rev()
            .nth(level)
            .ok_or("level out of range")?;
        frame.materialize();
        if n < 0 {
            let Some(extra) = &frame.extra else {
                return Ok(vec![Value::Nil]);
            };
            let mut values = extra.borrow_mut();
            let Some(slot) = values.get_mut((n.unsigned_abs() - 1) as usize) else {
                return Ok(vec![Value::Nil]);
            };
            let name = bytes("(vararg)");
            if let Some(v) = replacement {
                *slot = v;
                return Ok(vec![name]);
            }
            return Ok(vec![name, slot.clone()]);
        }
        let Some((name, slot)) = frame.bindings.get(index) else {
            return Ok(vec![Value::Nil]);
        };
        if let Some(v) = replacement {
            slot.replace(v);
            return Ok(vec![bytes(name)]);
        }
        Ok(vec![bytes(name), slot.borrow().clone()])
    }
}

#[test]
fn inspect_live_values_and_parameters() -> Result<()> {
    let src = br#"
        local function f(a,b,...)
            local d=debug
            assert(d.getlocal(1,1)=='a')
            assert(d.getlocal(1,3)=='(vararg table)' and d.getlocal(1,4)=='d')
            assert(d.setlocal(1,2,20)=='b')
            local k,v=d.getlocal(1,-1)
            assert(k=='(vararg)' and v==9)
            assert(d.setlocal(1,-1,22)=='(vararg)')
            return b+(...)
        end
        assert(debug.getlocal(f,2)=='b' and f(1,2,9)==42)
    "#;
    Lua::new().run(src)?;
    let proto = crate::codegen::compile_chunk(src, b"@test.lua")?;
    Lua::new().run_bytecode(&crate::chunk::dump(&proto, false)?)?;
    Ok(())
}

#[test]
fn repeat_bindings_live_through_closing_handlers() -> Result<()> {
    Lua::new().run(
        br#"
        local observations={}
        local function visit(done)
            repeat
                local x=11
                local guard <close> = setmetatable({}, {__close=function()
                    local name,value=debug.getlocal(2,2)
                    assert(name=='x' and value==11)
                    observations[#observations+1]=debug.getlocal(2,3)
                    done=true
                end})
            until done
        end
        visit(false)
        assert(#observations==2 and observations[1]=='guard' and observations[2]=='guard')
    "#,
    )?;
    Ok(())
}

#[test]
fn debug_replaced_varargs_survive_nested_collection() -> Result<()> {
    let source = br#"
        local function replace()
            assert(debug.setlocal(2, -1, {answer=42}))
            collectgarbage("collect")
        end
        local function inspect(...)
            replace()
            assert((...).answer==42)
        end
        inspect(false)
    "#;
    Lua::new().run(source)?;
    let proto = crate::codegen::compile_chunk(source, b"@gc.lua")?;
    Lua::new().run_bytecode(&crate::chunk::dump(&proto, false)?)?;
    Ok(())
}
