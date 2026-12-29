//! View lexical bindings without copying their values. Numeric levels count
//! down from the active native debug call, just like the Lua stack API.
use super::{Env, Lua, Rc, RefCell, Result, Slot, Value, Values, Varargs, at, bytes};
use crate::stdlib::integer;

pub(super) type Bindings = Rc<Vec<(Rc<str>, Slot)>>;
pub(super) type Extra = Rc<RefCell<Values>>;

#[derive(Default)]
pub(super) struct Locals {
    bindings: Bindings,
    extra: Option<Extra>,
}

impl Locals {
    pub(super) fn source(&mut self, env: &Env) {
        self.bindings = env.bindings.clone();
        self.extra = match &env.varargs {
            Varargs::Hidden(args) => Some(args.clone()),
            _ => None,
        };
    }

    pub(super) fn registers(&mut self, proto: &crate::chunk::Proto, pc: usize, regs: &[Slot], extra: &Extra) {
        let bindings = Rc::make_mut(&mut self.bindings);
        bindings.clear();
        let active = proto.debug.locals.iter().filter(|v| (v.start_pc..v.end_pc).contains(&(pc as u32)));
        for (local, slot) in active.zip(regs) {
            let label = local.name.as_deref().unwrap_or(b"(temporary)");
            bindings.push((Rc::from(String::from_utf8_lossy(label).as_ref()), slot.clone()));
        }
        self.extra = Some(extra.clone());
    }
}

impl Lua {
    pub(super) fn debug_local(&mut self, write: bool, args: &[Value]) -> Result<Values> {
        let (thread,args) = match args {
            [Value::Thread(id), tail @ ..] => (Some(*id), tail),
            _ => (None, args),
        };
        let target = at(args,0);
        let n = integer(&at(args,1))?;
        let index = usize::try_from(n.wrapping_sub(1)).unwrap_or(usize::MAX);
        if !write {
            if let Value::Function(id) = target {
                let label = if let Some(f) = self.byte_functions.get(&id) {
                    f.proto.debug.locals.iter().take(usize::from(f.proto.num_params))
                        .nth(index).and_then(|v| v.name.clone()).map(Value::bytes)
                } else {
                    self.functions[id].as_ref().and_then(|f| f.params.get(index)).map(|s| bytes(s))
                };
                return Ok(vec![label.unwrap_or(Value::Nil)]);
            }
            if matches!(target, Value::Native(_)) { return Ok(vec![Value::Nil]); }
        }
        let level = usize::try_from(integer(&target)?).map_err(|_| "level out of range")?;
        let replacement = if write {Some(args.get(2).ok_or("value expected")?.clone())} else {None};
        if level==0 && thread.is_none() && !write {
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
        let frame = state.locals.iter().rev().nth(level).ok_or("level out of range")?;
        if n < 0 {
            let Some(extra) = &frame.extra else {return Ok(vec![Value::Nil]);};
            let mut values = extra.borrow_mut();
            let Some(slot) = values.get_mut((n.unsigned_abs()-1) as usize) else {return Ok(vec![Value::Nil]);};
            let name = bytes("(vararg)");
            if let Some(v) = replacement {
                *slot=v;
                return Ok(vec![name]);
            }
            return Ok(vec![name,slot.clone()]);
        }
        let Some((name,slot)) = frame.bindings.get(index) else {return Ok(vec![Value::Nil]);};
        if let Some(v)=replacement {
            slot.replace(v);
            return Ok(vec![bytes(name)]);
        }
        Ok(vec![bytes(name),slot.borrow().clone()])
    }
}

#[test]
fn inspect_live_values_and_parameters() -> Result<()> {
    let src=br#"
        local function f(a,b,...)
            local d=debug
            assert(d.getlocal(1,1)=='a')
            assert(d.setlocal(1,2,20)=='b')
            local k,v=d.getlocal(1,-1)
            assert(k=='(vararg)' and v==9)
            assert(d.setlocal(1,-1,22)=='(vararg)')
            return b+(...)
        end
        assert(debug.getlocal(f,2)=='b' and f(1,2,9)==42)
    "#;
    Lua::new().run(src)?;
    let proto=crate::codegen::compile_chunk(src,b"@test.lua")?;
    Lua::new().run_bytecode(&crate::chunk::dump(&proto,false)?)?;
    Ok(())
}
