//! View lexical bindings without copying their values. Numeric levels count
//! down from the active native debug call, just like the Lua stack API.
use super::debug::debug_integer;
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

// getlocal sees all arguments. setlocal truncates its stack to the
// optional thread, level, position and replacement before lookup.
fn temporary(index: usize, argc: usize, write: bool, thread: bool) -> bool {
    index < argc && (!write || index < if thread { 4 } else { 3 })
}

impl Lua {
    pub(super) fn debug_local(
        &mut self,
        write: bool,
        raw: &[Value],
        library: bool,
    ) -> Result<Values> {
        let (thread, args) = match raw {
            [Value::Thread(id), tail @ ..] => (Some(*id), tail),
            _ => (None, raw),
        };
        let target = at(args, 0);
        let n = debug_integer(integer(&at(args, 1))?);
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
        let level =
            usize::try_from(debug_integer(integer(&target)?)).map_err(|_| "level out of range")?;
        let replacement = if write {
            Some(args.get(2).ok_or("value expected")?.clone())
        } else {
            None
        };
        #[cfg(feature = "c-host")]
        if let Some(id) = thread {
            let slots = if level == 0 && self.threads.visible_callback(id) {
                Some(self.host_slots(id))
            } else {
                self.threads.failed_parent(id, level)
            };
            if let Some(slots) = slots {
                let Some(slot) = slots.get_mut(index) else {
                    return Ok(vec![Value::Nil]);
                };
                let name = bytes("(C temporary)");
                if let Some(value) = replacement {
                    *slot = value;
                    return Ok(vec![name]);
                }
                return Ok(vec![name, slot.clone()]);
            }
        }
        if library && level == 0 && thread.is_none_or(|id| id == self.threads.current) {
            if !temporary(index, raw.len(), write, thread.is_some()) {
                return Ok(vec![Value::Nil]);
            }
            // This call's own C temporaries expire as it returns. For a
            // write only the name remains observable to the caller.
            let name = bytes("(C temporary)");
            return Ok(if write {
                vec![name]
            } else {
                vec![name, raw[index].clone()]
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
fn debug_positions_narrow_before_slot_selection() -> Result<()> {
    let src = br#"
        local big = 0x100000001
        local function inspect(a, ...)
            local name,v = debug.getlocal(big,big)
            assert(name=="a" and v==11)
            assert(debug.getinfo(big, "u").nparams==1)
            assert(debug.setlocal(big,big,42)=="a" and a==42)
            name,v = debug.getlocal(1,math.maxinteger)
            assert(name=="(vararg)" and v==23)
            assert(debug.setlocal(1,-big,33)=="(vararg)" and (...)==33)
            assert(debug.getlocal(1,math.mininteger)==nil)
            assert(debug.getlocal(1,0x80000000)==nil)
            assert(debug.getinfo(math.maxinteger)==nil)
        end
        inspect(11,23)
        assert(debug.getlocal(inspect,big)=="a")
        local function make(n) return function() return n end end
        local left,right = make(1),make(2)
        assert(debug.getupvalue(left,big)=="n")
        assert(debug.setupvalue(left,big,3)=="n" and left()==3)
        assert(debug.upvalueid(left,big)==debug.upvalueid(left,1))
        debug.upvaluejoin(left,big,right,big)
        assert(left()==2)

        local function run()
            local self = coroutine.running()
            local tag = "(C temporary)"
            local k,v = debug.getlocal(self,0,1)
            assert(k==tag and v==self)
            k,v = debug.getlocal(0,4,"extra",false)
            assert(k==tag and v==false)
            k,v = debug.getlocal(self,0,4,"extra")
            assert(k==tag and v=="extra")
            assert(debug.setlocal(0,1,"discarded")==tag)
            assert(debug.setlocal(0,3,nil)==tag)
            assert(debug.setlocal(0,4,true,"extra")==nil)
            assert(debug.setlocal(self,0,4,nil)==tag)
            assert(debug.setlocal(self,0,5,true,"extra")==nil)
            assert(debug.setlocal(0,-1,nil)==nil)
            assert(debug.setlocal(self,0,0,nil)==nil)
        end
        run()
        coroutine.wrap(run)()
    "#;
    Lua::new().run(src)?;
    let proto = crate::codegen::compile_chunk(src, b"=debug-indices")?;
    Lua::new().run_bytecode(&crate::chunk::dump(&proto, false)?)?;
    Ok(())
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
