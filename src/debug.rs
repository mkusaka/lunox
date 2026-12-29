//! Call/return hooks and inspection of active Lua functions.
use super::{Key, Lua, Result, Slot, Value, Values, at, bytes, render, table_id};
use crate::stdlib::integer;

#[derive(Default)]
pub(super) struct DebugState {
    pub(super) hook: Option<Value>,
    mask: Vec<u8>,
    busy: bool,
    stack: Values,
}

impl Lua {
    fn hook(&mut self, event: &str) -> Result<()> {
        if self.debug_state.busy || !self.debug_state.mask.contains(&event.as_bytes()[0]) {
            return Ok(());
        }
        if let Some(f) = self.debug_state.hook.clone() {
            self.debug_state.busy = true;
            let result = self.call(f, vec![bytes(event), Value::Nil]);
            self.debug_state.busy = false;
            result?;
        }
        Ok(())
    }

    pub(super) fn debug_call(&mut self, f: Value, args: Values) -> Result<Values> {
        self.debug_state.stack.push(f.clone());
        let result = self.hook("call").and_then(|()| self.dispatch(f, args)).and_then(|v| {
            self.hook("return")?;
            Ok(v)
        });
        self.debug_state.stack.pop();
        result
    }

    fn upvalue_at(&self, id: usize, index: usize) -> Option<(Value, Slot)> {
        if let Some(f) = self.byte_functions.get(&id) {
            let name = f.proto.debug.upvalue_names.get(index).and_then(Option::as_ref)
                .cloned().unwrap_or_default();
            return Some((Value::Bytes(name), f.upvalues.get(index)?.clone()));
        }
        let f = self.functions.get(id)?.as_ref()?;
        let mut keys: Vec<_> = f.locals.keys().collect();
        keys.sort_unstable_by_key(|s| (s.as_str() != "_ENV", *s));
        let name = *keys.get(index)?;
        Some((bytes(name), f.locals.get(name)?.clone()))
    }

    fn info(&mut self, target: Value, options: Value) -> Result<Value> {
        let f = match target {
            Value::Native(_) | Value::Function(_) => target,
            v => {
                let level = integer(&v)?;
                let Some(f) = self.debug_state.stack.iter().rev().nth(level as usize) else {
                    return Ok(Value::Nil);
                };
                f.clone()
            }
        };
        let opts = match options {
            Value::Nil => b"flnSrtu".to_vec(),
            Value::Bytes(v) if v.iter().all(|b| b"flnSrtu".contains(b)) => v,
            _ => return Err("invalid debug options".into()),
        };
        let id = self.guest_table()?;
        let mut what = "C";
        let mut source = bytes("=[C]");
        let (mut first, mut last, mut nups, mut params, mut vararg) = (-1, -1, 0, 0, true);
        if let Value::Function(index) = f {
            if let Some(func) = self.byte_functions.get(&index) {
                let p = &func.proto;
                first = i64::from(p.line_defined);
                last = i64::from(p.last_line_defined);
                what = if first == 0 { "main" } else { "Lua" };
                source = p.source.clone().map(Value::Bytes).unwrap_or_else(|| bytes("=?"));
                nups = p.upvalues.len();
                params = usize::from(p.num_params);
                vararg = p.flags & 3 != 0;
            } else if let Some(func) = self.functions[index].as_ref() {
                what = "Lua";
                source = bytes("=?");
                nups = func.locals.len();
                params = func.params.len();
                vararg = func.variadic.is_some();
            }
        }
        for (flag, key, value) in [
            (b'S', "what", bytes(what)), (b'S', "source", source),
            (b'S', "linedefined", Value::Int(first)), (b'S', "lastlinedefined", Value::Int(last)),
            (b'f', "func", f), (b'u', "nups", Value::Int(nups as i64)),
            (b'u', "nparams", Value::Int(params as i64)), (b'u', "isvararg", Value::Bool(vararg)),
            (b'l', "currentline", Value::Int(-1)),
        ] {
            if opts.contains(&flag) {
                self.set(id, Key::Bytes(key.as_bytes().to_vec()), value);
            }
        }
        Ok(Value::Table(id))
    }

    pub(super) fn debug_library(&mut self, name: &str, args: &[Value]) -> Result<Values> {
        let first = at(args, 0);
        let result = match name {
            "debug.getmetatable" => match first {
                Value::Table(id) => self.metatables.get(&id).copied().map(Value::Table).unwrap_or(Value::Nil),
                _ => Value::Nil,
            },
            "debug.setmetatable" => {
                let id = table_id(first.clone())?;
                match args.get(1) {
                    Some(Value::Nil) => { self.metatables.remove(&id); }
                    Some(Value::Table(mt)) => { self.metatables.insert(id, *mt); }
                    _ => return Err("table or nil expected".into()),
                }
                first
            }
            "debug.getinfo" => self.info(first, at(args, 1))?,
            "debug.getupvalue" | "debug.setupvalue" => {
                let Value::Function(id) = first else {
                    if matches!(first, Value::Native(_)) { return Ok(vec![]); }
                    return Err("function expected".into());
                };
                let index = integer(&at(args, 1))?.wrapping_sub(1) as usize;
                let Some((key, slot)) = self.upvalue_at(id, index) else { return Ok(vec![]); };
                if name == "debug.getupvalue" { return Ok(vec![key, slot.borrow().clone()]); }
                slot.replace(args.get(2).ok_or("missing upvalue")?.clone());
                key
            }
            "debug.sethook" => {
                match first {
                    Value::Nil => { self.debug_state.hook = None; self.debug_state.mask.clear(); }
                    Value::Native(_) | Value::Function(_) => {
                        let Value::Bytes(mask) = at(args, 1) else { return Err("mask expected".into()); };
                        if mask.contains(&b'l') || args.get(2).is_some_and(|n| *n != Value::Int(0)) {
                            return Err("line and count hooks are unsupported".into());
                        }
                        self.debug_state.mask = b"cr".iter().copied().filter(|c| mask.contains(c)).collect();
                        self.debug_state.hook = Some(first);
                    }
                    _ => return Err("function expected".into()),
                }
                return Ok(vec![]);
            }
            "debug.gethook" => {
                if let Some(f) = self.debug_state.hook.clone() {
                    return Ok(vec![f, Value::Bytes(self.debug_state.mask.clone()), Value::Int(0)]);
                }
                Value::Nil
            }
            "debug.traceback" => {
                let mut text = match first {
                    Value::Nil => Vec::new(),
                    Value::Bytes(_) | Value::Int(_) | Value::Float(_) => {
                        let mut s = render(&first);
                        s.push(b'\n');
                        s
                    }
                    _ => return Ok(vec![first]),
                };
                let level = match args.get(1) { None | Some(Value::Nil) => 1, Some(v) => integer(v)?.max(0) as usize };
                text.extend_from_slice(b"stack traceback:");
                for caller in self.debug_state.stack.iter().rev().skip(level) {
                    text.extend_from_slice(b"\n\t");
                    text.extend(render(caller));
                }
                Value::Bytes(text)
            }
            _ => return Err("unknown debug function".into()),
        };
        Ok(vec![result])
    }
}

#[test]
fn inspection_and_hook_reentrancy() -> Result<()> {
    Lua::new().run(br#"
        local d = require'debug'
        local t,mt = {},{__metatable='private'}
        assert(d.setmetatable(t,mt)==t and getmetatable(t)=='private' and d.getmetatable(t)==mt)
        local function f(a,b,...) return a+b end
        local i=d.getinfo(f,'ufS')
        assert(i.func==f and i.nparams==2 and i.isvararg and i.what=='Lua')
        local count=0
        local function hook(e) assert(e=='call' or e=='return') count=count+1 end
        d.sethook(hook,'cr')
        assert(d.gethook()==hook)
        f(1,2)
        d.sethook()
        assert(count>2 and d.gethook()==nil)
        local g=load('return x',nil,nil,{x=3})
        assert(d.setupvalue(g,1,{x=42})=='_ENV' and g()==42)
        assert(d.traceback('hello'):match('^hello'))
    "#)?;
    Ok(())
}
