//! Explicitly enabled interpreter for the stack programs in Lua's ltests.c.
//! Pointer tokens identify guest objects and never expose host addresses.
use super::{
    Flow, Key, Lua, Result, Value, Values, at, bytes, render, table_id, test_stack::ApiStack,
};
use crate::stdlib::{as_float, integer};
use Value::*;
use std::{cell::RefCell, rc::Rc};

fn take(s: &mut ApiStack, n: i64) -> Result<Values> {
    let start = s
        .values
        .len()
        .checked_sub(usize::try_from(n).map_err(|_| "negative count")?)
        .ok_or("stack underflow")?;
    Ok(s.values.split_off(start))
}
fn operand(s: &mut ApiStack) -> Result<Value> {
    let i = s.index()?;
    Ok(s.get(i))
}
fn transferred(values: Values) -> Values {
    values
        .into_iter()
        .map(|v| match v {
            Bool(_) | Bytes(_) => v,
            Int(_) | Float(_) => Value::bytes(render(&v)),
            _ => Nil,
        })
        .collect()
}

#[derive(Default)]
pub(super) struct Identities {
    keys: std::collections::HashMap<Key, u64>,
    strings: Vec<(std::rc::Weak<Vec<u8>>, u64)>,
    next: u64,
}
impl Identities {
    fn token(&mut self, v: Value) -> u64 {
        match v {
            Nil | Bool(_) | Int(_) | Float(_) => 0,
            UpvalueId(id) => id,
            Bytes(data) if data.len() > 40 => {
                let weak = Rc::downgrade(&data);
                self.strings.retain(|(w, _)| w.strong_count() > 0);
                if let Some((_, id)) = self.strings.iter().find(|(w, _)| w.ptr_eq(&weak)) {
                    return *id;
                }
                self.next += 1;
                self.strings.push((weak, self.next));
                self.next
            }
            value => {
                let Some(k) = Key::new(value) else { return 0 };
                *self.keys.entry(k).or_insert_with(|| {
                    self.next += 1;
                    self.next
                })
            }
        }
    }
}
impl Lua {
    /// Enable internal diagnostics and allocation fault injection for trusted tests.
    pub fn enable_test_api(&mut self) -> Result<()> {
        self.enable_test_inspection()?;
        self.test_heap_mut();
        let t = table_id(self.get(0, bytes("T")))?;
        for name in [
            "T.testC",
            "T.makeCfunc",
            "T.d2s",
            "T.s2d",
            "T.pushuserdata",
            "T.alloccount",
            "T.allocfailnext",
            "T.checkmemory",
            "T.checkpanic",
            "T.closestate",
            "T.doonnewstack",
            "T.doremote",
            "T.externstr",
            "T.externKstr",
            "T.gccolor",
            "T.gcstate",
            "T.getref",
            "T.loadlib",
            "T.newstate",
            "T.newuserdata",
            "T.querystr",
            "T.reallocstack",
            "T.ref",
            "T.resetCI",
            "T.sethook",
            "T.stacklevel",
            "T.totalmem",
            "T.trick",
            "T.udataval",
            "T.unref",
            "T.upvalue",
        ] {
            self.set(t, Key::bytes(name.as_bytes()[2..].to_vec()), Native(name));
        }
        Ok(())
    }
    pub(super) fn test_api(&mut self, name: &str, args: Values) -> Result<Values> {
        let first = at(&args, 0);
        Ok(vec![match name {
            "T.d2s" => Value::bytes(as_float(&first)?.to_ne_bytes().to_vec()),
            "T.s2d" => {
                let Bytes(b) = first else {
                    return Err("bytes expected".into());
                };
                Float(f64::from_ne_bytes(
                    b.as_slice().try_into().map_err(|_| "double expected")?,
                ))
            }
            "T.pushuserdata" => UpvalueId(integer(&first)? as u64),
            "T.makeCfunc" => self.api_closure(args, true)?,
            "T.querystr" | "T.stacklevel" => return self.test_stats(name),
            "T.gcstate" | "T.gccolor" | "T.checkmemory" => return self.test_gc(name, first),
            "T.sethook" => return self.set_test_hook(&args),
            "T.ref" | "T.getref" | "T.unref" | "T.upvalue" => return self.test_ref(name, args),
            "T.testC" => {
                if matches!(first, Thread(_) | Userdata(_)) {
                    let Bytes(p) = at(&args, 1) else {
                        return Err("program expected".into());
                    };
                    if let Userdata(id) = first {
                        let mut other = self.take_test_state(id)?;
                        let r = other.run_api(&p, vec![], vec![]);
                        self.put_test_state(id, other);
                        return r.map(transferred);
                    }
                    return self.run_api(&p, vec![], vec![]).map(transferred);
                }
                let Bytes(p) = first else {
                    return Err("program expected".into());
                };
                return self.run_api(&p, args, vec![]);
            }
            _ => return self.test_memory(name, args),
        }])
    }
    pub(super) fn api_closure(&mut self, upvalues: Values, fixed: bool) -> Result<Value> {
        if upvalues.len() > 255 {
            return Err("too many upvalues".into());
        }
        let id = self.guest_function(None)?;
        self.callback_slots.insert(
            id,
            upvalues
                .into_iter()
                .map(|v| Rc::new(RefCell::new(v)))
                .collect(),
        );
        self.api_closures.insert(id, fixed);
        Ok(Function(id))
    }
    pub(super) fn invoke_api(&mut self, id: usize, fixed: bool, args: Values) -> Result<Values> {
        let slots = self
            .callback_slots
            .get(&id)
            .ok_or("missing closure")?
            .clone();
        let up: Values = slots.iter().map(|v| v.borrow().clone()).collect();
        let Bytes(p) = at(if fixed { &up } else { &args }, 0) else {
            return Err("program expected".into());
        };
        let mut s = ApiStack::new(&p, args)?;
        s.upvalues = up;
        let result = self.execute_api(&mut s);
        for (v, x) in slots.iter().zip(s.upvalues) {
            v.replace(x);
        }
        result
    }
    pub(super) fn run_api(
        &mut self,
        program: &[u8],
        values: Values,
        upvalues: Values,
    ) -> Result<Values> {
        let mut s = ApiStack::new(program, values)?;
        s.upvalues = upvalues;
        self.execute_api(&mut s)
    }
    fn execute_api(&mut self, s: &mut ApiStack) -> Result<Values> {
        s.registry = Table(self.registry);
        let mark = self.roots.mark();
        self.roots.values(&s.values);
        self.roots.values(&s.upvalues);
        let mut close = vec![];
        let result = self.api_loop(s, &mut close);
        let result = self.close_scope(
            close.into_iter().map(|(_, v)| v).collect(),
            result.map(Flow::Return),
        );
        self.roots.restore(mark);
        match result? {
            Flow::Return(v) => Ok(v),
            _ => Err("invalid return".into()),
        }
    }
    fn is_host_callable(&self, value: &Value) -> bool {
        match value {
            Native(_) => true,
            Function(id) => self.callbacks.contains_key(id) || self.api_closures.contains_key(id),
            _ => false,
        }
    }
    fn api_call(&mut self, s: &mut ApiStack, protected: bool) -> Result<()> {
        let nargs = s.number()?;
        let nres = s.number()?;
        if !(-1..=68000).contains(&nres) {
            return Err("stack overflow".into());
        }
        let handler = if protected { s.index()? } else { 0 };
        let err = s.get(handler);
        let mut args = take(s, nargs)?;
        let f = s.pop()?;
        let mut out = if protected {
            let func = if handler == 0 {
                "pcall"
            } else {
                args.insert(0, err);
                "xpcall"
            };
            args.insert(0, f);
            let mut r = self.call(Native(func), args)?;
            if r.first() != Some(&Bool(true)) {
                let e = at(&r, 1);
                s.status = if e == bytes("not enough memory") {
                    "not enough memory"
                } else if e == bytes("error in error handling") {
                    "ERRERR"
                } else {
                    "ERRRUN"
                }
                .into();
                s.values.push(e);
                return Ok(());
            }
            s.status = "OK".into();
            r.remove(0);
            r
        } else {
            self.call(f, args)?
        };
        if nres >= 0 {
            out.resize(nres as usize, Nil)
        }
        s.values.extend(out);
        Ok(())
    }
    fn api_loop(&mut self, s: &mut ApiStack, close: &mut Vec<(i64, Value)>) -> Result<Values> {
        let mut warnings = vec![];
        while let Some(cmd) = s.next()? {
            self.tick()?;
            if s.top() > 68000 {
                return Err("stack overflow".into());
            }
            if cmd == "iscfunction" {
                let obj = operand(s)?;
                s.values.push(Bool(self.is_host_callable(&obj)));
                continue;
            }
            if cmd == "rawcheckstack" {
                let n = s.number()?;
                let fits = (0..=68000 - s.top()).contains(&n);
                s.values.push(Bool(
                    fits && (n <= 20 || self.test_alloc(n as usize * size_of::<Value>()).is_ok()),
                ));
                continue;
            }
            if s.basic(&cmd)? {
                while close.last().is_some_and(|(n, _)| *n > s.top()) {
                    let (_, v) = close.pop().ok_or("no closing slot")?;
                    self.close_scope(vec![v], Ok(Flow::Return(vec![])))?;
                }
                continue;
            }
            let value = match cmd.as_str() {
                "return" => {
                    let n = s.number()?;
                    return take(s, n);
                }
                "error" => return self.raise(s.pop()?),
                "topointer" | "touserdata" | "func2num" | "tocfunction" => {
                    let obj = operand(s)?;
                    let is_c = self.is_host_callable(&obj);
                    match cmd.as_str() {
                        "tocfunction" => {
                            if is_c {
                                obj
                            } else {
                                Nil
                            }
                        }
                        "func2num" if !is_c => Int(0),
                        "touserdata" if !matches!(obj, Userdata(_) | UpvalueId(_)) => UpvalueId(0),
                        _ => {
                            let id = self.api_ids.get_or_insert_with(Default::default).token(obj);
                            if cmd == "func2num" {
                                Int(id as i64)
                            } else {
                                UpvalueId(id)
                            }
                        }
                    }
                }
                "newmetatable" => {
                    let name = Value::bytes(s.token_bytes()?);
                    let mut mt = self.get(self.registry, name.clone());
                    let new = mt == Nil;
                    if new {
                        let id = self.guest_table()?;
                        mt = Table(id);
                        self.set(id, Key::bytes(b"__name".to_vec()), name.clone());
                        self.set(
                            self.registry,
                            Key::new(name).ok_or("invalid name")?,
                            mt.clone(),
                        );
                    }
                    s.values.push(mt);
                    Bool(new)
                }
                "testudata" => {
                    let obj = operand(s)?;
                    let mt = self.get(self.registry, Value::bytes(s.token_bytes()?));
                    Bool(
                        matches!(obj, Userdata(_))
                            && mt != Nil
                            && self.raw_metatable(&obj).map(Table) == Some(mt),
                    )
                }
                "threadstatus" => bytes(self.test_thread_status()),
                "sethook" => {
                    self.install_test_hook(s.number()?, s.number()?, s.token_bytes()?)?;
                    continue;
                }
                "append" => {
                    let t = table_id(operand(s)?)?;
                    self.checked_set(t, Key::Int(self.len(t) + 1), s.pop()?)?;
                    continue;
                }
                "alloccount" => {
                    self.test_memory("alloccount", vec![Int(s.number()?)])?;
                    continue;
                }
                "newuserdata" => self.test_userdata(
                    usize::try_from(s.number()?).map_err(|_| "block too big")?,
                    1,
                )?,
                "warning" | "warningC" => {
                    warnings.push(Value::bytes(s.token_bytes()?));
                    if cmd == "warning" {
                        self.warn(&warnings)?;
                        warnings.clear()
                    }
                    continue;
                }
                "call" | "pcall" => {
                    self.api_call(s, cmd == "pcall")?;
                    continue;
                }
                "pushcclosure" => {
                    let n = s.number()?;
                    self.api_closure(take(s, n)?, false)?
                }
                "newtable" => Table(self.guest_table()?),
                "getglobal" => self.lookup(Table(0), Value::bytes(s.token_bytes()?))?,
                "setglobal" => {
                    self.assign_value(Table(0), Key::bytes(s.token_bytes()?), s.pop()?)?;
                    continue;
                }
                "getmetatable" => self.raw_metatable(&operand(s)?).map_or(Nil, Table),
                "setmetatable" => {
                    let obj = operand(s)?;
                    let mt = match s.pop()? {
                        Nil => None,
                        Table(t) => Some(t),
                        _ => return Err("table expected".into()),
                    };
                    self.set_raw_metatable(&obj, mt);
                    continue;
                }
                "toclose" => {
                    let n = s.index()?;
                    let mut list = vec![];
                    self.register_close(&mut list, "(C temporary)", s.get(n))?;
                    close.extend(list.into_iter().map(|v| (n, v)));
                    continue;
                }
                "closeslot" => {
                    let n = s.index()?;
                    let (k, v) = close.pop().ok_or("no closing slot")?;
                    if k != n {
                        return Err("invalid closing slot".into());
                    }
                    self.close_scope(vec![v], Ok(Flow::Return(vec![])))?;
                    s.put(n, Nil)?;
                    continue;
                }
                "loadstring" | "loadfile" => {
                    let i = s.index()?;
                    if !s.valid(i) {
                        return Err(format!("bad argument #{i} (string expected, got no value)"));
                    }
                    let r = if cmd == "loadstring" {
                        let name = Value::bytes(s.token_bytes()?);
                        let mode = s.token_bytes()?;
                        self.call(
                            Native("load"),
                            vec![
                                s.get(i),
                                name,
                                if mode == b"B" {
                                    bytes("b")
                                } else {
                                    Value::bytes(mode)
                                },
                            ],
                        )?
                    } else {
                        let name = s.get(i);
                        let mut out =
                            self.call(Native("loadfile"), vec![name.clone(), bytes("t")])?;
                        if let [Nil, Bytes(err)] = out.as_slice() {
                            let mut msg = b"cannot open ".to_vec();
                            msg.extend(render(&name));
                            msg.extend(b": ");
                            msg.extend_from_slice(err);
                            out[1] = Value::bytes(msg);
                        }
                        out
                    };
                    if at(&r, 0) == Nil {
                        s.status = "ERRSYNTAX".into();
                        at(&r, 1)
                    } else {
                        s.status = "OK".into();
                        at(&r, 0)
                    }
                }
                "arith" => {
                    let op = s.token_bytes()?;
                    let b = s.pop()?;
                    match op.as_slice() {
                        b"_" => self.unary_op("-", b)?,
                        b"!" => self.unary_op("~", b)?,
                        _ => self.binary_op(
                            match op.as_slice() {
                                b"\\" => "//",
                                b"<" => "<<",
                                b">" => ">>",
                                _ => std::str::from_utf8(&op).map_err(|_| "invalid operator")?,
                            },
                            s.pop()?,
                            b,
                        )?,
                    }
                }
                "compare" => {
                    let op = match s.token_bytes()?.as_slice() {
                        b"LT" => "<",
                        b"LE" => "<=",
                        b"EQ" => "==",
                        _ => return Err("invalid comparison".into()),
                    };
                    let a = s.index()?;
                    let b = s.index()?;
                    if s.valid(a) && s.valid(b) {
                        self.binary_op(op, s.get(a), s.get(b))?
                    } else {
                        Bool(false)
                    }
                }
                "concat" => {
                    let n = s.number()?;
                    let mut args = take(s, n)?;
                    let mut b = args.pop().unwrap_or_else(|| bytes(""));
                    while let Some(a) = args.pop() {
                        b = self.binary_op("..", a, b)?
                    }
                    b
                }
                "len" | "Llen" => {
                    let v = self.unary_op("#", operand(s)?)?;
                    if cmd == "len" { v } else { Int(integer(&v)?) }
                }
                "Ltolstring" => Value::bytes(self.stringify(&operand(s)?)?),
                "objsize" => Int(match operand(s)? {
                    Table(t) => self.len(t),
                    Bytes(b) => b.len() as i64,
                    Userdata(t) => self.test_userdata_len(t).unwrap_or_default() as i64,
                    _ => 0,
                }),
                "next" => {
                    let key = s.pop()?;
                    let r = self.call(Native("next"), vec![s.get(-1), key])?;
                    if r.first() != Some(&Nil) {
                        s.values.extend(r)
                    }
                    continue;
                }
                "gettable" | "getfield" | "geti" | "rawget" | "rawgeti" | "rawgetp"
                | "settable" | "setfield" | "seti" | "rawset" | "rawseti" | "rawsetp" => {
                    let base = operand(s)?;
                    let set = cmd.contains("set");
                    let v = if set { s.pop()? } else { Nil };
                    let key = if cmd.ends_with("field") {
                        Value::bytes(s.token_bytes()?)
                    } else if cmd.ends_with('i') {
                        Int(s.number()?)
                    } else if cmd.ends_with('p') {
                        UpvalueId(s.number()? as u64)
                    } else {
                        s.pop()?
                    };
                    let raw = cmd.starts_with("raw");
                    if set {
                        let k = Key::new(key).ok_or("invalid key")?;
                        if raw {
                            self.checked_set(table_id(base)?, k, v)?
                        } else {
                            self.assign_value(base, k, v)?
                        }
                        continue;
                    }
                    if raw {
                        self.get(table_id(base)?, key)
                    } else {
                        self.lookup(base, key)?
                    }
                }
                _ => return Err(format!("unknown instruction {cmd}")),
            };
            self.roots.value(&value);
            s.values.push(value);
        }
        Ok(vec![])
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn api_stack_roots_and_callbacks_survive_nested_collection() -> Result<()> {
        let mut vm = Lua::new();
        vm.run(b"assert(T == nil)")?;
        vm.enable_test_api()?;
        vm.run(
            br#"
            local call=T.testC("pushint 17; pushcclosure 1; return 1")
            assert(T.testC("iscfunction 2; return 1",call))
            call("replace U1", {answer=42})
            collectgarbage()
            assert(call("pushvalue U1; return 1").answer==42)
            local f=T.makeCfunc("newtable; pushvalue 1; call 0 0; return 1")
            assert(type(f(collectgarbage))=="table")
            assert(T.testC("rawgeti R !M; return 1")==coroutine.running())
            local msg,status=T.testC("pcall 1 1 2; pushstatus; return 2",string.upper,error,"test")
            assert(msg=="TEST" and status=="ERRRUN")
            T.checkmemory()
        "#,
        )?;
        Ok(())
    }

    #[test]
    fn api_close_errors_and_arity() -> Result<()> {
        let mut vm = Lua::new();
        vm.enable_test_api()?;
        vm.run(
            br#"
            local events={}
            local mt={__close=function(v,e) events[#events+1]=v[1]..e end}
            local ok,msg=pcall(T.testC,"toclose 2; toclose 3; pushstring e; error",
                setmetatable({"a"},mt),setmetatable({"b"},mt))
            assert(not ok and msg=="e" and table.concat(events)=="beae")
            assert(not pcall(T.testC,"return 9"))
            assert(not pcall(T.testC,"call 0 999999"))
            assert(not pcall(T.testC,"pop 2"))
            local x=table.pack(T.testC("call 0 3; return 3",function() return 1,nil end))
            assert(x.n==3 and x[1]==1 and x[3]==nil)
        "#,
        )?;
        Ok(())
    }

    #[test]
    fn equality_uses_userdata_fallback_and_distinguishes_light_handles() -> Result<()> {
        let mut vm = Lua::new();
        vm.enable_test_api()?;
        vm.run(
            br#"
            local a,b=T.newuserdata(4),T.newuserdata(8)
            local mt={__eq=function()return true end}
            debug.setmetatable(b,mt)
            assert(a==b and not rawequal(a,b) and a~=T.pushuserdata(1))
            assert(T.testC("compare EQ 2 3; return 1",a,b))
            assert(T.testC("topointer 2; return 1",a)~=T.testC("topointer 2; return 1",b))
        "#,
        )?;
        Ok(())
    }

    #[test]
    fn reloaded_arithmetic_reports_own_source_position() -> Result<()> {
        let mut vm = Lua::new();
        vm.run(
            br#"
            local chunk=assert(load("local x = {}\nreturn 1 + x","=calculation"))
            local ok,msg=pcall(assert(load(string.dump(chunk))))
            assert(not ok and msg:find("calculation:2:",1,true),msg)
        "#,
        )?;
        Ok(())
    }
}
