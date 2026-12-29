//! A process-local stack protocol. Only the separate C client ever sees
//! pointers. Handles referring to C code are opaque positive integers.
use super::{
    Callback, Key, Lua, Result, Value, Values, at, bytes, render, table_id, test_stack::ApiStack,
    truth,
};
use crate::stdlib::{as_float, integer};
use Value::*;
use std::{
    cell::RefCell,
    io::{Read, Write},
    rc::Rc,
};

const MAX: usize = 1_000_000;
const BYTES: usize = 16 << 20;

fn receive() -> std::io::Result<(String, i64, i64, Vec<u8>)> {
    let mut input = std::io::stdin().lock();
    let mut h = [0; 40];
    input.read_exact(&mut h)?;
    let word = |n: usize| i64::from_le_bytes(h[n..n + 8].try_into().unwrap());
    let n = word(32) as usize;
    if n > BYTES {
        return Err(std::io::Error::other("C request exceeds frame limit"));
    }
    let mut data = vec![0; n];
    input.read_exact(&mut data)?;
    Ok((
        String::from_utf8_lossy(&h[..16])
            .trim_end_matches('\0')
            .to_string(),
        word(16),
        word(24),
        data,
    ))
}
fn send(status: i64, value: i64, data: &[u8]) -> Result<()> {
    let mut out = std::io::stdout().lock();
    let mut write = || -> std::io::Result<()> {
        for w in [status, value, data.len() as i64] {
            out.write_all(&w.to_le_bytes())?
        }
        out.write_all(data)?;
        out.flush()
    };
    write().map_err(|e| e.to_string())
}
fn kind(v: &Value) -> i64 {
    match v {
        Nil => 0,
        Bool(_) => 1,
        UpvalueId(_) => 2,
        Int(_) | Float(_) => 3,
        Bytes(_) => 4,
        Table(_) => 5,
        Native(_) | Function(_) => 6,
        Userdata(_) => 7,
        Thread(_) => 8,
    }
}
fn count(n: i64) -> Result<usize> {
    usize::try_from(n)
        .ok()
        .filter(|&n| n <= MAX)
        .ok_or_else(|| "stack overflow".into())
}

impl Lua {
    /// Run a trusted C client session on the worker's standard streams.
    /// Do not multiplex other input or output on these streams.
    pub fn serve_c_host() -> Result<()> {
        let mut vm = Self::new();
        let mut s = ApiStack::new(&[], vec![])?;
        s.registry = Table(vm.registry);
        // luaL_newstate starts with empty globals. Keep library objects rooted
        // independently until the caller explicitly opens them.
        let saved = vm.alloc();
        vm.tables.swap(0, saved);
        vm.roots.value(&Table(saved));
        for k in ["_LOADED", "_PRELOAD", "_IO_output"] {
            let value = vm.get(vm.registry, bytes(k));
            vm.roots.value(&value);
            vm.set(vm.registry, Key::bytes(k.as_bytes().to_vec()), Nil);
        }
        vm.host_session(&mut s, Some(saved))?;
        let output = vm.close();
        if !output.is_empty() {
            send(101, 0, &output)?
        }
        send(0, 0, &[])
    }
    pub(super) fn host_callback(&mut self, handle: i64, id: usize, args: Values) -> Result<Values> {
        let mut s = ApiStack::new(&[], vec![])?;
        if args.len() > MAX {
            return Err("stack overflow".into());
        }
        s.values = args;
        s.registry = Table(self.registry);
        s.upvalues = self.callback_slots[&id].clone();
        send(100, handle, &[])?;
        self.host_session(&mut s, None)
    }
    fn host_session(&mut self, s: &mut ApiStack, mut libraries: Option<usize>) -> Result<Values> {
        loop {
            let (op, a, b, data) = receive().map_err(|e| e.to_string())?;
            match op.as_str() {
                "finish" => {
                    if a < 0 {
                        return self.raise(s.pop()?);
                    }
                    let i = s
                        .values
                        .len()
                        .checked_sub(count(a)?)
                        .ok_or("invalid result count")?;
                    return Ok(s.values.split_off(i));
                }
                "open" => {
                    if let Some(saved) = libraries.take() {
                        let entries = self.tables[saved]
                            .entries()
                            .map(|(k, v)| (k.clone(), v.clone()))
                            .collect::<Vec<_>>();
                        for (k, v) in entries {
                            self.set(0, k, v)
                        }
                        for (k, v) in [
                            ("_LOADED", Table(self.modules[2])),
                            ("_PRELOAD", Table(self.modules[1])),
                            ("_IO_output", Userdata(self.stdout_id)),
                        ] {
                            self.set(self.registry, Key::bytes(k.as_bytes().to_vec()), v)
                        }
                    }
                }
                _ => (),
            }
            let mark = self.roots.mark();
            self.roots.values(&s.values);
            for cell in &s.upvalues {
                self.roots.slot(cell)
            }
            let result = self.host_step(s, &op, a, b, data);
            self.roots.restore(mark);
            let output = self.take_output();
            if !output.is_empty() {
                send(101, 0, &output)?
            }
            match result {
                Ok((n, p)) => send(0, n, &p)?,
                Err(e) => {
                    s.values
                        .push(self.pending_error.take().unwrap_or_else(|| bytes(&e)));
                    send(-1, 0, e.as_bytes())?
                }
            }
        }
    }
    fn host_step(
        &mut self,
        s: &mut ApiStack,
        op: &str,
        a: i64,
        b: i64,
        data: Vec<u8>,
    ) -> Result<(i64, Vec<u8>)> {
        let x = s.get(a);
        let mut n = 0;
        let mut payload = vec![];
        match op {
            "open" => {}
            "top" => n = s.top(),
            "resize" => {
                let size = count(if a < 0 { s.top() + 1 + a } else { a })?;
                s.values.resize(size, Nil)
            }
            "copy" => s.put(b, x)?,
            "rotate" => {
                let i = count(if a < 0 {
                    s.top() + a
                } else {
                    a.checked_sub(1).ok_or("bad index")?
                })?;
                let t = s.values.get_mut(i..).ok_or("bad index")?;
                if !t.is_empty() {
                    t.rotate_right(b.rem_euclid(t.len() as i64) as usize)
                }
            }
            "type" => n = if s.valid(a) { kind(&x) } else { -1 },
            "integer" => n = i64::from(matches!(x, Int(_))),
            "truth" => n = i64::from(truth(&x)),
            "toint" | "tonum" => {
                if let Ok(v) = if op == "toint" {
                    integer(&x)
                } else {
                    as_float(&x).map(|f| f.to_bits() as i64)
                } {
                    n = v;
                    payload.push(1)
                }
            }
            "tostring" => {
                if matches!(x, Bytes(_) | Int(_) | Float(_)) {
                    payload = render(&x);
                    n = 1;
                    if !matches!(x, Bytes(_)) {
                        s.put(a, Value::bytes(payload.clone()))?
                    }
                }
            }
            "push" => s.values.push(match a {
                0 => Nil,
                1 => Bool(b != 0),
                2 => UpvalueId(b as u64),
                3 => Int(b),
                4 => Value::bytes(data),
                5 => Float(f64::from_bits(b as u64)),
                6 => Table(self.guest_table()?),
                _ => return Err("bad tag".into()),
            }),
            "ptr" => {
                if let UpvalueId(id) = x {
                    n = id as i64
                }
            }
            "isc" => {
                n = i64::from(
                    matches!(x, Native(_))
                        || matches!(x,Function(id) if self.callbacks.contains_key(&id)),
                )
            }
            "cfunc" => {
                if let Function(id) = x
                    && let Some(Callback::Peer(h)) = self.callbacks.get(&id)
                {
                    n = *h
                }
            }
            "closure" => {
                // Light C functions compare by address. The client interns that
                // address locally. Reuse a live function with the same handle.
                if b == 0
                    && let Some((&id, _)) = self.callbacks.iter().find(|(id, cb)| {
                        matches!(cb,Callback::Peer(h) if *h==a)
                            && self.callback_slots.get(id).is_some_and(Vec::is_empty)
                    })
                {
                    s.values.push(Function(id));
                    return Ok((0, vec![]));
                }
                let base = s
                    .values
                    .len()
                    .checked_sub(count(b)?)
                    .ok_or("missing upvalues")?;
                let slots = s
                    .values
                    .drain(base..)
                    .map(|v| Rc::new(RefCell::new(v)))
                    .collect();
                let id = self.alloc_function(None);
                self.callbacks.insert(id, Callback::Peer(a));
                self.callback_slots.insert(id, slots);
                s.values.push(Function(id))
            }
            "load" => {
                let mode = s.pop()?;
                let name = s.pop()?;
                let r = self.load_value(&[Value::bytes(data), name, mode])?;
                if at(&r, 0) == Nil {
                    n = 3;
                    s.values.push(at(&r, 1))
                } else {
                    s.values.push(at(&r, 0))
                }
            }
            "pcall" => {
                let handler = s.pop()?;
                let index = s
                    .values
                    .len()
                    .checked_sub(count(a)? + 1)
                    .ok_or("missing function")?;
                let mut args = s.values.split_off(index);
                let f = if handler == Nil {
                    "pcall"
                } else {
                    args.insert(1, handler);
                    "xpcall"
                };
                let outer = std::mem::take(&mut self.handler_exhausted);
                let result = self.call(Native(f), args);
                let exhausted = std::mem::replace(&mut self.handler_exhausted, outer);
                let mut r = result?.into_iter();
                if r.next() == Some(Bool(true)) {
                    if b == -1 {
                        s.values.extend(r)
                    } else {
                        let len = count(b)?;
                        s.values.extend(r.take(len));
                        s.values.resize(index + len, Nil)
                    }
                } else {
                    n = if f == "xpcall" && exhausted { 5 } else { 2 };
                    s.values.push(r.next().unwrap_or(Nil))
                }
            }
            "get" | "rawget" | "set" | "rawset" => {
                let set = op.ends_with("set");
                let value = if set { s.pop()? } else { Nil };
                let key = s.pop()?;
                let table = if a == 0 { Table(0) } else { x };
                if set {
                    let key = Key::new(key).ok_or("invalid table key")?;
                    if op == "rawset" {
                        self.set(table_id(table)?, key, value)
                    } else {
                        self.assign_value(table, key, value)?
                    }
                } else {
                    let v = if op == "rawget" {
                        self.get(table_id(table)?, key)
                    } else {
                        self.lookup(table, key)?
                    };
                    n = kind(&v);
                    s.values.push(v);
                }
            }
            "getmt" => {
                if let Some(mt) = self.raw_metatable(&x) {
                    s.values.push(Table(mt));
                    n = 1
                }
            }
            "setmt" => {
                let mt = s.pop()?;
                self.set_raw_metatable(&x, if mt == Nil { None } else { Some(table_id(mt)?) });
                n = 1
            }
            "rawlen" => {
                n = match x {
                    Bytes(v) => v.len() as i64,
                    Table(i) => self.len(i),
                    _ => 0,
                }
            }
            "len" => s.values.push(self.unary_op("#", x)?),
            "next" => {
                let key = s.pop()?;
                let r = self.call(Native("next"), vec![x, key])?;
                if at(&r, 0) != Nil {
                    n = 1;
                    s.values.extend(r)
                }
            }
            "ref" | "unref" => {
                let v = if op == "ref" { s.pop()? } else { Int(b) };
                let r = self.test_ref(if op == "ref" { "T.ref" } else { "T.unref" }, vec![v, x])?;
                if let Some(Int(id)) = r.first() {
                    n = *id
                }
            }
            "equal" => {
                n = i64::from(
                    s.valid(a)
                        && s.valid(b)
                        && self.call(Native("rawequal"), vec![x, s.get(b)])?.first()
                            == Some(&Bool(true)),
                )
            }
            "eq" | "lt" | "le" => {
                if s.valid(a) && s.valid(b) {
                    n = i64::from(truth(&self.binary_op(
                        match op {
                            "eq" => "==",
                            "lt" => "<",
                            _ => "<=",
                        },
                        x,
                        s.get(b),
                    )?))
                }
            }
            "arith" => {
                let rhs = s.pop()?;
                let op = *[
                    "+", "-", "*", "%", "^", "/", "//", "&", "|", "~", "<<", ">>", "-", "~",
                ]
                .get(a as usize)
                .ok_or("invalid operator")?;
                let v = if a >= 12 {
                    self.unary_op(op, rhs)?
                } else {
                    self.binary_op(op, s.pop()?, rhs)?
                };
                s.values.push(v);
            }
            "concat" => {
                let mut v = if a == 0 { bytes("") } else { s.pop()? };
                for _ in 1..count(a)? {
                    v = self.binary_op("..", s.pop()?, v)?
                }
                s.values.push(v)
            }
            "gc" if self.finalizing() => n = -1,
            "gc" => {
                let what = *[
                    "stop",
                    "restart",
                    "collect",
                    "count",
                    "count",
                    "step",
                    "isrunning",
                ]
                .get(a as usize)
                .ok_or("unsupported GC option")?;
                let r = self.call(Native("collectgarbage"), vec![bytes(what), Int(b)])?;
                n = match at(&r, 0) {
                    Bool(v) => v as i64,
                    Float(v) if a == 4 => (v.fract() * 1024.) as i64,
                    Float(v) => v as i64,
                    Int(v) => v,
                    _ => 0,
                };
            }
            "dump" => match self.dump_function(s.get(-1), a != 0) {
                Ok(Bytes(v)) => payload = (*v).clone(),
                _ => n = 1,
            },
            _ => return Err("unknown host operation".into()),
        }
        Ok((n, payload))
    }
}
