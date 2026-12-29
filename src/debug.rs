//! Call/return hooks and inspection of active Lua functions.
use super::{Key, Lua, Result, Slot, Value, Values, at, bytes, render};
use crate::stdlib::integer;

#[derive(Default)]
pub(super) struct UpvalueIds {
    entries: Vec<(std::rc::Weak<std::cell::RefCell<Value>>, u64)>,
    next: u64,
}

impl UpvalueIds {
    // Never return a host address. Weak handles do not keep captured values
    // alive and expired identities are not recycled.
    fn get(&mut self, slot: &Slot) -> Result<Value> {
        let key = std::rc::Rc::downgrade(slot);
        self.entries.retain(|(s, _)| s.strong_count() > 0);
        if let Some((_, id)) = self.entries.iter().find(|(s, _)| s.ptr_eq(&key)) {
            return Ok(Value::UpvalueId(*id));
        }
        self.next = self.next.checked_add(1).ok_or("upvalue identity limit")?;
        self.entries.push((key, self.next));
        Ok(Value::UpvalueId(self.next))
    }
}

#[derive(Default)]
pub(super) struct DebugState {
    pub(super) hook: Option<Value>,
    mask: Vec<u8>,
    busy: bool,
    pub(super) stack: Values,
    positions: Vec<Position>,
    names: Vec<Option<String>>,
}

// Defer line-table decoding to inspection. Most calls never ask for it.
enum Position {
    Line(i64),
    Byte(std::rc::Rc<super::bytevm::ByteFn>, usize),
}

impl Position {
    fn line(&self) -> i64 {
        match self {
            Self::Line(n) => *n,
            Self::Byte(f, pc) => {
                let p = &f.proto;
                let debug = &p.debug;
                let count = debug.absolute_lines.partition_point(|&(i, _)| i as usize <= *pc);
                let (start, mut line) = match debug.absolute_lines[..count].last() {
                    Some(&(index, line)) => (index as usize + 1, i64::from(line)),
                    None => (0, i64::from(p.line_defined)),
                };
                let Some(deltas) = debug.line_deltas.get(start..(*pc + 1)) else {
                    return -1;
                };
                for &delta in deltas {
                    if delta == i8::MIN {
                        return -1;
                    }
                    line += i64::from(delta);
                }
                line
            }
        }
    }
}

impl DebugState {
    pub(super) fn push(&mut self, f: Value) {
        self.stack.push(f);
        self.positions.push(Position::Line(-1));
        self.names.push(None);
    }

    pub(super) fn pop(&mut self) {
        self.stack.pop();
        self.positions.pop();
        self.names.pop();
    }

    pub(super) fn source_line(&mut self, line: u32) {
        if let Some(top) = self.positions.last_mut() {
            *top = Position::Line(i64::from(line));
        }
    }

    pub(super) fn byte_line(&mut self, f: std::rc::Rc<super::bytevm::ByteFn>, pc: usize) {
        if let Some(top) = self.positions.last_mut() {
            *top = Position::Byte(f, pc);
        }
    }
}

impl Lua {
    pub(super) fn hook(&mut self, event: &str) -> Result<()> {
        if self.debug_state.busy || !self.debug_state.mask.contains(&event.as_bytes()[0]) {
            return Ok(());
        }
        if let Some(f) = self.debug_state.hook.clone() {
            self.debug_state.busy = true;
            let line = if event=="line" {
                self.debug_state.positions.last().map(|p| Value::Int(p.line())).unwrap_or(Value::Nil)
            } else { Value::Nil };
            let result = self.call(f, vec![bytes(event), line]);
            self.debug_state.busy = false;
            result?;
        }
        Ok(())
    }

    pub(super) fn line_hook(&mut self, f: &std::rc::Rc<super::bytevm::ByteFn>, pc: usize) -> Result<()> {
        if self.debug_state.busy || !self.debug_state.mask.contains(&b'l') { return Ok(()); }
        let previous = self.debug_state.positions.last().map_or(-1, Position::line);
        let back = matches!(self.debug_state.positions.last(), Some(Position::Byte(_, last)) if pc <= *last);
        self.debug_state.byte_line(f.clone(), pc);
        let next = self.debug_state.positions.last().map_or(-1, Position::line);
        if back || previous != next || pc == 0 { self.hook("line")?; }
        Ok(())
    }

    pub(super) fn debug_call(&mut self, f: Value, args: Values, name: Option<&str>) -> Result<Values> {
        self.debug_state.push(f.clone());
        if let Some(slot) = self.debug_state.names.last_mut() {
            *slot = name.map(str::to_owned);
        }
        let result = self.hook("call").and_then(|()| self.dispatch(f, args)).and_then(|v| {
            self.roots.values(&v);
            self.hook("return")?;
            Ok(v)
        });
        self.debug_state.pop();
        result
    }

    fn upvalue_at(&self, id: usize, index: usize) -> Option<(Value, Slot)> {
        if let Some(f) = self.byte_functions.get(&id) {
            let name = f.proto.debug.upvalue_names.get(index).and_then(Option::as_ref)
                .cloned().unwrap_or_default();
            return Some((Value::bytes(name), f.upvalues.get(index)?.clone()));
        }
        let f = self.functions.get(id)?.as_ref()?;
        let frame = f.compile_frame().ok()?;
        let name = frame.proto.debug.upvalue_names.get(index)?.as_ref()?;
        Some((Value::bytes(name.clone()), frame.upvalues.get(index)?.clone()))
    }

    fn info(&mut self, target: Value, options: Value) -> Result<Value> {
        let mut currentline = -1;
        let mut name = Value::Nil;
        let f = match target {
            Value::Native(_) | Value::Function(_) => target,
            v => {
                let level = integer(&v)?;
                let Some(f) = self.debug_state.stack.iter().rev().nth(level as usize) else {
                    return Ok(Value::Nil);
                };
                if let Some(Some(caller)) = self.debug_state.names.iter().rev().nth(level as usize) {
                    name = bytes(caller);
                } else if let Value::Native(native) = f {
                    name = bytes(native.rsplit('.').next().unwrap_or(native));
                }
                currentline = self.debug_state.positions.iter().rev().nth(level as usize)
                    .map_or(-1, Position::line);
                f.clone()
            }
        };
        let opts = match options {
            Value::Nil => b"flnSrtu".to_vec(),
            Value::Bytes(v) if v.iter().all(|b| b"flnSrtu".contains(b)) => std::rc::Rc::unwrap_or_clone(v),
            _ => return Err("invalid debug options".into()),
        };
        let id = self.guest_table()?;
        let mut what = "C";
        let mut source = bytes("=[C]");
        let (mut first, mut last, mut nups, mut params, mut vararg) = (-1, -1, 0, 0, true);
        if f == Value::Nil {
            // Top-level executions have no guest function handle.
            what = "main";
            source = bytes("=?");
            first = 0;
            last = 0;
            nups = 1;
        } else if let Value::Function(index) = f {
            if let Some(func) = self.byte_functions.get(&index) {
                let p = &func.proto;
                first = i64::from(p.line_defined);
                last = i64::from(p.last_line_defined);
                what = if first == 0 { "main" } else { "Lua" };
                source = p.source.clone().map(Value::bytes).unwrap_or_else(|| bytes("=?"));
                nups = p.upvalues.len();
                params = usize::from(p.num_params);
                vararg = p.flags & 3 != 0;
            } else if let Some(func) = self.functions[index].as_ref() {
                what = "Lua";
                source = bytes("=?");
                nups = func.compile_frame()?.upvalues.len();
                params = func.params.len();
                vararg = func.variadic.is_some();
            }
        }
        for (flag, key, value) in [
            (b'S', "what", bytes(what)), (b'S', "source", source),
            (b'S', "linedefined", Value::Int(first)), (b'S', "lastlinedefined", Value::Int(last)),
            (b'f', "func", f), (b'u', "nups", Value::Int(nups as i64)),
            (b'u', "nparams", Value::Int(params as i64)), (b'u', "isvararg", Value::Bool(vararg)),
            (b'l', "currentline", Value::Int(currentline)),
            (b'n', "name", name),
        ] {
            if opts.contains(&flag) {
                self.set(id, Key::bytes(key.as_bytes().to_vec()), value);
            }
        }
        Ok(Value::Table(id))
    }

    pub(super) fn debug_library(&mut self, name: &str, args: &[Value]) -> Result<Values> {
        let first = at(args, 0);
        let result = match name {
            "debug.getmetatable" => self.raw_metatable(&first).map(Value::Table).unwrap_or(Value::Nil),
            "debug.setmetatable" => {
                let mt = match args.get(1) {
                    Some(Value::Nil) => None,
                    Some(Value::Table(mt)) => Some(*mt),
                    _ => return Err("table or nil expected".into()),
                };
                self.set_raw_metatable(&first, mt);
                first
            }
            "debug.getinfo" => self.info(first, at(args, 1))?,
            "debug.upvalueid" => {
                let Value::Function(id) = first else { return Err("function expected".into()) };
                let index = integer(&at(args, 1))?.wrapping_sub(1) as usize;
                let (_, slot) = self.upvalue_at(id, index).ok_or("invalid upvalue index")?;
                self.upvalue_ids.get(&slot)?
            }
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
            "debug.sethook" | "debug.gethook" => {
                let (state, args) = match args {
                    [Value::Thread(thread), rest @ ..] => (self.threads.debug_for(*thread, &mut self.debug_state), rest),
                    _ => (&mut self.debug_state, args),
                };
                if name == "debug.gethook" {
                    if let Some(f) = state.hook.clone() {
                        return Ok(vec![f, Value::bytes(state.mask.clone()), Value::Int(0)]);
                    }
                    return Ok(vec![Value::Nil]);
                }
                match at(args, 0) {
                    Value::Nil => { state.hook = None; state.mask.clear(); }
                    f @ (Value::Native(_) | Value::Function(_)) => {
                        let Value::Bytes(mask) = at(args, 1) else { return Err("mask expected".into()); };
                        if args.get(2).is_some_and(|n| *n != Value::Int(0)) {
                            return Err("count hooks are unsupported".into());
                        }
                        state.mask = b"crl".iter().copied().filter(|c| mask.contains(c)).collect();
                        state.hook = Some(f);
                    }
                    _ => return Err("function expected".into()),
                }
                return Ok(vec![]);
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
                Value::bytes(text)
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

#[test]
fn call_lines_match_across_multiline_returns_and_nested_calls() -> Result<()> {
    let source = b"local function probe()\n return [[\nabc\n]], debug.getinfo(1).currentline\nend\nprint(probe())\nlocal function f()\n return debug.getinfo(1)\nend\nprint(f().currentline)\nprint(debug.getinfo\n(1).currentline)\nprint(debug.getinfo(1).currentline)\nlocal function g()\n return debug.getinfo(2).currentline\nend\nprint(g())";
    let mut vm = Lua::new();
    vm.run(source)?;
    let expected = b"abc\n\t4\n8\n12\n13\n17\n";
    assert_eq!(vm.take_output(), expected);
    let proto = crate::codegen::compile_chunk(source, b"=lines")?;
    vm.run_bytecode(&crate::chunk::dump(&proto, false)?)?;
    assert_eq!(vm.take_output(), expected);
    vm.run_bytecode(&crate::chunk::dump(&proto, true)?)?;
    assert_eq!(vm.take_output(), b"abc\n\t-1\n-1\n-1\n-1\n-1\n");
    Ok(())
}

#[test]
fn loaded_chunks_track_mixed_newlines_and_absolute_records() -> Result<()> {
    let mut vm = Lua::new();
    for (literal, line) in [("'a\\z  \n\n\nb'", 4), ("[[\rabc\n\rdef\r\n]]", 4)] {
        let source = format!("local f=assert(load([==[return {literal}, require'debug'.getinfo(1).currentline]==])) local _,n=f() assert(n=={line})");
        vm.run(source.as_bytes())?;
    }
    let source = format!("{}print(debug.getinfo(1).currentline)", "\n".repeat(300));
    let proto = crate::codegen::compile_chunk(source.as_bytes(), b"=long")?;
    vm.run_bytecode(&crate::chunk::dump(&proto, false)?)?;
    assert_eq!(vm.take_output(), b"301\n");
    Ok(())
}
