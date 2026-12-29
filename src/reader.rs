//! Read-only snapshots supplied by the explicitly installed FileLoader.
//! Lua handles are opaque userdata. The bytes and cursor stay private to this VM.
use super::{Key, Lua, Rc, RefCell, Result, Value, Values, bytes, render};
use crate::stdlib::{integer, numeric};
use std::collections::HashMap;

type Handle = Rc<RefCell<Option<Cursor>>>;

#[derive(Default)]
pub(super) struct Readers {
    handles: HashMap<usize, Handle>,
    stdin: Option<Handle>,
    stdin_id: Option<usize>,
}

impl Readers {
    pub(super) fn remove(&mut self, id: usize) {
        self.handles.remove(&id);
        if self.stdin_id == Some(id) {
            self.stdin_id = None;
        }
    }

    pub(super) fn file_type(&self, value: &Value) -> Value {
        match value {
            Value::Userdata(id) if self.stdin_id == Some(*id) => bytes("file"),
            Value::Userdata(id) if self.handles.contains_key(id) => {
                bytes(if self.handles[id].borrow().is_some() {
                    "file"
                } else {
                    "closed file"
                })
            }
            _ => Value::Nil,
        }
    }
}

enum Format {
    Count(usize),
    Line(bool),
    All,
    Number,
}

fn formats(args: &[Value]) -> Result<Vec<Format>> {
    if args.is_empty() {
        return Ok(vec![Format::Line(false)]);
    }
    args.iter()
        .map(|arg| match arg {
            Value::Int(_) | Value::Float(_) => Ok(Format::Count(integer(arg)? as usize)),
            Value::Bytes(text) => match text.strip_prefix(b"*").unwrap_or(text).first() {
                Some(b'l') => Ok(Format::Line(false)),
                Some(b'L') => Ok(Format::Line(true)),
                Some(b'a') => Ok(Format::All),
                Some(b'n') => Ok(Format::Number),
                _ => Err("invalid read format".into()),
            },
            _ => Err("string or integer expected".into()),
        })
        .collect()
}

struct Cursor {
    data: Vec<u8>,
    position: usize,
}

impl Cursor {
    fn handle(data: Vec<u8>) -> Handle {
        Rc::new(RefCell::new(Some(Self { data, position: 0 })))
    }

    fn read(&mut self, formats: &[Format]) -> Values {
        let mut results = Vec::new();
        for format in formats {
            let rest = self.data.get(self.position..).unwrap_or_default();
            let value = match *format {
                Format::All => {
                    self.position += rest.len();
                    Value::bytes(rest.to_vec())
                }
                _ if rest.is_empty() => Value::Nil,
                Format::Count(count) => {
                    let n = count.min(rest.len());
                    self.position += n;
                    Value::bytes(rest[..n].to_vec())
                }
                Format::Line(include_newline) => {
                    let n = rest.iter().position(|&b| b == b'\n').unwrap_or(rest.len());
                    let newline = n < rest.len();
                    self.position += n + usize::from(newline);
                    Value::bytes(rest[..n + usize::from(include_newline && newline)].to_vec())
                }
                Format::Number => self.number(),
            };
            let stop = value == Value::Nil;
            results.push(value);
            if stop {
                break;
            }
        }
        results
    }

    fn consume(&mut self, test: impl Fn(u8) -> bool) -> bool {
        if self.data.get(self.position).is_some_and(|&b| test(b)) {
            self.position += 1;
            true
        } else {
            false
        }
    }

    fn number(&mut self) -> Value {
        while self.consume(|b| b.is_ascii_whitespace() || b == 11) {}
        let start = self.position;
        let sign = |b| matches!(b, b'+' | b'-');
        self.consume(sign);
        let hex = self.consume(|b| b == b'0') && self.consume(|b| matches!(b, b'x' | b'X'));
        let digit = |b: u8| {
            if hex {
                b.is_ascii_hexdigit()
            } else {
                b.is_ascii_digit()
            }
        };
        while self.consume(digit) {}
        if self.consume(|b| b == b'.') {
            while self.consume(digit) {}
        }
        if self.consume(|b| b.to_ascii_lowercase() == if hex { b'p' } else { b'e' }) {
            self.consume(sign);
            while self.consume(|b| b.is_ascii_digit()) {}
        }
        numeric(&Value::bytes(self.data[start..self.position].to_vec())).unwrap_or(Value::Nil)
    }

    fn seek(&mut self, args: &[Value]) -> Result<Values> {
        let base = match args.first() {
            None | Some(Value::Nil) => self.position,
            Some(Value::Bytes(s)) => match s.as_slice() {
                b"set" => 0,
                b"cur" => self.position,
                b"end" => self.data.len(),
                _ => return Err("invalid seek origin".into()),
            },
            _ => return Err("seek origin must be a string".into()),
        };
        let offset = match args.get(1) {
            None | Some(Value::Nil) => 0,
            Some(n) => integer(n)?,
        };
        let target = base as i128 + i128::from(offset);
        if let (Ok(pos), Ok(n)) = (usize::try_from(target), i64::try_from(target)) {
            self.position = pos;
            Ok(vec![Value::Int(n)])
        } else {
            Ok(vec![
                Value::Nil,
                bytes("invalid seek position"),
                Value::Int(22),
            ])
        }
    }
}

fn filename(arg: Option<&Value>) -> Result<Vec<u8>> {
    match arg {
        Some(Value::Bytes(s)) => Ok(s.to_vec()),
        Some(n @ (Value::Int(_) | Value::Float(_))) => Ok(render(n)),
        _ => Err("filename expected".into()),
    }
}

impl Lua {
    pub(super) fn install_readers(&mut self) {
        self.readers.stdin = None;
        if let Value::Table(io) = self.get(0, bytes("io")) {
            let stdin = self.alloc();
            self.readers.stdin_id = Some(stdin);
            let methods = self.alloc();
            let mt = self.alloc();
            self.set(mt, Key::bytes(b"__index".to_vec()), Value::Table(methods));
            self.set(mt, Key::bytes(b"__name".to_vec()), bytes("FILE*"));
            self.install_metatable(stdin, mt);
            self.set(io, Key::bytes(b"stdin".to_vec()), Value::Userdata(stdin));
            self.set(
                methods,
                Key::bytes(b"read".to_vec()),
                Value::Native("reader.read"),
            );
            self.set(
                methods,
                Key::bytes(b"lines".to_vec()),
                Value::Native("reader.lines"),
            );
            self.set(
                methods,
                Key::bytes(b"close".to_vec()),
                Value::Native("reader.close"),
            );
            for (key, name) in [
                ("open", "reader.open"),
                ("read", "reader.stdin"),
                ("close", "reader.close"),
                ("lines", "reader.io_lines"),
            ] {
                self.set(io, Key::bytes(key.as_bytes().to_vec()), Value::Native(name));
            }
        }
    }

    fn add_reader(&mut self, data: Vec<u8>) -> Result<(Value, Handle)> {
        let id = self.guest_table()?;
        let mt = self.guest_table()?;
        let methods = self.guest_table()?;
        self.set(mt, Key::bytes(b"__index".to_vec()), Value::Table(methods));
        self.set(mt, Key::bytes(b"__name".to_vec()), bytes("FILE*"));
        for (key, name) in [
            ("read", "reader.read"),
            ("lines", "reader.lines"),
            ("seek", "reader.seek"),
            ("close", "reader.close"),
        ] {
            self.set(methods, Key::bytes(key.as_bytes().to_vec()), Value::Native(name));
        }
        self.set(
            mt,
            Key::bytes(b"__close".to_vec()),
            Value::Native("reader.finish"),
        );
        self.set(mt, Key::bytes(b"__metatable".to_vec()), bytes("file"));
        self.metatables.insert(id, mt);
        let handle = Cursor::handle(data);
        self.readers.handles.insert(id, handle.clone());
        Ok((Value::Userdata(id), handle))
    }

    fn read_lines(
        &mut self,
        handle: Handle,
        args: &[Value],
        close: Option<Value>,
    ) -> Result<Values> {
        if handle.borrow().is_none() {
            return Err("file is already closed".into());
        }
        let formats = formats(args)?;
        let auto = close.is_some();
        let id = self.guest_function(None)?;
        self.callbacks.insert(
            id,
            Box::new(move |_| {
                let mut file = handle.borrow_mut();
                let values = file
                    .as_mut()
                    .ok_or("file is already closed")?
                    .read(&formats);
                if values.first() == Some(&Value::Nil) {
                    if auto {
                        *file = None;
                    }
                    return Ok(Vec::new());
                }
                Ok(values)
            }),
        );
        let iterator = Value::Function(id);
        Ok(match close {
            Some(file) => vec![iterator, Value::Nil, Value::Nil, file],
            None => vec![iterator],
        })
    }

    pub(super) fn read_io(&mut self, name: &str, args: &[Value]) -> Result<Values> {
        let reader = self.file_loader.as_ref().ok_or("file loading disabled")?;
        if matches!(name, "reader.read" | "reader.lines" | "reader.close")
            && matches!(args.first(), Some(Value::Userdata(id)) if self.readers.stdin_id == Some(*id))
        {
            return match name {
                "reader.read" => self.read_io("reader.stdin", &args[1..]),
                "reader.lines" => {
                    let mut request = args.to_vec();
                    request[0] = Value::Nil;
                    self.read_io("reader.io_lines", &request)
                }
                _ => Ok(vec![Value::Nil, bytes("cannot close standard file")]),
            };
        }
        if name == "reader.stdin"
            || (name == "reader.io_lines" && matches!(args.first(), None | Some(Value::Nil)))
        {
            if self.readers.stdin.is_none() {
                self.readers.stdin = Some(Cursor::handle(reader(None)?));
            }
            let input = self.readers.stdin.clone().ok_or("missing input")?;
            if name == "reader.io_lines" {
                return self.read_lines(input, args.get(1..).unwrap_or_default(), None);
            }
            return Ok(input
                .borrow_mut()
                .as_mut()
                .ok_or("closed input")?
                .read(&formats(args)?));
        }
        if matches!(name, "reader.open" | "reader.io_lines") {
            let path = filename(args.first())?;
            let open = name == "reader.open";
            if open && !matches!(args.get(1), None | Some(Value::Nil)) {
                let mode = filename(args.get(1))?;
                if !matches!(mode.as_slice(), b"r" | b"rb") {
                    return Err("only read-only modes r and rb are available".into());
                }
            }
            let data = match reader(Some(&path)) {
                Ok(data) => data,
                Err(err) if open => return Ok(vec![Value::Nil, bytes(&err)]),
                Err(err) => return Err(err),
            };
            let (file, handle) = self.add_reader(data)?;
            if open {
                return Ok(vec![file]);
            }
            return self.read_lines(handle, &args[1..], Some(file));
        }
        let Some(Value::Userdata(id)) = args.first() else {
            return Err("file expected".into());
        };
        let handle = self.readers.handles.get(id).ok_or("file expected")?.clone();
        let args = &args[1..];
        if name == "reader.lines" {
            return self.read_lines(handle, args, None);
        }
        let mut file = handle.borrow_mut();
        if name == "reader.finish" {
            *file = None;
            return Ok(Vec::new());
        }
        let cursor = file.as_mut().ok_or("attempt to use a closed file")?;
        match name {
            "reader.close" => {
                *file = None;
                Ok(vec![Value::Bool(true)])
            }
            "reader.read" => Ok(cursor.read(&formats(args)?)),
            "reader.seek" => cursor.seek(args),
            _ => Err("unsupported read operation".into()),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn input(path: Option<&[u8]>) -> Result<Vec<u8>> {
        match path {
            Some(b"sample") => Ok(b"  -3.5e1 0x1p+2\nA\0B\nlast".to_vec()),
            None => Ok(b"x\ny\nz".to_vec()),
            _ => Err("denied".into()),
        }
    }

    #[test]
    fn read_seek_and_close() -> Result<()> {
        let mut vm = Lua::new();
        vm.set_file_loader(input);
        vm.run(
            br#"
            local f = assert(io.open("sample","rb"))
            assert(io.type(f)=="file" and f:read(0)=="" and f:seek()==0)
            local n,m,line = f:read("*n","n","L")
            assert(n==-35 and m==4 and line=="\n")
            assert(f:read()=="A\0B")
            assert(f:read("a")=="last")
            assert(f:read(0)==nil and f:read("*a")=="")
            assert(f:seek("end",-4) and f:read(2)=="la")
            assert(f:seek("cur",-1) and f:read(5)=="ast")
            assert(f:seek("set",0)==0 and f:read(1)==" ")
            assert(f:seek("set",-1)==nil)
            assert(io.close(f) and io.type(f)=="closed file")
            assert(not pcall(f.close,f) and not pcall(f.read,f))
        "#,
        )?;
        Ok(())
    }

    #[test]
    fn lines_have_distinct_close_policies() -> Result<()> {
        let mut vm = Lua::new();
        vm.set_file_loader(input);
        vm.run(
            br#"
            local iter,a,b,handle = io.lines("sample","L")
            assert(a==nil and b==nil and io.type(handle)=="file")
            assert(iter()=="  -3.5e1 0x1p+2\n")
            assert(iter()=="A\0B\n" and iter()=="last" and iter()==nil)
            assert(io.type(handle)=="closed file" and not pcall(iter))
            local f = assert(io.open("sample"))
            for line in f:lines() do break end
            assert(f:read()=="A\0B")
            assert(f:close())
            local next_line, _, _, closing = io.lines("sample")
            for line in next_line,nil,nil,closing do break end
            assert(io.type(closing)=="closed file")
        "#,
        )?;
        Ok(())
    }

    #[test]
    fn access_requires_reader_and_gc_releases_snapshots() -> Result<()> {
        let mut vm = Lua::new();
        vm.run(b"assert(io.open==nil and io.read==nil and io.lines==nil)")?;
        vm.set_file_loader(input);
        vm.run(
            br#"
            assert(not pcall(io.open,"sample","w"))
            local f,reason = io.open("missing")
            assert(f==nil and reason=="denied")
            assert(not pcall(io.lines,"missing"))
            assert(io.type(io.stdin)=="file" and io.stdin:read()=="x")
            for line in io.lines() do assert(line=="y") break end
            assert(io.read("l")=="z")
            remaining = assert(io.open("sample")):lines()
        "#,
        )?;
        assert!(vm.readers.handles.is_empty());
        vm.run(br#"assert(remaining()=="  -3.5e1 0x1p+2")"#)?;
        Ok(())
    }
}
