//! Explicit host capability for loadfile and dofile.
use super::{Key, Lua, Result, Value, Values, at, bytes, render};
use std::io::Read;

pub(super) type FileLoader = Box<dyn Fn(Option<&[u8]>) -> Result<Vec<u8>>>;

fn cli_read(name: Option<&[u8]>) -> Result<Vec<u8>> {
    if let Some(path) = name {
        #[cfg(unix)]
        let path = <std::ffi::OsStr as std::os::unix::ffi::OsStrExt>::from_bytes(path);
        #[cfg(not(unix))]
        let path = std::str::from_utf8(path).map_err(|_| "invalid filename encoding")?;
        std::fs::read(path).map_err(|err| format!("cannot open file: {err}"))
    } else {
        let mut data = Vec::new();
        std::io::stdin()
            .read_to_end(&mut data)
            .map_err(|err| err.to_string())?;
        Ok(data)
    }
}

pub(super) fn script(mut data: Vec<u8>) -> Vec<u8> {
    let mut start = if data.starts_with(b"\xef\xbb\xbf") {
        3
    } else {
        0
    };
    if data.get(start) == Some(&b'#') {
        let Some(line) = data.iter().position(|&byte| byte == b'\n') else {
            return Vec::new();
        };
        // Preserve line numbers for text, but keep binary signatures at byte zero.
        start = line + usize::from(data.get(line + 1) == Some(&0x1b));
    }
    if start != 0 {
        data.drain(..start);
    }
    data
}

impl Lua {
    /// Install loadfile, dofile, read-only io operations, package.searchpath,
    /// and the Lua module searcher using only the supplied reader. A missing
    /// filename means stdin. The reader is responsible for access and size
    /// limits. Return an error to deny a request without a filesystem fallback.
    pub fn set_file_loader<F>(&mut self, reader: F)
    where
        F: Fn(Option<&[u8]>) -> Result<Vec<u8>> + 'static,
    {
        self.file_loader = Some(Box::new(reader));
        self.install_file_searcher();
        self.install_readers();
        for name in ["loadfile", "dofile"] {
            self.set(0, Key::bytes(name.as_bytes().to_vec()), Value::Native(name));
        }
    }

    /// Grant unrestricted file reads and stdin access. Only for trusted scripts.
    pub fn enable_cli_files(&mut self) {
        self.set_file_loader(cli_read);
    }

    pub(super) fn load_file(&mut self, name: &str, args: Values) -> Result<Values> {
        let reader = self.file_loader.as_ref().ok_or("file loading disabled")?;
        let run = name == "dofile";
        let mut args = args.into_iter();
        let filename = match args.next() {
            Some(Value::Bytes(path)) => Some(std::rc::Rc::unwrap_or_clone(path)),
            Some(n @ (Value::Int(_) | Value::Float(_))) => Some(render(&n)),
            Some(Value::Nil) | None => None,
            _ => return Err("filename must be a string".into()),
        };
        let mode = if run {
            Value::Nil
        } else {
            match args.next() {
                None | Some(Value::Nil) => Value::Nil,
                Some(Value::Bytes(m)) if !m.contains(&b'B') => Value::Bytes(m),
                Some(n @ (Value::Int(_) | Value::Float(_))) => Value::bytes(render(&n)),
                _ => return Err("invalid load mode".into()),
            }
        };
        let data = match reader(filename.as_deref()) {
            Ok(data) => data,
            Err(message) if run => return Err(message),
            Err(message) => return Ok(vec![Value::Nil, bytes(&message)]),
        };
        let label = filename.map_or_else(|| bytes("stdin"), Value::bytes);
        let mut inputs = vec![Value::bytes(script(data)), label, mode];
        if !run {
            inputs.extend(args.take(1));
            return self.load_value(&inputs);
        }
        let loaded = self.load_value(&inputs)?;
        match at(&loaded, 0) {
            Value::Nil => self.raise(at(&loaded, 1)),
            function => self.call(function, Vec::new()),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn files_require_explicit_access() -> Result<()> {
        let mut vm = Lua::new();
        vm.run(b"assert(loadfile == nil and dofile == nil)")?;
        assert!(vm.load_file("dofile", vec![]).is_err());
        vm.set_file_loader(|_| Err("denied".into()));
        vm.run(
            br#"
            local f, err = loadfile("missing")
            assert(f == nil and err == "denied")
            assert(not pcall(dofile, "missing"))
        "#,
        )?;
        Ok(())
    }

    #[test]
    fn file_environment_modes_and_returns() -> Result<()> {
        let mut vm = Lua::new();
        vm.set_file_loader(|path| match path {
            Some(b"source") => Ok(b"\xef\xbb\xbf#!/lua\nreturn answer, 2".to_vec()),
            Some(b"syntax") => Ok(b"local =".to_vec()),
            Some(b"runtime") => Ok(b"error('failed')".to_vec()),
            None => Ok(b"return 9".to_vec()),
            _ => Err("unknown file".into()),
        });
        vm.run(
            br#"
            answer = 1
            local f = assert(loadfile("source", "t", {answer = 42}))
            assert(f() == 42)
            local x, y = dofile("source", "b", {})
            assert(x == 1 and y == 2)
            assert(loadfile("source", "b") == nil)
            assert(loadfile("syntax") == nil)
            assert(not pcall(dofile, "syntax"))
            assert(not pcall(dofile, "runtime"))
            assert(dofile() == 9)
        "#,
        )?;
        Ok(())
    }
}
