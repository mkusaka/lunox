//! Explicit host capability for loadfile and dofile.
use super::{Key, Lua, Result, Value, Values, at, bytes, render};
use std::io::{self, Read};

pub(crate) type FileRead = std::result::Result<Vec<u8>, FileError>;
pub(super) type FileLoader = Box<dyn Fn(Option<&[u8]>) -> FileRead>;

pub(crate) enum FileError {
    Open(io::Error),
    Read(io::Error),
    Missing,
    Message(String),
}

impl From<FileError> for String {
    fn from(error: FileError) -> Self {
        match error {
            FileError::Open(error) => format!("cannot open file: {error}"),
            FileError::Read(error) => error.to_string(),
            FileError::Missing => "no such file".into(),
            FileError::Message(message) => message,
        }
    }
}

impl FileError {
    fn load_message(self, filename: Option<&[u8]>) -> Value {
        let open_error = match self {
            Self::Open(error) => Some(error),
            Self::Missing => Some(io::Error::from_raw_os_error(2)),
            // luaL_loadfilex clears errno before checking the read failure.
            Self::Read(_) => None,
            Self::Message(message) => return bytes(&message),
        };
        let mut detail = if open_error.is_some() {
            b"cannot open ".to_vec()
        } else {
            b"cannot read ".to_vec()
        };
        detail.extend_from_slice(filename.unwrap_or(b"stdin"));
        if let Some(error) = open_error.filter(|error| error.raw_os_error() != Some(0)) {
            detail.extend_from_slice(b": ");
            detail.extend_from_slice(super::reader::io_error_text(&error).as_bytes());
        }
        Value::bytes(detail)
    }
}

fn cli_read(name: Option<&[u8]>) -> FileRead {
    let mut data = Vec::new();
    if let Some(path) = name {
        #[cfg(unix)]
        let path = <std::ffi::OsStr as std::os::unix::ffi::OsStrExt>::from_bytes(path);
        #[cfg(not(unix))]
        let path = std::str::from_utf8(path)
            .map_err(|_| FileError::Message("invalid filename encoding".into()))?;
        std::fs::File::open(path)
            .map_err(FileError::Open)?
            .read_to_end(&mut data)
    } else {
        io::stdin().read_to_end(&mut data)
    }
    .map_err(FileError::Read)?;
    Ok(data)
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
        self.install_file_loader(move |name| reader(name).map_err(FileError::Message));
    }

    pub(crate) fn install_file_loader(
        &mut self,
        reader: impl Fn(Option<&[u8]>) -> FileRead + 'static,
    ) {
        self.file_loader = Some(Box::new(reader));
        self.install_file_searcher();
        self.install_readers();
        for name in ["loadfile", "dofile"] {
            self.set(0, Key::bytes(name.as_bytes().to_vec()), Value::Native(name));
        }
    }

    /// Grant unrestricted file reads and stdin access. Only for trusted scripts.
    pub fn enable_cli_files(&mut self) {
        self.install_file_loader(cli_read);
    }

    /// Permit CLI reads while keeping all mutations in a private workspace.
    /// Only enable this for trusted scripts. Never opens a host file for writing.
    pub fn enable_cli_overlay(&mut self) {
        self.cli_overlay(false);
    }

    /// Overlay with nested virtual module paths. Writes remain in memory.
    pub fn enable_cli_tree_overlay(&mut self) {
        self.cli_overlay(true);
    }

    fn cli_overlay(&mut self, tree: bool) {
        self.install_workspace(tree,false,cli_read, |name| {
            // Exclusive creation must not reuse a host entry, including
            // dangling symlinks. os.tmpname generates ASCII names.
            #[cfg(unix)]
            let path = <std::ffi::OsStr as std::os::unix::ffi::OsStrExt>::from_bytes(name);
            #[cfg(not(unix))]
            let Ok(path) = std::str::from_utf8(name) else {return true;};
            !matches!(std::fs::symlink_metadata(path), Err(e) if e.kind()==std::io::ErrorKind::NotFound)
        });
    }

    // The C-host workspace models C string filenames. Rust reader
    // and writer callbacks receive every byte, including embedded NULs.
    pub(super) fn workspace_path(&self, path: Vec<u8>) -> Vec<u8> {
        #[cfg(feature = "c-host")]
        if self.peer.is_some() {
            let mut path = path;
            path.truncate(crate::stdlib::option_name(&path).len());
            return path;
        }
        path
    }

    pub(super) fn dofile_chunk(&mut self, args: Values) -> Result<Value> {
        let loaded = self.file_chunk("dofile", args)?;
        match at(&loaded, 0) {
            Value::Nil => Err(self.debug_state.argument_text(render(&at(&loaded, 1)))),
            function => Ok(function),
        }
    }

    pub(super) fn load_file(&mut self, name: &str, args: Values) -> Result<Values> {
        if name == "dofile" {
            let function = self.dofile_chunk(args)?;
            return self.call(function, Vec::new());
        }
        self.file_chunk(name, args)
    }

    fn file_chunk(&mut self, name: &str, mut args: Values) -> Result<Values> {
        // dofile discards extra arguments only after validating the path.
        // Both loaders must reject bad options before calling the reader.
        if self.argument_string(&mut args, 0)?.is_none()
            && args.first().is_some_and(|v| !matches!(v, Value::Nil))
        {
            return self.base_argument(name, args, 1, Some("string"));
        }
        if name == "dofile" {
            args.truncate(1);
        } else if let Some(mode) = self.argument_string(&mut args, 1)? {
            if crate::stdlib::option_name(mode).contains(&b'B') {
                return self.base_failure(name, args, 2, None, "invalid mode");
            }
        } else if args.get(1).is_some_and(|v| !matches!(v, Value::Nil)) {
            return self.base_argument(name, args, 2, Some("string"));
        }
        let reader = self.file_loader.as_ref().ok_or("file loading disabled")?;
        let mut args = args.into_iter();
        let filename = match args.next() {
            Some(Value::Bytes(path)) => {
                Some(self.workspace_path(std::rc::Rc::unwrap_or_clone(path)))
            }
            _ => None,
        };
        let mode = args.next().unwrap_or(Value::Nil);
        let data = match reader(filename.as_deref()) {
            Ok(data) if self.input_fits(data.len()) => data,
            Ok(_) => return Ok(vec![Value::Nil, bytes("file data limit exceeded")]),
            Err(error) => return Ok(vec![Value::Nil, error.load_message(filename.as_deref())]),
        };
        let label = filename.map_or_else(
            || bytes("=stdin"),
            |mut path| {
                path.insert(0, b'@');
                Value::bytes(path)
            },
        );
        let mut inputs = vec![Value::bytes(script(data)), label, mode];
        inputs.extend(args.take(1));
        self.load_value(&inputs)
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
        vm.set_file_loader(|path| {
            if path == Some(b"missing\0tail".as_slice()) {
                Err("no such file".into())
            } else {
                Err("denied".into())
            }
        });
        vm.run(
            br#"
            local f, err = loadfile("missing")
            assert(f == nil and err == "denied")
            assert(not pcall(dofile, "missing"))
            local ok, reason = pcall(dofile, "missing\0tail")
            assert(not ok and reason == "no such file")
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
            assert(loadfile("source", "t\0B")() == 1)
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
