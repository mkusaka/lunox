//! VM-buffered standard output. No direct host descriptors are exposed.
use super::{Key, Lua, Result, Value, Values, bytes, render};

impl Lua {
    /// Route io.stderr writes and flushes to an explicit host sink.
    /// Without this opt-in, stdout and stderr share the buffered output.
    /// The output buffer limit does not apply to an external sink.
    pub fn set_stderr(&mut self, stream: impl std::io::Write + 'static) {
        self.stderr = Some(Box::new(stream));
    }

    pub(super) fn open_io(&mut self) {
        let module = self.alloc();
        let stdout = self.alloc();
        self.stdout_id = stdout;
        let stderr = self.alloc();
        self.readers.stderr_id = Some(stderr);
        let methods = self.alloc();
        let mt = self.alloc();
        self.set(mt, Key::bytes(b"__index".to_vec()), Value::Table(methods));
        self.set(mt, Key::bytes(b"__name".to_vec()), bytes("FILE*"));
        self.install_metatable(stdout, mt);
        self.install_metatable(stderr, mt);
        self.set(
            module,
            Key::bytes(b"stderr".to_vec()),
            Value::Userdata(stderr),
        );
        self.set(0, Key::bytes(b"io".to_vec()), Value::Table(module));
        self.set(
            module,
            Key::bytes(b"stdout".to_vec()),
            Value::Userdata(stdout),
        );
        for (id, key, name) in [
            (module, "write", "io.write"),
            (module, "output", "io.output"),
            (module, "flush", "io.flush"),
            (module, "type", "io.type"),
            (methods, "write", "io.file.write"),
            (methods, "flush", "io.file.flush"),
            (methods, "close", "io.file.close"),
        ] {
            self.set(id, Key::bytes(key.as_bytes().to_vec()), Value::Native(name));
        }
    }

    pub(super) fn io_library(&mut self, name: &str, args: &[Value]) -> Result<Values> {
        let stdout = Value::Userdata(self.stdout_id);
        if name == "io.output" {
            return Ok(vec![self.default_stream(true, args.first())?]);
        }
        if matches!(name, "io.write" | "io.flush")
            && let Some(id) = self.readers.output
        {
            let file = Value::Userdata(id);
            if self.readers.file_type(&file) == bytes("closed file") {
                return Err("default output file is closed".into());
            }
            let mut call = vec![file];
            call.extend_from_slice(args);
            if self.readers.stderr_id == Some(id) {
                return self.io_library(
                    if name == "io.write" {
                        "io.file.write"
                    } else {
                        "io.file.flush"
                    },
                    &call,
                );
            }
            return self.read_io(
                if name == "io.write" {
                    "reader.write"
                } else {
                    "reader.flush"
                },
                &call,
            );
        }
        let mut destination = stdout.clone();
        let args = if name.starts_with("io.file.") {
            if args.first() != Some(&stdout)
                && !matches!(args.first(), Some(Value::Userdata(id)) if self.readers.stderr_id==Some(*id))
            {
                return Err("file expected".into());
            }
            destination = args[0].clone();
            &args[1..]
        } else {
            args
        };
        let external = destination != stdout && self.stderr.is_some();
        let failed = |err: std::io::Error| {
            crate::writer::failure(&err.to_string(), i64::from(err.raw_os_error().unwrap_or(5)))
        };
        let result = match name {
            "io.type" => match args.first() {
                Some(value) if *value == stdout => bytes("file"),
                Some(value) => self.readers.file_type(value),
                None => return Err("value expected".into()),
            },
            "io.file.close" => return Ok(vec![Value::Nil, bytes("cannot close standard file")]),
            "io.flush" | "io.file.flush" => {
                if external
                    && let Some(stream) = self.stderr.as_mut()
                    && let Err(err) = stream.flush()
                {
                    return Ok(failed(err));
                }
                Value::Bool(true)
            }
            "io.write" | "io.file.write" => {
                let mark = self.output.len();
                for (index, arg) in args.iter().enumerate() {
                    let number;
                    let data = match arg {
                        Value::Bytes(s) => s.as_slice(),
                        Value::Int(_) | Value::Float(_) => {
                            number = render(arg);
                            number.as_slice()
                        }
                        _ => return Err(self.bad_argument(name, index + 1, "string", arg)),
                    };
                    if external && let Some(stream) = self.stderr.as_mut() {
                        if let Err(err) = stream.write_all(data) {
                            return Ok(failed(err));
                        }
                    } else {
                        self.append_marked(mark, data)?;
                    }
                }
                destination
            }
            _ => return Err("unsupported I/O operation".into()),
        };
        Ok(vec![result])
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn stdout_capture_preserves_bytes_and_order() -> Result<()> {
        let mut vm = Lua::new();
        vm.run(
            br#"
            assert(type(io.stdout) == 'userdata' and not pcall(rawlen,io.stdout))
            assert(not pcall(rawset,io.stdout,'write',false))
            assert(io.output() == io.stdout and io.type(io.stdout) == 'file')
            assert(io.write('a',0):write('\0') == io.stdout)
            print('x')
            assert(io.stdout:flush() and io.flush())
            assert(not pcall(io.write, 'b', false))
        "#,
        )?;
        assert_eq!(vm.take_output(), b"a0\0x\nb");
        Ok(())
    }
}
