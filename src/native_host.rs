//! Optional native module bridge. Only the explicit child process loads C code.
//! Use trusted binaries and modules. A child inherits the caller's OS rights.
use crate::{Lua, Value};
use std::cell::RefCell;
use std::io::{Read, Write};
use std::path::Path;
use std::process::{Child, Command, Stdio};

const MAX_FRAME: usize = 16 * 1024 * 1024;

struct Host(Child);

impl Host {
    fn request(&mut self, request: &[u8]) -> std::io::Result<Vec<u8>> {
        if request.len() > MAX_FRAME {
            return Err(std::io::Error::other("native request too large"));
        }
        let input = self
            .0
            .stdin
            .as_mut()
            .ok_or_else(|| std::io::Error::other("missing native input"))?;
        input.write_all(&(request.len() as u32).to_le_bytes())?;
        input.write_all(request)?;
        input.flush()?;
        let output = self
            .0
            .stdout
            .as_mut()
            .ok_or_else(|| std::io::Error::other("missing native output"))?;
        let mut header = [0; 4];
        output.read_exact(&mut header)?;
        let n = u32::from_le_bytes(header) as usize;
        if n == 0 || n > MAX_FRAME {
            return Err(std::io::Error::other("invalid native response size"));
        }
        let mut response = vec![0; n];
        output.read_exact(&mut response)?;
        Ok(response)
    }
}

impl Drop for Host {
    fn drop(&mut self) {
        drop(self.0.stdin.take());
        // Allow orderly closure of the remote Lua state and its libraries.
        for _ in 0..20 {
            if let Ok(Some(_)) = self.0.try_wait() {
                return;
            }
            std::thread::sleep(std::time::Duration::from_millis(2));
        }
        let _ = self.0.kill();
        let _ = self.0.wait();
    }
}

impl Lua {
    /// Connect a trusted Lua 5.5 executable as a native extension host.
    /// Install a file reader first. The child may access host files, spawn
    /// processes and block. It has a separate registry, allocator and GC.
    /// Arguments are scalars. Results support scalars, exported functions
    /// and acyclic table snapshots. No C pointers enter the Rust VM.
    pub fn enable_native_host(&mut self, path: &Path) -> Result<(), String> {
        if !path.is_absolute() {
            return Err("native host requires an absolute executable path".into());
        }
        let mut host = Host(
            Command::new(path)
                .args(["-E", "-e", include_str!("native_server.lua")])
                .stdin(Stdio::piped())
                .stdout(Stdio::piped())
                .spawn()
                .map_err(|e| format!("cannot launch native host: {e}"))?,
        );
        if host.request(b"?").map_err(|e| e.to_string())? != b"Lua 5.5" {
            return Err("expected a Lua 5.5 native host".into());
        }
        let host = RefCell::new(Some(host));
        self.set_function("__lunox_request", move |args| {
            let [Value::Bytes(request)] = args else {
                return Err("binary native request expected".into());
            };
            let mut slot = host.borrow_mut();
            match slot
                .as_mut()
                .ok_or("native host disconnected")?
                .request(request)
            {
                Ok(data) => Ok(vec![Value::bytes(data)]),
                Err(e) => {
                    *slot = None;
                    Err(format!("native host disconnected: {e}"))
                }
            }
        });
        self.run(include_bytes!("native_client.lua"))?;
        Ok(())
    }
}

impl Lua {
    /// Allow writes to regular, flat filenames in a trusted private working
    /// directory. This is not a sandbox. Do not share the directory with
    /// other writers, or run scripts from an untrusted source.
    pub fn enable_cli_writes(&mut self) {
        use crate::{FileChange, writer::WriteError};
        use std::fs;
        fn filename(name: &[u8]) -> Result<&Path, WriteError> {
            let s = std::str::from_utf8(name)
                .map_err(|_| WriteError::Message("invalid filename".into()))?;
            if matches!(s, "" | "." | "..") || s.contains(['/', '\\', ':', '\0']) {
                return Err(WriteError::Message(
                    "expected a single host filename".into(),
                ));
            }
            let path = Path::new(s);
            if fs::symlink_metadata(path).is_ok_and(|meta| !meta.is_file()) {
                return Err(WriteError::Message("regular files only".into()));
            }
            Ok(path)
        }
        self.install_file_writer(|change| {
            match change {
                FileChange::Create(name) => fs::File::create_new(filename(name)?).map(drop),
                FileChange::Write { name, data } => fs::write(filename(name)?, data),
                FileChange::Remove(name) => fs::remove_file(filename(name)?),
                FileChange::Rename { from, to } => fs::rename(filename(from)?, filename(to)?),
            }
            .map_err(WriteError::Io)
        });
    }
}
