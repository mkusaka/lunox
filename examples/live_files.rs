//! Run upstream files.lua without editing it or evaluating command strings.
//! Only this executable's fixed child modes are started. The filesystem
//! remains virtual. Unix pipe pressure and child statuses come from the OS.
#![forbid(unsafe_code)]

#[cfg(not(unix))]
fn main() {
    eprintln!("live_files requires Unix");
    std::process::exit(1);
}

#[cfg(unix)]
fn main() -> Result<(), Box<dyn std::error::Error>> {
    unix::run()
}

#[cfg(unix)]
mod unix {
    use lunox::{CommandRequest, CommandStatus, Lua, WritePipe};
    use rustix::fs::{OFlags, fcntl_getfl, fcntl_setfl};
    use rustix::process::{Signal, getpid, kill_process};
    use std::{
        cell::{Cell, RefCell},
        fs::File,
        io::{self, Read, Write},
        os::unix::process::ExitStatusExt,
        process::{Command, Stdio},
        rc::Rc,
    };

    fn status(mode: &str) -> io::Result<CommandStatus> {
        let result = Command::new(std::env::current_exe()?)
            .arg(mode)
            .env_clear()
            .stdin(Stdio::null())
            .stdout(Stdio::null())
            .status()?;
        match (result.signal(), result.code()) {
            (Some(signal), _) => Ok(CommandStatus::Signal(signal)),
            (_, Some(code)) => Ok(CommandStatus::Exit(code)),
            _ => Err(io::Error::other("unrecognized child state")),
        }
    }

    fn child(mode: &str) -> io::Result<()> {
        let code = match mode {
            "--success" => 0,
            "--missing" => 127,
            "--exit3" => 3,
            "--exit20" => 20,
            "--exit129" => 129,
            "--hangup" | "--kill" => {
                let signal = if mode == "--hangup" {
                    Signal::HUP
                } else {
                    Signal::KILL
                };
                kill_process(getpid(), signal)?;
                return Err(io::Error::other("child signal ignored"));
            }
            "--nested" => match status("--hangup")? {
                CommandStatus::Signal(n) => 128 + n,
                _ => return Err(io::Error::other("expected signal")),
            },
            _ => return Err(io::Error::other("unknown child mode")),
        };
        std::process::exit(code)
    }

    #[derive(Default)]
    struct State {
        staged: RefCell<Option<(Vec<u8>, Vec<u8>)>>,
        blocked: Cell<bool>,
        requests: Cell<usize>,
    }

    // The reader drains its first 10000 bytes synchronously so even a
    // 4096-byte pipe exercises the same path, independent of scheduling.
    struct Output {
        read: File,
        write: File,
        path: Option<Vec<u8>>,
        consumed: Vec<u8>,
        state: Rc<State>,
    }

    impl Write for Output {
        fn write(&mut self, data: &[u8]) -> io::Result<usize> {
            let remaining = 10000 - self.consumed.len();
            let amount = if remaining == 0 {
                if self.path.is_some() {
                    return Err(io::Error::other("fixture input too large"));
                }
                data.len()
            } else {
                remaining.min(data.len()).min(4096)
            };
            match self.write.write(&data[..amount]) {
                Ok(n) => {
                    if remaining > 0 {
                        let old = self.consumed.len();
                        self.consumed.resize(old + n, 0);
                        self.read.read_exact(&mut self.consumed[old..])?;
                    }
                    Ok(n)
                }
                Err(e) => {
                    self.state
                        .blocked
                        .set(e.kind() == io::ErrorKind::WouldBlock);
                    Err(e)
                }
            }
        }
        fn flush(&mut self) -> io::Result<()> {
            self.write.flush()
        }
    }

    impl WritePipe for Output {
        fn set_nonblocking(&mut self) -> io::Result<()> {
            fcntl_setfl(&self.write, fcntl_getfl(&self.write)? | OFlags::NONBLOCK)?;
            Ok(())
        }
        fn close(self: Box<Self>) -> io::Result<CommandStatus> {
            if let Some(path) = self.path {
                *self.state.staged.borrow_mut() = Some((path, self.consumed));
            } else if self.consumed.len() != 10000 || !self.state.blocked.get() {
                return Err(io::Error::other("nonblocking pipe did not fill"));
            }
            Ok(CommandStatus::Exit(0))
        }
    }

    fn command(
        state: &State,
        request: CommandRequest<'_>,
    ) -> Result<(CommandStatus, Vec<u8>), String> {
        state.requests.set(state.requests.get() + 1);
        let key = match request {
            CommandRequest::Read(cmd) if cmd.starts_with(b"cat - < ") => {
                let (path, data) = state.staged.borrow_mut().take().ok_or("no staged pipe")?;
                if cmd.strip_prefix(b"cat - < ") != Some(path.as_slice()) {
                    return Err("pipe name mismatch".into());
                }
                return Ok((CommandStatus::Exit(0), data));
            }
            CommandRequest::Read(cmd) | CommandRequest::Execute(cmd) => cmd,
            _ => return Err("unexpected buffered write".into()),
        };
        let mode = match key {
            b"ls > /dev/null" | br#""fixture" -e " ""# | br#""fixture" -e "os.exit(0, true)""# => {
                "--success"
            }
            b"not-to-be-found-command" => "--missing",
            b"exit 3" => "--exit3",
            b"exit 129" => "--exit129",
            b"kill -s HUP $$" => "--hangup",
            b"kill -s KILL $$" => "--kill",
            b"sh -c 'kill -s HUP $$'" => "--nested",
            br#""fixture" -e "os.exit(20, true)""# => "--exit20",
            _ => return Err("unexpected command".into()),
        };
        Ok((status(mode).map_err(|e| e.to_string())?, Vec::new()))
    }

    pub(super) fn run() -> Result<(), Box<dyn std::error::Error>> {
        if let Some(mode) = std::env::args().nth(1) {
            return Ok(child(&mode)?);
        }
        let source = std::fs::read("target/reference/lua-5.5.1-tests/files.lua")?;
        let state = Rc::new(State::default());
        let mut vm = Lua::new();
        vm.set_args(&[b"fixture".to_vec(), b"files.lua".to_vec()], 1);
        vm.enable_os();
        vm.enable_temp_files();
        let commands = state.clone();
        vm.set_command_handler(move |request| command(&commands, request));
        let pipes = state.clone();
        vm.set_write_pipe_handler(move |key| {
            const RECEIVER: &[u8] =
                br#"lua -e 'assert(io.stdin:setvbuf("no")); assert(#io.read(1e4) == 1e4)'"#;
            let path = if key.trim_ascii() == RECEIVER {
                None
            } else {
                let name = key.strip_prefix(b"cat - > ").ok_or("unsupported pipe")?;
                let seq = name
                    .strip_prefix(b"lunox-")
                    .and_then(|n| n.strip_suffix(b".tmp"))
                    .ok_or("unexpected filename")?;
                if seq.len() != 16 || !seq.iter().all(u8::is_ascii_hexdigit) {
                    return Err("bad temporary name".into());
                }
                Some(name.to_vec())
            };
            pipes.requests.set(pipes.requests.get() + 1);
            let (reader, writer) = rustix::pipe::pipe().map_err(|e| e.to_string())?;
            Ok(Box::new(Output {
                read: reader.into(),
                write: writer.into(),
                state: pipes.clone(),
                path,
                consumed: vec![],
            }))
        });
        vm.install_pipe_nonblocking("nonblock");
        vm.run(b"assert(T==nil); T={nonblock=nonblock}; nonblock=nil; _port=false; _soft=false")?;
        vm.run_script_named(&source, &[], b"@files.lua")?;
        assert!(state.blocked.get());
        assert_eq!(state.requests.get(), 23);
        let output = String::from_utf8(vm.take_output())?;
        for marker in [
            "testing failed write",
            "testing large files",
            "testing popen/pclose and execute",
            "(done)",
            "testing date/time",
            "test done on",
            "Lua 5.5",
        ] {
            assert!(output.contains(marker), "{marker}");
        }
        println!("live files.lua passed");
        Ok(())
    }
}
