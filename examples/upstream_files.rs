//! Run the original files.lua with a deterministic virtual host.
//! Command bytes are opaque fixture keys. No shell or subprocess is used.
//! The internal T.nonblock test requires the upstream C test module.
#![forbid(unsafe_code)]
use lunox::{
    CommandRequest,
    CommandStatus::{Exit, Signal},
    Lua,
};
use std::{
    cell::{Cell, RefCell},
    rc::Rc,
};

fn main() -> Result<(), String> {
    let source = std::fs::read("target/reference/lua-5.5.1-tests/files.lua")
        .map_err(|e| format!("run scripts/reference.sh first ({e})"))?;
    let mut vm = Lua::new();
    vm.set_args(&[b"virtual-lua".to_vec(), b"files.lua".to_vec()], 1);
    vm.enable_os();
    vm.enable_temp_files();
    let count = Rc::new(Cell::new(0usize));
    let calls = count.clone();
    let pipe = RefCell::new(None::<(Vec<u8>, Vec<u8>)>);
    vm.set_command_handler(move |req| {
        calls.set(calls.get() + 1);
        let key = match req {
            CommandRequest::Write { command, input } => {
                let name = command
                    .strip_prefix(b"cat - > ")
                    .ok_or("unexpected write key")?;
                if name.is_empty() || pipe.borrow().is_some() {
                    return Err("unexpected pipe state".into());
                }
                *pipe.borrow_mut() = Some((name.to_vec(), input.to_vec()));
                return Ok((Exit(0), vec![]));
            }
            CommandRequest::Read(cmd) if cmd.starts_with(b"cat - < ") => {
                let (name, input) = pipe.take().ok_or("no virtual input")?;
                if cmd.strip_prefix(b"cat - < ") != Some(name.as_slice()) {
                    return Err("pipe name mismatch".into());
                }
                return Ok((Exit(0), input));
            }
            CommandRequest::Read(cmd) | CommandRequest::Execute(cmd) => cmd,
        };
        let status = match key {
            b"ls > /dev/null"
            | br#""virtual-lua" -e " ""#
            | br#""virtual-lua" -e "os.exit(0, true)""# => Exit(0),
            b"not-to-be-found-command" => Exit(127),
            b"exit 3" => Exit(3),
            b"exit 129" | b"sh -c 'kill -s HUP $$'" => Exit(129),
            b"kill -s HUP $$" => Signal(1),
            b"kill -s KILL $$" => Signal(9),
            br#""virtual-lua" -e "os.exit(20, true)""# => Exit(20),
            _ => return Err("unrecognized command".into()),
        };
        Ok((status, vec![]))
    });
    vm.run(b"_port=false; _soft=false; T=nil")?;
    let result = vm.run_script_named(&source, &[], b"@files.lua");
    let output = vm.take_output();
    let text = String::from_utf8_lossy(&output);
    result?;
    assert_eq!(count.get(), 22);
    for marker in [
        "testing i/o",
        "testing large files",
        "testing popen/pclose and execute",
        "(done)",
        "testing date/time",
        "test done on",
        "Lua 5.5",
    ] {
        assert!(text.contains(marker), "{marker}")
    }
    assert!(!text.contains("skipping file tests"));
    println!(
        "files.lua passed with {} virtual command requests",
        count.get()
    );
    Ok(())
}
