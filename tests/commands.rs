//! Exercise the status and pipe cases from files.lua using only in-memory
//! fixtures. Commands are opaque lookup keys. No child process is launched.
use lunox::{CommandRequest, CommandStatus, Lua};

#[test]
fn read_pipe_and_execute_agree_on_exit_and_signal_status() -> Result<(), String> {
    let mut vm = Lua::new();
    vm.set_command_handler(|request| {
        let (CommandRequest::Read(key) | CommandRequest::Execute(key)) = request else {
            return Err("unexpected write".into());
        };
        let status = match key {
            b"success" => CommandStatus::Exit(0),
            b"missing" => CommandStatus::Exit(127),
            b"exit3" => CommandStatus::Exit(3),
            b"exit20" => CommandStatus::Exit(20),
            b"exit129" => CommandStatus::Exit(129),
            b"hangup" => CommandStatus::Signal(1),
            b"killed" => CommandStatus::Signal(9),
            _ => return Err("unsupported".into()),
        };
        Ok((status, Vec::new()))
    });
    vm.run(
        br#"
        assert(os.execute())
        for _, case in ipairs{
            {"success","exit",0}, {"missing","exit",127},
            {"exit3","exit",3}, {"exit20","exit",20}, {"exit129","exit",129},
            {"hangup","signal",1}, {"killed","signal",9},
        } do
            local key, reason, status = table.unpack(case)
            local pipe = assert(io.popen(key))
            local success, what, code = pipe:close()
            assert(io.type(pipe) == "closed file" and not pcall(io.close, pipe))
            local ok, cause, value = os.execute(key)
            assert(ok == success and what == cause and value == code)
            assert(what == reason and code == status)
            if status == 0 then assert(success == true) else assert(success == nil) end
        end
        "#,
    )?;
    assert!(vm.take_output().is_empty());
    Ok(())
}

#[test]
fn virtual_pipe_transfers_data_once_on_close() -> Result<(), String> {
    let mut vm = Lua::new();
    let data = std::cell::RefCell::new(Vec::new());
    vm.set_command_handler(move |request| match request {
        CommandRequest::Write {
            command: b"append",
            input,
        } => {
            data.borrow_mut().extend_from_slice(input);
            Ok((CommandStatus::Exit(0), Vec::new()))
        }
        CommandRequest::Read(b"snapshot") => Ok((CommandStatus::Exit(0), data.borrow().clone())),
        _ => Err("denied".into()),
    });
    vm.run(
        br#"
        for _, mode in ipairs{"","r+","rw"} do
            local ok, err = pcall(io.popen, "append", mode)
            assert(not ok and err:find("invalid mode",1,true))
        end
        local function snapshot()
            local p = assert(io.popen("snapshot","r"))
            local s = p:read("a")
            assert(io.close(p))
            return s
        end
        local p = assert(io.popen("append","w"))
        assert(p:write("one", "\0") == p and p:flush())
        assert(snapshot() == "")
        local ok, what, code = io.close(p)
        assert(ok == true and what == "exit" and code == 0)
        assert(not pcall(p.close,p))
        do
            local second <close> = assert(io.popen("append","w"))
            assert(second:write("two"))
        end
        local denied = assert(io.popen("unsupported","w"))
        local ok, why = denied:close()
        assert(ok == nil and why == "denied" and io.type(denied) == "closed file")
        collectgarbage()
        assert(snapshot() == "one\0two")
        "#,
    )?;
    Ok(())
}
