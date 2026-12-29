use lunox::{ExitRequest, FileChange, Lua, Value};

#[test]
fn cursor_limits_precede_mutation_and_release_on_close() -> Result<(), String> {
    let mut vm = Lua::new();
    vm.enable_temp_files();
    vm.set_io_limits(Some(2), Some(6));
    vm.run(
        br#"
        local f=assert(io.open("a","w+"))
        assert(f:write("abc"))
        local g=assert(io.tmpfile())
        assert(g:write("xyz"))
        assert(not io.open("a","w"))
        assert(not g:write("!"))
        assert(g:seek()==3)
        g:seek("set")
        assert(g:read("a")=="xyz")
        assert(g:close())
        assert(f:write("def"))
        assert(not f:write("x","y"))
        assert(f:seek()==6)
        f:close()
        local f=assert(io.open("a"))
        assert(f:read("a")=="abcdef")
        f:close()
        local h=assert(io.open("other","w+"))
        assert(not h:write("x") and h:seek()==0)
        assert(os.remove("a"))
        assert(h:write("x"))
        h:close()
    "#,
    )?;
    Ok(())
}

#[test]
fn load_limits_cover_iterators_callbacks_and_interruption() -> Result<(), String> {
    let mut vm = Lua::new();
    vm.set_file_loader(|_| Ok(b"return 42".to_vec()));
    vm.set_io_limits(Some(1), Some(8));
    vm.run(
        br#"
        assert(not loadfile("x"))
        assert(not io.open("x"))
        local calls=0
        local f,msg=load(function() calls=calls+1; return "abc" end)
        assert(not f and msg:find("limit") and calls==3)
        local f,msg=load(function() error("reader interrupted",0) end)
        assert(not f and msg=="reader interrupted")
    "#,
    )?;
    vm.set_io_limits(Some(1), Some(9));
    vm.run(
        br#"
        it=io.lines("x")
        collectgarbage()
        assert(not io.open("y"))
        assert(it()=="return 42")
        assert(it()==nil)
        assert(io.open("z")):close()
    "#,
    )?;
    vm.set_io_limits(None, None);
    vm.set_budget(Some(60));
    assert!(vm.run(b"while true do io.open('x'):close() end").is_err());
    vm.set_budget(None);
    vm.run(b"collectgarbage();assert(dofile('x')==42)")?;
    Ok(())
}

#[test]
fn writer_denial_and_output_overflow_are_atomic() -> Result<(), String> {
    let mut vm = Lua::new();
    vm.set_file_loader(|_| Ok(b"XYZ".to_vec()));
    vm.set_file_writer(|change| match change {
        FileChange::Write { data: b"XYZ", .. } => Ok(()),
        _ => Err("rejected".into()),
    });
    vm.set_io_limits(Some(1), Some(4));
    vm.set_output_limit(Some(6));
    vm.run(
        br#"
        io.write("ok")
        for i=1,50 do
            local f=assert(io.open("x","r+"))
            assert(not f:write("A","B"))
            assert(f:seek()==0 and f:read("a")=="XYZ")
            f:close()
            assert(not pcall(io.write,"12","345"))
            assert(not pcall(print,"1","23"))
        end
    "#,
    )?;
    assert_eq!(vm.take_output(), b"ok");
    Ok(())
}

#[test]
fn exit_during_protected_calls_survives_finalizer_errors() -> Result<(), String> {
    let mut vm = Lua::new();
    vm.enable_os();
    for code in 1..=24 {
        let script = format!(
            "xpcall(function() os.exit({code},true) end,function() print('unexpected') end); print('after')"
        );
        assert!(vm.run(script.as_bytes()).is_err());
        assert_eq!(
            vm.take_exit_request(),
            Some(ExitRequest {
                status: code,
                close: true
            })
        );
        assert_eq!(vm.run(b"return 1")?, [Value::Int(1)]);
    }
    vm.run(
        br#"
        first=setmetatable({}, {__gc=function() print("done") end})
        last=setmetatable({}, {__gc=function() error("interrupted") end})
    "#,
    )?;
    assert!(vm.run(b"os.exit(false,true)").is_err());
    assert_eq!(vm.close(), b"done\n");
    Ok(())
}

#[test]
fn all_files_share_methods_and_close_idempotently() -> Result<(), String> {
    let mut vm = Lua::new();
    vm.enable_temp_files();
    vm.run(
        br#"
        local mt = getmetatable(io.stdout)
        assert(mt.__name == "FILE*" and mt.__gc == mt.__close)
        for _, s in ipairs{io.stdin, io.stdout, io.stderr} do
            assert(getmetatable(s) == mt)
            for _, key in ipairs{"lines","read","write","close","flush","setvbuf","seek"} do
                assert(type(s[key]) == "function" and s[key] == mt.__index[key])
            end
            assert(select('#', mt.__gc(s)) == 0 and io.type(s) == "file")
            local ok, reason, code = s:close()
            assert(ok == nil and reason == "cannot close standard file" and code == nil)
            assert(s:flush())
        end
        assert(not pcall(io.close, nil))
        local f = assert(io.tmpfile())
        assert(getmetatable(f) == mt and f:write("abc"))
        assert(f:seek("set") == 0 and io.stdin.read(f, "a") == "abc")
        assert(select('#', mt.__gc(f)) == 0)
        assert(io.type(f) == "closed file" and tostring(f) == "file (closed)")
        assert(not pcall(f.flush, f) and not pcall(io.close, f))
        assert(select('#', mt.__close(f)) == 0)
        local h = assert(io.tmpfile())
        debug.setmetatable(h, {})
        assert(io.type(h) == nil and not pcall(io.close, h))
        debug.setmetatable(h, mt)
        assert(io.type(h) == "file" and h:close())
        "#,
    )?;
    Ok(())
}

#[test]
fn file_gc_respects_iterator_roots_and_finalizes_only_once() -> Result<(), String> {
    let mut vm = Lua::new();
    vm.enable_temp_files();
    vm.run(
        br#"
        local mt = getmetatable(io.stdout)
        local close = mt.__gc
        local calls, saved = 0, nil
        mt.__gc = function(f)
            calls = calls + 1
            saved = f
            close(f)
        end
        local function lines()
            local f = assert(io.tmpfile())
            assert(f:write("hello") and f:seek("set"))
            return f:lines()
        end
        local iter = lines()
        collectgarbage()
        assert(calls == 0 and iter() == "hello")
        iter = nil
        collectgarbage()
        assert(calls == 1 and io.type(saved) == "closed file")
        saved = nil
        collectgarbage()
        assert(calls == 1)
        mt.__gc = close
        "#,
    )?;
    Ok(())
}

#[test]
fn finalizing_pipes_never_submits_commands() -> Result<(), String> {
    use lunox::{CommandRequest, CommandStatus};
    let mut vm = Lua::new();
    let seen = std::rc::Rc::new(std::cell::RefCell::new(Vec::new()));
    let calls = seen.clone();
    vm.set_command_handler(move |request| {
        let CommandRequest::Write { input, .. } = request else {
            return Err("unexpected command".into());
        };
        calls.borrow_mut().push(input.to_vec());
        Ok((CommandStatus::Exit(0), Vec::new()))
    });
    vm.run(
        br#"
        do local f <close> = assert(io.popen("feed","w")); f:write("lexical") end
        do local f = assert(io.popen("feed","w")); f:write("discard") end
        collectgarbage()
        pending = assert(io.popen("feed", "w"))
        pending:write("shutdown")
        "#,
    )?;
    vm.close();
    assert_eq!(*seen.borrow(), vec![b"lexical".to_vec()]);
    Ok(())
}

#[test]
fn closing_exit_unwinds_locals_and_keeps_host_in_control() -> Result<(), String> {
    let mut vm = Lua::new();
    vm.enable_os();
    let script = br#"
        local a <close> = setmetatable({}, {__close=function(_, e) print("first", e) end})
        local b <close> = setmetatable({}, {__close=function(_, e)
            print("second", e)
            error("cleanup", 0)
        end})
        os.exit(23, true)
    "#;
    assert!(vm.run(script).is_err());
    assert_eq!(
        vm.take_exit_request(),
        Some(ExitRequest {
            status: 23,
            close: true
        })
    );
    assert_eq!(vm.take_output(), b"second\tnil\nfirst\tcleanup\n");
    vm.run(
        br#"
        a = setmetatable({}, {__gc=function() print("old") end})
        b = setmetatable({}, {__gc=function()
            print("new")
            c = setmetatable({}, {__gc=function() print("unexpected") end})
            os.exit(37, true)
        end})
    "#,
    )?;
    let (output, exit) = vm.close_with_exit();
    assert_eq!(output, b"new\nold\n");
    assert_eq!(
        exit,
        Some(ExitRequest {
            status: 37,
            close: true
        })
    );
    Ok(())
}
