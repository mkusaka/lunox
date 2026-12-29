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
