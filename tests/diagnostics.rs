use lunox::Lua;

#[test]
fn lexical_names_and_error_locations() -> Result<(), String> {
    Lua::new().run(
        br#"
        local function check(code, expected)
            local ok, msg = pcall(assert(load(code, "=guest")))
            assert(not ok and msg:find("guest:1: ", 1, true) == 1)
            assert(msg:find(expected, 1, true), msg)
        end
        check("local obj = {} return obj:missing()", "method 'missing'")
        check("local x return x + 1", "local 'x'")
        check("local x return (function() return x.y end)()", "upvalue 'x'")
        check("return abc()", "global 'abc'")
        check("local x = {} return x.y + 1", "field 'y'")
        check("return 1 % 0", "'n%0'")
        check("return 1 >> {}", "bitwise operation on a table value")
        check("return 1 < '2'", "compare number with string")
        check("return 1 .. {}", "concatenate a table value")
        local f = assert(load("error('stop')", "@/private/dir/example.lua"))
        local ok, msg = pcall(f)
        assert(not ok and msg == "example.lua:1: stop", msg)
        for _,label in ipairs{[[@Q:\fixture\example.lua]], [[@\\host\share\example.lua]]} do
            local f=assert(load("error('stop')",label))
            local ok,msg=pcall(f)
            assert(not ok and msg=="example.lua:1: stop")
            local _,why=load("local =",label)
            assert(why:find("example.lua:1:",1,true)==1)
        end
        local _, msg = pcall(error, nil)
        assert(msg == "<no error object>")
    "#,
    )?;
    Ok(())
}

#[test]
fn metamethod_errors_are_not_relabelled() -> Result<(), String> {
    Lua::new().run(
        br#"
        local x = setmetatable({}, {__add=function() error("a value", 0) end})
        local ok, msg = pcall(function() return x + 1 end)
        assert(not ok and msg == "a value", msg)
        local y = setmetatable({}, {__add=42})
        local ok, msg = pcall(function() return y + 1 end)
        assert(not ok and msg:find("metamethod 'add'",1,true))
    "#,
    )?;
    Ok(())
}

#[test]
fn protected_calls_retry_handlers_and_recover() -> Result<(), String> {
    Lua::new().run(
        br#"
        local function handler(n)
            if type(n)~="number" then return n end
            if n>0 then error(n-1) end
            return "ok"
        end
        local ok, message=xpcall(error,handler,150)
        assert(not ok and message=="ok")
        local ok, message=xpcall(error,handler,250)
        assert(not ok and message=="C stack overflow")
        assert(pcall(function() return 42 end))
    "#,
    )?;
    Ok(())
}

#[test]
fn source_limits_and_original_token_spelling() -> Result<(), String> {
    Lua::new().run(
        br#"
        assert(load("local a"..(",a"):rep(199)))
        local f,msg=load("local a"..(",a"):rep(200))
        assert(f==nil and msg:find("too many local variables"))
        local f,msg=load("f(x"..(",x"):rep(260)..")")
        assert(f==nil and msg:find("too many registers"))
        for _,token in ipairs{"1.000", "'hello'", "[[world]]"} do
            local f,msg=load(token)
            assert(f==nil and msg:find("near '"..token.."'",1,true),msg)
        end
    "#,
    )?;
    Ok(())
}

#[test]
fn deep_load_uses_register_execution_and_limits_nesting() -> Result<(), String> {
    let mut vm = Lua::new();
    for (prefix, open, middle, close) in [
        ("return ", "(", "4", ")"),
        ("local function f(n) return n end return ", "f(", "4", ")"),
        ("", "do ", "", " end"),
        ("", "function f() ", "", " end"),
        ("return ", "{", "4", "}"),
    ] {
        for n in [100, 500] {
            let source = format!("{prefix}{}{middle}{}", open.repeat(n), close.repeat(n));
            let code = if n == 100 {
                format!("local f=assert(load([==[{source}]==])); f()")
            } else {
                format!("assert(not load([==[{source}]==]))")
            };
            vm.run(code.as_bytes())?;
        }
    }
    Ok(())
}

#[test]
fn host_owns_guest_exit_and_can_resume() -> Result<(), String> {
    let mut lua = Lua::new();
    lua.enable_os();
    let program=b"local co=coroutine.create(function() os.exit(5,true) end); coroutine.resume(co); print('after')";
    assert!(lua.run(program).is_err());
    assert_eq!(
        lua.exit_request(),
        Some(lunox::ExitRequest {
            status: 5,
            close: true
        })
    );
    assert!(lua.run(b"print('still stopped')").is_err());
    assert!(lua.take_output().is_empty());
    assert!(lua.take_exit_request().is_some());
    lua.run(
        br#"local f,msg,why=package.loadlib("none","*"); assert(not f and msg and why=="absent")"#,
    )?;
    Ok(())
}

#[test]
fn commands_require_a_host_callback() -> Result<(), String> {
    use lunox::{CommandRequest, CommandStatus};
    let mut lua = Lua::new();
    lua.enable_os();
    lua.run(b"assert(io.popen==nil and os.execute==nil)")?;
    lua.set_command_handler(|request| match request {
        CommandRequest::Execute(b"run") => Ok((CommandStatus::Exit(0), b"ok".to_vec())),
        CommandRequest::Read(b"read") => Ok((CommandStatus::Exit(7), b"hello\n".to_vec())),
        CommandRequest::Write {
            command: b"feed",
            input: b"a\0b",
        } => Ok((CommandStatus::Signal(12), Vec::new())),
        _ => Err("denied".into()),
    });
    lua.run(
        br#"
        assert(os.execute())
        local ok,what,code=os.execute('run')
        assert(ok and what=='exit' and code==0)
        assert(not os.execute('other'))
        assert(not pcall(io.popen,'read','r+'))
        assert(not io.popen('other'))
        local f=assert(io.popen('read'))
        assert(f:read()=='hello' and not f:seek())
        local ok,what,code=f:close()
        assert(not ok and what=='exit' and code==7)
        local w=assert(io.popen('feed','w'))
        assert(w:write('a\0','b'))
        local ok,what,code=io.close(w)
        assert(not ok and what=='signal' and code==12)
        old=assert(io.popen('feed','w'))
    "#,
    )?;
    assert_eq!(lua.take_output(), b"ok");
    lua.set_command_handler(|_| Err("no commands".into()));
    lua.run(b"assert(io.type(old)=='closed file')")?;
    Ok(())
}
