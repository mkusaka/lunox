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
