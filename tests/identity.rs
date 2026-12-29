//! Object IDs are meaningful only inside one Lua state. Observe exported
//! objects through Lua weak tables, never by injecting IDs into another VM.
use lunox::{Lua, Value, chunk, codegen};
use std::rc::Rc;

#[test]
fn byte_strings_share_storage_and_outlive_their_vm() -> Result<(), String> {
    let payload = {
        let mut lua = Lua::new();
        let mut values = lua.run(
            br#"
            local s = string.rep("a\0\255", 64)
            local t = {[s] = true}
            assert(t[string.rep("a\0\255", 64)])
            return s, s
        "#,
        )?;
        let [Value::Bytes(first), Value::Bytes(second)] = values.as_slice() else {
            return Err("missing string results".into());
        };
        assert!(Rc::ptr_eq(first, second));
        lua.clear_exported_values();
        lua.run(b"collectgarbage()")?;
        values.remove(0)
    };
    assert_eq!(payload, Value::bytes([97, 0, 255].repeat(64)));
    // Byte strings are scalar results and can be passed through a host callback.
    let mut other = Lua::new();
    other.set_function("payload", move |_| Ok(vec![payload.clone()]));
    other.run(br#"assert(payload() == string.rep("a\0\255", 64))"#)?;
    Ok(())
}

#[test]
fn same_names_in_two_vms_have_independent_state_and_lifetimes() -> Result<(), String> {
    fn state(token: i64) -> Result<Lua, String> {
        let mut lua = Lua::new();
        lua.enable_temp_files();
        lua.set_function("token", move |_| Ok(vec![Value::Int(token)]));
        lua.run(
            br#"
            local counter = token()
            package.preload.counter = function()
                return function() counter = counter + 1; return counter end
            end
            next_value = require("counter")
            stream = assert(io.open("shared", "w+"))
            assert(stream:write(token()))
            task = coroutine.create(function() return token() end)
            print(token())
        "#,
        )?;
        Ok(lua)
    }
    let mut left = state(7)?;
    let mut right = state(40)?;
    assert_eq!(left.take_output(), b"7\n");
    assert_eq!(right.take_output(), b"40\n");
    left.run(
        br#"
        assert(next_value() == 8 and require("counter")() == 9)
        assert(stream:seek("set") and stream:read("n") == 7)
        assert(stream:close() and os.remove("shared"))
        assert(coroutine.close(task))
        package.loaded.counter = nil
        token = nil
    "#,
    )?;
    drop(left);
    right.run(
        br#"
        assert(next_value() == 41 and require("counter")() == 42)
        assert(token() == 40 and io.type(stream) == "file")
        assert(stream:seek("set") and stream:read("n") == 40)
        assert(stream:close())
        local file <close> = assert(io.open("shared"))
        assert(file:read("n") == 40)
        local ok, value = coroutine.resume(task)
        assert(ok and value == 40)
    "#,
    )?;
    Ok(())
}

const EXPORTS: &[u8] = br#"
    weak = setmetatable({}, {__mode="v"})
    local t = {value=123}
    local cell = {n=40}
    local function increment() cell.n = cell.n + 1; return cell.n end
    local file = assert(io.tmpfile())
    assert(file:write("alive"))
    local task = coroutine.create(function()
        local state = {value=42}
        coroutine.yield()
        return state.value
    end)
    assert(coroutine.resume(task))
    weak[1], weak[2], weak[3], weak[4] = t, increment, file, task
    return t, increment, file, task
"#;

fn check_exports(bytecode: bool) -> Result<(), String> {
    let mut lua = Lua::new();
    lua.enable_temp_files();
    let exports = if bytecode {
        let proto = codegen::compile_chunk(EXPORTS, b"=identity")?;
        lua.run_bytecode(&chunk::dump(&proto, true)?)?
    } else {
        lua.run(EXPORTS)?
    };
    assert!(matches!(
        exports.as_slice(),
        [
            Value::Table(_),
            Value::Function(_),
            Value::Userdata(_),
            Value::Thread(_)
        ]
    ));
    for _ in 0..3 {
        let aliases = lua.run(
            br#"
            collectgarbage("collect")
            local other <close> = assert(io.tmpfile())
            local task = coroutine.create(function() end)
            assert(weak[1].value == 123 and weak[1] ~= {})
            assert(weak[3] ~= other and io.type(weak[3]) == "file")
            assert(weak[4] ~= task and coroutine.status(weak[4]) == "suspended")
            return weak[1], weak[2], weak[3], weak[4]
        "#,
        )?;
        assert_eq!(aliases, exports);
    }
    drop(exports);
    // Rust drops alone do not release the VM's export roots.
    lua.run(
        br#"
        collectgarbage()
        assert(weak[2]() == 41 and weak[2]() == 42)
        assert(weak[3]:seek("set") and weak[3]:read("a") == "alive")
        local ok, value = coroutine.resume(weak[4])
        assert(ok and value == 42)
    "#,
    )?;
    lua.clear_exported_values();
    lua.run(
        br#"
        collectgarbage()
        collectgarbage()
        assert(next(weak) == nil)
    "#,
    )?;
    Ok(())
}

#[test]
fn exported_source_handles_preserve_identity_until_released() -> Result<(), String> {
    check_exports(false)
}

#[test]
fn exported_bytecode_handles_preserve_identity_until_released() -> Result<(), String> {
    check_exports(true)
}
