//! Recover a trusted VM after quota failures and handle guest termination.
#![forbid(unsafe_code)]

use lunox::{ExitRequest, Lua, Value};

pub fn main() -> Result<(), String> {
    let mut lua = Lua::new();
    lua.enable_os();
    lua.enable_temp_files();

    lua.set_budget(Some(64));
    assert!(lua.run(b"started=true; while true do end").is_err());
    assert!(lua.exit_request().is_none());
    lua.set_budget(Some(10_000));
    assert_eq!(lua.run(b"return started")?, [Value::Bool(true)]);

    lua.set_allocation_budget(Some(0), None);
    assert!(lua.run(b"return {}").is_err());
    lua.set_allocation_budget(Some(32), Some(16));

    lua.set_output_limit(Some(4));
    lua.run(b"print('ok')")?;
    assert!(lua.run(b"io.write('x','y')").is_err());
    assert_eq!(lua.take_output(), b"ok\n");

    lua.set_io_limits(Some(1), Some(4));
    lua.run(
        br#"
        local f = assert(io.open("data", "w+"))
        assert(f:write("abcd"))
        assert(not f:write("x"))
        assert(f:seek() == 4)
        assert(not io.open("data", "w"))
        assert(f:close())
    "#,
    )?;

    // Acknowledge the exit and start another chunk in the same state.
    assert!(lua.run(b"pcall(os.exit, 7); print('bad')").is_err());
    assert_eq!(
        lua.take_exit_request(),
        Some(ExitRequest {
            status: 7,
            close: false
        })
    );
    assert!(lua.take_output().is_empty());
    let values = lua.run(b"local f <close> = assert(io.open('data')); return f:read('a')")?;
    assert_eq!(values, [Value::bytes(b"abcd".to_vec())]);

    // This host honors the second request by closing the state.
    lua.run(b"keep = setmetatable({}, {__gc = function() print('bye') end})")?;
    assert!(lua.run(b"os.exit(true, true)").is_err());
    assert_eq!(
        lua.exit_request(),
        Some(ExitRequest {
            status: 0,
            close: true
        })
    );
    let trailing = lua.close();
    assert_eq!(trailing, b"bye\n");
    print!("{}", String::from_utf8_lossy(&trailing));
    Ok(())
}
