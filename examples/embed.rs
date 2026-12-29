//! Embed a trusted Lua chunk with a Rust callback and byte-oriented arguments.
#![forbid(unsafe_code)]

use lunox::{Lua, Value};

pub fn main() -> Result<(), String> {
    let mut lua = Lua::new();
    lua.set_budget(Some(10_000));
    lua.set_allocation_budget(Some(32), Some(16));
    lua.set_output_limit(Some(1024));

    lua.set_function("double", |args| match args {
        [Value::Int(n)] => n
            .checked_mul(2)
            .map(|value| vec![Value::Int(value)])
            .ok_or_else(|| "integer overflow".into()),
        _ => Err("expected one integer".into()),
    });

    let args = [b"demo.lua".to_vec(), vec![0, 255]];
    lua.set_args(&args, 0);
    let values = lua.run_script_named(
        br#"
            assert(not pcall(double, "not a number"))
            local payload = ...
            assert(payload == arg[1])
            local answer = double(21)
            print(arg[0], answer)
            return answer, payload
        "#,
        &args[1..],
        b"=demo",
    )?;
    assert_eq!(values, [Value::Int(42), Value::bytes(vec![0, 255])]);

    let output = lua.take_output();
    assert_eq!(output, b"demo.lua\t42\n");
    print!("{}", String::from_utf8_lossy(&output));
    assert!(lua.close().is_empty());
    Ok(())
}
