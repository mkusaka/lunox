//! Execute the very same programs linked from the embedding guide.
#![forbid(unsafe_code)]

#[path = "../examples/embed.rs"]
mod embed;
#[path = "../examples/recover.rs"]
mod recover;

#[test]
fn callback_and_binary_arguments() -> Result<(), String> {
    embed::main()
}

#[test]
fn recover_after_limits_and_guest_exit() -> Result<(), String> {
    recover::main()
}

#[test]
fn bytecode_exit_preserves_prior_state() -> Result<(), String> {
    use lunox::{ExitRequest, Lua, Value, chunk, codegen};

    let mut lua = Lua::new();
    lua.enable_os();
    let program = codegen::compile_chunk(b"answer=42; os.exit(9); answer=0", b"=job")?;
    let data = chunk::dump(&program, false)?;
    assert!(lua.run_bytecode(&data).is_err());
    assert_eq!(
        lua.take_exit_request(),
        Some(ExitRequest {
            status: 9,
            close: false
        })
    );
    assert_eq!(lua.run(b"return answer")?, [Value::Int(42)]);
    Ok(())
}
