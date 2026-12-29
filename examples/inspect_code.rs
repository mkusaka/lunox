//! Run a source test with Lunox's opt-in prototype inspection library.
//! cargo run --example inspect_code -- target/reference/lua-5.5.1-tests/code.lua
//! Assertions about exact optimizer output are left intact and fail the process.
use lunox::Lua;
use std::{env, fs, io::Write, path::PathBuf};

fn main() -> Result<(), String> {
    let mut args = env::args_os().skip(1);
    let path = match (args.next(), args.next()) {
        (Some(path), None) => PathBuf::from(path),
        _ => return Err("usage: inspect_code source.lua".into()),
    };
    let source = fs::read(&path).map_err(|err| err.to_string())?;
    let basename = path.file_name().ok_or("missing filename")?;
    let mut name = vec![b'@'];
    name.extend_from_slice(basename.as_encoded_bytes());
    let mut lua = Lua::new();
    lua.enable_command_diagnostics();
    lua.enable_test_inspection()?;
    let result = lua.run_script_named(&source, &[], &name);
    std::io::stdout()
        .write_all(&lua.take_output())
        .map_err(|err| err.to_string())?;
    result.map(|_| ())
}
