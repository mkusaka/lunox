//! Trusted diagnostic host for the Lua 5.5.1 test fixtures.
use lunox::Lua;
use std::{env, fs, io::Write, path::PathBuf};

fn main() -> Result<(), String> {
    let mut args = env::args_os().skip(1);
    let (path, suite) = match (args.next(), args.next(), args.next()) {
        (Some(path), None, None) => (PathBuf::from(path), false),
        (Some(option), Some(path), None) if option == "--suite" => (PathBuf::from(path), true),
        _ => return Err("usage: internal [--suite] source.lua".into()),
    };
    let source = fs::read(&path).map_err(|err| err.to_string())?;
    let basename = path.file_name().ok_or("missing filename")?;
    let mut name = vec![b'@'];
    name.extend_from_slice(basename.as_encoded_bytes());
    let mut lua = Lua::new();
    lua.enable_command_diagnostics();
    lua.enable_os();
    if suite {
        // Only the trusted upstream driver can opt into host reads. Run
        // from its private fixture directory. Writes remain in the VM.
        lua.enable_cli_overlay();
        lua.set_args(
            &[b"internal".to_vec(), basename.as_encoded_bytes().to_vec()],
            1,
        );
        lua.run(b"os.execute=nil; io.popen=nil; _port=true; _soft=false")?;
    } else {
        lua.enable_temp_files();
    }
    lua.enable_test_api()?;
    let result = lua.run_script_named(lunox::compiler::script_body(&source), &[], &name);
    std::io::stdout()
        .write_all(&lua.close())
        .map_err(|err| err.to_string())?;
    result.map(|_| ())
}
