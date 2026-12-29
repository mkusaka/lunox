//! Read a chunk from stdin. Write its canonical encoding, strip debug info
//! with --strip, or run a trusted test chunk and emit its output with --run.
use lunox::{Lua, chunk};
use std::io::{self, Read, Write};

fn main() -> Result<(), String> {
    let mut data = Vec::new();
    io::stdin()
        .lock()
        .take(64 * 1024 * 1024 + 1)
        .read_to_end(&mut data)
        .map_err(|err| err.to_string())?;
    let output = match std::env::args().nth(1).as_deref() {
        Some("--run") => {
            let mut lua = Lua::new();
            lua.set_budget(Some(1_000_000));
            lua.run_bytecode(&data)?;
            lua.take_output()
        }
        None => chunk::dump(&chunk::load(&data)?, false)?,
        Some("--strip") => chunk::dump(&chunk::load(&data)?, true)?,
        _ => return Err("usage: roundtrip [--strip|--run]".into()),
    };
    io::stdout()
        .lock()
        .write_all(&output)
        .map_err(|err| err.to_string())
}
