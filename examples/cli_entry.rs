//! The lunox CLI as a static library, entered from c-host/cli.c.
//! See scripts/linux-dynamic.sh.
#![forbid(unsafe_code)]
#[allow(dead_code)]
#[path = "../src/main.rs"]
mod cli;

// ThinLTO drops an entry that no Rust code refers to. The build script finds
// the mangled name in the archive, so no global name needs to be reserved.
#[used]
static ENTRY: extern "C" fn() = lunox_cli_entry;

extern "C" fn lunox_cli_entry() {
    // Unwinding must not reach C. Use the status of a panicking Rust main.
    let status = std::panic::catch_unwind(cli::status).map_or(101, i32::from);
    // Flushes stdout, as returning from a Rust main would.
    std::process::exit(status)
}
