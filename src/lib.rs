#![forbid(unsafe_code)]
//! Lunox targets the Lua 5.5 language.
pub const LUA_VERSION: &str = "Lua 5.5";

mod cells;
mod collectable;
pub mod compiler;
mod kernels;
pub mod lexer;
mod ops;
mod pattern;
mod random;
mod scope_slot;
mod stdlib;
mod vm;

pub use ops::render;
pub use vm::{CommandRequest, CommandStatus, ExitRequest, Lua, Value, WritePipe};
pub mod chunk;
pub mod codegen;
pub mod opcode;
pub mod validate;

#[cfg(test)]
mod vararg;

mod writer;
pub use writer::FileChange;
mod native_host;
mod numeric_loop;

#[cfg(all(unix, feature = "signals"))]
static INTERRUPTED: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(false);

/// Install process-wide SIGINT handling once at standalone CLI startup.
/// The first signal raises a catchable error at the next VM tick. A second
/// signal before that tick requests the OS default action.
pub fn install_interrupt_handler() -> Result<(), String> {
    #[cfg(all(unix, feature = "signals"))]
    {
        use signal_hook::{consts::SIGINT, flag};
        static INSTALLED: std::sync::OnceLock<Result<(), String>> = std::sync::OnceLock::new();
        INSTALLED
            .get_or_init(|| {
                let guard = flag::register_conditional_default(SIGINT, &INTERRUPTED)
                    .map_err(|e| e.to_string())?;
                if let Err(e) = flag::register(SIGINT, &INTERRUPTED) {
                    signal_hook::low_level::unregister(guard);
                    return Err(e.to_string());
                }
                Ok(())
            })
            .clone()
    }
    #[cfg(not(all(unix, feature = "signals")))]
    Ok(())
}

#[inline]
fn interrupt_requested() -> bool {
    #[cfg(all(unix, feature = "signals"))]
    return INTERRUPTED.load(std::sync::atomic::Ordering::Relaxed);
    #[cfg(not(all(unix, feature = "signals")))]
    false
}

fn interrupt_pending() -> bool {
    #[cfg(all(unix, feature = "signals"))]
    return interrupt_requested() && INTERRUPTED.swap(false, std::sync::atomic::Ordering::Relaxed);
    #[cfg(not(all(unix, feature = "signals")))]
    false
}
