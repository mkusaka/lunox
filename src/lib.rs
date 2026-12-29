#![forbid(unsafe_code)]
//! Lunox targets the Lua 5.5 language.
pub const LUA_VERSION: &str = "Lua 5.5";

pub mod compiler;
pub mod lexer;
mod ops;
mod pattern;
mod random;
mod stdlib;
mod vm;

pub use ops::render;
pub use vm::{Lua, Value};
pub mod opcode;
pub mod chunk;
pub mod validate;
pub mod codegen;

mod vararg;

mod writer;
pub use writer::FileChange;
mod numeric_loop;
