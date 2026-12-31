//! Iterator count after lua_tointeger and the C int conversion.
#![feature(proc_macro_hygiene)]
use vstd::prelude::*;

#[path = "../src/kernels/line_fields.rs"]
mod kernels;
pub(crate) use kernels::*;

verus! {
const MAX:usize=1_000_000;

}
