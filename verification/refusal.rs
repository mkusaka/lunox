//! Refused allocations. The contracts of Staged and Reserving are assumed of
//! src/storage.rs, src/test_memory.rs and src/gc.rs.
#![feature(proc_macro_hygiene)]
use vstd::prelude::*;

#[path = "../src/kernels/refusal.rs"]
mod kernels;
use kernels::*;
#[path = "fragments/refusal_traits.rs"]
mod refusal_traits;
use refusal_traits::*;

fn main() {}
