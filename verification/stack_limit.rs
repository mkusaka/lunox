//! The production value-stack bound, including arbitrary machine-sized inputs.
#![feature(proc_macro_hygiene)]
use vstd::prelude::*;

#[path = "../src/kernels/stack_limit.rs"]
mod kernel;
