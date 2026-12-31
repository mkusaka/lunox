//! Argument and result transfer between a frame's registers and its open
//! results, on the code the runtime calls. Cells is the boundary: its
//! contracts are assumed of src/cells.rs. dispatch.rs compiles the same file
//! and refines its register window by these kernels.
#![feature(proc_macro_hygiene)]
use vstd::prelude::*;

#[path = "fragments/stack_unit.rs"]
mod stack_unit;

verus! {
// Value has its scalar tags and one that stands for every heap object.
#[derive(Clone,Copy,PartialEq,Eq,Structural)]
pub enum Value { Nil, Bool(bool), Int(i64), Float(u64), Object(u64) }
pub open spec fn scalar_value(v: Value) -> bool { !(v is Object) }
}

fn main() {}
