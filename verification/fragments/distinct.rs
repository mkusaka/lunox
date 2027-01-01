//! One definition of "one cell per register", shared by the transfer kernels
//! (fragments/stack_unit.rs) and the aliasing theorems (aliasing.rs). ids
//! names the cell of each register.
use vstd::prelude::*;

verus! {
pub open spec fn distinct_ids(ids: Seq<int>) -> bool {
    forall |i: int, j: int| 0 <= i < j < ids.len() ==> ids[i] != ids[j]
}
}
