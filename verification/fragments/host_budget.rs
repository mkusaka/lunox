//! Production sweep and callback allowances and strict pause comparison.
use vstd::prelude::*;

#[path = "../../src/kernels/host_budget.rs"]
mod kernels;
pub(crate) use kernels::*;

verus! {
    pub open spec fn list_batches(n:int) -> int {
        if n<=0 {1} else {(n-1)/20+1}
    }

    pub open spec fn residue(quota:usize,remaining:usize) -> usize {
        if quota>remaining*20 {(quota-remaining*20) as usize} else {0usize}
    }

    pub open spec fn allowance(quota:usize) -> int {
        if quota==0 {0int} else {
            let rounded=((quota-1)/20+1)*20;
            if rounded>usize::MAX {usize::MAX as int} else {rounded}
        }
    }

    pub open spec fn reserved(available:usize,pending:usize) -> int {
        let capacity=if available==0 {0int} else {(available-1)/10+1};
        if pending<capacity {pending as int} else {capacity}
    }

}
