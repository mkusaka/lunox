//! Production sweep and callback allowances and strict pause comparison.
use vstd::prelude::*;

verus! {
    pub open spec fn list_batches(n:int) -> int {
        if n<=0 {1} else {(n-1)/20+1}
    }

    pub(super) fn list_sweeps(n: usize) -> (batches: usize)
        ensures
            batches==list_batches(n as int),1<=batches,
            n>0 ==> (batches-1)*20<n<=batches*20,
            (batches-1)*20<=usize::MAX,
    {
        // START RUST
        if n == 0 { 1 } else { (n - 1) / 20 + 1 }
        // END RUST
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

    pub(super) fn sweep_batches(quota: usize, remaining: usize) -> (out: (usize, usize, usize))
        ensures
            out.0<=remaining,
            out.1==residue(quota,remaining),out.2==allowance(quota),
            remaining>0 && quota>0 ==> out.0<remaining,
            out.1==if quota>remaining*20 {quota-remaining*20} else {0int},
            out.1>0 ==> out.0==0,
            out.2>=quota,out.2<quota+20,
            quota==0 ==> out==(remaining,0usize,0usize),
            quota>0 ==> ({
                let rounded=((quota-1)/20+1)*20;
                &&& out.0==if remaining>list_batches(quota as int) {
                    remaining-list_batches(quota as int)
                } else {0int}
                &&& out.2==if rounded>usize::MAX {usize::MAX as int} else {rounded}
            }),
    {
        // START RUST
        if quota == 0 {
            return (remaining, 0, 0);
        }
        let batches = list_sweeps(quota);
        let next = remaining.saturating_sub(batches);
        let available = quota.saturating_sub(remaining.saturating_mul(20));
        (next, available, batches.saturating_mul(20))
        // END RUST
    }

    pub open spec fn reserved(available:usize,pending:usize) -> int {
        let capacity=if available==0 {0int} else {(available-1)/10+1};
        if pending<capacity {pending as int} else {capacity}
    }

    pub(super) fn callback_starts(available: usize, pending: usize) -> (out: usize)
        ensures
            out==reserved(available,pending),
            out<=pending,
            available>pending*10 ==> out==pending,
            out<pending ==> available<=out*10,
            available==0 ==> out==0,
            available>0 ==> out==if (available-1)/10+1<pending {(available-1)/10+1} else {pending as int},
    {
        // START RUST
        if available == 0 {
            return 0;
        }
        let starts = (available - 1) / 10 + 1;
        starts.min(pending)
        // END RUST
    }

    pub(super) fn sweep_pause(available: usize, charged: usize) -> (out: bool)
        ensures out==(available>charged*10),
    {
        // START RUST
        available > charged.saturating_mul(10)
        // END RUST
    }
}
