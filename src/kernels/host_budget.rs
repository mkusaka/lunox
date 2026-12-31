//! Kernels proved by verification/fragments/host_budget.rs.
#[cfg(verus_keep_ghost)]
use super::*;

// An empty sweep list still costs one step. Subtract before rounding
// up so even the largest saturating counter remains representable.
#[cfg(any(verus_keep_ghost, any(feature = "c-host", test)))]
#[cfg_attr(verus_keep_ghost, verus_spec(batches =>
    ensures
        batches==list_batches(n as int),1<=batches,
        n>0 ==> (batches-1)*20<n<=batches*20,
        (batches-1)*20<=usize::MAX,
))]
pub(crate) fn list_sweeps(n: usize) -> usize {
    if n == 0 { 1 } else { (n - 1) / 20 + 1 }
}

// Sweep whole batches. Only work left after the last sweep can
// start a finalizer, even if the last batch was partially occupied.
#[cfg(any(verus_keep_ghost, any(feature = "c-host", test)))]
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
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
))]
pub(crate) fn sweep_batches(quota: usize, remaining: usize) -> (usize, usize, usize) {
    if quota == 0 {
        return (remaining, 0, 0);
    }
    let batches = list_sweeps(quota);
    let next = remaining.saturating_sub(batches);
    let available = quota.saturating_sub(remaining.saturating_mul(20));
    (next, available, batches.saturating_mul(20))
}

#[cfg(any(verus_keep_ghost, any(feature = "c-host", test)))]
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    ensures
        out==reserved(available,pending),
        out<=pending,
        available>pending*10 ==> out==pending,
        out<pending ==> available<=out*10,
        available==0 ==> out==0,
        available>0 ==> out==if (available-1)/10+1<pending {(available-1)/10+1} else {pending as int},
))]
pub(crate) fn callback_starts(available: usize, pending: usize) -> usize {
    if available == 0 {
        return 0;
    }
    let starts = (available - 1) / 10 + 1;
    starts.min(pending)
}

#[cfg(any(verus_keep_ghost, any(feature = "c-host", test)))]
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    ensures out==(available>charged*10),
))]
pub(crate) fn sweep_pause(available: usize, charged: usize) -> bool {
    available > charged.saturating_mul(10)
}
