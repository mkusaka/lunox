//! Kernels proved by verification/host_threads.rs.
#[cfg(verus_keep_ghost)]
use super::*;

#[cfg(any(verus_keep_ghost, feature = "c-host"))]
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    ensures
        status==0 ==> out==recovered,
        status==1 ==> out,
        status!=0 && status!=1 ==> out==protected,
))]
pub(crate) fn continuation_boundary(status: i64, protected: bool, recovered: bool) -> bool {
    status == 1 || if status == 0 { recovered } else { protected }
}

// Lua 5.5 leaves the output parameter untouched on a resume
// precondition failure. Only yields count a suffix of the visible stack.
#[cfg(any(verus_keep_ghost, feature = "c-host"))]
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    ensures
        !entered ==> out == Some(-1i64),
        entered && yielded ==> (out.is_some() == (n <= top && n <= i32::MAX)),
        entered && !yielded ==> (out.is_some() == (top <= i32::MAX)),
        entered && out.is_some() ==> 0 <= out.unwrap() <= i32::MAX,
        entered && out.is_some() ==> out.unwrap() <= top,
        entered && out.is_some() && yielded ==> out.unwrap() == n,
        entered && out.is_some() && !yielded ==> out.unwrap() == top,
))]
pub(crate) fn resume_count(entered: bool, yielded: bool, top: usize, n: usize) -> Option<i64> {
    if !entered {
        return Some(-1);
    }
    let count = if yielded { n } else { top };
    if count > i32::MAX as usize || count > top {
        None
    } else {
        Some(count as i64)
    }
}
