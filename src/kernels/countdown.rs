//! Kernels proved by verification/register.rs.
#[cfg(verus_keep_ghost)]
use super::*;

// These two kernels are checked against verification/loops.rs.
// numeric_for rejects a zero step before converting the limit.
#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    requires delta != 0,
    ensures result == countdown(start,end,delta),
))]
pub(crate) fn integer_remaining(start: i64, end: i64, delta: i64) -> Option<u64> {
    if (delta > 0 && start > end) || (delta < 0 && start < end) {
        return None;
    }
    Some(start.abs_diff(end) / delta.abs_diff(0))
}

#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    ensures result == if count == 0 { None } else {
        Some(((count-1) as u64,x.wrapping_add(delta)))
    },
))]
pub(crate) fn integer_next(count: u64, x: i64, delta: i64) -> Option<(u64, i64)> {
    if count == 0 {
        return None;
    }
    Some((count - 1, x.wrapping_add(delta)))
}

// FORLOOP commits the candidate only if the floating comparison admits it.
#[inline]
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    ensures out == if within { Some(next) } else { None },
))]
pub(crate) fn float_next<T>(next: T, within: bool) -> Option<T> {
    if within { Some(next) } else { None }
}
