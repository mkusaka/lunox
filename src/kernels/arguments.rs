//! Kernels proved by verification/fragments/arguments.rs.
#[cfg(verus_keep_ghost)]
use super::*;
#[cfg(not(verus_keep_ghost))]
use crate::vm::Value;

#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    ensures
        out <= tail.len(),
        tail.len() < 256 ==> out == 0,
        forall |j:int| 0 <= j < out ==> #[trigger] tail@[j] == Value::Nil,
        tail.len() >= 256 && out < tail.len() ==> tail@[out as int] != Value::Nil,
))]
pub(crate) fn hole_prefix(tail: &[Value]) -> usize {
    if tail.len() < 256 {
        return 0;
    }
    let mut n = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant n <= tail.len(),
            forall |j:int| 0 <= j < n ==> #[trigger] tail@[j] == Value::Nil,
        decreases tail.len()-n,
    ))]
    while n < tail.len() && matches!(tail[n], Value::Nil) {
        n += 1;
    }
    n
}

// A zero hint requests a fresh scan. A retained hint can extend
// beyond the clipped range, but cannot hide its first non-nil value.
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    requires
        forall |j:int| 0 <= j < known && j < tail.len() ==> #[trigger] tail@[j] == Value::Nil,
        0 < known < tail.len() ==> tail@[known as int] != Value::Nil,
    ensures
        out <= tail.len(),
        tail.len() < 256 ==> out == 0,
        forall |j:int| 0 <= j < out ==> #[trigger] tail@[j] == Value::Nil,
        tail.len() >= 256 && out < tail.len() ==> tail@[out as int] != Value::Nil,
))]
pub(crate) fn snapshot_holes(tail: &[Value], known: usize) -> usize {
    if known == 0 {
        hole_prefix(tail)
    } else if tail.len() < 256 {
        0
    } else {
        known.min(tail.len())
    }
}

// Both lengths partition one existing argument slice.
#[cfg_attr(verus_keep_ghost, verus_spec(gap =>
    requires fixed+holes <= usize::MAX,
    ensures gap.start == holes, gap.end == holes+fixed,
))]
pub(crate) fn argument_gap(fixed: usize, holes: usize) -> std::ops::Range<usize> {
    holes..holes + fixed
}
