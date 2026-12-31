//! Kernels proved by verification/concat.rs.
#[cfg(verus_keep_ghost)]
use super::*;

// Both operands are byte-sized. Even before checking maxstacksize
// the initial end is at most 510. Every continuation shrinks the window.
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    ensures
        out.is_some() == (start + 2 <= end <= u16::MAX),
        out.is_some() ==> out.unwrap().0 == start && out.unwrap().1 == end,
))]
pub(crate) fn concat_window(start: usize, end: usize) -> Option<(u16, u16)> {
    if start < end && end - start >= 2 && end <= u16::MAX as usize {
        Some((start as u16, end as u16))
    } else {
        None
    }
}
