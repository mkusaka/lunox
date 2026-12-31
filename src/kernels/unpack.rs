//! Kernels proved by verification/unpack.rs.
#[cfg(verus_keep_ghost)]
use super::*;

// Both endpoints were checked against the result limit before the scan.
#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    requires start <= index, index - start < 999999,
    ensures result == index - start,
))]
pub(crate) fn unpack_offset(start: i64, index: i64) -> usize {
    start.abs_diff(index) as usize
}
