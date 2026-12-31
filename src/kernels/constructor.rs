//! Kernels proved by verification/fragments/constructor.rs.
#[cfg(verus_keep_ghost)]
use super::*;

// SETLIST always writes from the first slot after its encoded base.
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    requires 0 <= base <= u32::MAX, i < 63,
    ensures out == base + i + 1,
))]
pub(crate) fn list_key(base: i64, i: usize) -> i64 {
    base + i as i64 + 1
}
