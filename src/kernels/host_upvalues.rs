//! Kernels proved by verification/host_upvalues.rs.
#[cfg(verus_keep_ghost)]
use super::*;

// The C client represents ordinary light userdata by negative signed
// handles. Keep generated upvalue identities in the positive half.
#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    ensures
        result.is_none() == (current >= i64::MAX as u64),
        result.is_some() ==> current < result.unwrap() <= i64::MAX
            && result.unwrap() == current + 1,
))]
pub(crate) fn next_upvalue(current: u64) -> Option<u64> {
    if current < i64::MAX as u64 {
        Some(current + 1)
    } else {
        None
    }
}
