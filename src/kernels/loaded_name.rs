//! Kernels proved by verification/loaded_name.rs.
#[cfg(verus_keep_ghost)]
use super::*;

#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    ensures c_length(bytes@,out as int),
))]
pub(crate) fn option_length(bytes: &[u8]) -> usize {
    let mut n = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n<=bytes.len(),
            forall |i:int| 0<=i<n ==> #[trigger] bytes@[i]!=0,
        decreases bytes.len()-n,
    ))]
    while n < bytes.len() && bytes[n] != 0 {
        n += 1;
    }
    n
}
