//! Kernels proved by verification/info_options.rs.
#[cfg(verus_keep_ghost)]
use super::*;

// Return the validated prefix before the C string terminator.
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    ensures
        match out {
            Some(n)=>accepted(options@,n as int),
            None=>forall |n:int| !accepted(options@,n),
        },
))]
pub(crate) fn info_extent(options: &[u8]) -> Option<usize> {
    let mut i = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i<=options.len(),
            forall |j:int| 0<=j<i ==> flag(#[trigger] options@[j]),
        decreases options.len()-i,
    ))]
    while i < options.len() && options[i] != 0 {
        if !matches!(
            options[i],
            b'f' | b'l' | b'n' | b'S' | b'L' | b'r' | b't' | b'u'
        ) {
            return None;
        }
        i += 1;
    }
    Some(i)
}
