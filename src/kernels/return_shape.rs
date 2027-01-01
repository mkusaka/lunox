//! Hidden-vararg frame adjustment shared by lowering and validation.
#[cfg(verus_keep_ghost)]
use super::*;

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) const HIDDEN_ARGS: u8 = 1;

#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    ensures out == if flags == 1 {params+1} else {0},
))]
pub(crate) fn vararg_adjustment(flags: u8, params: u8) -> usize {
    if flags == HIDDEN_ARGS {
        usize::from(params) + 1
    } else {
        0
    }
}
