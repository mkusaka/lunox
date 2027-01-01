//! Lua value-stack admission; the native call counter is independent.
#[cfg(verus_keep_ghost)]
use super::*;

pub(crate) const MAX_STACK: usize = 1_000_000;
pub(crate) const ERROR_STACK: usize = MAX_STACK + 200;

#[cfg_attr(verus_keep_ghost, verus_spec(fits =>
    ensures fits <==> top as int + needed as int <= limit as int,
))]
#[inline(always)]
pub(crate) fn stack_fits(top: usize, needed: usize, limit: usize) -> bool {
    top <= limit && needed <= limit - top
}
