//! Kernels proved by verification/fragments/retry.rs.
#[cfg(verus_keep_ghost)]
use super::*;
#[cfg(not(verus_keep_ghost))]
use crate::vm::NATIVE_LIMIT;

#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    ensures out==if success {None} else if previous.is_some() {previous} else {Some(location)},
))]
pub(crate) fn overflow_site(
    previous: Option<Vec<u8>>,
    success: bool,
    location: Vec<u8>,
) -> Option<Vec<u8>> {
    if success {
        None
    } else if previous.is_some() {
        previous
    } else {
        Some(location)
    }
}

// At the limit Lua raises a new error before entering guest code. Its
// handler runs one level deeper, in the emergency reserve. Exhausting
// that reserve bypasses all further attempts (Lua 5.5 luaE_checkcstack).
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    ensures
        out.is_none()==(capacity(depth as int)==0),
        out.is_some() ==> ({
            let (next,overflow)=out.unwrap();
            &&& next==level(depth as int,1)
            &&& depth<next<220 && next!=200
            &&& overflow==(depth==199)
            &&& capacity(next as int)+1==capacity(depth as int)
        }),
))]
pub(crate) fn next_handler_depth(depth: usize) -> Option<(usize, bool)> {
    if depth >= NATIVE_LIMIT / 10 * 11 - 1 {
        None
    } else if depth + 1 == NATIVE_LIMIT {
        Some((depth + 2, true))
    } else {
        Some((depth + 1, false))
    }
}

// A message handler entered after an overflow can still make protected
// calls until the error-handling reserve is exhausted.
#[inline]
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    ensures
        out.is_some() == native_protection_fails(depth + pending + 1),
))]
pub(crate) fn protected_native_error(depth: usize, pending: usize) -> Option<&'static str> {
    match depth.saturating_add(pending).saturating_add(1) {
        NATIVE_LIMIT => Some("C stack overflow"),
        depth if depth >= NATIVE_LIMIT / 10 * 11 => Some("error in error handling"),
        _ => None,
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    ensures out == (!handler || depth >= 200),
))]
pub(crate) fn reject_protected_overflow(depth: usize, handler: bool) -> bool {
    !handler || depth >= NATIVE_LIMIT
}
