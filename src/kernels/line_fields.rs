//! Kernels proved by verification/line_fields.rs.
#[cfg(verus_keep_ghost)]
use super::*;
#[cfg(all(not(verus_keep_ghost), feature = "c-host"))]
use crate::vm::host_api::MAX;

// The generator has its control argument and n formats. g_read checks
// room for n results and LUA_MINSTACK before consuming any input.
#[cfg(any(verus_keep_ghost, feature = "c-host"))]
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    ensures
        out.is_some() <==> 2*(raw as int)+21 < MAX,
        raw<=0 ==> out==Some(0usize),
        out.is_some() && raw>0 ==> out.unwrap()==raw,
        out.is_some() ==> out.unwrap()+1<MAX,
))]
pub(crate) fn line_fields(raw: i32) -> Option<usize> {
    if raw <= 0 {
        return Some(0);
    }
    let n = raw as usize;
    if n > (MAX - 2 - 20) / 2 {
        None
    } else {
        Some(n)
    }
}
