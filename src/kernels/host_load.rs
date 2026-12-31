//! Kernels proved by verification/host_load.rs.
#[cfg(verus_keep_ghost)]
use super::*;

// Source, name and mode share one frame. Checked suffix lengths keep
// malformed frames from indexing outside the input even on 32-bit hosts.
#[cfg(any(verus_keep_ghost, feature = "c-host"))]
#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    ensures
        result.is_some() == (name + mode <= total),
        result.is_some() ==> result.unwrap().0 <= result.unwrap().1 <= total,
        result.is_some() ==> result.unwrap().0 + name == result.unwrap().1,
        result.is_some() ==> result.unwrap().1 + mode == total,
        result.is_some() ==> result.unwrap().0 + name + mode == total,
))]
pub(crate) fn load_boundaries(total: usize, name: usize, mode: usize) -> Option<(usize, usize)> {
    let mode_start = total.checked_sub(mode)?;
    let name_start = mode_start.checked_sub(name)?;
    Some((name_start, mode_start))
}

#[cfg(any(verus_keep_ghost, feature = "c-host"))]
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    ensures
        out.is_ok()==(-1<=n<=usize::MAX),
        out.is_ok() ==> out.unwrap()==extent(n),
))]
pub(crate) fn load_length(n: i64) -> std::result::Result<usize, &'static str> {
    if n == -1 {
        Ok(0)
    } else {
        usize::try_from(n).map_err(|_| "invalid load length")
    }
}

#[cfg(any(verus_keep_ghost, feature = "c-host"))]
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    ensures
        out.is_ok()==(-1<=name && -1<=mode && extent(name)+extent(mode)<=total),
        out.is_ok() ==> {
            let (a,b)=out.unwrap();
            &&& a<=b<=total
            &&& a+extent(name)==b
            &&& b+extent(mode)==total
            &&& name == -1 ==> a==b
            &&& mode == -1 ==> b==total
        },
))]
pub(crate) fn load_splits(
    total: usize,
    name: i64,
    mode: i64,
) -> std::result::Result<(usize, usize), &'static str> {
    load_boundaries(total, load_length(name)?, load_length(mode)?).ok_or("invalid load frame")
}
