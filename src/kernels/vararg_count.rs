//! Lua validates the raw n field before limiting the number of reads.
#[cfg(verus_keep_ghost)]
use super::*;

#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    ensures
        out.is_some() <==> 0 <= n <= 1073741823,
        out.is_some() ==> out.unwrap() <= n,
        out.is_some() ==> out.unwrap() == match wanted {
            Some(limit) if limit < n => limit as int,
            _ => n as int,
        },
))]
pub(crate) fn vararg_count(n: i64, wanted: Option<usize>) -> Option<usize> {
    let count = usize::try_from(n).ok()?;
    if count > i32::MAX as usize / 2 {
        return None;
    }
    match wanted {
        Some(limit) if limit < count => Some(limit),
        _ => Some(count),
    }
}
