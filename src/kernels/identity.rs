//! Kernels proved by verification/identity.rs.
#[cfg(verus_keep_ghost)]
use super::*;

/// A slot index always comes from an allocated Vec<Value>, whose byte
/// length is bounded by isize::MAX. Lua's array keys start at one.
#[cfg_attr(verus_keep_ghost, verus_spec(key =>
    requires i < i64::MAX,
    ensures key == i+1,
))]
pub(crate) fn slot_key(i: usize) -> i64 {
    i as i64 + 1
}

#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    ensures
        out.is_some() <==> 1 <= key <= usize::MAX,
        out.is_some() ==> out.unwrap()+1 == key,
))]
pub(crate) fn array_offset(key: i64) -> Option<usize> {
    usize::try_from(key).ok()?.checked_sub(1)
}

// len and capacity come from the same Vec<Value>. Its allocation fits
// in isize::MAX bytes, so the one-past key for a dense run fits in i64.
#[inline]
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    requires len <= capacity < i64::MAX,
    ensures
        out.is_some() <==> index == len+1 && count > 0 && len < capacity,
        match out {
            None => true,
            Some((n,end)) => 0 < n <= count && n+len <= capacity
                && (n == count || n+len == capacity) && end == index+n,
        },
))]
pub(crate) fn dense_run(
    index: i64,
    count: usize,
    len: usize,
    capacity: usize,
) -> Option<(usize, i64)> {
    let n = count.min(capacity - len);
    if n > 0 && array_offset(index) == Some(len) {
        Some((n, index + n as i64))
    } else {
        None
    }
}
