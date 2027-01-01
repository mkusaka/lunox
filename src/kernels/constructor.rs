//! Kernels proved by verification/fragments/constructor.rs.
#[cfg(verus_keep_ghost)]
use super::*;

// SETLIST always writes from the first slot after its encoded base.
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    requires 0 <= base <= u32::MAX, i < 63,
    ensures out == base + i + 1,
))]
pub(crate) fn list_key(base: i64, i: usize) -> i64 {
    base + i as i64 + 1
}

// Lua 5.5 maxtostore chooses a SETLIST batch using the registers
// remaining after allocating the constructor itself.
#[cfg_attr(verus_keep_ghost, verus_spec(n =>
    ensures
        n > 0,
        free > 0 ==> n <= free,
        free < 80 ==> n == 1,
        80 <= free < 160 ==> n == 10,
        free >= 160 ==> n == free / 5,
))]
pub(crate) fn constructor_batch(free: usize) -> usize {
    if free >= 160 {
        free / 5
    } else if free >= 80 {
        10
    } else {
        1
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    ensures ({
        let bits = if hash == 0 { 0int } else { usize::BITS - ((hash - 1) as usize).leading_zeros() + 1 };
        let fixed = array - (if open { 1int } else { 0int });
        out.is_some() == (bits <= 32 && fixed >= 0)
            && (out.is_some() ==> out.unwrap().0 == bits && out.unwrap().1 == fixed)
    }),
))]
pub(crate) fn constructor_hints(hash: usize, array: usize, open: bool) -> Option<(usize, usize)> {
    let bits = if hash == 0 {
        0
    } else {
        (usize::BITS - (hash - 1).leading_zeros()) as usize + 1
    };
    if bits > 32 {
        return None;
    }
    Some((bits, array.checked_sub(open as usize)?))
}
