//! Kernels proved by verification/deferred.rs.
#[cfg(verus_keep_ghost)]
use super::*;

// Lua's findindex accepts every integer slot in the allocated array,
// including an uninitialized suffix. Clamp only the subsequent scan so
// an accepted cursor never forms a slice beyond the materialized prefix.
#[inline]
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    ensures out==match offset {
        Some(i) if i<capacity => Some(if i<prefix { (i+1) as usize } else { prefix }),
        _ => None,
    },
    out.is_some() ==> out.unwrap()<=prefix,
))]
pub(crate) fn array_resume(offset: Option<usize>, capacity: usize, prefix: usize) -> Option<usize> {
    match offset {
        Some(i) if i < capacity => Some((i + 1).min(prefix)),
        _ => None,
    }
}

// Reserve for each distinct argument position without touching a
// hash table. An already observed smaller capacity still forces growth.
// A fresh argv entry needs one more index position even if the hash
// table has not been built yet. An observed reservation cannot grow
// implicitly. Fall back to normal insertion when either store is full.
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    ensures
        out.is_some() == (n < slots && n < u8::MAX
            && (index.is_none() || n < index.unwrap())),
        out.is_some() ==> out.unwrap() as int == n as int + 1,
))]
pub(crate) fn argument_hint(n: usize, slots: usize, index: Option<usize>) -> Option<u8> {
    let limit = match index {
        Some(allocated) => slots.min(allocated),
        None => slots,
    };
    if n < limit && n < u8::MAX as usize {
        Some((n + 1) as u8)
    } else {
        None
    }
}

// Physical limits of the last raw probe. A deleted hash key remains
// a cursor and is not a free slot. Never grow either container here.
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    ensures out==match offset {
        Some(i) => i<array,
        None => match bytes {
            Some(n) => n<=40 && (erase || (sparse.0<sparse.1 && sparse.0<sparse.2 && vacant)),
            None => false,
        },
    },
))]
pub(crate) fn fast_placement(
    offset: Option<usize>,
    bytes: Option<usize>,
    erase: bool,
    array: usize,
    sparse: (usize, usize, usize),
    vacant: bool,
) -> bool {
    if let Some(i) = offset {
        return i < array;
    }
    let (len, entries, index) = sparse;
    matches!(bytes, Some(n) if n <= crate::chunk::MAX_SHORT_STRING)
        && (erase || (len < entries && len < index && vacant))
}

#[inline]
#[cfg_attr(verus_keep_ghost, verus_spec(yes =>
    ensures yes == needs_compaction(holes as nat, len as nat),
))]
pub(crate) fn compact_sparse(holes: usize, len: usize) -> bool {
    holes > 16 && holes >= len / 2
}

#[inline]
#[cfg_attr(verus_keep_ghost, verus_spec(possible =>
    ensures
        possible == candidate(field@, target@),
        field@ == target@ ==> possible,
))]
pub(crate) fn field_candidate(field: &[u8], target: &[u8]) -> bool {
    field.len() == target.len() && field.first() == target.first()
}
