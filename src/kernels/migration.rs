//! Kernels proved by verification/migration.rs.
#[cfg(verus_keep_ghost)]
use super::*;

// Route live entries only after the destination reservation succeeds.
#[inline]
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    ensures
        out.is_some() <==> offset.is_some() && offset.unwrap() < capacity,
        out.is_some() ==> out == offset,
))]
pub(crate) fn migration_slot(offset: Option<usize>, capacity: usize) -> Option<usize> {
    match offset {
        Some(i) if i < capacity => Some(i),
        _ => None,
    }
}

/// A candidate prefix must add at least one key and be at least one-third
/// full. Return the required number of entries outside the chosen prefix.
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    ensures out == if added != 0 && slots <= 3 * filled && filled <= total {
        Some((total-filled) as usize)
    } else { None },
))]
pub(crate) fn sparse_remainder(
    slots: usize,
    added: usize,
    filled: usize,
    total: usize,
) -> Option<usize> {
    if added == 0 || slots > filled.saturating_mul(3) {
        return None;
    }
    total.checked_sub(filled)
}

/// Pick the largest eligible power-of-two prefix. Each key contributes to
/// at most one bucket. The caller includes the pending insertion in total.
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    requires histogram(counts@,total),
    ensures out == largest(counts@,counts.len() as nat,total),
))]
pub(crate) fn select_prefix(counts: &[usize], total: usize) -> (usize, usize) {
    let mut capacity = 0;
    let mut sparse = total;
    let mut filled = 0;
    let mut slots = 1usize;
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            histogram(counts@,total),
            i <= counts.len(),
            i < counts.len() ==> slots == width(i as nat),
            filled == prefix(counts@,i as nat),
            (capacity,sparse) == largest(counts@,i as nat,total),
        decreases counts.len()-i,
    ))]
    while i < counts.len() && slots <= total.saturating_mul(3) {
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(prefix(counts@,i as nat+1) <= total);
        }
        let added = counts[i];
        filled += added;
        if let Some(rest) = sparse_remainder(slots, added, filled, total) {
            capacity = slots;
            sparse = rest;
        }
        slots = slots.saturating_mul(2);
        i += 1;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        cutoff(counts@,i as nat,counts.len() as nat,total);
    }
    (capacity, sparse)
}
