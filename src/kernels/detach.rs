//! CLOSE, proved by verification/aliasing.rs and verification/dispatch.rs.
#[cfg(verus_keep_ghost)]
use super::*;
#[cfg(not(verus_keep_ghost))]
use crate::cells::Detach;

// CLOSE gives every register from A up a new cell with the same value, so
// closures keep the old one.
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires valid(*old(r)),
    ensures valid(*final(r)), released(*old(r), *final(r), from as int, width_of(*old(r))),
))]
#[inline]
pub(crate) fn detach_from<R: Detach>(r: &mut R, from: usize) {
    let mut i = from;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant from <= i, valid(*old(r)), valid(*r), width_of(*r) == width_of(*old(r)),
            released(*old(r), *r, from as int, i as int),
        decreases width_of(*r) - i,
    ))]
    while i < r.width() {
        #[cfg(verus_keep_ghost)]
        proof_decl! { let ghost before = *r; }
        r.detach(i);
        #[cfg(verus_keep_ghost)]
        proof! { lemma_released(*old(r), before, *r, from as int, i as int); }
        i += 1;
    }
}
