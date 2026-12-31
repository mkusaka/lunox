//! The detachment of captured registers, proved by verification/aliasing.rs.
#[cfg(verus_keep_ghost)]
use super::*;
#[cfg(not(verus_keep_ghost))]
use crate::cells::Detach;
#[cfg(not(verus_keep_ghost))]
use crate::chunk::Upvalue;

// RETURN with pending closers gives each register a child prototype captures
// a new cell. None is a capture past the registers.
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    requires valid(*old(r)),
    ensures valid(*final(r)),
        (out is Some) == (forall |j: int| 0 <= j < items@.len() && (#[trigger] items@[j]).in_stack
            ==> items@[j].index < width_of(*old(r))),
        out is Some ==> released_listed(*old(r), *final(r), items@, items@.len() as int),
))]
pub(crate) fn detach_listed<R: Detach>(r: &mut R, items: &[Upvalue]) -> Option<()> {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= items.len(), valid(*old(r)), valid(*r), width_of(*r) == width_of(*old(r)),
            forall |j: int| 0 <= j < i && (#[trigger] items@[j]).in_stack
                ==> items@[j].index < width_of(*old(r)),
            released_listed(*old(r), *r, items@, i as int),
        decreases items.len() - i,
    ))]
    while i < items.len() {
        #[cfg(verus_keep_ghost)]
        proof_decl! { let ghost before = *r; }
        if items[i].in_stack {
            let n = usize::from(items[i].index);
            if n >= r.width() {
                return None;
            }
            r.detach(n);
        }
        #[cfg(verus_keep_ghost)]
        proof! { lemma_listed(*old(r), before, *r, items@, i as int); }
        i += 1;
    }
    Some(())
}
