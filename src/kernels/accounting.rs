//! Native level charges held by frames, proved by verification/transitions.rs.
#[cfg(verus_keep_ghost)]
use super::*;
#[cfg(not(verus_keep_ghost))]
use crate::kernels::protected::{charged_boundary, repay_native};
#[cfg(not(verus_keep_ghost))]
use crate::vm::coroutine::Activation;

// A metamethod or generic iterator call takes a native level and leaves the
// charge on the calling frame.
#[inline]
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires *old(depth) < usize::MAX,
    ensures *final(depth) == *old(depth) + 1, *final(charged),
))]
pub(crate) fn charge_call(depth: &mut usize, charged: &mut bool) {
    *depth += 1;
    *charged = true;
}

// The callee returned, or its error passed this frame.
#[inline]
#[cfg_attr(verus_keep_ghost, verus_spec(
    ensures !*final(charged), *final(depth) == repaid(*old(depth) as int, floor as int, *old(charged)),
))]
pub(crate) fn repay_call(depth: &mut usize, floor: usize, charged: &mut bool) {
    let was = *charged;
    *charged = false;
    repay_native(depth, floor, was);
}

// The protected call at index returned or caught.
#[inline]
#[cfg_attr(verus_keep_ghost, verus_spec(
    ensures *final(depth)
        == repaid(*old(depth) as int, floor as int, index == 0 || base.is_none()),
))]
pub(crate) fn repay_boundary(depth: &mut usize, floor: usize, index: usize, base: Option<usize>) {
    repay_native(depth, floor, charged_boundary(index, base));
}

// An error reached a protected call. Give back every level that the frames
// above it hold, before their close methods run.
// The let chain would need edition 2024, which the kernels verify without.
// The unit indexes a Vec, so the parameter is not a slice.
#[allow(clippy::collapsible_if, clippy::collapsible_match, clippy::ptr_arg)]
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires from <= old(entries).len(), floor <= *old(depth),
        substitutions(old(entries)@.skip(from as int)) <= *old(sync),
    ensures final(entries)@.len() == old(entries)@.len(),
        forall |j: int| 0 <= j < from ==> #[trigger] final(entries)@[j] == old(entries)@[j],
        forall |j: int| from <= j < old(entries)@.len()
            ==> cleared(old(entries)@[j], #[trigger] final(entries)@[j]),
        *final(depth) == lowered(*old(depth) as int, floor as int,
            levels(old(entries)@.skip(from as int)) as int),
        *final(sync) == *old(sync) - substitutions(old(entries)@.skip(from as int)),
))]
pub(crate) fn repay_region(
    entries: &mut Vec<Activation>,
    from: usize,
    depth: &mut usize,
    floor: usize,
    sync: &mut usize,
) {
    let mut i = from;
    #[cfg(verus_keep_ghost)]
    proof_decl! { let ghost region = entries@.skip(from as int); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant from <= i <= entries.len(), entries@.len() == old(entries)@.len(),
            region == old(entries)@.skip(from as int),
            floor <= *old(depth), substitutions(region) <= *old(sync),
            forall |j: int| 0 <= j < from ==> #[trigger] entries@[j] == old(entries)@[j],
            forall |j: int| from <= j < i ==> cleared(old(entries)@[j], #[trigger] entries@[j]),
            forall |j: int| i <= j < entries.len() ==> #[trigger] entries@[j] == old(entries)@[j],
            *depth == lowered(*old(depth) as int, floor as int, levels(region.take(i - from)) as int),
            *sync == *old(sync) - substitutions(region.take(i - from)),
        decreases entries.len() - i,
    ))]
    while i < entries.len() {
        #[cfg(verus_keep_ghost)]
        proof! { region_step(region, i - from); }
        if let Activation::Substitution(frame) = &mut entries[i] {
            if frame.charged {
                frame.charged = false;
                *sync -= 1;
            }
        }
        match &mut entries[i] {
            Activation::Lua(frame) => repay_call(depth, floor, &mut frame.native_dispatch),
            Activation::Pairs(row) => repay_call(depth, floor, &mut row.1),
            _ => {}
        }
        i += 1;
    }
    #[cfg(verus_keep_ghost)]
    proof! { assert(region.take(i - from) =~= region); }
}

// gsub's callback counts outside native_depth, on the frame that runs it.
#[inline]
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires *old(sync) < usize::MAX,
    ensures *final(sync) == *old(sync) + 1, *final(charged),
))]
pub(crate) fn charge_substitution(sync: &mut usize, charged: &mut bool) {
    *sync += 1;
    *charged = true;
}

// The callback returned. Says whether there was one to accept.
#[inline]
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    requires *old(charged) ==> *old(sync) > 0,
    ensures out == *old(charged), !*final(charged),
        *final(sync) == *old(sync) - if *old(charged) { 1int } else { 0int },
))]
pub(crate) fn repay_substitution(sync: &mut usize, charged: &mut bool) -> bool {
    let was = *charged;
    *charged = false;
    if was {
        *sync -= 1;
    }
    was
}
