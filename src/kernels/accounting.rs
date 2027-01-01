//! Native level charges held by frames, proved by verification/transitions.rs.
#[cfg(verus_keep_ghost)]
use super::*;
#[cfg(not(verus_keep_ghost))]
use crate::kernels::protected::{charged_boundary, repay_native};
#[cfg(not(verus_keep_ghost))]
use crate::vm::coroutine::Activation;

// A protected call or a resumed child counts its caller's pending
// dispatches as native depth. Its own unwind floor starts fresh.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) struct DispatchDepth {
    pub(crate) depth: usize,
    pub(crate) pending: usize,
    pub(crate) close_floor: usize,
}

#[inline]
#[cfg_attr(verus_keep_ghost, verus_spec(saved =>
    requires *old(depth) + *old(pending) <= usize::MAX,
    ensures
        saved.depth == *old(depth), saved.pending == *old(pending),
        saved.close_floor == *old(close_floor),
        *final(depth) == *old(depth) + *old(pending),
        *final(pending) == 0, *final(close_floor) == 0,
))]
pub(crate) fn enter_dispatch_depth(
    depth: &mut usize,
    pending: &mut usize,
    close_floor: &mut usize,
) -> DispatchDepth {
    let saved = DispatchDepth {
        depth: *depth,
        pending: *pending,
        close_floor: *close_floor,
    };
    *depth += saved.pending;
    *pending = 0;
    *close_floor = 0;
    saved
}

#[inline]
#[cfg_attr(verus_keep_ghost, verus_spec(
    ensures
        *final(depth) == saved.depth, *final(pending) == saved.pending,
        *final(close_floor) == saved.close_floor,
))]
pub(crate) fn leave_dispatch_depth(
    depth: &mut usize,
    pending: &mut usize,
    close_floor: &mut usize,
    saved: DispatchDepth,
) {
    *depth = saved.depth;
    *pending = saved.pending;
    *close_floor = saved.close_floor;
}

// A fresh dispatch starts at the caller's depth and may incur a charge
// for the boundary it just entered.
#[inline(always)]
#[cfg_attr(verus_keep_ghost, verus_spec(floor =>
    requires *old(depth) + charge <= usize::MAX,
    ensures floor == *old(depth), *final(depth) == floor + charge, floor <= *final(depth),
))]
pub(crate) fn enter_run(depth: &mut usize, charge: usize) -> usize {
    let floor = *depth;
    *depth += charge;
    floor
}

// A metamethod or generic iterator call takes a native level and leaves the
// charge on the calling frame.
#[inline]
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires *old(depth) < usize::MAX, !*old(charged),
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

// Retain dispatches at or below the nearest protection when a synchronous
// library callback must close its failed frames before returning to it.
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    requires substitutions(entries@) <= sync,
    ensures match out {
        Some((index, floor)) =>
            boundary(entries@, entries@.len()) == Some((index, entries@[index as int]->Protected_1))
            && index < entries.len() && entries@[index as int] is Protected
            && floor == sync - substitutions(entries@.skip(index as int + 1)),
        None => boundary(entries@, entries@.len()).is_none(),
    },
))]
pub(crate) fn protected_dispatch_floor(
    entries: &[Activation],
    sync: usize,
) -> Option<(usize, usize)> {
    let mut i = entries.len();
    let mut floor = sync;
    #[cfg(verus_keep_ghost)]
    proof! { assert(entries@.take(i as int) =~= entries@); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= entries.len(), substitutions(entries@) <= sync,
            boundary(entries@, i as nat) == boundary(entries@, entries@.len()),
            floor as int == sync as int - substitutions(entries@) as int + substitutions(entries@.take(i as int)) as int,
        decreases i,
    ))]
    while i != 0 {
        i -= 1;
        #[cfg(verus_keep_ghost)]
        proof! {
            region_step(entries@, i as int);
            assert(floor as int == sync as int - substitutions(entries@) as int
                + substitutions(entries@.take(i as int + 1)) as int);
        }
        match &entries[i] {
            Activation::Protected(_, _) => {
                #[cfg(verus_keep_ghost)]
                proof! { substitutions_split(entries@, i as int + 1); }
                return Some((i, floor));
            }
            Activation::Substitution(frame) if frame.charged => floor -= 1,
            _ => {}
        }
    }
    None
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
