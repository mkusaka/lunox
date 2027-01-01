//! Registered close slots and the close list loop of one unwind.
#[cfg(verus_keep_ghost)]
use super::*;
#[cfg(not(verus_keep_ghost))]
use crate::vm::Closing;

#[path = "close_registers.rs"]
mod registers;
pub(crate) use registers::{close_register_in_order, pop_close_register, push_close_register};

/// What became of the targets that did not run.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) enum Stopped {
    /// Every target ran.
    Done,
    /// The thread keeps the rest for recovery or reset.
    Retained,
    /// The state is exiting and drops the rest.
    Exited,
}

// Run the close method of each listed target once, newest first.
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    ensures
        !E::can_stop() ==> out is Done,
        out is Done ==> final(effects).ran() == old(effects).ran() + newest_first(ids::<C, E>(list@)),
        exists |k: int| 0 <= k <= list@.len() && #[trigger] closed(*old(effects), *final(effects), list@, k, out),
))]
pub(crate) fn close_each<C, E: Closing<C>>(effects: &mut E, list: Vec<C>) -> Stopped {
    let mut rest = list;
    let mut detached = false;
    let stopped;
    #[cfg(verus_keep_ghost)]
    proof! { assert(newest_first(ids::<C, E>(list@).skip(list@.len() as int)) =~= Seq::<E::Id>::empty()); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant_except_break
            rest@.len() <= list@.len(),
            ids::<C, E>(rest@) == ids::<C, E>(list@).take(rest@.len() as int),
            effects.ran() == old(effects).ran()
                + newest_first(ids::<C, E>(list@).skip(rest@.len() as int)),
            effects.kept() == old(effects).kept(),
        ensures
            !E::can_stop() ==> stopped is Done,
            stopped is Done ==> effects.ran() == old(effects).ran() + newest_first(ids::<C, E>(list@))
                && rest@.len() == 0 && effects.kept() == old(effects).kept(),
            stopped is Retained ==> effects.kept()
                == old(effects).kept() + ids::<C, E>(list@).take(rest@.len() as int),
            stopped is Exited ==> effects.kept() == old(effects).kept(),
            exists |k: int| 0 <= k <= list@.len() && #[trigger] closed(*old(effects), *effects, list@, k, stopped),
        decreases rest@.len(),
    ))]
    loop {
        if effects.keeps_rest() {
            #[cfg(verus_keep_ghost)]
            proof_decl! { let ghost k = rest@.len() as int; }
            if !rest.is_empty() {
                effects.retain(rest);
            }
            stopped = Stopped::Retained;
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(effects.kept() =~= old(effects).kept() + ids::<C, E>(list@).take(k));
                assert(closed(*old(effects), *effects, list@, k, stopped));
            }
            break;
        }
        #[cfg(verus_keep_ghost)]
        proof_decl! { let ghost left = rest@; }
        let Some(target) = rest.pop() else {
            stopped = Stopped::Done;
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(ids::<C, E>(list@).skip(0) =~= ids::<C, E>(list@));
                assert(closed(*old(effects), *effects, list@, 0, stopped));
            }
            break;
        };
        if effects.exits() {
            stopped = Stopped::Exited;
            #[cfg(verus_keep_ghost)]
            proof! { assert(closed(*old(effects), *effects, list@, left.len() as int, stopped)); }
            break;
        }
        effects.prepare();
        if effects.leaves_rest() {
            // The message handler left this target to coroutine recovery
            // or closed the coroutine before the target could run.
            rest.push(target);
            #[cfg(verus_keep_ghost)]
            proof! { assert(ids::<C, E>(rest@) =~= ids::<C, E>(left)); }
            effects.retain(rest);
            stopped = Stopped::Retained;
            #[cfg(verus_keep_ghost)]
            proof! { assert(closed(*old(effects), *effects, list@, left.len() as int, stopped)); }
            break;
        }
        if !detached && effects.failed() {
            effects.detach(&mut rest);
            detached = true;
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            let n = rest@.len() as int;
            assert(left.drop_last() =~= left.take(n));
            assert(ids::<C, E>(left)[n] == ids::<C, E>(list@)[n]);
            assert(ids::<C, E>(rest@) =~= ids::<C, E>(list@).take(n));
            assert(newest_first(ids::<C, E>(list@).skip(n))
                =~= newest_first(ids::<C, E>(list@).skip(n + 1)).push(E::id(target)));
        }
        effects.call(target);
    }
    stopped
}
