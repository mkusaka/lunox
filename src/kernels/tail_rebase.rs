//! Reopen native tail result windows below a coroutine's recovery boundary.
#[cfg(verus_keep_ghost)]
use super::{Receiver as Activation, *};
#[cfg(not(verus_keep_ghost))]
use crate::{kernels::continuation::resume_native_tail, vm::coroutine::Activation};

#[cfg_attr(verus_keep_ghost, verus_spec(
    requires catch <= old(stack).len(),
    ensures rebased_tails(old(stack)@, final(stack)@, catch as int),
))]
pub(crate) fn rebase_native_tails(stack: &mut [Activation], catch: usize) {
    let mut i = 0;
    #[cfg(verus_keep_ghost)]
    proof! { reveal(rebased_tails); reveal(resumed_receiver); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= catch <= stack.len(), rebased_tails(old(stack)@, stack@, i as int),
        decreases catch - i,
    ))]
    while i < catch {
        if let Activation::Lua(frame) = &mut stack[i] {
            resume_native_tail(&mut frame.suspension.waiting);
        }
        i += 1;
    }
}
