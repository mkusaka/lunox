//! Route the register step that returns control to the heap loop.
#[cfg(verus_keep_ghost)]
use super::*;
#[cfg(not(verus_keep_ghost))]
use crate::kernels::handler_frames::native_call_full;
#[cfg(not(verus_keep_ghost))]
use crate::vm::Values;
#[cfg(not(verus_keep_ghost))]
use crate::vm::bytevm::{ByteExit, CallName, Step};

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

// What the run loop does next with the Lua frame on top of the stack.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) enum Follow<E> {
    // The thread suspends and keeps the frame.
    Park(Values),
    // The error goes to the nearest boundary.
    Raise(E),
    // A running frame must not still own the previous call's charge.
    InvalidCharge,
    // A metamethod or iterator call has no native level left. The frame
    // takes no charge. The run loop checks the pushed arguments before raising.
    Overflow(&'static str, usize),
    Enter(ByteExit, CallName),
    // The frame leaves and runs its remaining close methods.
    Leave(ByteExit),
}

// Lua enters metamethods and generic iterators through luaD_call. Ordinary
// CALL (including __call redirects) continues in the interpreter without
// that native level.
#[inline(always)]
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    ensures match step {
        Ok(Step::Call(target, args, name)) =>
            if name.is_some() && *old(charged) {
                out is InvalidCharge && *final(depth) == *old(depth) && *final(charged)
            } else if name.is_some() && native_call_error_at(*old(depth) as int + pending as int + 1).is_some() {
                out == Follow::<E>::Overflow(native_call_error_at(*old(depth) as int + pending as int + 1).unwrap(), args@.len() as usize)
                    && *final(depth) == *old(depth) && *final(charged) == *old(charged)
            } else {
                &&& out == Follow::<E>::Enter(ByteExit::TailCall(target, args), name)
                &&& *final(depth) == *old(depth) + if name.is_some() { 1int } else { 0int }
                &&& *final(charged) == (*old(charged) || name.is_some())
            },
        _ => *final(depth) == *old(depth) && *final(charged) == *old(charged) && match step {
            Ok(Step::HookYield) => out matches Follow::Park(values) && values@.len() == 0,
            Ok(Step::End(exit)) => out == Follow::Leave(exit),
            Err(error) => out == Follow::Raise(error),
            Ok(Step::Call(..)) => false,
        },
    },
))]
pub(crate) fn follow<E>(
    step: std::result::Result<Step, E>,
    depth: &mut usize,
    pending: usize,
    charged: &mut bool,
) -> Follow<E> {
    match step {
        Ok(Step::HookYield) => Follow::Park(Vec::new()),
        Ok(Step::Call(target, args, name)) => {
            if name.is_some() {
                if *charged {
                    return Follow::InvalidCharge;
                }
                if let Some(error) = native_call_full(*depth, pending) {
                    return Follow::Overflow(error, args.len());
                }
                charge_call(depth, charged);
            }
            Follow::Enter(ByteExit::TailCall(target, args), name)
        }
        Ok(Step::End(exit)) => Follow::Leave(exit),
        Err(error) => Follow::Raise(error),
    }
}

// A completed native call enters the return route only on success.
#[inline]
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    ensures out == match reply {
        Ok(values) => Ok(ByteExit::Return(values)),
        Err(error) => Err(error),
    },
))]
pub(crate) fn native_reply<E>(
    reply: std::result::Result<Values, E>,
) -> std::result::Result<ByteExit, E> {
    Ok(ByteExit::Return(reply?))
}
