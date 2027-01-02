//! Thread-state ownership shared by the transition and dispatch proofs.
#[cfg(verus_keep_ghost)]
use super::*;
#[cfg(not(verus_keep_ghost))]
use crate::vm::{Value, Values, bytevm::ByteExit, coroutine::Stack};

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) enum Failure {
    Runtime,
    Memory,
    // After lua_resume the API stack owns the ordinary error object.
    // The host can pop it or supply a replacement before either close.
    #[cfg(any(verus_keep_ghost, feature = "c-host"))]
    Exposed,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) enum State {
    New(Value),
    Active,
    Suspended(Stack),
    Failed(Stack, Value, Failure),
    Dead,
}

// Take the parked frames of a thread that can run. A refusal must leave
// the state alone, since a failed thread still owns its close list.
#[inline(always)]
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    ensures match *old(state) {
        State::New(target) => *final(state) is Active && out.is_some()
            && out.unwrap().0@.len()==0 && out.unwrap().1==ByteExit::TailCall(target,args),
        State::Suspended(stack) => *final(state) is Active && out.is_some()
            && out.unwrap().0==stack && out.unwrap().1==ByteExit::Return(args),
        _ => out.is_none() && *final(state)==*old(state),
    },
))]
pub(crate) fn begin_resume(state: &mut State, args: Values) -> Option<(Stack, ByteExit)> {
    if !matches!(state, State::New(_) | State::Suspended(_)) {
        return None;
    }
    let mut parked = State::Active;
    std::mem::swap(state, &mut parked);
    match parked {
        State::New(target) => Some((Vec::new(), ByteExit::TailCall(target, args))),
        State::Suspended(stack) => Some((stack, ByteExit::Return(args))),
        _ => None,
    }
}

// What a run leaves its thread as. A yield parks the frames as they are, so
// protected calls keep their handlers, and an error keeps them for the reset.
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    ensures match outcome {
        Ok((values, yielded)) => out.1 == Ok::<Values, Value>(values)
            && (yielded ==> out.0 == State::Suspended(stack))
            && (!yielded ==> out.0 is Dead),
        Err((error, kind)) => out.1 == Err::<Values, Value>(error)
            && out.0 == State::Failed(stack, error, kind),
    },
))]
#[inline]
pub(crate) fn publish(
    stack: Stack,
    outcome: std::result::Result<(Values, bool), (Value, Failure)>,
) -> (State, std::result::Result<Values, Value>) {
    match outcome {
        Ok((values, true)) => (State::Suspended(stack), Ok(values)),
        Ok((values, false)) => (State::Dead, Ok(values)),
        Err((error, kind)) => (State::Failed(stack, error.clone(), kind), Err(error)),
    }
}
