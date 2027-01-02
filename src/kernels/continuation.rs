//! Kernels proved by verification/fragments/continuation.rs.
#[cfg(verus_keep_ghost)]
use super::*;
#[cfg(not(verus_keep_ghost))]
use crate::kernels::{at::at, dispatch::complete};
#[cfg(not(verus_keep_ghost))]
use crate::vm::Values;
#[cfg(not(verus_keep_ghost))]
use crate::vm::bytevm::{Destination, Frame};
#[cfg(not(verus_keep_ghost))]
type Result<T> = std::result::Result<T, String>;

#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    ensures
        out.is_some()==direct_error(*waiting,callee,operands,len),
        out.is_some() ==> out.unwrap()==callee+1 && 0<out.unwrap()<len,
))]
pub(crate) fn error_argument(
    waiting: &Option<Destination>,
    callee: usize,
    operands: usize,
    len: usize,
) -> Option<usize> {
    let start = match waiting {
        Some(Destination::Results(start, _) | Destination::NativeTail(start)) => start,
        _ => return None,
    };
    if *start != callee || operands == 1 {
        return None;
    }
    let arg = start.checked_add(1)?;
    if arg < len { Some(arg) } else { None }
}

// A real coroutine resume turns the interrupted native tail call into
// open delivery at A; the saved instruction will consume that window.
#[inline]
#[cfg_attr(verus_keep_ghost, verus_spec(
    ensures *final(waiting) == match *old(waiting) {
        Some(Destination::NativeTail(a)) => Some(Destination::Results(a, 0)),
        other => other,
    },
))]
pub(crate) fn resume_native_tail(waiting: &mut Option<Destination>) {
    if let Some(Destination::NativeTail(a)) = *waiting {
        *waiting = Some(Destination::Results(a, 0));
    }
}

// Only a native tail that completed without suspending bypasses delivery.
#[inline(always)]
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    requires can_accept(*old(r), results@),
    ensures call_delivered(*old(r), *final(r), results, out),
))]
pub(crate) fn accept_call(r: &mut Frame, results: Values) -> Result<Option<Values>> {
    match r.suspension.take_destination()? {
        Destination::NativeTail(_) => return Ok(Some(results)),
        Destination::Results(start, count) => r.store_owned(start, count, results)?,
        dest => complete(r, dest, at(&results, 0))?,
    }
    Ok(None)
}

// The Lua delivery lemmas start with a regular or already resumed caller.
#[cfg(any(test, verus_keep_ghost))]
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    requires can_accept(*old(r), results@),
        !(old(r).suspension.waiting matches Some(Destination::NativeTail(_))),
    ensures delivered(*old(r), *final(r), results@, out),
))]
pub(crate) fn accept_return(r: &mut Frame, results: Values) -> Result<()> {
    accept_call(r, results).map(|_| ())
}
