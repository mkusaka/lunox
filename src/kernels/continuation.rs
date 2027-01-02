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

// A yield or protected coroutine unwind interrupts the native call.
// Its continuation delivers open results at A to the saved instruction.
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

// A synchronous native tail stores its reply but does not fetch the trailer.
#[inline(always)]
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    requires can_accept(*old(r), results@),
    ensures call_delivered(*old(r), *final(r), results, out),
))]
pub(crate) fn accept_call(r: &mut Frame, results: Values) -> Result<Option<Values>> {
    match r.suspension.take_destination()? {
        Destination::NativeTail(start) => {
            r.store_results(start, 0, &results)?;
            return Ok(Some(results));
        }
        Destination::Results(start, count) => r.store_owned(start, count, results)?,
        dest => complete(r, dest, at(&results, 0))?,
    }
    Ok(None)
}

// Destination projection used by the single-frame delivery lemmas.
#[cfg(any(test, verus_keep_ghost))]
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    requires can_accept(*old(r), results@),
    ensures delivered(*old(r), *final(r), results@, out),
))]
pub(crate) fn accept_return(r: &mut Frame, results: Values) -> Result<()> {
    accept_call(r, results)?;
    Ok(())
}
