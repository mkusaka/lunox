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
    let Some(Destination::Results(start, _)) = waiting else {
        return None;
    };
    if *start != callee || operands == 1 {
        return None;
    }
    let arg = start.checked_add(1)?;
    if arg < len { Some(arg) } else { None }
}

// Consume a return exactly once. A regular call receives all its values,
// while a metamethod uses the first result (nil for an empty return).
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    requires can_accept(*old(r), results@),
    ensures delivered(*old(r), *final(r), results@, out),
))]
pub(crate) fn accept_return(r: &mut Frame, results: Values) -> Result<()> {
    match r.suspension.take_destination()? {
        Destination::Results(start, count) => r.store_owned(start, count, results),
        dest => complete(r, dest, at(&results, 0)),
    }
}
