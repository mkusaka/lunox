//! Kernels proved by verification/fragments/continuation.rs.
#[cfg(verus_keep_ghost)]
use super::*;
#[cfg(not(verus_keep_ghost))]
use crate::vm::bytevm::Destination;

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
