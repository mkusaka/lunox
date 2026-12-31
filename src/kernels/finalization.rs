//! Kernels proved by verification/finalization.rs.
#[cfg(verus_keep_ghost)]
use super::*;
#[cfg(not(verus_keep_ghost))]
use crate::vm::Value;
#[cfg(not(verus_keep_ghost))]
use crate::vm::Values;

// Partition against the first mark, before any temporary roots are added.
#[cfg_attr(verus_keep_ghost, verus_spec(keep =>
    requires old(pending).len()<usize::MAX,
    ensures
        keep==live,
        final(pending)@==if live { old(pending)@ } else { old(pending)@.push(id) },
))]
pub(crate) fn pend_finalizer(id: usize, live: bool, pending: &mut Vec<usize>) -> bool {
    if !live {
        pending.push(id);
    }
    live
}

// A collection can itself begin in a hook. Save the old flag before
// any finalizer runs and restore it when the batch is complete.
#[cfg_attr(verus_keep_ghost, verus_spec(prior =>
    ensures *final(active), *final(hooks), prior==*old(hooks),
))]
pub(crate) fn begin_finalization(active: &mut bool, hooks: &mut bool) -> bool {
    *active = true;
    let prior = *hooks;
    *hooks = true;
    prior
}

// Lua 5.5 omits the second argument on ordinary scope exit. Closing
// with an explicit nil error object is a different call.
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    ensures out@==match error {
        Some(e)=>seq![value,e],
        None=>seq![value],
    },
))]
pub(crate) fn close_arguments(value: Value, error: Option<Value>) -> Values {
    match error {
        Some(error) => vec![value, error],
        None => vec![value],
    }
}

// Pop earlier batches first, in reverse registration order within each batch.
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    requires fresh.len()+old(deferred).len()<=usize::MAX,
    ensures
        final(deferred).len()==0,
        out@==if fresh.len()==0 { old(deferred)@ } else { fresh@+old(deferred)@ },
))]
pub(crate) fn combine_finalizers(mut fresh: Vec<usize>, deferred: &mut Vec<usize>) -> Vec<usize> {
    if fresh.is_empty() {
        std::mem::swap(&mut fresh, deferred);
    } else {
        fresh.append(deferred);
    }
    fresh
}

#[cfg_attr(verus_keep_ghost, verus_spec(directions =>
    ensures directions==(stdin==Some(id),stdout==id || stderr==Some(id)),
))]
pub(crate) fn standard_stream(
    id: usize,
    stdout: usize,
    stdin: Option<usize>,
    stderr: Option<usize>,
) -> (bool, bool) {
    (stdin == Some(id), stdout == id || stderr == Some(id))
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok =>
    ensures ok==((direction.1 || include_input && direction.0) && actual==Some(expected)),
))]
pub(crate) fn plain_stream(
    direction: (bool, bool),
    include_input: bool,
    expected: usize,
    actual: Option<usize>,
) -> bool {
    (direction.1 || include_input && direction.0) && actual == Some(expected)
}
