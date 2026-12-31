//! Kernels proved by verification/fragments/bootstrap.rs.
#[cfg(verus_keep_ghost)]
use super::*;
#[cfg(not(verus_keep_ghost))]
use crate::vm::Builtin;

#[cfg_attr(verus_keep_ghost, verus_spec(slots =>
    ensures covers(slots),
))]
pub(crate) fn linked_bootstrap() -> [Builtin; 7] {
    [
        Builtin::Global,
        Builtin::StringMeta,
        Builtin::Io,
        Builtin::FileMeta,
        Builtin::Package,
        Builtin::Loaded,
        Builtin::Registry,
    ]
}

#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    requires pair[0].0 != pair[1].0,
    ensures out == lookup(streams(pair),id),
))]
pub(crate) fn stream_binding(id: usize, pair: [(usize, usize); 2]) -> Option<usize> {
    if id == pair[0].0 {
        Some(pair[0].1)
    } else if id == pair[1].0 {
        Some(pair[1].1)
    } else {
        None
    }
}
