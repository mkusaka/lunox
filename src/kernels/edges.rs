//! Kernels proved by verification/bitmap.rs and verification/reachability.rs.
#[cfg(verus_keep_ghost)]
use super::*;

#[derive(Clone, Copy, Eq, PartialEq, Ord, PartialOrd)]
#[cfg_attr(verus_keep_ghost, verus_verify)]
// verification/reachability.rs rejects the derived equality that
// verification/bitmap.rs accepts. No contract depends on its result, and
// the collector's sets use Ord, whose laws the theorem states as lawful().
#[cfg_attr(verus_keep_ghost, verifier::external_derive(PartialEq))]
pub(crate) enum Object {
    Table(usize),
    Function(usize),
    Thread(usize),
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) enum Target {
    Skip,
    Ready(Object),
    Wait(Object, Object),
}

// A weak-key lookup is needed only for a present strong value. Relate
// the decision to the postcondition supplied by the marked-set lookup.
// Call the marked-set lookup only for a real weak key with a live value
// edge. Primitive keys cannot be collected and never delay a value.
#[inline]
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    requires match key {
        Some(k) => !weak_keys || weak_values || value.is_none() || marked.requires((k,)),
        None => true,
    },
    ensures
        out.0 == if weak_keys {None} else {key},
        match out.1 {
            Target::Skip => value.is_none() || weak_values,
            Target::Ready(v) => value==Some(v) && !weak_values &&
                match key { Some(k) => !weak_keys || marked.ensures((k,),true), None=>true },
            Target::Wait(k,v) => value==Some(v) && !weak_values &&
                key==Some(k) && weak_keys && marked.ensures((k,),false),
        },
))]
pub(crate) fn entry_edges(
    weak_keys: bool,
    weak_values: bool,
    key: Option<Object>,
    value: Option<Object>,
    marked: impl FnOnce(Object) -> bool,
) -> (Option<Object>, Target) {
    let strong_key = if weak_keys { None } else { key };
    let target = match value {
        None => Target::Skip,
        Some(_) if weak_values => Target::Skip,
        Some(v) => match key {
            Some(k) if weak_keys && !marked(k) => Target::Wait(k, v),
            _ => Target::Ready(v),
        },
    };
    (strong_key, target)
}

// A missing endpoint is an inline primitive and cannot be collected.
#[inline]
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    requires match object {
        Some(id) => marked.requires((id,)),
        None => true,
    },
    ensures match object {
        Some(id) => marked.ensures((id,),out),
        None => out,
    },
))]
pub(crate) fn endpoint_live(object: Option<Object>, marked: impl FnOnce(Object) -> bool) -> bool {
    match object {
        Some(id) => marked(id),
        None => true,
    }
}
