//! Kernels proved by verification/iterator_return.rs.
#[cfg(verus_keep_ghost)]
use super::*;
#[cfg(not(verus_keep_ghost))]
use crate::vm::{Value, Values};

// A terminal nil is the only result, but the index is still visible as
// a separate native temporary when the return hook can inspect it.
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    ensures
        out.0@ == if value is Nil { seq![Value::Nil] } else { seq![index,value] },
        out.1 == if value is Nil && return_slots { Some(index) } else { None },
))]
pub(crate) fn iterator_results(
    index: Value,
    value: Value,
    return_slots: bool,
) -> (Values, Option<Value>) {
    if !matches!(value, Value::Nil) {
        return (vec![index, value], None);
    }
    (vec![Value::Nil], return_slots.then_some(index))
}
