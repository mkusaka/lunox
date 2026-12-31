//! Kernels proved by verification/fragments/continuation.rs.
#[cfg(verus_keep_ghost)]
use super::*;
#[cfg(not(verus_keep_ghost))]
use crate::vm::Value;

#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    ensures out==if i<values.len() {values@[i as int]} else {Value::Nil},
))]
pub(crate) fn at(values: &[Value], i: usize) -> Value {
    values.get(i).cloned().unwrap_or(Value::Nil)
}
