//! Primitive and metamethod selection for the unary register operators.
#[cfg(verus_keep_ghost)]
use super::*;
#[cfg(not(verus_keep_ghost))]
use crate::ops::truth;
#[cfg(not(verus_keep_ghost))]
use crate::vm::bytevm::{Operation, integer_operand};
#[cfg(not(verus_keep_ghost))]
use crate::vm::{Lua, Value};
#[cfg(not(verus_keep_ghost))]
type Result<T> = std::result::Result<T, String>;

#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    ensures unary_selected(binary_answers(*vm), op, value, out),
))]
pub(crate) fn unary_fallback(vm: &Lua, op: &str, value: Value) -> Result<Operation> {
    if op == "not" {
        return Ok(Operation::Ready(Value::Bool(!truth(&value))));
    }
    if (op == "#" && matches!(value, Value::Bytes(_)))
        || (op == "-" && matches!(value, Value::Int(_) | Value::Float(_)))
        || (op == "~" && integer_operand(&value))
    {
        return Ok(Operation::Ready(vm.unary_primitive(op, value)?));
    }
    let (field, event) = if op == "#" {
        ("__len", "len")
    } else if op == "-" {
        ("__unm", "unm")
    } else if op == "~" {
        ("__bnot", "bnot")
    } else {
        return Ok(Operation::Ready(vm.unary_primitive(op, value)?));
    };
    match vm.metamethod(&value, field) {
        Some(method) => Ok(Operation::Call(method, vec![value.clone(), value], event)),
        None => Ok(Operation::Ready(vm.unary_missing(op, value)?)),
    }
}

// Report a rejected target at the unary instruction, before exposing a
// callee activation to a message handler.
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    ensures unary_admitted(binary_answers(*old(vm)), op, value, out), *final(vm) == *old(vm),
))]
pub(crate) fn register_unary(vm: &mut Lua, op: &str, value: Value) -> Result<Operation> {
    let result = unary_fallback(vm, op, value);
    let operation = result?;
    let Operation::Call(method, _, event) = &operation else {
        return Ok(operation);
    };
    if let Err(err) = vm.check_callable(method) {
        return Err(vm.unary_rejected(err, event));
    }
    Ok(operation)
}
