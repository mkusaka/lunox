//! Primitive precedence, raw unary metamethod selection and register admission.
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
    ensures prepared_unary(unary_answers(*vm), op, value, out),
))]
pub(crate) fn prepare_unary(vm: &Lua, op: &str, value: Value) -> Result<Operation> {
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
    if let Some(method) = vm.metamethod(&value, field) {
        return Ok(Operation::Call(method, vec![value.clone(), value], event));
    }
    Ok(Operation::Ready(vm.unary_miss(op, value)?))
}

#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    ensures admitted_unary(unary_answers(*vm), op, value, out),
))]
pub(crate) fn register_unary(vm: &Lua, op: &str, value: Value) -> Result<Operation> {
    let operation = prepare_unary(vm, op, value)?;
    let Operation::Call(method, _, event) = &operation else {
        return Ok(operation);
    };
    match vm.check_callable(method) {
        Ok(()) => Ok(operation),
        Err(err) => Err(vm.unary_rejection(err, event)),
    }
}
