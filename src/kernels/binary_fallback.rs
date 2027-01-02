//! Decide which binary metamethod to call after the primitive path fails.
#[cfg(verus_keep_ghost)]
use super::*;
#[cfg(not(verus_keep_ghost))]
use crate::kernels::fallback::{arithmetic_event_index, arithmetic_operands};
#[cfg(not(verus_keep_ghost))]
use crate::opcode::Instruction;
#[cfg(not(verus_keep_ghost))]
use crate::vm::bytevm::{Frame, Operation, numeric_primitive};
#[cfg(not(verus_keep_ghost))]
use crate::vm::{Lua, Value};
#[cfg(not(verus_keep_ghost))]
type Result<T> = std::result::Result<T, String>;

#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum BinaryRoute {
    Join,
    Primitive,
    Fallback,
}

#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    ensures out == binary_route_spec(binary_answers(*vm), op, *a, *b),
))]
#[inline]
pub(crate) fn binary_route(vm: &Lua, op: &str, a: &Value, b: &Value) -> BinaryRoute {
    if op == ".."
        && matches!(a, Value::Int(_) | Value::Float(_) | Value::Bytes(_))
        && matches!(b, Value::Int(_) | Value::Float(_) | Value::Bytes(_))
    {
        return BinaryRoute::Join;
    }
    if numeric_primitive(op, a, b)
        || ((op == "<" || op == "<=" || op == ">" || op == ">=")
            && matches!((a, b), (Value::Bytes(_), Value::Bytes(_))))
        || (!matches!((a, b), (Value::Bytes(_), _) | (_, Value::Bytes(_)))
            && !vm.has_metatable(a)
            && !vm.has_metatable(b))
    {
        BinaryRoute::Primitive
    } else {
        BinaryRoute::Fallback
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    ensures prepared_helper(binary_answers(*old(vm)), *r, helper, out), *final(vm) == *old(vm),
))]
pub(crate) fn arithmetic_helper_operation(
    vm: &mut Lua,
    r: &Frame,
    helper: Instruction,
) -> Result<Operation> {
    // The suffix carries the original operation, even after negation or exchange.
    let original = [
        "+", "-", "*", "%", "^", "/", "//", "&", "|", "~", "<<", ">>",
    ];
    let Some(i) = arithmetic_event_index(helper.c()) else {
        return Err(vm.invalid_arithmetic_helper());
    };
    let (left, right) = arithmetic_operands(r, helper)?;
    #[cfg(verus_keep_ghost)]
    proof! { assert(original@ =~= helper_names()); }
    match binary_fallback(vm, original[i], left, right) {
        Ok(operation) => Ok(operation),
        Err(err) => Err(vm.arithmetic_error(r, helper, err)),
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    ensures binary_fallback_post(binary_answers(*vm), op, a, b, out),
))]
pub(crate) fn binary_fallback(vm: &Lua, op: &str, mut a: Value, mut b: Value) -> Result<Operation> {
    if op == ">" || op == ">=" {
        std::mem::swap(&mut a, &mut b);
    }
    let (field, event) = if op == "==" || op == "~=" {
        let same = a == b;
        if same && matches!(a, Value::Userdata(_)) {
            return Ok(Operation::Ready(Value::Bool(op == "==")));
        }
        if same
            || !matches!(
                (&a, &b),
                (Value::Table(_), Value::Table(_)) | (Value::Userdata(_), Value::Userdata(_))
            )
        {
            return Ok(Operation::Ready(vm.binary_primitive(op, a, b)?));
        }
        ("__eq", "eq")
    } else if op == "<" || op == ">" {
        ("__lt", "lt")
    } else if op == "<=" || op == ">=" {
        ("__le", "le")
    } else if op == "+" {
        ("__add", "add")
    } else if op == "-" {
        ("__sub", "sub")
    } else if op == "*" {
        ("__mul", "mul")
    } else if op == "/" {
        ("__div", "div")
    } else if op == "//" {
        ("__idiv", "idiv")
    } else if op == "^" {
        ("__pow", "pow")
    } else if op == "%" {
        ("__mod", "mod")
    } else if op == "&" {
        ("__band", "band")
    } else if op == "|" {
        ("__bor", "bor")
    } else if op == "~" {
        ("__bxor", "bxor")
    } else if op == "<<" {
        ("__shl", "shl")
    } else if op == ">>" {
        ("__shr", "shr")
    } else if op == ".." {
        ("__concat", "concat")
    } else {
        return Ok(Operation::Ready(vm.binary_primitive(op, a, b)?));
    };
    let method = match vm.metamethod(&a, field) {
        Some(f) => Some(f),
        None => vm.metamethod(&b, field),
    };
    let Some(f) = method else {
        // Only distinct tables or distinct userdata reach the equality
        // probes. A miss keeps their raw identity comparison.
        if event == "eq" {
            return Ok(Operation::Ready(Value::Bool(op == "~=")));
        }
        if event == "lt" || event == "le" {
            return Err(vm.ordered_comparison_error(&a, &b));
        }
        return Ok(Operation::Ready(vm.binary_fallback_miss(op, a, b)?));
    };
    if let Err(err) = vm.check_callable(&f) {
        return Err(vm.binary_fallback_reject(err, event));
    }
    Ok(Operation::Call(f, vec![a, b], event))
}
