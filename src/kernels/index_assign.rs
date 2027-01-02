//! Effect order and redirection for a table assignment.
#[cfg(verus_keep_ghost)]
use super::*;
#[cfg(not(verus_keep_ghost))]
use crate::vm::bytevm::{AssignmentKey, Operation};
#[cfg(not(verus_keep_ghost))]
use crate::vm::{Lua, Value};
#[cfg(not(verus_keep_ghost))]
type Result<T> = std::result::Result<T, String>;

#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    ensures assignment_answer(*old(vm), *final(vm), root, key, value, out),
))]
pub(crate) fn assign_chain(
    vm: &mut Lua,
    root: Value,
    key: AssignmentKey,
    value: Value,
) -> Result<Operation> {
    #[cfg(verus_keep_ghost)]
    proof_decl! { let ghost original = value; }
    let mut pending = value;
    let replaced = match root {
        Value::Table(id) => vm.assignment_replace_live(id, &key, &mut pending),
        _ => false,
    };
    if replaced {
        let out = Ok(Operation::Ready(Value::Nil));
        #[cfg(verus_keep_ghost)]
        proof! { assignment_exit(*old(vm), *vm, root, root, key, original, 0, out); }
        return out;
    }
    assign_chain_slow(vm, root, key, pending)
}

#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    ensures assignment_answer(*old(vm), *final(vm), root, key, value, out),
))]
#[inline(never)]
fn assign_chain_slow(
    vm: &mut Lua,
    root: Value,
    key: AssignmentKey,
    value: Value,
) -> Result<Operation> {
    let mut base = root;
    let mut hop = 0;
    macro_rules! done {
        ($reply:expr) => {{
            let out = $reply;
            #[cfg(verus_keep_ghost)]
            proof! { assignment_exit(*old(vm), *vm, root, base, key, value, hop as nat, out); }
            return out;
        }};
    }
    macro_rules! stored {
        ($write:expr) => {{
            let out = match $write {
                Ok(()) => Ok(Operation::Ready(Value::Nil)),
                Err(e) => Err(e),
            };
            done!(out);
        }};
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant 0 <= hop <= 2000, *vm == *old(vm),
            assignment_reached(index_answers(*vm), root, key, hop as nat) == Some(base),
        decreases 2000 - hop,
    ))]
    while hop < 2000 {
        match base {
            Value::Table(id) if vm.assignment_existing(id, &key) => {
                stored!(vm.assignment_overwrite(id, key, value));
            }
            _ => (),
        }
        let (meta, handler) = vm.assignment_method(&base);
        match handler {
            None => {
                let Value::Table(id) = base else {
                    done!(Err(vm.index_error(&base)));
                };
                stored!(vm.assignment_missing(id, meta, key, value));
            }
            Some(f @ (Value::Function(_) | Value::Native(_))) => {
                let original = vm.assignment_callback_key(&key);
                done!(Ok(Operation::Call(
                    f,
                    vec![base, original, value],
                    "newindex"
                )));
            }
            Some(other) => base = other,
        }
        hop += 1;
    }
    // The last redirect may complete a fast write but cannot call another handler.
    if let Value::Table(id) = base {
        if vm.assignment_existing(id, &key) {
            stored!(vm.assignment_overwrite(id, key, value));
        }
        if vm.assignment_vacancy(id, &key, &value) {
            stored!(vm.assignment_fast_insert(id, key, value));
        }
    }
    done!(Err(vm.assignment_chain_error()));
}
