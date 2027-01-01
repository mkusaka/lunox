//! Raw reads and `__index` redirection, including the terminal raw probe.
#[cfg(verus_keep_ghost)]
use super::*;
#[cfg(not(verus_keep_ghost))]
use crate::vm::bytevm::Operation;
#[cfg(not(verus_keep_ghost))]
use crate::vm::{Lua, Value};
#[cfg(not(verus_keep_ghost))]
type Result<T> = std::result::Result<T, String>;

#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    requires
        forall |id: usize| probe.requires((id,)),
        forall |id: usize, v: Option<Value>| #[trigger] probe.ensures((id,), v) ==> v == index_raw(index_answers(*vm), id, key_view@),
        key.requires(()), forall |k: Value| #[trigger] key.ensures((), k) ==> k == key_view@,
    ensures lookup_answer(index_answers(*vm), root, key_view@, out),
))]
pub(crate) fn lookup_chain(
    vm: &Lua,
    root: Value,
    probe: impl Fn(usize) -> Option<Value>,
    key: impl FnOnce() -> Value,
    #[cfg(verus_keep_ghost)] key_view: Ghost<Value>,
) -> Result<Operation> {
    let mut base = root;
    let mut hop = 0;
    macro_rules! found {
        ($reply:expr) => {{
            let out = $reply;
            #[cfg(verus_keep_ghost)]
            proof! { lookup_exit(index_answers(*vm), root, base, key_view@, hop as nat, out); }
            return out;
        }};
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant 0 <= hop <= 2000,
            forall |id: usize| probe.requires((id,)),
            forall |id: usize, v: Option<Value>| #[trigger] probe.ensures((id,), v) ==> v == index_raw(index_answers(*vm), id, key_view@),
            key.requires(()), forall |k: Value| #[trigger] key.ensures((), k) ==> k == key_view@,
            index_reached(index_answers(*vm), root, key_view@, hop as nat) == Some(base),
        decreases 2000 - hop,
    ))]
    while hop < 2000 {
        let raw = match base {
            Value::Table(id) => probe(id),
            _ => None,
        };
        if let Some(raw) = raw {
            found!(Ok(Operation::Ready(raw)));
        }
        match vm.metamethod(&base, "__index") {
            None if matches!(base, Value::Table(_)) => found!(Ok(Operation::Ready(Value::Nil))),
            None => found!(Err(vm.index_error(&base))),
            Some(f @ (Value::Function(_) | Value::Native(_))) => {
                found!(Ok(Operation::Call(f, vec![base, key()], "index")));
            }
            Some(other) => base = other,
        }
        hop += 1;
    }
    // Each redirect ends with a raw lookup. The final one can
    // still hit, but cannot start another metamethod dispatch.
    let raw = match base {
        Value::Table(id) => probe(id),
        _ => None,
    };
    if let Some(raw) = raw {
        found!(Ok(Operation::Ready(raw)));
    }
    found!(Err(vm.index_chain_error()));
}
