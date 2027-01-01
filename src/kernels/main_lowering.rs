//! The implicit binding of a main prototype.
#[cfg(verus_keep_ghost)]
use super::*;
#[cfg(not(verus_keep_ghost))]
use crate::chunk::Upvalue;

#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    ensures out.0@.len()==1, out.0@[0]@=="_ENV"@,
        out.1@.len()==1, out.1@[0].in_stack, out.1@[0].index==0, out.1@[0].kind==0,
))]
pub(crate) fn main_environment() -> (Vec<String>, Vec<Upvalue>) {
    (
        vec!["_ENV".to_owned()],
        vec![Upvalue {
            in_stack: true,
            index: 0,
            kind: 0,
        }],
    )
}
