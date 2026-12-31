//! Kernels proved by verification/captures.rs.
#[cfg(verus_keep_ghost)]
use super::*;
#[cfg(not(verus_keep_ghost))]
use crate::compiler::FunctionScope;

#[cfg_attr(verus_keep_ghost, verus_spec(start =>
    requires ordered(scopes@),
    ensures
        start <= scopes.len(),
        forall|i:int| 0 <= i < scopes.len() ==> (i >= start <==> index < scopes@[i].base),
))]
pub(crate) fn capture_start(scopes: &[FunctionScope], index: usize) -> usize {
    let mut n = scopes.len();
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n <= scopes.len(),
            forall|i:int| n <= i < scopes.len() ==> index < scopes@[i].base,
        decreases n,
    ))]
    while n > 0 && index < scopes[n - 1].base {
        n -= 1;
    }
    n
}

// The implicit environment crosses every nested scope. Numbering
// explicit bindings from one preserves each original strict bound.
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    requires
        ordered(scopes@),
        match binding { Some(i) => i < usize::MAX, None => true },
    ensures
        out.0 <= scopes.len(),
        match binding { Some(i) => out.1 == i + 1, None => out.1 == 0 },
        forall|i:int| 0 <= i < scopes.len() ==> (i >= out.0 <==> out.1 <= scopes@[i].base),
))]
pub(crate) fn capture_route(scopes: &[FunctionScope], binding: Option<usize>) -> (usize, usize) {
    match binding {
        Some(index) => (capture_start(scopes, index), index + 1),
        None => (0, 0),
    }
}
