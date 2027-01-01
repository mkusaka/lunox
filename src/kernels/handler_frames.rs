//! Kernels proved by verification/handler_frames.rs.
#[cfg(verus_keep_ghost)]
use super::*;
#[cfg(not(verus_keep_ghost))]
use crate::vm::NATIVE_LIMIT;
#[cfg(not(verus_keep_ghost))]
use crate::vm::coroutine::{FailedRows, HeapRows};
#[cfg(verus_keep_ghost)]
#[path = "../../verification/fragments/heap_rows.rs"]
mod heap_rows;
#[cfg(verus_keep_ghost)]
pub(crate) use heap_rows::{FailedRows, HeapRows};

#[allow(clippy::len_zero)]
#[cfg_attr(verus_keep_ghost, verus_spec(ok =>
    requires old(rows).rows().len() + old(trace).len() <= usize::MAX,
    ensures
        ok == (!overflow && forall|i: int| 0 <= i < old(trace).len() ==> #[trigger] R::failed_row(old(trace)@[i]).is_some()),
        !ok ==> final(trace)@ == old(trace)@ && final(rows).rows() == old(rows).rows(),
        ok ==> final(trace).len() == 0 && final(rows).rows().len() == old(rows).rows().len() + old(trace).len(),
        ok ==> forall|i: int| 0 <= i < old(rows).rows().len() ==> #[trigger] final(rows).rows()[i] == old(rows).rows()[i],
        ok ==> forall|i: int| old(rows).rows().len() <= i < final(rows).rows().len() ==>
            Some(#[trigger] final(rows).rows()[i]) == R::failed_row(old(trace)@[final(rows).rows().len() - 1 - i]),
))]
pub(crate) fn restore_exposed<T, R: FailedRows<T>>(
    rows: &mut R,
    trace: &mut Vec<T>,
    overflow: bool,
) -> bool {
    if overflow {
        return false;
    }
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant !overflow, i <= trace.len(), trace@ == old(trace)@, rows.rows() == old(rows).rows(),
            forall|j: int| 0 <= j < i ==> #[trigger] R::failed_row(trace@[j]).is_some(),
        decreases trace.len() - i,
    ))]
    while i < trace.len() {
        if !R::inspectable(&trace[i]) {
            return false;
        }
        i += 1;
    }
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost base = old(rows).rows().len();
        let ghost count = old(trace).len();
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant !overflow, base == old(rows).rows().len(), count == old(trace).len(),
            base + count <= usize::MAX, trace.len() <= count,
            rows.rows().len() + trace.len() == base + count,
            trace@ == old(trace)@.take(trace.len() as int),
            forall|j: int| 0 <= j < count ==> #[trigger] R::failed_row(old(trace)@[j]).is_some(),
            forall|j: int| 0 <= j < base ==> #[trigger] rows.rows()[j] == old(rows).rows()[j],
            forall|j: int| base <= j < rows.rows().len() ==>
                Some(#[trigger] rows.rows()[j]) == R::failed_row(old(trace)@[base + count - 1 - j]),
        decreases trace.len(),
    ))]
    while trace.len() != 0 {
        #[cfg(verus_keep_ghost)]
        proof_decl! { let ghost last = trace.len() - 1; }
        let Some(entry) = trace.pop() else {
            #[cfg(verus_keep_ghost)]
            proof! { assert(false); }
            return false;
        };
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(entry == old(trace)@[last]);
            assert(R::failed_row(old(trace)@[last]).is_some());
            assert(trace@ =~= old(trace)@.take(last));
        }
        if !rows.publish_failed(entry) {
            #[cfg(verus_keep_ghost)]
            proof! { assert(false); }
            return false;
        }
    }
    true
}

// Finalizers must not replace the enclosing handler's failure state.
#[inline(always)]
#[cfg_attr(verus_keep_ghost, verus_spec(saved =>
    ensures saved == (*old(trace), *old(insertion), *old(overflow)),
        final(trace).is_none(), final(insertion).is_none(), final(overflow).is_none(),
))]
pub(crate) fn take_failure<T, E>(
    trace: &mut Option<T>,
    insertion: &mut Option<usize>,
    overflow: &mut Option<E>,
) -> (Option<T>, Option<usize>, Option<E>) {
    (trace.take(), insertion.take(), overflow.take())
}

#[inline(always)]
#[cfg_attr(verus_keep_ghost, verus_spec(
    ensures (*final(trace), *final(insertion), *final(overflow)) == saved,
))]
pub(crate) fn restore_failure<T, E>(
    trace: &mut Option<T>,
    insertion: &mut Option<usize>,
    overflow: &mut Option<E>,
    saved: (Option<T>, Option<usize>, Option<E>),
) {
    *trace = saved.0;
    *insertion = saved.1;
    *overflow = saved.2;
}

// The operand description, if any, belongs immediately below the error.
#[cfg(any(feature = "c-host", verus_keep_ghost))]
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires old(row).len() + (if label.is_some() { 1int } else { 0 })
        + (if error.is_some() { 1int } else { 0 }) <= usize::MAX,
    ensures final(row)@ == ({
        let args = match label { Some(value) => old(row)@.push(value), None => old(row)@ };
        match error { Some(value) => args.push(value), None => args }
    }),
))]
pub(crate) fn finish_diagnostic_row<T>(row: &mut Vec<T>, label: Option<T>, error: Option<T>) {
    if let Some(label) = label {
        row.push(label);
    }
    if let Some(error) = error {
        row.push(error);
    }
}

// The native entry owns the first synchronous row already.
#[inline(always)]
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    ensures out == (resumable || depth != 0),
        final(traced)@ == if !resumable && depth != 0 { old(traced)@.push(depth) } else { old(traced)@ },
))]
pub(crate) fn trace_entry(traced: &mut Vec<usize>, depth: usize, resumable: bool) -> bool {
    if resumable {
        return true;
    }
    if depth == 0 {
        return false;
    }
    traced.push(depth);
    true
}

#[inline(always)]
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    ensures out == (traced@.len() > 0 && traced@.last() == depth),
))]
pub(crate) fn traced_at(traced: &[usize], depth: usize) -> bool {
    traced.last() == Some(&depth)
}

#[inline(always)]
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires tracked ==> old(traced).len() > 0, old(rows).rows().len() > 0,
    ensures final(traced)@ == if tracked { old(traced)@.drop_last() } else { old(traced)@ },
        final(rows).rows() == old(rows).rows().drop_last(),
))]
pub(crate) fn pop_traced_row<D: HeapRows>(traced: &mut Vec<usize>, rows: &mut D, tracked: bool) {
    rows.pop_heap_row();
    if tracked {
        traced.pop();
    }
}

#[inline(always)]
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires old(rows).rows().len() >= old(traced).len(),
        forall|i: int, j: int| 0 <= i < j < old(traced).len() ==> old(traced)@[i] < old(traced)@[j],
    ensures final(traced).len() <= old(traced).len(),
        final(traced)@ == old(traced)@.take(final(traced).len() as int),
        final(rows).rows() == old(rows).rows().take((old(rows).rows().len() - old(traced).len() + final(traced).len()) as int),
        forall|i: int| 0 <= i < old(traced).len() ==> (i < final(traced).len()) == (#[trigger] old(traced)@[i] <= index),
))]
pub(crate) fn trim_traced_rows<D: HeapRows>(traced: &mut Vec<usize>, rows: &mut D, index: usize) {
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant traced@ == old(traced)@.take(traced.len() as int), traced.len() <= old(traced).len(),
            old(rows).rows().len() >= old(traced).len(),
            rows.rows() == old(rows).rows().take((old(rows).rows().len() - old(traced).len() + traced.len()) as int),
            forall|i: int, j: int| 0 <= i < j < old(traced).len() ==> old(traced)@[i] < old(traced)@[j],
            forall|i: int| traced.len() <= i < old(traced).len() ==> #[trigger] old(traced)@[i] > index,
        decreases traced.len(),
    ))]
    while matches!(traced.last(), Some(slot) if *slot > index) {
        #[cfg(verus_keep_ghost)]
        proof! { assert(old(traced)@[traced.len() - 1] == traced@.last()); }
        pop_traced_row(traced, rows, true);
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        assert forall|i: int| 0 <= i < traced.len() implies #[trigger] old(traced)@[i] <= index by {
            let j = traced.len() - 1;
            assert(traced@[j] == traced@.last());
            if i < j { assert(old(traced)@[i] < old(traced)@[j]); }
        }
    }
}

#[inline(always)]
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires old(rows).rows().len() >= traced.len(),
    ensures final(rows).rows() == old(rows).rows().take((old(rows).rows().len() - traced.len()) as int),
))]
pub(crate) fn finish_traced_rows<D: HeapRows>(traced: Vec<usize>, rows: &mut D) {
    let mut left = traced.len();
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant left <= traced.len() <= old(rows).rows().len(),
            rows.rows() == old(rows).rows().take((old(rows).rows().len() - traced.len() + left) as int),
        decreases left,
    ))]
    while left != 0 {
        rows.pop_heap_row();
        left -= 1;
    }
}

// luaE_checkcstack rejects entry at the ordinary limit and at the
// end of the error-handler reserve, but admits calls between them.
#[inline]
#[cfg_attr(verus_keep_ghost, verus_spec(error =>
    ensures error == native_call_error_at(depth as int + pending as int + 1),
))]
pub(crate) fn native_call_full(depth: usize, pending: usize) -> Option<&'static str> {
    match depth.saturating_add(pending).saturating_add(1) {
        NATIVE_LIMIT => Some("C stack overflow"),
        level if level >= NATIVE_LIMIT / 10 * 11 => Some("error in error handling"),
        _ => None,
    }
}

#[cfg(verus_keep_ghost)]
verus! {
    pub(crate) open spec fn native_call_error_at(level: int) -> Option<&'static str> {
        if level == 200 { Some("C stack overflow") }
        else if level >= 220 { Some("error in error handling") }
        else { None }
    }
}

// Admit one direct library runner. Nested synchronous callbacks need
// their own protected boundary while the first runner is still live.
#[inline]
#[cfg_attr(verus_keep_ghost, verus_spec(saved =>
    ensures
        saved.is_some() == library_heap_admitted(library, protected, *old(active)),
        saved.is_some() ==> saved == Some(*old(active))
            && *final(active) == (*old(active) || library != 0),
        saved.is_none() ==> *final(active) == *old(active),
))]
pub(crate) fn enter_library_heap(
    active: &mut bool,
    library: usize,
    protected: usize,
) -> Option<bool> {
    let outer = *active;
    if library == protected || !outer {
        *active = outer || library != 0;
        Some(outer)
    } else {
        None
    }
}

#[inline]
#[cfg_attr(verus_keep_ghost, verus_spec(returned =>
    ensures *final(active) == saved, returned == outcome,
))]
pub(crate) fn leave_library_heap<T>(active: &mut bool, saved: bool, outcome: T) -> T {
    *active = saved;
    outcome
}
