//! Kernels proved by verification/stack.rs.
#[cfg(verus_keep_ghost)]
use super::*;
#[cfg(not(verus_keep_ghost))]
use crate::cells::Cells;
#[cfg(not(verus_keep_ghost))]
use crate::cells::Selector;
#[cfg(not(verus_keep_ghost))]
use crate::kernels::arguments::{hole_prefix, snapshot_holes};
#[cfg(not(verus_keep_ghost))]
use crate::kernels::at::at;
#[cfg(not(verus_keep_ghost))]
use crate::kernels::open_results::{adopt_prefix, return_len, split_holes};
#[cfg(not(verus_keep_ghost))]
use crate::kernels::operands::open_top;
#[cfg(not(verus_keep_ghost))]
use crate::vm::{Value, Values};

// Open results above the registers. The stack past them reads as holes
// nils followed by buffer[prefix..].
#[cfg_attr(not(verus_keep_ghost), derive(Default))]
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub struct Spill {
    pub buffer: Values,
    pub prefix: usize,
    // A borrowed vararg list or a caller's temporary snapshot may have
    // a long run of nil slots before its first actual value.
    pub holes: usize,
    // Unlike holes, these nils are physically present in an adopted
    // tail. Truncation can shorten the known run. Any overwrite drops it.
    pub known_nils: usize,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Spill {
    #[cfg_attr(verus_keep_ghost, verus_spec(out =>
        requires self.prefix <= self.buffer.len(),
        ensures out@ == self.buffer@.skip(self.prefix as int),
    ))]
    pub(crate) fn tail(&self) -> &[Value] {
        &self.buffer[self.prefix..]
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(out =>
        requires wf(*self),
        ensures out == over(*self).len(),
    ))]
    pub(crate) fn len(&self) -> usize {
        self.holes + self.tail().len()
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(
        requires wf(*old(self)),
        ensures wf(*final(self)),
            over(*final(self)) == cut(over(*old(self)), len as int),
    ))]
    pub(crate) fn truncate(&mut self, len: usize) {
        let (holes, keep) = split_holes(len, self.holes);
        self.holes = holes;
        if keep < self.tail().len() {
            #[cfg(verus_keep_ghost)]
            proof! { assert(self.buffer@.len() == vstd::std_specs::vec::spec_vec_len(&self.buffer)); }
            self.buffer.truncate(self.prefix + keep);
        }
        #[cfg(verus_keep_ghost)]
        proof! { assert(over(*self) =~= cut(over(*old(self)), len as int)); }
    }

    // Make the holes physical, so the whole tail can be borrowed.
    #[cfg_attr(verus_keep_ghost, verus_spec(
        requires wf(*old(self)),
        ensures wf(*final(self)), final(self).holes == 0, over(*final(self)) == over(*old(self)),
            final(self).known_nils == old(self).known_nils,
    ))]
    pub(crate) fn expand(&mut self) {
        if self.holes != 0 {
            let mut values = Vec::with_capacity(self.len());
            values.resize(self.holes, Value::Nil);
            values.append(&mut self.buffer);
            self.buffer = values;
            self.holes = 0;
        }
        #[cfg(verus_keep_ghost)]
        proof! { assert(over(*self) =~= over(*old(self))); }
    }

    // Write tail over the start of the open results, keeping what is above.
    #[cfg_attr(verus_keep_ghost, verus_spec(
        requires wf(*old(self)), holes <= tail.len(),
            forall |j: int| 0 <= j < holes ==> #[trigger] tail@[j] == Value::Nil,
        ensures wf(*final(self)),
            over(*final(self)) == overwritten(over(*old(self)), tail@),
    ))]
    pub(crate) fn overwrite(&mut self, tail: &[Value], holes: usize) {
        self.known_nils = 0;
        if self.len() > tail.len() {
            self.expand();
            #[cfg(verus_keep_ghost)]
            proof_decl! { let ghost mid = *self; }
            let mut i = 0;
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant i <= tail.len(), wf(mid), mid.holes == 0,
                    mid.prefix + tail.len() <= mid.buffer.len(),
                    self.prefix == mid.prefix, self.holes == 0, self.known_nils == 0,
                    self.buffer.len() == mid.buffer.len(),
                    forall |j: int| 0 <= j < self.buffer.len() ==> #[trigger] self.buffer@[j]
                        == if mid.prefix <= j < mid.prefix + i { tail@[j - mid.prefix] }
                            else { mid.buffer@[j] },
                decreases tail.len() - i,
            ))]
            while i < tail.len() {
                self.buffer[self.prefix + i] = tail[i].clone();
                i += 1;
            }
        } else {
            self.prefix = 0;
            self.holes = holes;
            self.buffer.clear();
            self.buffer.extend_from_slice(&tail[holes..]);
        }
        #[cfg(verus_keep_ghost)]
        proof! { assert(over(*self) =~= overwritten(over(*old(self)), tail@)); }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    ensures out == scalar_value(*v),
))]
pub(crate) fn scalar(v: &Value) -> bool {
    matches!(
        v,
        Value::Nil | Value::Bool(_) | Value::Int(_) | Value::Float(_)
    )
}

// Whether every value can live in the spill, where the collector does not
// look, and how long its leading nil run is.
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    ensures out is Some ==> out->0 <= tail.len()
        && (forall |j: int| 0 <= j < out->0 ==> #[trigger] tail@[j] == Value::Nil)
        && (0 < out->0 < tail.len() ==> tail@[out->0 as int] != Value::Nil),
        (out is Some) == all_scalar(tail@),
))]
pub(crate) fn scalar_prefix(tail: &[Value]) -> Option<usize> {
    let holes = hole_prefix(tail);
    let mut i = holes;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant holes <= i <= tail.len(),
            forall |j: int| 0 <= j < holes ==> #[trigger] tail@[j] == Value::Nil,
            forall |j: int| 0 <= j < i ==> scalar_value(#[trigger] tail@[j]),
        decreases tail.len() - i,
    ))]
    while i < tail.len() {
        if !scalar(&tail[i]) {
            return None;
        }
        i += 1;
    }
    Some(holes)
}

// The values of stack slots [begin, end).
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    requires wf(*spill),
    ensures (out is Ok) == in_stack(regs.view(), *spill, begin as int, end as int),
        out is Ok ==> out->Ok_0@ == stack(regs.view(), *spill).subrange(begin as int, end as int),
))]
pub(crate) fn range<C: Cells>(
    regs: &C,
    spill: &Spill,
    begin: usize,
    end: usize,
) -> std::result::Result<Values, &'static str> {
    let width = regs.width();
    let fixed_end = if end < width { end } else { width };
    let spill_end = end.saturating_sub(width);
    if begin > fixed_end {
        return Err("invalid register range");
    }
    let (holes, keep) = split_holes(spill_end, spill.holes);
    if keep > spill.tail().len() {
        return Err("invalid open result range");
    }
    let mut values = Vec::with_capacity((fixed_end - begin).saturating_add(spill_end));
    let mut i = begin;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant begin <= i <= fixed_end, fixed_end <= regs.view().len(),
            values@ == regs.view().subrange(begin as int, i as int),
        decreases fixed_end - i,
    ))]
    while i < fixed_end {
        values.push(regs.get(i));
        i += 1;
        #[cfg(verus_keep_ghost)]
        proof! { assert(values@ =~= regs.view().subrange(begin as int, i as int)); }
    }
    let at_hole = values.len();
    values.resize(at_hole + holes, Value::Nil);
    values.extend_from_slice(&spill.tail()[..keep]);
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(values@ =~= regs.view().subrange(begin as int, fixed_end as int) + nils(holes as int)
            + spill.buffer@.skip(spill.prefix as int).take(keep as int));
        assert(values@ =~= stack(regs.view(), *spill).subrange(begin as int, end as int));
    }
    Ok(values)
}

// The arguments of a CALL or the results of a RETURN. A returning frame is
// leaving. A caller stays live, so it keeps a compact copy of a sparse tail
// for later hooks and passes the original allocation to the callee. Both
// re-read the shared fixed cells.
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    requires wf(*old(spill)), over(*old(spill)).len() <= *old(extent),
    ensures (out is Ok) == in_stack(regs.view(), *old(spill), begin as int, end as int),
        out is Ok ==> out->Ok_0@
            == stack(regs.view(), *old(spill)).subrange(begin as int, end as int),
        wf(*final(spill)), over(*final(spill)).len() <= *final(extent),
        !returning ==> *final(extent) == *old(extent)
            && (out is Ok ==> cut(over(*final(spill)), end as int - regs.view().len())
                == cut(over(*old(spill)), end as int - regs.view().len())),
))]
pub(crate) fn transfer_range<C: Cells>(
    regs: &C,
    spill: &mut Spill,
    extent: &mut usize,
    begin: usize,
    end: usize,
    returning: bool,
) -> std::result::Result<Values, &'static str> {
    let width = regs.width();
    if spill.holes != 0 {
        return range(regs, spill, begin, end);
    }
    let layout = (spill.prefix, spill.tail().len());
    let Some(len) = return_len((begin, end), width, layout) else {
        return range(regs, spill, begin, end);
    };
    let saved = if returning {
        *extent = 0;
        Spill::default()
    } else {
        let tail = &spill.tail()[..end - width];
        #[cfg(verus_keep_ghost)]
        proof! { assert(tail@ =~= spill.buffer@.skip(spill.prefix as int).take(end - width)); }
        let holes = snapshot_holes(tail, spill.known_nils);
        if holes <= tail.len() / 2 {
            return range(regs, spill, begin, end);
        }
        let mut buffer = Vec::new();
        buffer.extend_from_slice(&tail[holes..]);
        #[cfg(verus_keep_ghost)]
        proof! { assert(nils(holes as int) + buffer@.skip(0) =~= tail@); }
        Spill {
            buffer,
            prefix: 0,
            holes,
            known_nils: 0,
        }
    };
    let mut saved = saved;
    std::mem::swap(spill, &mut saved);
    let mut values = saved.buffer;
    values.truncate(len);
    #[cfg(verus_keep_ghost)]
    proof_decl! { let ghost taken = values@; }
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= width - begin, begin <= width, width == regs.view().len(),
            values.len() == len, taken.len() == len, width - begin <= len,
            forall |j: int| 0 <= j < len ==> #[trigger] values@[j]
                == if j < i { regs.view()[begin + j] } else { taken[j] },
        decreases width - begin - i,
    ))]
    while i < width - begin {
        values[i] = regs.get(begin + i);
        i += 1;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(values@ =~= stack(regs.view(), *old(spill)).subrange(begin as int, end as int));
        if !returning {
            assert(cut(over(*spill), end - width) =~= cut(over(*old(spill)), end - width));
        }
    }
    Ok(values)
}

// The selection select('#', ...) or GETVARG takes from the open results. The
// materialized tail is tried first; a pick that starts in the nil run needs
// its holes, even when every picked value is nil.
#[inline]
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    requires wf(*old(spill)),
    ensures wf(*final(spill)), over(*final(spill)) == over(*old(spill)),
        match out {
            Some(values) => used <= over(*old(spill)).len()
                && vm.chosen(*index, len, over(*old(spill)).take(used as int)) == Some(values@),
            None => used > over(*old(spill)).len()
                || vm.chosen(*index, len, over(*old(spill)).take(used as int)) is None,
        },
))]
pub(crate) fn select_open<S: Selector>(
    spill: &mut Spill,
    vm: &S,
    index: &Value,
    len: usize,
    used: usize,
) -> Option<Values> {
    let (_holes, keep) = split_holes(used, spill.holes);
    if keep > spill.tail().len() {
        return None;
    }
    let tail = &spill.tail()[..keep];
    let values = vm.select_tail(index, len, tail);
    #[cfg(verus_keep_ghost)]
    proof! {
        let all = over(*spill).take(used as int);
        assert(all =~= nils(_holes as int) + tail@);
        vm.suffix(*index, len, nils(_holes as int), tail@);
    }
    if values.is_some() || spill.holes == 0 {
        #[cfg(verus_keep_ghost)]
        proof! { if spill.holes == 0 { assert(over(*spill).take(used as int) =~= tail@); } }
        return values;
    }
    spill.expand();
    if used > spill.tail().len() {
        return None;
    }
    let tail = &spill.tail()[..used];
    #[cfg(verus_keep_ghost)]
    proof! { assert(over(*spill).take(used as int) =~= tail@); }
    vm.select_tail(index, len, tail)
}

// Turn the open results into cells, for readers that address the stack by
// slot and for the collector.
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires wf(*old(spill)), over(*old(spill)).len() <= *old(extent),
        old(regs).view().len() + *old(extent) <= usize::MAX,
    ensures wf(*final(spill)), *final(extent) == 0, over(*final(spill)).len() == 0,
        final(regs).view().len() >= old(regs).view().len(),
        *old(extent) == 0 ==> final(regs).view() == old(regs).view(),
        old(regs).distinct() ==> final(regs).distinct(),
        forall |j: int| 0 <= j < old(regs).view().len() ==> #[trigger] final(regs).ids()[j] == old(regs).ids()[j],
        *old(extent) != 0 ==> final(regs).view()
            == padded(stack(old(regs).view(), *old(spill)), old(regs).view().len() + *old(extent)),
))]
pub(crate) fn materialize<C: Cells>(regs: &mut C, spill: &mut Spill, extent: &mut usize) {
    if *extent != 0 {
        let width = regs.width();
        let end = width + *extent;
        let mut taken = Spill::default();
        std::mem::swap(spill, &mut taken);
        regs.resize(width + taken.holes);
        let mut i = taken.prefix;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant taken.prefix <= i <= taken.buffer.len(),
                old(regs).distinct() ==> regs.distinct(),
                regs.view().len() >= old(regs).view().len(),
                forall |j: int| 0 <= j < old(regs).view().len() ==> #[trigger] regs.ids()[j] == old(regs).ids()[j],
                regs.view() == padded(old(regs).view(), old(regs).view().len() + taken.holes)
                    + taken.buffer@.subrange(taken.prefix as int, i as int),
            decreases taken.buffer.len() - i,
        ))]
        while i < taken.buffer.len() {
            regs.push(taken.buffer[i].clone());
            i += 1;
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(regs.view() =~= padded(old(regs).view(), old(regs).view().len() + taken.holes)
                    + taken.buffer@.subrange(taken.prefix as int, i as int));
            }
        }
        regs.resize(end);
        *extent = 0;
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(regs.view()
                =~= padded(stack(old(regs).view(), *old(spill)), end as int));
        }
    }
}

// A failed CALL exposes the arguments, not the unused registers beyond them.
#[cfg(any(feature = "c-host", verus_keep_ghost))]
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires wf(*old(spill)), over(*old(spill)).len() <= *old(extent),
        old(regs).view().len() + *old(extent) <= usize::MAX,
    ensures wf(*final(spill)), *final(extent) == 0, over(*final(spill)).len() == 0,
        final(regs).view() == cut(materialized(old(regs).view(), *old(spill), *old(extent)), end as int),
        forall |i: int| 0 <= i < old(regs).view().len() && i < final(regs).view().len() ==>
            #[trigger] final(regs).ids()[i] == old(regs).ids()[i],
))]
pub(crate) fn materialize_failed<C: Cells>(
    regs: &mut C,
    spill: &mut Spill,
    extent: &mut usize,
    end: usize,
) {
    materialize(regs, spill, extent);
    regs.truncate(end);
}

#[cfg(any(feature = "c-host", verus_keep_ghost))]
#[cfg_attr(verus_keep_ghost, verus_spec(out => ensures out@ == regs.view()))]
pub(crate) fn failed_register_values<C: Cells>(regs: &C) -> Values {
    let width = regs.width();
    let mut values = Vec::with_capacity(width);
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= width, width == regs.view().len(), values@ == regs.view().take(i as int),
        decreases width - i,
    ))]
    while i < width {
        values.push(regs.get(i));
        i += 1;
        #[cfg(verus_keep_ghost)]
        proof! { assert(values@ =~= regs.view().take(i as int)); }
    }
    #[cfg(verus_keep_ghost)]
    proof! { assert(values@ =~= regs.view()); }
    values
}

// Store a result list at start. count is zero for an open list, which sets
// top, and otherwise one more than the number of registers to fill.
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    requires wf(*old(spill)), over(*old(spill)).len() <= *old(extent),
        old(regs).view().len() + *old(extent) + vals.len() <= usize::MAX,
    ensures wf(*final(spill)), over(*final(spill)).len() <= *final(extent),
        stored(old(regs).view(), *old(spill), final(regs).view(), *final(spill), *final(top),
            start as int, count as int, vals@, out is Ok),
        final(regs).view().len() >= old(regs).view().len(),
        old(regs).distinct() ==> final(regs).distinct(),
))]
#[cfg_attr(verus_keep_ghost, verifier::rlimit(40))]
pub(crate) fn store_results<C: Cells>(
    regs: &mut C,
    spill: &mut Spill,
    extent: &mut usize,
    top: &mut Option<usize>,
    start: usize,
    count: usize,
    vals: &[Value],
) -> std::result::Result<(), &'static str> {
    let width = regs.width();
    let n = if count == 0 {
        if start > width {
            return Err("invalid result register");
        }
        let Some(end) = open_top(start, vals.len()) else {
            return Err("open result overflow");
        };
        *top = Some(end);
        if end > width {
            let fixed = width - start;
            let tail = &vals[fixed..];
            if let Some(holes) = scalar_prefix(tail) {
                // Keep any slots above the new top until CALL clears
                // them. A shorter result list does not write those slots.
                if *extent < tail.len() {
                    *extent = tail.len();
                }
                spill.overwrite(tail, holes);
                #[cfg(verus_keep_ghost)]
                proof! {
                    assert(over(*spill).take(tail.len() as int) =~= tail@);
                    assert forall |j: int| fixed <= j < vals.len() implies
                        #[trigger] stack(regs.view(), *spill)[start + j] == vals@[j] by {
                        assert(over(*spill).take(tail.len() as int)[j - fixed] == vals@[j]);
                    }
                    assert(stack(regs.view(), *spill).take(start as int)
                        =~= stack(old(regs).view(), *old(spill)).take(start as int));
                }
                fixed
            } else {
                materialize(regs, spill, extent);
                if end > regs.width() {
                    regs.resize(end);
                }
                #[cfg(verus_keep_ghost)]
                proof! {
                    assert(stack(regs.view(), *spill).take(start as int)
                        =~= stack(old(regs).view(), *old(spill)).take(start as int));
                }
                vals.len()
            }
        } else {
            vals.len()
        }
    } else {
        *top = None;
        count - 1
    };
    #[cfg(verus_keep_ghost)]
    proof_decl! { let ghost mid = regs.view(); }
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(ready(old(regs).view(), *old(spill), mid, *spill, *top, start as int,
            count as int, vals@, n as int));
    }
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= n, regs.view().len() == mid.len(),
            old(regs).distinct() ==> regs.distinct(),
            wf(*spill), over(*spill).len() <= *extent, mid.len() >= old(regs).view().len(),
            count == 0 ==> n == 0 || start + n <= mid.len(),
            count != 0 ==> n == count - 1 && mid == old(regs).view() && *spill == *old(spill),
            i > 0 ==> start + i <= mid.len(),
            forall |j: int| 0 <= j < mid.len() ==> #[trigger] regs.view()[j]
                == if start <= j < start + i { value_at(vals@, j - start) } else { mid[j] },
        decreases n - i,
    ))]
    while i < n {
        if start >= regs.width() || i >= regs.width() - start {
            return Err("invalid register");
        }
        regs.set(start + i, at(vals, i));
        i += 1;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_stored(old(regs).view(), *old(spill), mid, regs.view(), *spill, *top,
            start as int, count as int, vals@, n as int);
    }
    Ok(())
}

// store_results for a caller that gives up the list. An open list that
// covers every live spill slot keeps its allocation.
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    requires wf(*old(spill)), over(*old(spill)).len() <= *old(extent),
        old(regs).view().len() + *old(extent) + vals.len() <= usize::MAX,
    ensures wf(*final(spill)), over(*final(spill)).len() <= *final(extent),
        stored(old(regs).view(), *old(spill), final(regs).view(), *final(spill), *final(top),
            start as int, count as int, vals@, out is Ok),
        final(regs).view().len() >= old(regs).view().len(),
        old(regs).distinct() ==> final(regs).distinct(),
))]
// The kernels verify under edition 2021, which has no let chains.
#[allow(clippy::collapsible_if)]
pub(crate) fn store_owned<C: Cells>(
    regs: &mut C,
    spill: &mut Spill,
    extent: &mut usize,
    top: &mut Option<usize>,
    start: usize,
    count: usize,
    mut vals: Values,
) -> std::result::Result<(), &'static str> {
    let old_len = spill.len();
    let width = regs.width();
    if count == 0 {
        if let Some(fixed) = adopt_prefix(start, vals.len(), width, old_len) {
            if let Some(known_nils) = scalar_prefix(&vals[fixed..]) {
                let Some(end) = open_top(start, vals.len()) else {
                    return Err("open result overflow");
                };
                #[cfg(verus_keep_ghost)]
                proof_decl! { let ghost old_vals = vals@; }
                let mut i = 0;
                #[cfg_attr(verus_keep_ghost, verus_spec(
                    invariant i <= fixed, start + fixed == width, width == regs.view().len(),
                        old(regs).distinct() ==> regs.distinct(),
                        fixed < vals.len(), vals.len() == old_vals.len(),
                        forall |j: int| 0 <= j < width ==> #[trigger] regs.view()[j]
                            == if start <= j < start + i { old_vals[j - start] }
                                else { old(regs).view()[j] },
                        forall |j: int| i <= j < vals.len() ==> #[trigger] vals@[j] == old_vals[j],
                    decreases fixed - i,
                ))]
                while i < fixed {
                    let mut value = Value::Nil;
                    std::mem::swap(&mut vals[i], &mut value);
                    regs.set(start + i, value);
                    i += 1;
                }
                *top = Some(end);
                if *extent < vals.len() - fixed {
                    *extent = vals.len() - fixed;
                }
                *spill = Spill {
                    buffer: vals,
                    prefix: fixed,
                    holes: 0,
                    known_nils,
                };
                #[cfg(verus_keep_ghost)]
                proof! {
                    assert(over(*spill) =~= old_vals.skip(fixed as int));
                    assert(stack(regs.view(), *spill).subrange(start as int, end as int) =~= old_vals);
                    assert(stack(regs.view(), *spill).take(start as int)
                        =~= stack(old(regs).view(), *old(spill)).take(start as int));
                }
                return Ok(());
            }
        }
    }
    store_results(regs, spill, extent, top, start, count, &vals)
}

// CALL sets the stack top. Dead temporaries above it must not retain weak
// keys through a collection in the callee.
#[cfg_attr(verus_keep_ghost, verus_spec(
    ensures final(regs).view() == padded(cut(old(regs).view(), from as int), old(regs).view().len() as int),
        old(regs).distinct() ==> final(regs).distinct(),
))]
pub(crate) fn clear_from<C: Cells>(regs: &mut C, from: usize) {
    let width = regs.width();
    let mut i = if from < width { from } else { width };
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= width, width == regs.view().len(), width == old(regs).view().len(),
            old(regs).distinct() ==> regs.distinct(),
            from < width ==> from <= i, from >= width ==> i == width,
            forall |j: int| 0 <= j < width ==> #[trigger] regs.view()[j]
                == if from <= j < i { Value::Nil } else { old(regs).view()[j] },
        decreases width - i,
    ))]
    while i < width {
        regs.set(i, Value::Nil);
        i += 1;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(regs.view() =~= padded(cut(old(regs).view(), from as int), width as int));
    }
}
