//! Debugger view of ordinary xpcall frames, from capture through the
//! protection boundary. A frame projects the function, source position,
//! mutable binding identities and lexical name. None denotes a rendered
//! heap position without an inspectable activation.
#![feature(proc_macro_hygiene)]
use vstd::prelude::*;

#[path = "../src/kernels/handler_frames.rs"]
mod kernels;
pub(crate) use kernels::*;
#[path = "fragments/stack_unit.rs"]
mod stack_unit;
use stack_unit::{Cells, Spill, failed_register_values, materialize_failed, materialized, over, wf};
use stack_unit::operands;

verus! {
#[derive(Clone, Copy, PartialEq, Eq, Structural)]
pub enum Value { Nil, Bool(bool), Int(i64), Float(u64), Object(u64) }
pub open spec fn scalar_value(v: Value) -> bool { !(v is Object) }
}

verus! {
    const NATIVE_LIMIT: usize = 200;

    type CallSite=(u64,u64); // position and lexical name
    type Frame=(u64,CallSite,u64);

    spec fn restorable(trace:Seq<Option<Frame>>, overflow:bool) -> bool {
        !overflow && forall |i:int| 0<=i<trace.len() ==> #[trigger] trace[i] != None
    }

    spec fn extension(before:Seq<Frame>,added:Seq<Option<Frame>>,after:Seq<Frame>) -> bool {
        &&& after.len()==before.len()+added.len()
        &&& forall |i:int| 0<=i<after.len() ==> {
            let row=#[trigger] after[i];
            if i<before.len() { row==before[i] }
            else { Some(row)==added[after.len()-1-i] }
        }
    }

    // Model the entire finalizer batch as arbitrary writes, including
    // any early exit. The caller retains ownership of all saved objects.
    fn isolate<T,E>(trace:&mut Option<T>, insertion:&mut Option<usize>,
                    overflow:&mut Option<E>, effects:(Option<T>,Option<usize>,Option<E>))
        ensures *final(trace)==*old(trace), *final(insertion)==*old(insertion),
                *final(overflow)==*old(overflow),
    {
        let saved = take_failure(trace, insertion, overflow);
        assert(*trace==None && *insertion==None && *overflow==None);
        *trace=effects.0;
        *insertion=effects.1;
        *overflow=effects.2;
        restore_failure(trace, insertion, overflow, saved);
    }

    // Dispatch depth and a Lua target are separate admission conditions.
    spec fn library_heap_admitted(library: usize, protected: usize, active: bool) -> bool {
        library == protected || !active
    }

    // Successful and failed executions both pass through the same
    // restoration. An active library runner closes the direct entry
    // exception, while a matching protected depth still admits nesting.
    fn nested_library_heap<T, E>(
        active: &mut bool, library: usize, protected: usize,
        nested_library: usize, nested_protected: usize,
        outcome: Result<T, E>, nested_outcome: Result<T, E>,
    ) -> (returned: Option<(Result<T, E>, Option<Result<T, E>>)>)
        ensures
            *final(active) == *old(active),
            returned == if library_heap_admitted(library, protected, *old(active)) {
                let inside = *old(active) || library != 0;
                let nested = if library_heap_admitted(nested_library, nested_protected, inside) {
                    Some(nested_outcome)
                } else {
                    None
                };
                Some((outcome, nested))
            } else {
                None
            },
    {
        let Some(outer) = enter_library_heap(active, library, protected) else {
            return None;
        };
        let inside = *active;
        let nested = match enter_library_heap(active, nested_library, nested_protected) {
            Some(saved) => Some(leave_library_heap(active, saved, nested_outcome)),
            None => None,
        };
        assert(*active == inside);
        Some((leave_library_heap(active, outer, outcome), nested))
    }

    impl FailedRows<Option<Frame>> for Vec<Frame> {
        type Row = Frame;
        spec fn failed_row(entry: Option<Frame>) -> Option<Frame> { entry }
        spec fn rows(&self) -> Seq<Frame> { self@ }
        fn inspectable(entry: &Option<Frame>) -> bool { entry.is_some() }
        fn publish_failed(&mut self, entry: Option<Frame>) -> bool {
            if let Some(frame) = entry {
                self.push(frame);
                true
            } else {
                false
            }
        }
    }

    fn expose(live:&mut Vec<Frame>,trace:&mut Vec<Option<Frame>>,overflow:bool)
        -> (ok:bool)
        requires old(live).len()+old(trace).len()<=usize::MAX,
        ensures
            ok==restorable(old(trace)@,overflow),
            ok ==> final(trace).len()==0 && extension(old(live)@,old(trace)@,final(live)@),
            !ok ==> final(trace)@==old(trace)@ && final(live)@==old(live)@,
    {
        let ok = restore_exposed(live, trace, overflow);
        proof {
            if !overflow {
                if ok {
                    assert forall |i:int| 0 <= i < old(trace).len()
                        implies #[trigger] old(trace)@[i] != None by {
                        assert(<Vec<Frame> as FailedRows<Option<Frame>>>::failed_row(old(trace)@[i]).is_some());
                    }
                } else if restorable(old(trace)@, overflow) {
                    assert forall |i:int| 0 <= i < old(trace).len()
                        implies #[trigger] <Vec<Frame> as FailedRows<Option<Frame>>>::failed_row(old(trace)@[i]).is_some() by {
                        assert(old(trace)@[i] != None);
                    }
                    assert(false);
                }
            }
        }
        ok
    }

    // The handler that threw remains below all of its children and
    // above all the original failed calls. This composition can be
    // repeated at any retry depth, including empty child traces.
    proof fn retry(before:Seq<Frame>,first:Seq<Option<Frame>>,active:Seq<Frame>,
                   handler:Frame,children:Seq<Option<Frame>>,after:Seq<Frame>)
        requires
            extension(before,first,active),
            extension(active.push(handler),children,after),
        ensures extension(before,children+seq![Some(handler)]+first,after),
    {
        let combined=children+seq![Some(handler)]+first;
        assert forall |i:int| 0<=i<after.len() implies {
            let row=#[trigger] after[i];
            if i<before.len() {row==before[i]}
            else {Some(row)==combined[after.len()-1-i]}
        } by {
            let j=after.len()-1-i;
            if i<active.len() {
                assert(after[i]==active.push(handler)[i]);
                assert(after[i]==active[i]);
                if i>=before.len() {
                    assert(Some(active[i])==first[active.len()-1-i]);
                    assert(combined[j]==first[active.len()-1-i]);
                }
            } else if i==active.len() {
                assert(after[i]==active.push(handler)[i]);
                assert(combined[j]==Some(handler));
            } else {
                assert(combined[j]==children[j]);
            }
        }
    }

    // An existing register carries its cell identity. Materialized
    // spill entries carry only their value, in newly created cells.
    // The CALL operand includes the function, and fixed arity encodes
    // one extra value. Open CALL uses and clears the saved top instead.
    fn failed_call_end(top: &mut Option<usize>, callee: usize, arity: usize) -> (end: Option<usize>)
        requires callee < usize::MAX,
        ensures
            arity == 0 ==> end == *old(top) && final(top).is_none(),
            arity != 0 ==> *final(top) == *old(top)
                && end.is_some() == (callee + arity <= usize::MAX)
                && (end.is_some() ==> end.unwrap() == callee + arity),
    {
        operands::result_end(top, callee + 1, arity)
    }

    // The caller has resolved a failed CALL and may omit the diagnostic if
    // allocating it failed. The operand label is selected by the frame adapter.
    fn exposed_failed_call<C: Cells>(
        regs: &mut C, spill: &mut Spill, extent: &mut usize, top: &mut Option<usize>,
        callee: usize, arity: usize, label: Option<Value>, diagnostic: Option<Value>,
    ) -> (row: Vec<Value>)
        requires
            callee < old(regs).view().len(), wf(*old(spill)), over(*old(spill)).len() <= *old(extent),
            old(regs).view().len() + *old(extent) + 2 <= usize::MAX,
            arity == 0 ==> old(top).is_some() && callee < (*old(top)).unwrap()
                <= old(regs).view().len() + *old(extent),
            arity != 0 ==> callee + arity <= old(regs).view().len() + *old(extent),
        ensures ({
            let end = if arity == 0 { (*old(top)).unwrap() as int } else { callee + arity };
            let slots = materialized(old(regs).view(), *old(spill), *old(extent)).take(end);
            let args = match label { Some(value) => slots.push(value), None => slots };
            &&& final(regs).view() == slots && final(regs).view().len() == end
            &&& final(regs).view()[callee as int] == old(regs).view()[callee as int]
            &&& forall |i: int| 0 <= i < old(regs).view().len() && i < end ==>
                #[trigger] final(regs).ids()[i] == old(regs).ids()[i]
            &&& arity == 0 ==> final(top).is_none()
            &&& arity != 0 ==> *final(top) == *old(top)
            &&& row@ == match diagnostic { Some(value) => args.push(value), None => args }
        }),
    {
        let end = failed_call_end(top, callee, arity).unwrap();
        materialize_failed(regs, spill, extent, end);
        let ghost full = materialized(old(regs).view(), *old(spill), *old(extent));
        assert(full.len() == old(regs).view().len() + *old(extent));
        assert(full[callee as int] == old(regs).view()[callee as int]);
        assert(regs.view() =~= full.take(end as int));
        let mut row = failed_register_values(regs);
        finish_diagnostic_row(&mut row, label, diagnostic);
        row
    }

}

verus! {
    // A row is the identity of the corresponding function/site/locals
    // triple. Hook edits can change that row's contents, so they are
    // deliberately not part of its identity.
    type HookRow = u64;
    impl HeapRows for Vec<HookRow> {
        type Row = HookRow;
        spec fn rows(&self) -> Seq<HookRow> { self@ }
        fn pop_heap_row(&mut self) { self.pop(); }
    }

    // Pair each tracked depth with its row in the debugger suffix.

    spec fn hook_slots(
        slots: Seq<usize>, rows: Seq<HookRow>, caller: Seq<HookRow>,
    ) -> bool {
        &&& rows.len() == caller.len() + slots.len()
        &&& rows.take(caller.len() as int) == caller
        &&& forall |i:int| 0 <= i < slots.len() ==>
            #[trigger] slots[i] > 0
        &&& forall |i:int,j:int| 0 <= i < j < slots.len() ==>
            #[trigger] slots[i] < #[trigger] slots[j]
    }

    spec fn hooks_fit_heap(slots: Seq<usize>, heap_depth: int) -> bool {
        slots.len() == 0 || slots.last() < heap_depth
    }

    // The resumable path publishes its normal debugger row without a
    // synchronous ledger entry. An empty synchronous heap is already
    // represented by the enclosing dispatcher.
    fn trace_heap_slots(
        slots: &mut Vec<usize>, rows: &mut Vec<HookRow>,
        depth: usize, resumable: bool, row: HookRow, Ghost(caller): Ghost<Seq<HookRow>>,
    ) -> (publish: bool)
        requires
            hook_slots(old(slots)@, old(rows)@, caller),
            !resumable && depth > 0 ==> ({
                &&& old(rows)@.len() < usize::MAX
                &&& hooks_fit_heap(old(slots)@, depth as int)
            }),
        ensures
            hook_slots(final(slots)@, final(rows)@, caller),
            publish == (resumable || depth > 0),
            ({
                let synchronous = !resumable && publish;
                &&& final(slots)@ == if synchronous { old(slots)@.push(depth) } else { old(slots)@ }
                &&& final(rows)@ == if synchronous { old(rows)@.push(row) } else { old(rows)@ }
                &&& (synchronous ==> hooks_fit_heap(final(slots)@, depth + 1))
            }),
    {
        let ghost before = slots@;
        let publish = trace_entry(slots, depth, resumable);
        if resumable || !publish { return publish; }
        rows.push(row);
        proof {
            assert(rows@.take(caller.len() as int) =~= caller);
            assert forall |i:int,j:int| 0 <= i < j < slots@.len() implies
                #[trigger] slots@[i] < #[trigger] slots@[j] by {
                if j == before.len() && i != j - 1 {
                    assert(before[i] < before[j - 1]);
                }
            }
        }
        true
    }

    // A completed tracked return pops its ownership record even if
    // the hook disabled itself. A failing hook leaves the record for
    // the recovery loop or the wrapper cleanup. Returning a tail call
    // skips the return hook and supplies ok=true for the pop.
    fn traced_heap_return(
        slots: &mut Vec<usize>, rows: &mut Vec<HookRow>, depth: usize, ok: bool,
        Ghost(caller): Ghost<Seq<HookRow>>,
    ) -> (matched: bool)
        requires
            hook_slots(old(slots)@, old(rows)@, caller),
            hooks_fit_heap(old(slots)@, depth + 1),
        ensures
            hook_slots(final(slots)@, final(rows)@, caller),
            matched == (old(slots)@.len() > 0 && old(slots)@.last() == depth),
            ok ==> hooks_fit_heap(final(slots)@, depth as int),
            if matched && ok {
                &&& final(slots)@ == old(slots)@.drop_last()
                &&& final(rows)@ == old(rows)@.drop_last()
            } else {
                &&& final(slots)@ == old(slots)@
                &&& final(rows)@ == old(rows)@
            },
    {
        let matched = traced_at(slots, depth);
        if matched && ok {
            let ghost before = slots@;
            pop_traced_row(slots, rows, true);
            proof {
                assert(rows@.take(caller.len() as int) =~= caller);
                if slots@.len() > 0 {
                    assert(slots@.last() == before[before.len() - 2]);
                    assert(before[before.len() - 2] < before.last());
                }
            }
        }
        matched
    }

    // Recovery visits the failing debug slots only after the message
    // handler, then removes the suffix above the protected activation
    // before running closers. The protected row survives to its return.
    fn recover_heap_slots(
        slots: &mut Vec<usize>, rows: &mut Vec<HookRow>, index: usize,
        Ghost(caller): Ghost<Seq<HookRow>>,
    )
        requires hook_slots(old(slots)@, old(rows)@, caller),
        ensures
            hook_slots(final(slots)@, final(rows)@, caller),
            hooks_fit_heap(final(slots)@, index + 1),
            final(slots)@ == old(slots)@.take(final(slots)@.len() as int),
            final(rows)@ == old(rows)@.take(final(rows)@.len() as int),
            forall |i:int| 0 <= i < old(slots)@.len() ==>
                (i < final(slots)@.len()) == (#[trigger] old(slots)@[i] <= index),
    {
        trim_traced_rows(slots, rows, index);
        assert(rows@.take(caller.len() as int) =~= caller);
        if slots.len() != 0 {
            assert(slots@.last() == old(slots)@[slots.len() - 1]);
        }
    }

    // A terminal return/error discards every synchronous debug record
    // still owned by this dispatch. A resumable dispatch starts with
    // an empty synchronous ledger and uses its separate restore path.
    fn finish_heap_slots(
        slots: Vec<usize>, rows: &mut Vec<HookRow>, Ghost(caller): Ghost<Seq<HookRow>>,
    )
        requires hook_slots(slots@, old(rows)@, caller),
        ensures final(rows)@ == caller,
    {
        pop_heap_rows(rows, slots.len());
    }

    // A reset discards the whole visible stack before invoking a closer.
    fn clear_reset_rows(rows: &mut Vec<HookRow>)
        ensures final(rows)@ == Seq::<HookRow>::empty(),
    {
        let count = rows.len();
        pop_heap_rows(rows, count);
        assert(rows@ =~= Seq::<HookRow>::empty());
    }
}
