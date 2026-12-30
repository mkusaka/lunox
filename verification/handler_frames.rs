//! Debugger view of ordinary xpcall frames, from capture through the
//! protection boundary. A frame projects the function, source position,
//! mutable binding identities and lexical name. None denotes a rendered
//! heap position without an inspectable activation.
use vstd::prelude::*;

verus! {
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
        let failed=trace.take();
        let failed_at=insertion.take();
        let overflow_site=overflow.take();
        assert(*trace==None && *insertion==None && *overflow==None);
        *trace=effects.0;
        *insertion=effects.1;
        *overflow=effects.2;
        *trace=failed;
        *insertion=failed_at;
        *overflow=overflow_site;
    }

    fn expose(live:&mut Vec<Frame>,trace:&mut Vec<Option<Frame>>,overflow:bool)
        -> (ok:bool)
        requires old(live).len()+old(trace).len()<=usize::MAX,
        ensures
            ok==restorable(old(trace)@,overflow),
            ok ==> final(trace).len()==0 && extension(old(live)@,old(trace)@,final(live)@),
            !ok ==> final(trace)@==old(trace)@ && final(live)@==old(live)@,
    {
        if overflow {return false;}
        let mut i=0usize;
        while i<trace.len()
            invariant
                !overflow, i<=trace.len(), trace@==old(trace)@, live@==old(live)@,
                forall |j:int| 0<=j<i ==> #[trigger] trace@[j]!=None,
            decreases trace.len()-i,
        {
            if trace[i].is_none() {
                assert(!restorable(trace@,overflow));
                return false;
            }
            i+=1;
        }
        assert(restorable(old(trace)@,overflow));
        let base=live.len();
        let count=trace.len();
        while trace.len()>0
            invariant
                restorable(old(trace)@,overflow),
                base==old(live).len(), count==old(trace).len(),
                base+count<=usize::MAX,
                trace.len()<=count, live.len()+trace.len()==base+count,
                trace@==old(trace)@.take(trace.len() as int),
                forall |j:int| 0<=j<live.len() ==> {
                    let row=#[trigger] live@[j];
                    if j<base {row==old(live)@[j]}
                    else {Some(row)==old(trace)@[base+count-1-j]}
                },
            decreases trace.len(),
        {
            let ghost last=trace.len()-1;
            assert(trace@[last]==old(trace)@[last]);
            assert(trace@[last]!=None);
            let frame=trace.pop().unwrap().unwrap();
            assert(trace@ =~= old(trace)@.take(last));
            live.push(frame);
        }
        true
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

    // The retained base is require. Subsequent rows can be another
    // require or a Lua closure, including ordinary Lua helpers.
    spec fn loader_row(row: (bool, bool), offset: int) -> bool {
        if offset == 0 { row.0 } else { row.0 || row.1 }
    }

    fn enter_nested_peer(
        rows: &[(bool, bool)], retry: bool, empty_trace: bool, owner: bool,
        deferred: bool, depth: usize, unprotected: &mut usize,
    ) -> (saved: Option<usize>)
        ensures
            saved.is_some() == (
                rows@.len() > 1 && retry && empty_trace && owner && !deferred
                && forall |i:int| 0 <= i < rows@.len() ==> loader_row(#[trigger] rows@[i], i)
            ),
            saved.is_some() ==> saved.unwrap() == *old(unprotected) && *final(unprotected) == depth,
            saved.is_none() ==> *final(unprotected) == *old(unprotected),
    {
        if rows.len() <= 1 || !retry || !empty_trace || !owner || deferred {
            return None;
        }
        let mut i = 0;
        while i < rows.len()
            invariant
                i <= rows@.len(), rows@.len() > 1, retry, empty_trace, owner, !deferred,
                *unprotected == *old(unprotected),
                forall |j:int| 0 <= j < i ==> loader_row(#[trigger] rows@[j], j),
            decreases rows.len() - i,
        {
            let row = rows[i];
            if !(if i == 0 { row.0 } else { row.0 || row.1 }) {
                assert(!loader_row(rows@[i as int], i as int));
                return None;
            }
            i += 1;
        }
        let previous = *unprotected;
        *unprotected = depth;
        Some(previous)
    }

    fn leave_nested_peer(
        saved: Option<usize>, failed: bool, deferred: bool, has_failed_calls: bool,
        unprotected: &mut usize, require_peer: &mut bool,
    )
        ensures
            *final(unprotected) == if saved.is_some() { saved.unwrap() } else { *old(unprotected) },
            *final(require_peer) == (
                *old(require_peer) || (saved.is_some() && failed && deferred && has_failed_calls)
            ),
    {
        if let Some(previous) = saved {
            *unprotected = previous;
            if failed && deferred && has_failed_calls {
                *require_peer = true;
            }
        }
    }

    // The native opcode's allowlist omits pcall and pcallk. Even an
    // allowlisted operation deeper inside a protected caller must match
    // the current unprotected depth before advancing it.
    fn enter_host_step(
        current: bool, unprotected_op: bool, owner: bool, stack_len: usize,
        unprotected: &mut usize,
    ) -> (advanced: bool)
        requires *old(unprotected) < usize::MAX,
        ensures
            advanced == (current && unprotected_op && owner && stack_len == *old(unprotected) + 1),
            *final(unprotected) == *old(unprotected) + if advanced { 1int } else { 0int },
    {
        if current && unprotected_op && owner && stack_len == *unprotected + 1 {
            *unprotected += 1;
            true
        } else {
            false
        }
    }

    // Project only the failure bookkeeping performed by host_finish.
    // Local unwinding and its callback effects are outside this result.
    fn finish_host_failure(
        failed: bool, resetting: bool, finalizing: bool, owner: bool,
        stack_len: usize, unprotected: usize, resume_prefix: usize,
        has_record: bool, has_function: bool, has_closers: bool,
    ) -> (effects: (bool, bool, bool))
        requires unprotected < usize::MAX,
        ensures ({
            let publish = failed && (resetting || !finalizing) && owner
                && (resetting || stack_len == unprotected + 1);
            &&& effects.0 == (publish && !resetting && has_record)
            &&& effects.1 == (publish && !resetting && unprotected != resume_prefix && has_function)
            &&& effects.2 == (publish && (!resetting || has_closers))
        }),
    {
        if failed && (resetting || !finalizing) && owner
            && (resetting || stack_len == unprotected + 1)
        {
            (
                !resetting && has_record,
                !resetting && unprotected != resume_prefix && has_function,
                !resetting || has_closers,
            )
        } else {
            (false, false, false)
        }
    }

    fn capture_loader_entry(
        native_target: bool, has_failure: bool, root_available: bool, protected_boundary: bool,
    ) -> (capture: bool)
        ensures capture == (native_target && has_failure && root_available && !protected_boundary),
    {
        native_target && has_failure && root_available && !protected_boundary
    }

    // Crossing pcall leaves the outer depth unchanged. The protected
    // frame adds a level, and a deeper require cannot reset the depth
    // through a row that fails the Lua-loader classification.
    fn protected_peer_failure(
        rows: &[(bool, bool)], Ghost(boundary): Ghost<int>,
        unprotected: usize, protected_len: usize, inner_len: usize,
        finalizing: bool, resume_prefix: usize,
        has_record: bool, has_function: bool, has_closers: bool,
    ) -> (effects: (bool, bool, bool))
        requires
            unprotected < usize::MAX,
            unprotected + 1 < inner_len, protected_len <= inner_len,
            0 <= boundary < rows@.len(),
            !loader_row(rows@[boundary], boundary),
        ensures effects == (false, false, false),
    {
        let mut depth = unprotected;
        let captured = capture_loader_entry(true, true, true, true);
        assert(!captured);
        // The protected opcode does not advance the recorded depth.
        let advanced = enter_host_step(true, false, true, protected_len, &mut depth);
        assert(!advanced && depth == unprotected);
        // A nested unprotected opcode still cannot cross the extra frame.
        let advanced = enter_host_step(true, true, true, inner_len, &mut depth);
        assert(!advanced && depth == unprotected);
        // Even with an active retry, the protected frame blocks the path.
        let saved = enter_nested_peer(rows, true, true, true, false, inner_len - 1, &mut depth);
        assert(!loader_row(rows@[boundary], boundary));
        assert(saved.is_none() && depth == unprotected);
        finish_host_failure(true, false, finalizing, true, inner_len, depth, resume_prefix,
            has_record, has_function, has_closers)
    }

    spec fn loader_trace(trace: Seq<Option<Frame>>, peer: bool) -> Seq<Option<Frame>> {
        if peer && trace.len() > 1 { trace.skip(1) } else { trace }
    }

    // The peer callback's own failed chain is reattached separately.
    // Keep the direct require activation, or remove just the first
    // callee when the trace also holds nested Lua/require activations.
    fn publish_loader(live:&mut Vec<Frame>,trace:&mut Vec<Option<Frame>>,overflow:bool,
                      failed:bool,pending:bool,resetting:bool,owner:bool,deferred:bool,
                      base_throw:bool,registers:bool,peer:bool,slots:bool) -> (ok:bool)
        requires old(live).len()+old(trace).len()<=usize::MAX,
        ensures ({
            let rows = loader_trace(old(trace)@, peer);
            &&& ok == (failed && !resetting && owner
                && (peer
                    || (!deferred && ((pending && base_throw && old(trace).len()>1)
                        || (!pending && ((registers && old(trace).len()==2)
                            || (slots && old(trace).len()>1))))))
                && restorable(rows,overflow) && rows.len()>0)
            &&& ok ==> extension(old(live)@,rows,final(live)@)
            &&& ok && deferred ==> peer
            &&& ok && peer && old(trace).len()==1 ==> final(live).len()==old(live).len()+1
            &&& ok && peer && old(trace).len()>1 ==>
                final(live).len()==old(live).len()+old(trace).len()-1
            &&& ok && !peer ==> final(live).len()>=old(live).len()+2
            &&& !ok ==> final(live)@==old(live)@
            &&& final(trace).len()==0
        }),
    {
        let base=live.len();
        let direct=(registers && !pending && trace.len()==2)
            || (!pending && slots && trace.len()>1);
        let thrown=pending && base_throw && trace.len()>1;
        if peer && trace.len()>1 {
            trace.remove(0);
        }
        assert(trace@ == loader_trace(old(trace)@, peer));
        if failed && !resetting && owner && (peer || ((direct || thrown) && !deferred)) {
            let _=expose(live,trace,overflow);
        }
        trace.clear();
        live.len()>base
    }

    // Failed C calls supply the innermost debugger levels. At every
    // remaining level the row is the original Lua/require suffix, in
    // order. Direct C searchers still retain the single require row.
    proof fn restored_peer(before:Seq<Frame>,trace:Seq<Option<Frame>>,parent:Seq<Frame>,
                           failures:Seq<Frame>,level:int)
        requires
            extension(before,loader_trace(trace,true),parent),
            trace.len()>0, failures.len()>0,
            0<=level<failures.len()+loader_trace(trace,true).len(),
        ensures ({
            let rows=loader_trace(trace,true);
            let after=parent+Seq::new(failures.len(),|i:int| failures[failures.len()-1-i]);
            let index=after.len()-1-level;
            let retained=level-failures.len() + if trace.len()>1 { 1int } else { 0int };
            &&& after.len()==before.len()+rows.len()+failures.len()
            &&& after.take(before.len() as int)==before
            &&& 0<=index<after.len()
            &&& level<failures.len() ==> after[index]==failures[level]
            &&& level>=failures.len() ==> Some(after[index])==trace[retained]
        }),
    {
        let frames=Seq::new(failures.len(),|i:int| failures[failures.len()-1-i]);
        let after=parent+frames;
        let index=after.len()-1-level;
        assert(after.take(before.len() as int) =~= before) by {
            assert forall |j:int| 0<=j<before.len() implies #[trigger] after[j]==before[j] by {
                assert(after[j]==parent[j]);
            }
        }
        if level<failures.len() {
            assert(after[index]==frames[index-parent.len()]);
            assert(frames[index-parent.len()]==failures[level]);
        } else {
            assert(after[index]==parent[index]);
            assert(Some(parent[index])==loader_trace(trace,true)[level-failures.len()]);
        }
    }

    // The first captured row is the innermost throw. Every other row,
    // including require itself, falls in the exact additional range
    // visited by Threads::trace. No pre-existing frame is in that range.
    proof fn caller_range(before:Seq<Frame>,trace:Seq<Option<Frame>>,
                          live:Seq<Frame>,level:int)
        requires
            extension(before,trace,live), trace.len()>1,
            0<=level<live.len(),
        ensures ({
            let index=live.len()-1-level;
            &&& 0<=index<live.len()
            &&& (before.len()<=index<live.len()-1) == (1<=level<trace.len())
            &&& level<trace.len() ==> Some(live[index])==trace[level]
            &&& level>=trace.len() ==> index<before.len() && live[index]==before[index]
            &&& level==trace.len()-1 ==> index==before.len()
        }),
    {
        let index=live.len()-1-level;
        assert(0<=index<live.len());
        if index<before.len() {
            assert(live[index]==before[index]);
        } else {
            assert(Some(live[index])==trace[live.len()-1-index]);
        }
    }

    // Each promoted buffer consumes the current slot, even after a
    // debug write. Captured indices arrive innermost first. Reversing
    // that list and popping from the end preserves exactly that order.
    // Nested loads append their resources in encounter order. Each
    // lexical scope contributes cells in reverse registration order.
    spec fn append_scope(inside:Seq<int>, local:Seq<int>) -> Seq<int> {
        inside + Seq::new(local.len(),|i:int| local[local.len()-1-i])
    }

    proof fn nested_order(inside:Seq<int>, local:Seq<int>, outer:Seq<int>, step:int)
        requires 0<=step<inside.len()+local.len()+outer.len(),
        ensures ({
            let pending=append_scope(append_scope(inside,local),outer);
            &&& pending.len()==inside.len()+local.len()+outer.len()
            &&& pending[step]==(if step<inside.len() {inside[step]}
                else if step<inside.len()+local.len() {
                    local[inside.len()+local.len()-1-step]
                } else {outer[pending.len()-1-step]})
        }),
    {
        let first=append_scope(inside,local);
        let pending=append_scope(first,outer);
        if step<first.len() {
            assert(pending[step]==first[step]);
            if step>=inside.len() {
                let rev=Seq::new(local.len(),|i:int| local[local.len()-1-i]);
                assert(first[step]==rev[step-inside.len()]);
            }
        } else {
            let rev=Seq::new(outer.len(),|i:int| outer[outer.len()-1-i]);
            assert(pending[step]==rev[step-first.len()]);
        }
    }

    proof fn close_marker(captured:Seq<int>,slots:Seq<usize>,
                          edited:int,replacement:usize,step:int)
        requires
            0<=step<captured.len(),
            0<=captured[step]<slots.len(),
            0<=edited<slots.len(),
        ensures ({
            let pending=Seq::new(captured.len(),|i:int| captured[captured.len()-1-i]);
            let current=slots.update(edited,replacement);
            let index=pending.len()-1-step;
            &&& 0<=index<pending.len()
            &&& pending[index]==captured[step]
            &&& current[pending[index]]==
                    (if captured[step]==edited {replacement} else {slots[captured[step]]})
        }),
    {
        let pending=Seq::new(captured.len(),|i:int| captured[captured.len()-1-i]);
        assert(pending[pending.len()-1-step]==captured[step]);
    }

    // Once handler and any recursive attempts return, popping to the
    // original base cannot remove or reorder a protected caller.
    proof fn cleanup(before:Seq<Frame>,trace:Seq<Option<Frame>>,active:Seq<Frame>,
                     attempts:Seq<Frame>)
        requires extension(before,trace,active),
        ensures (active+attempts).take(before.len() as int)==before,
    {
        assert((active+attempts).take(before.len() as int) =~= before);
    }
}

// BEGIN restore_handler_frames
// pub(in crate::vm) fn restore_handler_frames(&mut self) {
//     let state = &mut self.debug_state;
//     let Some(trace) = &mut state.failed else {
//         return;
//     };
//     if state.failed_at.is_some() || trace.iter().any(|entry| entry.activation.is_none()) {
//         return;
//     }
//     // Failed frames arrive innermost first. Materialize shared slots
//     // before publishing the frame so a handler can edit a binding,
//     // collect, and inspect the new value again.
//     while let Some(entry) = trace.pop() {
//         let Some(mut frame) = entry.activation else {
//             break;
//         };
//         frame.locals.materialize();
//         frame.locals.root_for_hook(&mut self.roots);
//         self.roots.value(&frame.function);
//         state.stack.push(frame.function);
//         state.sites.push(frame.site);
//         state.locals.push(frame.locals);
//     }
// }
// END restore_handler_frames

// BEGIN finish_require_trace
// fn finish_require_trace(&mut self, failed: bool, stack: &mut Stack) -> bool {
//     let base = self.debug_state.stack.len();
//     let registers = self
//         .threads
//         .peer_failure
//         .as_mut()
//         .and_then(|failure| failure.require_frame.take());
//     let direct = registers.is_some()
//         && self.pending_error.is_none()
//         && self
//             .debug_state
//             .failed
//             .as_ref()
//             .is_some_and(|trace| trace.len() == 2);
//     // Instruction failures (such as IDIV by zero) have no explicit
//     // error object. Keep the nested Lua owners of deferred slots.
//     #[cfg(target_os = "linux")]
//     let direct = direct
//         || (self.pending_error.is_none()
//             && !self.debug_state.require_closers.is_empty()
//             && self
//                 .debug_state
//                 .failed
//                 .as_ref()
//                 .is_some_and(|trace| trace.len() > 1));
//     let thrown = self.pending_error.is_some() && self.debug_state.nested_base_throw();
//     let peer = self
//         .threads
//         .peer_failure
//         .as_ref()
//         .is_some_and(|frame| frame.require_peer);
//     // resume_target restores the peer from failed_calls. Keep the Lua
//     // loaders and intervening require frames in the handler trace.
//     if peer
//         && let Some(trace) = &mut self.debug_state.failed
//         && trace.len() > 1
//     {
//         trace.remove(0);
//     }
//     if failed
//         && !self.threads.closing_self()
//         && self.threads.peer_failure.as_ref().is_some_and(|frame| {
//             frame.id == self.threads.current
//                 && (peer || ((direct || thrown) && frame.deferred.is_empty()))
//         })
//     {
//         self.restore_handler_frames();
//     }
//     self.debug_state.failed = None;
//     self.debug_state.retry_depth = None;
//     if self.debug_state.stack.len() > base {
//         // Both Lua and C loader resources sit above require's
//         // buffer and below the innermost error temporaries.
//         #[cfg(target_os = "linux")]
//         if (registers.is_some() || peer) && !self.debug_state.require_closers.is_empty() {
//             self.debug_state.require_close_depth = Some(stack.len());
//         }
//         if let Some(frame) = registers {
//             stack.push(Activation::Lua(frame));
//         }
//         if direct {
//             self.debug_state.require_prefix = None;
//         }
//         self.debug_state.require_base = Some(base);
//         true
//     } else {
//         self.debug_state.require_base = None;
//         self.debug_state.require_prefix = None;
//         false
//     }
// }
// END finish_require_trace

// BEGIN nested_base_throw
// pub(super) fn nested_base_throw(&self) -> bool {
//     self.failed.as_ref().is_some_and(|trace| {
//         trace.len() > 1
//             && matches!(
//                 trace[0].activation.as_deref().map(|frame| &frame.function),
//                 Some(Value::Native("error" | "assert"))
//             )
//     })
// }
// END nested_base_throw

// BEGIN sole_base_throw
// pub(super) fn sole_base_throw(&self) -> bool {
//     self.failed.as_ref().is_some_and(|trace| {
//         trace.len() == 1
//             && matches!(
//                 trace[0].activation.as_deref().map(|frame| &frame.function),
//                 Some(Value::Native("error" | "assert"))
//             )
//     })
// }
// END sole_base_throw

// BEGIN native_subcall
// fn native_subcall(&mut self, target: Value, args: Values) -> Result<Values> {
//     // Both require and the ordering primitives call guest code without
//     // a protection boundary. Only a directly failing C callback can
//     // expose its stack above the original unprotected native.
//     let outer = if let Value::Function(id) = &target
//         && matches!(self.callbacks.get(id), Some(Callback::Peer(h)) if *h > 0)
//         && let Some(base) = self.debug_state.require_base
//         && self.debug_state.stack.len().checked_sub(1) == Some(base)
//         && self.debug_state.retry_depth == Some(self.native_depth)
//         && self.debug_state.failed.as_ref().is_some_and(Vec::is_empty)
//         && let Some(failure) = &mut self.threads.peer_failure
//         && failure.id == self.threads.current
//         && failure.deferred.is_empty()
//     {
//         Some(std::mem::replace(
//             &mut failure.unprotected,
//             self.debug_state.stack.len(),
//         ))
//     } else {
//         None
//     };
//     let result = self.call(target, args);
//     if let Some(depth) = outer
//         && let Some(failure) = &mut self.threads.peer_failure
//     {
//         failure.unprotected = depth;
//         if result.is_err()
//             && !failure.failed_calls.is_empty()
//             && !failure.deferred.is_empty()
//             && let Some(trace) = &mut self.debug_state.failed
//         {
//             // resume_target restores those C frames from failed_calls.
//             // Keep only the caller itself in the handler's capture.
//             trace.clear();
//             failure.require_peer = true;
//         }
//     }
//     result
// }
// END native_subcall

// BEGIN retain_loader_closers
// fn retain_loader_closers(&mut self, slots: &mut Vec<Slot>) {
//     if !slots.is_empty()
//         && self.debug_state.require_base.is_some()
//         && self.debug_state.retry_depth == Some(self.native_depth)
//         && self.debug_state.failed.is_some()
//         && (self.pending_error.is_none()
//             || self.debug_state.sole_base_throw()
//             || self.debug_state.nested_base_throw()
//             || self
//                 .threads
//                 .peer_failure
//                 .as_ref()
//                 .is_some_and(|f| f.require_peer))
//         && !self.threads.closing_self()
//         && self.threads.peer_failure.as_ref().is_some_and(|failure| {
//             failure.id == self.threads.current
//                 && (failure.deferred.is_empty() || failure.require_peer)
//         })
//     {
//         self.debug_state
//             .require_closers
//             .extend(slots.drain(..).rev());
//     }
// }
// END retain_loader_closers

// BEGIN host_callback
// pub(super) fn host_callback(
//     &mut self,
//     handle: i64,
//     id: usize,
//     args: Values,
//     caller: super::gc::Mark,
// ) -> Result<Values> {
//     if handle < 0 {
//         let name = *self
//             .peer
//             .as_ref()
//             .ok_or("no host")?
//             .natives
//             .get(count(!handle)?)
//             .ok_or("invalid host builtin")?;
//         if matches!(name, host_lines::NAME | WRAP_ENTRY) {
//             let slots = self
//                 .callback_slots
//                 .get(&id)
//                 .ok_or("missing closure cells")?
//                 .clone();
//             return if name == WRAP_ENTRY {
//                 self.call_host_wrapper(&slots, args, Some(caller))
//             } else {
//                 self.call_lines(&slots, args.first())
//             };
//         }
//         let pattern = name == host_gmatch::NAME;
//         let state = self
//             .callback_slots
//             .get(&id)
//             .and_then(|slots| slots.get(if pattern { 2 } else { 0 }))
//             .ok_or("missing builtin state")?;
//         if host_libraries::package_entry(name) {
//             let cell = state.clone();
//             return self.call_package(name, &cell, &args);
//         }
//         let state = state.borrow().clone();
//         if pattern {
//             return self.call_gmatch(state, &args);
//         }
//         // Captured random closures run here without a host_finish
//         // round trip. Both append results above all input arguments.
//         let results = self.call_random(name, state, &args)?;
//         if self.debug_state.hook_mask & 2 != 0
//             && !self.debug_state.busy
//             && self.debug_state.stack.last() == Some(&Function(id))
//             && let Some(frame) = self.debug_state.locals.last_mut()
//         {
//             let temporary: Rc<str> = Rc::from("(C temporary)");
//             let slots = Rc::make_mut(&mut frame.bindings);
//             slots.clear();
//             slots.extend(
//                 args.into_iter()
//                     .map(|value| (temporary.clone(), Rc::new(RefCell::new(value)))),
//             );
//         }
//         return Ok(results);
//     }
//     let mut s = ApiStack::new(&[], vec![])?;
//     if args.len() > MAX {
//         return Err("stack overflow".into());
//     }
//     // Direct requests park a function position in call_bases. A
//     // fresh resume checked its complete base before moving arguments.
//     #[cfg(target_os = "linux")]
//     {
//         let thread = self.threads.current;
//         let prefix = thread_prefix(&self.peer.as_ref().unwrap().call_bases, thread);
//         if prefix != 0 && !self.callback_space(thread, prefix, args.len())? {
//             self.host_quota_error()?;
//         }
//     }
//     s.values = args;
//     s.registry = Table(self.registry);
//     s.upvalues = self.callback_slots[&id].clone();
//     send(
//         Reply::Call,
//         handle,
//         &(self.threads.current as i64).to_le_bytes(),
//     )?;
//     // Loader helpers may call one another before reaching C. Cross
//     // only Lua functions and require, never another native boundary.
//     let depth = self.debug_state.stack.len().saturating_sub(1);
//     let saved = if !self.debug_state.stack.is_empty()
//         && let Some(base) = self.debug_state.require_base
//         && depth > base + 1
//         && self.debug_state.retry_depth == Some(self.native_depth)
//         && self.debug_state.failed.as_ref().is_some_and(Vec::is_empty)
//         && self.debug_state.stack[base..depth]
//             .iter()
//             .enumerate()
//             .all(|(i, f)| {
//                 self.host_require_target(f)
//                     || (i > 0
//                         && matches!(f, Function(id) if self.byte_functions.contains_key(id)
//                         || self.functions.get(*id).is_some_and(Option::is_some)))
//             })
//         && let Some(failure) = &mut self.threads.peer_failure
//         && failure.id == self.threads.current
//         && failure.deferred.is_empty()
//     {
//         Some(std::mem::replace(&mut failure.unprotected, depth))
//     } else {
//         None
//     };
//     let result = self.host_callback_session(&mut s, vec![]);
//     if let Some(previous) = saved
//         && let Some(failure) = &mut self.threads.peer_failure
//     {
//         failure.unprotected = previous;
//         if result.is_err() && !failure.deferred.is_empty() && !failure.failed_calls.is_empty() {
//             failure.require_peer = true;
//         }
//     }
//     result
// }
// END host_callback

// BEGIN host_finish_failure
// let resetting = self.threads.closing_self();
// if results < 0
//     && (resetting || !self.finalizing())
//     && let Some(failure) = &mut self.threads.peer_failure
//     && failure.id == self.threads.current
//     && (resetting || self.debug_state.stack.len() == failure.unprotected + 1)
// {
//     // lua_resume exposes the innermost failed frame. Keep its
//     // stack even when it has no pending close method. A self-close
//     // bypasses every protection boundary and discards that stack.
//     let expose = !resetting && failure.deferred.is_empty();
//     if !resetting {
//         if has_record {
//             // Commit only unprotected errors. A pcall can recover and
//             // immediately reuse the record of its failed callee.
//             send(Reply::RetainFrame, failure.id as i64, &[])?;
//         }
//         if !expose || allocation_failed {
//             // The forwarded callee error and client_oom's own
//             // slot are not caller temporaries.
//             s.values.pop();
//         }
//         if failure.unprotected != failure.resume_prefix
//             && let Some(function) = self.debug_state.stack.last()
//         {
//             failure.failed_calls.push(function.clone());
//         }
//     }
//     if !resetting || !closing.is_empty() {
//         let stack = std::mem::replace(s, ApiStack::new(&[], vec![])?);
//         failure
//             .deferred
//             .push(super::test_api::ApiContinuation::peer(stack, closing, None));
//     }
//     return outcome;
// }
// END host_finish_failure

// BEGIN host_protection_step
// // Operators and indexing can enter C metamethods directly.
// // As with lua_call, there is no protection boundary between
// // these callbacks and the caller. lua_pcall still unwinds.
// let unprotected = if current
//     && matches!(
//         op.as_str(),
//         "call"
//             | "callk"
//             | "arith"
//             | "concat"
//             | "len"
//             | "eq"
//             | "lt"
//             | "le"
//             | "get"
//             | "set"
//             | "geti"
//             | "seti"
//             | "setfield"
//             | "closeslot"
//             | "resize"
//     )
//     && let Some(failure) = &mut self.threads.peer_failure
//     && failure.id == id
//     && self.debug_state.stack.len() == failure.unprotected + 1
// {
//     failure.unprotected += 1;
//     true
// } else {
//     false
// };
// END host_protection_step

// BEGIN protected_loader_capture
// // API-style native errors may leave a partial stack.
// // Only the unprotected activation publishes it.
// let capture = matches!(target, Value::Native(_) | Value::Function(_))
//     && self.threads.peer_failure.is_some()
//     && self.debug_state.require_base.is_none()
//     && protected_boundary(stack).is_none();
// #[cfg(feature = "c-host")]
// if capture {
//     self.threads.peer_failure.as_mut().unwrap().base_error_depth =
//         Some(self.depth + 1);
// }
// #[cfg(feature = "c-host")]
// let trace_nested = capture
//     && self.threads.yield_depth == Some(self.depth + 1)
//     && self.debug_state.failed.is_none()
//     && self.debug_state.retry_depth.is_none()
//     && (self.host_require_target(&target)
//         || matches!(target, Value::Native("math.min" | "math.max")));
// #[cfg(feature = "c-host")]
// if trace_nested {
//     // A loader or an ordering metamethod can throw from
//     // a nested Lua activation. Retain the innermost error
//     // or assert frame, respecting inner protected calls.
//     self.debug_state.require_base = Some(self.debug_state.stack.len());
//     self.debug_state.failed = Some(Vec::new());
//     self.debug_state.retry_depth = Some(self.native_depth);
// }
// END protected_loader_capture
