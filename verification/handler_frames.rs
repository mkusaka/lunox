//! Debugger view of ordinary xpcall frames, from capture through the
//! protection boundary. A frame projects the function, source position,
//! mutable binding identities and lexical name. None denotes a rendered
//! heap position without an inspectable activation.
use vstd::prelude::*;

verus! {
    const NATIVE_LIMIT: usize = 200;

    fn native_call_full(depth: usize, pending: usize) -> (full: bool)
        ensures full == (depth as int + pending as int + 1 >= 200),
    {
        // START RUST
        depth >= NATIVE_LIMIT - 1 || pending >= NATIVE_LIMIT - 1 - depth
        // END RUST
    }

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

    // Dispatch depth and a Lua target are separate admission conditions.
    spec fn library_heap_admitted(library: usize, protected: usize, active: bool) -> bool {
        library == protected || !active
    }

    fn enter_library_heap(active: &mut bool, library: usize, protected: usize) -> (saved: Option<bool>)
        ensures
            saved.is_some() == library_heap_admitted(library, protected, *old(active)),
            saved.is_some() ==> saved == Some(*old(active))
                && *final(active) == (*old(active) || library != 0),
            saved.is_none() ==> *final(active) == *old(active),
    {
        // START RUST
        let outer = *active;
        if library == protected || !outer {
            *active = outer || library != 0;
            Some(outer)
        } else {
            None
        }
        // END RUST
    }

    fn leave_library_heap<T>(active: &mut bool, saved: bool, outcome: T) -> (returned: T)
        ensures *final(active) == saved, returned == outcome,
    {
        // START RUST
        *active = saved;
        outcome
        // END RUST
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

    // The original loader starts at require. A fresh unprotected
    // lua_call starts its own segment, where the first helper can be Lua.
    spec fn loader_row(row: (bool, bool), offset: int, bridged: bool) -> bool {
        row.0 || ((offset > 0 || bridged) && row.1)
    }

    spec fn nested_peer_entry(
        rows: Seq<(bool, bool)>, base: Option<usize>, entry: Option<usize>,
        retry: bool, empty_trace: bool, owner: bool, deferred: bool,
    ) -> bool {
        let depth = rows.len() - 1;
        let start = if entry.is_some() { entry.unwrap() } else { base.unwrap() };
        &&& base.is_some() && depth > base.unwrap() + 1 && start < depth
        &&& retry && empty_trace && owner && !deferred
        &&& forall |i:int| start <= i < depth ==>
            loader_row(#[trigger] rows[i], i - start, entry.is_some())
    }

    fn enter_nested_peer(
        rows: &[(bool, bool)], base: Option<usize>, entry: Option<usize>,
        retry: bool, empty_trace: bool, owner: bool, deferred: bool, unprotected: &mut usize,
    ) -> (saved: Option<usize>)
        requires base.is_some() ==> base.unwrap() < usize::MAX,
        ensures
            saved.is_some() == nested_peer_entry(rows@, base, entry, retry, empty_trace, owner, deferred),
            saved.is_some() ==> saved.unwrap() == *old(unprotected) && *final(unprotected) == rows@.len() - 1,
            saved.is_none() ==> *final(unprotected) == *old(unprotected),
    {
        let depth = rows.len().saturating_sub(1);
        let Some(base_index) = base else { return None; };
        if depth <= base_index + 1 || !retry || !empty_trace || !owner || deferred {
            return None;
        }
        let start = entry.unwrap_or(base_index);
        if start >= depth {
            return None;
        }
        let mut i = start;
        while i < depth
            invariant
                start <= i <= depth, depth == rows@.len() - 1,
                start == if entry.is_some() { entry.unwrap() } else { base_index },
                base == Some(base_index), depth > base_index + 1, start < depth,
                retry, empty_trace, owner, !deferred,
                *unprotected == *old(unprotected),
                forall |j:int| start <= j < i ==> loader_row(#[trigger] rows@[j], j - start, entry.is_some()),
            decreases depth - i,
        {
            let row = rows[i];
            if !(row.0 || ((i > start || entry.is_some()) && row.1)) {
                assert(!loader_row(rows@[i as int], i - start, entry.is_some()));
                return None;
            }
            i += 1;
        }
        let previous = *unprotected;
        *unprotected = depth;
        Some(previous)
    }

    // A scoped plain lua_call permits a new segment. Other calls
    // leave this provision alone; a mismatched retry depth rejects
    // admission even when the segment consists entirely of Lua.
    fn scope_loader_entry(
        entry: &mut Option<usize>, plain_call: bool, depth: usize, after_call: Option<usize>,
    ) -> (inside: Option<usize>)
        ensures
            inside == if plain_call { Some(depth) } else { *old(entry) },
            *final(entry) == if plain_call { *old(entry) } else { after_call },
    {
        let previous = *entry;
        if plain_call {
            *entry = Some(depth);
        }
        let inside = *entry;
        *entry = after_call;
        if plain_call {
            *entry = previous;
        }
        inside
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
            rows@.len() == inner_len,
            0 <= boundary < rows@.len() - 1,
            !loader_row(rows@[boundary], boundary, false),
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
        let saved = enter_nested_peer(rows, Some(0), None, true, true, true, false, &mut depth);
        assert(!loader_row(rows@[boundary], boundary, false));
        assert(saved.is_none() && depth == unprotected);
        finish_host_failure(true, false, finalizing, true, inner_len, depth, resume_prefix,
            has_record, has_function, has_closers)
    }

    fn admit_require_bridge(
        plain_call: bool, calls_pcall_adapter: bool, require_active: bool, retry: bool,
        empty_trace: bool, owner: bool, at_unprotected_depth: bool, deferred: bool, lua_target: bool,
    ) -> (bridge: bool)
        ensures bridge == (plain_call && calls_pcall_adapter && require_active && retry
            && empty_trace && owner && at_unprotected_depth && !deferred && lua_target),
    {
        plain_call && calls_pcall_adapter && require_active && retry && empty_trace
            && owner && at_unprotected_depth && !deferred && lua_target
    }

    fn capture_implicit_leaf(
        entry: Option<usize>, stack_len: usize, retry: bool,
        trace_len: Option<usize>, saved_len: Option<usize>,
        failed: bool, pending_error: bool, owned_frame: bool, normal_close: bool,
        resetting: bool, owner: bool, deferred: bool,
    ) -> (capture: bool)
        ensures capture == (entry.is_some() && stack_len > entry.unwrap()
            && retry && trace_len.is_some() && saved_len == trace_len
            && failed && !pending_error && owned_frame && !normal_close
            && !resetting && owner && !deferred),
    {
        if let Some(base) = entry {
            stack_len > base && retry && trace_len.is_some() && saved_len == trace_len
                && failed && !pending_error && owned_frame && !normal_close
                && !resetting && owner && !deferred
        } else {
            false
        }
    }

    // run_proto saves the owned frame before debug_call appends its trace
    // row. Equal prefixes therefore remain aligned at the next unwind.
    proof fn aligned_bridge_capture(
        saved: Seq<u64>, trace: Seq<Option<Frame>>, frame: u64, row: Option<Frame>,
    )
        requires saved.len() == trace.len(),
        ensures
            saved.push(frame).len() == trace.push(row).len(),
            saved.push(frame).last() == frame, trace.push(row).last() == row,
            saved.push(frame).first() == if saved.len() == 0 { frame } else { saved.first() },
    {
        if saved.len() == 0 {
            assert(saved.push(frame)[0] == frame);
        } else {
            assert(saved.push(frame)[0] == saved[0]);
        }
    }

    // An implicit failure keeps its live leaf frame and has no promoted
    // close prefix. Explicit failures reserve their synthetic API
    // continuation only after the implicit branch has returned.
    fn capture_require_bridge(
        trace: &mut Option<Vec<Option<Frame>>>, previous: Option<Vec<Option<Frame>>>,
        bridge_call: bool, implicit_count: usize, failed_pair: bool, nested_throw: bool,
        peer: bool, deferred: bool, close_count: usize,
    ) -> (bridge: (Option<(usize, usize)>, bool))
        ensures
            bridge.0.is_some() == (bridge_call && (implicit_count > 0
                || (failed_pair && nested_throw && peer && !deferred && old(trace).is_some()))),
            bridge.1 == (bridge_call && implicit_count == 0 && failed_pair && nested_throw
                && peer && !deferred && old(trace).is_some()),
            bridge_call && implicit_count > 0 ==> bridge.0 == Some((implicit_count, 0)) && !bridge.1,
            bridge.1 ==> bridge.0 == Some(((*old(trace)).unwrap().len(), close_count)),
            bridge.0.is_some() ==> *final(trace) == *old(trace),
            bridge.0.is_none() ==> *final(trace) == previous,
    {
        if bridge_call && implicit_count > 0 {
            return (Some((implicit_count, 0)), false);
        }
        if bridge_call && failed_pair && nested_throw && peer && !deferred {
            if let Some(rows) = &*trace {
                return (Some((rows.len(), close_count)), true);
            }
        }
        *trace = previous;
        (None, false)
    }

    spec fn loader_trace(trace: Seq<Option<Frame>>, peer: bool, bridge: bool) -> Seq<Option<Frame>> {
        if peer && !bridge && trace.len() > 1 { trace.skip(1) } else { trace }
    }

    spec fn peer_tail(failures: Seq<Frame>, peer: bool, bridge: bool) -> Seq<Frame> {
        if peer && bridge && failures.len() > 0 { failures.drop_last() } else { failures }
    }

    // Normal peers remove the leading callee from the captured trace.
    // The bridge already captured both Lua rows and the C caller, so
    // it preserves the trace and removes the duplicate failed call.
    fn publish_loader(live:&mut Vec<Frame>,trace:&mut Vec<Option<Frame>>,
                      calls:&mut Vec<Frame>,overflow:bool,
                      failed:bool,pending:bool,resetting:bool,owner:bool,deferred:bool,
                      base_throw:bool,registers:bool,peer:bool,slots:bool,bridge:bool) -> (ok:bool)
        requires old(live).len()+old(trace).len()<=usize::MAX,
        ensures ({
            let rows = loader_trace(old(trace)@, peer, bridge);
            &&& ok == (failed && !resetting && owner
                && (peer
                    || (!deferred && ((pending && base_throw && old(trace).len()>1)
                        || (!pending && ((registers && old(trace).len()==2)
                            || (slots && old(trace).len()>1))))))
                && restorable(rows,overflow) && rows.len()>0)
            &&& ok ==> extension(old(live)@,rows,final(live)@)
            &&& ok && deferred ==> peer
            &&& ok && peer && old(trace).len()==1 ==> final(live).len()==old(live).len()+1
            &&& ok && peer && !bridge && old(trace).len()>1 ==>
                final(live).len()==old(live).len()+old(trace).len()-1
            &&& ok && peer && bridge ==> final(live).len()==old(live).len()+old(trace).len()
            &&& ok && !peer ==> final(live).len()>=old(live).len()+2
            &&& !ok ==> final(live)@==old(live)@
            &&& final(trace).len()==0
            &&& final(calls)@==peer_tail(old(calls)@,peer,bridge)
        }),
    {
        let base=live.len();
        let direct=(registers && !pending && trace.len()==2)
            || (!pending && slots && trace.len()>1);
        let thrown=pending && base_throw && trace.len()>1;
        if peer && bridge {
            calls.pop();
        } else if peer && trace.len()>1 {
            trace.remove(0);
        }
        assert(trace@ == loader_trace(old(trace)@, peer, bridge));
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
            extension(before,loader_trace(trace,true,false),parent),
            trace.len()>0, failures.len()>0,
            0<=level<failures.len()+loader_trace(trace,true,false).len(),
        ensures ({
            let rows=loader_trace(trace,true,false);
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
            assert(Some(parent[index])==loader_trace(trace,true,false)[level-failures.len()]);
        }
    }

    proof fn restored_bridge(
        before: Seq<Frame>, trace: Seq<Option<Frame>>, parent: Seq<Frame>,
        failures: Seq<Frame>, level: int,
    )
        requires
            extension(before, trace, parent), failures.len() > 0,
            0 <= level < failures.len() - 1 + trace.len(),
        ensures ({
            let tail = peer_tail(failures, true, true);
            let after = parent + Seq::new(tail.len(), |i:int| tail[tail.len() - 1 - i]);
            let position = after.len() - 1 - level;
            &&& after.len() == before.len() + trace.len() + failures.len() - 1
            &&& after.take(before.len() as int) == before
            &&& level < tail.len() ==> after[position] == failures[level]
            &&& level >= tail.len() ==> Some(after[position]) == trace[level - tail.len()]
        }),
    {
        let tail = peer_tail(failures, true, true);
        let frames = Seq::new(tail.len(), |i:int| tail[tail.len() - 1 - i]);
        let after = parent + frames;
        let position = after.len() - 1 - level;
        assert(after.take(before.len() as int) =~= before) by {
            assert forall |i:int| 0 <= i < before.len() implies #[trigger] after[i] == before[i] by {
                assert(after[i] == parent[i]);
            }
        }
        if level < tail.len() {
            assert(after[position] == frames[position - parent.len()]);
            assert(tail[level] == failures[level]);
        } else {
            assert(after[position] == parent[position]);
            assert(Some(parent[position]) == trace[level - tail.len()]);
        }
    }

    fn bridge_parent_level(
        level: usize, inner: Option<usize>, top_is_lua: bool,
    ) -> (parent: Option<usize>)
        ensures
            inner.is_none() || top_is_lua ==> parent == Some(level),
            inner.is_some() && !top_is_lua ==> (
                parent.is_some() == (inner.unwrap() <= level && level - inner.unwrap() + 1 <= usize::MAX)
                && (parent.is_some() ==> parent.unwrap() == level - inner.unwrap() + 1)
            ),
    {
        if let Some(inner) = inner {
            if top_is_lua { Some(level) } else { level.checked_sub(inner)?.checked_add(1) }
        } else {
            Some(level)
        }
    }

    // finish_close drains the first count captured markers, feeds them
    // to unwind in reverse input order, and leaves the other markers
    // for the ordinary boundary walk around the C caller.
    proof fn bridge_closer_order(markers: Seq<int>, count: nat, step: int)
        requires count <= markers.len(), 0 <= step < count,
        ensures ({
            let prefix = markers.take(count as int);
            let remaining = markers.skip(count as int);
            let unwind_input = Seq::new(count, |i:int| prefix[count - 1 - i]);
            &&& prefix + remaining == markers
            &&& unwind_input[count - 1 - step] == markers[step]
            &&& remaining.len() == markers.len() - count
        }),
    {
        let prefix = markers.take(count as int);
        let remaining = markers.skip(count as int);
        assert(prefix + remaining =~= markers);
        let unwind_input = Seq::new(count, |i:int| prefix[count - 1 - i]);
        assert(unwind_input[count - 1 - step] == prefix[step]);
        assert(prefix[step] == markers[step]);
    }

    enum BridgeActivation {
        Lua(u64),
        Api(u64),
    }

    struct BridgeOwner {
        synthetic: Option<u64>,
        leaves: Vec<u64>,
    }

    spec fn exclusive_bridge(owner: &BridgeOwner) -> bool {
        owner.synthetic.is_none() || owner.leaves@.len() == 0
    }

    // Implicit captures append to the saved Lua frames. Only the first
    // frame carries the exposed-error slot. The explicit branch can only
    // create its synthetic continuation while the Lua collection is empty.
    fn capture_bridge_owner(owner: &mut BridgeOwner, implicit: bool, token: u64)
        -> (expose_error: bool)
        requires
            old(owner).synthetic.is_none(),
            implicit ==> old(owner).leaves@.len() < usize::MAX,
            !implicit ==> old(owner).leaves@.len() == 0,
        ensures
            exclusive_bridge(final(owner)),
            expose_error == (implicit && old(owner).leaves@.len() == 0),
            final(owner).leaves@ == if implicit {
                old(owner).leaves@.push(token)
            } else {
                old(owner).leaves@
            },
            final(owner).synthetic == if implicit { None } else { Some(token) },
    {
        if implicit {
            let expose_error = owner.leaves.is_empty();
            owner.leaves.push(token);
            expose_error
        } else {
            owner.synthetic = Some(token);
            false
        }
    }

    spec fn reversed_peer_frames(calls: Seq<u64>) -> Seq<BridgeActivation> {
        Seq::new(calls.len(), |i:int| BridgeActivation::Api(calls[calls.len() - 1 - i]))
    }

    spec fn reversed_lua_frames(leaves: Seq<u64>) -> Seq<BridgeActivation> {
        Seq::new(leaves.len(), |i:int| BridgeActivation::Lua(leaves[leaves.len() - 1 - i]))
    }

    spec fn bridge_top(owner: &BridgeOwner) -> Seq<BridgeActivation> {
        if owner.synthetic.is_some() {
            seq![BridgeActivation::Api(owner.synthetic.unwrap())]
        } else {
            reversed_lua_frames(owner.leaves@)
        }
    }

    // The two captured groups are innermost first. Reverse each when
    // pushing so popping sees the Lua group first, followed by C and
    // surrounding frames. Taking the Vec removes its old owner.
    fn attach_bridge(
        stack: &mut Vec<BridgeActivation>, calls: &[u64], owner: &mut BridgeOwner,
    )
        requires
            exclusive_bridge(old(owner)),
            old(stack)@.len() + calls@.len() + bridge_top(old(owner)).len() <= usize::MAX,
        ensures
            final(stack)@ == old(stack)@ + reversed_peer_frames(calls@) + bridge_top(old(owner)),
            final(owner).synthetic.is_none(), final(owner).leaves@.len() == 0,
    {
        let ghost outer = stack@;
        let mut i = calls.len();
        while i > 0
            invariant
                i <= calls@.len(),
                *owner == *old(owner),
                stack@.len() == outer.len() + calls@.len() - i,
                outer.len() + calls@.len() + bridge_top(old(owner)).len() <= usize::MAX,
                forall |j:int| 0 <= j < stack@.len() ==> {
                    let row = #[trigger] stack@[j];
                    if j < outer.len() { row == outer[j] }
                    else { row == BridgeActivation::Api(calls@[calls@.len() + outer.len() - 1 - j]) }
                },
            decreases i,
        {
            i -= 1;
            stack.push(BridgeActivation::Api(calls[i]));
        }
        assert(stack@ =~= outer + reversed_peer_frames(calls@)) by {
            assert forall |j:int| 0 <= j < stack@.len() implies
                #[trigger] stack@[j] == (outer + reversed_peer_frames(calls@))[j] by {
                if j >= outer.len() {
                    assert((outer + reversed_peer_frames(calls@))[j] ==
                        reversed_peer_frames(calls@)[j - outer.len()]);
                }
            }
        }
        if let Some(api) = owner.synthetic.take() {
            assert(owner.leaves@.len() == 0);
            stack.push(BridgeActivation::Api(api));
            assert(stack@ =~= outer + reversed_peer_frames(calls@) + bridge_top(old(owner)));
        } else {
            let mut leaves = Vec::new();
            std::mem::swap(&mut leaves, &mut owner.leaves);
            let ghost saved = leaves@;
            let ghost base = stack@;
            let count = leaves.len();
            while leaves.len() > 0
                invariant
                    count == saved.len(), leaves@ == saved.take(leaves@.len() as int),
                    leaves@.len() <= count, stack@.len() + leaves@.len() == base.len() + count,
                    base.len() + count <= usize::MAX,
                    forall |j:int| 0 <= j < stack@.len() ==> {
                        let row = #[trigger] stack@[j];
                        if j < base.len() { row == base[j] }
                        else { row == BridgeActivation::Lua(saved[base.len() + count - 1 - j]) }
                    },
                decreases leaves.len(),
            {
                let ghost last = leaves@.len() - 1;
                let leaf = leaves.pop().unwrap();
                assert(leaf == saved[last]);
                assert(leaves@ =~= saved.take(last));
                stack.push(BridgeActivation::Lua(leaf));
            }
            assert(stack@ =~= base + reversed_lua_frames(saved)) by {
                assert forall |j:int| 0 <= j < stack@.len() implies
                    #[trigger] stack@[j] == (base + reversed_lua_frames(saved))[j] by {
                    if j >= base.len() {
                        assert((base + reversed_lua_frames(saved))[j] ==
                            reversed_lua_frames(saved)[j - base.len()]);
                    }
                }
            }
        }
    }

    // An exposed leaf register row cannot be replaced by the ordinary
    // innermost C row or by a pre-existing outer Lua activation.
    fn choose_implicit_row(
        has_leaf: bool, has_caller: bool, resetting: bool,
        pending_error: bool, outer_lua_failure: bool,
    ) -> (choices: (bool, bool, bool))
        ensures
            choices.0 == (has_leaf && has_caller),
            choices.1 == (!has_leaf && !resetting && has_caller),
            choices.2 == (!choices.1 && !has_leaf && !resetting && !pending_error && outer_lua_failure),
            choices.0 ==> !choices.1 && !choices.2,
    {
        let leaf = has_leaf && has_caller;
        let native = !has_leaf && !resetting && has_caller;
        let lua = !native && !has_leaf && !resetting && !pending_error && outer_lua_failure;
        (leaf, native, lua)
    }

    // The forwarded diagnostic comes out of the C caller. Lua's
    // visible failure row appends it after the registers and optional label.
    fn expose_implicit_row(
        registers: &[u64], caller: &mut Vec<u64>, label: Option<u64>,
    ) -> (row: Vec<u64>)
        requires
            registers@.len() + (if old(caller)@.len() == 0 { 0int }
                else if label.is_some() { 2int } else { 1int }) <= usize::MAX,
        ensures
            old(caller)@.len() == 0 ==> final(caller)@ == old(caller)@ && row@ == registers@,
            old(caller)@.len() > 0 ==> ({
                let prefix = if label.is_some() { registers@.push(label.unwrap()) } else { registers@ };
                &&& final(caller)@ == old(caller)@.drop_last()
                &&& row@ == prefix.push(old(caller)@.last())
                &&& label.is_some() ==> row@[registers@.len() as int] == label.unwrap()
                    && row@.len() == registers@.len() + 2
            }),
    {
        let error = caller.pop();
        let mut row = Vec::new();
        let mut i = 0;
        while i < registers.len()
            invariant i <= registers@.len(), row@ == registers@.take(i as int),
            decreases registers.len() - i,
        {
            row.push(registers[i]);
            assert(row@ =~= registers@.take(i as int + 1));
            i += 1;
        }
        assert(row@ =~= registers@);
        if let Some(diagnostic) = error {
            if let Some(label) = label {
                row.push(label);
            }
            row.push(diagnostic);
        }
        row
    }

    // An existing register carries its cell identity. Materialized
    // spill entries carry only their value, in newly created cells.
    type CallSlot = (Option<u64>, u64);

    spec fn expanded_call_slots(
        registers: Seq<CallSlot>, buffer: Seq<u64>, prefix: usize,
        holes: usize, extent: usize, nil: u64,
    ) -> Seq<CallSlot> {
        registers + Seq::new(extent as nat, |i:int| {
            let index = prefix + i - holes;
            (None, if i < holes || index >= buffer.len() { nil } else { buffer[index] })
        })
    }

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
        let start = callee + 1;
        if arity == 0 {
            top.take()
        } else {
            start.checked_add(arity - 1)
        }
    }

    // Apply the failure branch's materialize_spill and truncate. The
    // prefix consists of the same fixed cells, not cloned values.
    fn capture_failed_arguments(
        registers: &mut Vec<CallSlot>, buffer: &[u64], prefix: usize,
        holes: usize, extent: usize, nil: u64,
        top: &mut Option<usize>, callee: usize, arity: usize,
    ) -> (end: Option<usize>)
        requires
            callee < old(registers)@.len(), prefix <= buffer@.len(),
            extent == 0 || holes + buffer@.len() - prefix <= extent,
            old(registers)@.len() + extent <= usize::MAX,
        ensures
            arity == 0 ==> end == *old(top) && final(top).is_none(),
            arity != 0 ==> *final(top) == *old(top)
                && end.is_some() == (callee + arity <= usize::MAX)
                && (end.is_some() ==> end.unwrap() == callee + arity),
            end.is_none() ==> final(registers)@ == old(registers)@,
            end.is_some() ==> ({
                let full = expanded_call_slots(old(registers)@, buffer@, prefix, holes, extent, nil);
                let bound = if end.unwrap() <= full.len() { end.unwrap() as int } else { full.len() as int };
                &&& final(registers)@ == full.take(bound)
                &&& end.unwrap() <= full.len() ==> final(registers)@.len() == end.unwrap()
                &&& forall |i:int| 0 <= i < final(registers)@.len() && i < old(registers)@.len()
                    ==> #[trigger] final(registers)@[i] == old(registers)@[i]
            }),
    {
        let Some(end) = failed_call_end(top, callee, arity) else {
            return None;
        };
        let ghost full = expanded_call_slots(registers@, buffer@, prefix, holes, extent, nil);
        let base = registers.len();
        let mut i = 0;
        while i < extent
            invariant
                i <= extent, base == old(registers)@.len(), base + extent <= usize::MAX,
                prefix <= buffer@.len(),
                full == expanded_call_slots(old(registers)@, buffer@, prefix, holes, extent, nil),
                registers@ == full.take(base + i),
            decreases extent - i,
        {
            let value = if i < holes {
                nil
            } else {
                let offset = i - holes;
                if offset < buffer.len() - prefix { buffer[prefix + offset] } else { nil }
            };
            let ghost prior = registers@;
            registers.push((None, value));
            assert(full[base + i] == (None, value));
            assert(registers@ == prior.push(full[base + i]));
            assert(registers@ =~= full.take(base + i + 1));
            i += 1;
        }
        assert(registers@ =~= full);
        registers.truncate(end);
        assert forall |i:int| 0 <= i < registers@.len() && i < old(registers)@.len()
            implies #[trigger] registers@[i] == old(registers)@[i] by {
            assert(registers@[i] == full[i]);
        }
        Some(end)
    }

    spec fn failure_values(slots: Seq<CallSlot>) -> Seq<u64> {
        Seq::new(slots.len(), |i:int| slots[i].1)
    }

    // operand_label uses the callee register for CALL and TAILCALL.
    // Its formatted token is eligible only for a byte diagnostic whose
    // message ends in that exact rendered label.
    fn callable_failure_row(
        slots: &[CallSlot], forwarded: &mut Vec<u64>, label: Option<u64>, matching_suffix: bool,
    ) -> (row: Vec<u64>)
        requires slots@.len() + 2 <= usize::MAX,
        ensures ({
            let values = failure_values(slots@);
            let show = matching_suffix && label.is_some() && old(forwarded)@.len() > 0;
            &&& old(forwarded)@.len() == 0 ==> row@ == values && final(forwarded)@ == old(forwarded)@
            &&& old(forwarded)@.len() > 0 ==> final(forwarded)@ == old(forwarded)@.drop_last()
                && row@ == (if show { values.push(label.unwrap()) } else { values })
                    .push(old(forwarded)@.last())
        }),
    {
        let mut values = Vec::new();
        let mut i = 0;
        while i < slots.len()
            invariant i <= slots@.len(), values@ == failure_values(slots@).take(i as int),
            decreases slots.len() - i,
        {
            values.push(slots[i].1);
            assert(values@ =~= failure_values(slots@).take(i as int + 1));
            i += 1;
        }
        assert(values@ =~= failure_values(slots@));
        expose_implicit_row(values.as_slice(), forwarded, if matching_suffix { label } else { None })
    }

    // Compose the argument-top failure branch with the visible row.
    // Valid frames guarantee an end inside the materialized extent.
    fn exposed_failed_call(
        registers: &mut Vec<CallSlot>, buffer: &[u64], prefix: usize, holes: usize,
        extent: usize, nil: u64, top: &mut Option<usize>, callee: usize, arity: usize,
        forwarded: &mut Vec<u64>, label: Option<u64>, matching_suffix: bool,
    ) -> (row: Vec<u64>)
        requires
            callee < old(registers)@.len(), prefix <= buffer@.len(),
            extent == 0 || holes + buffer@.len() - prefix <= extent,
            old(registers)@.len() + extent + 2 <= usize::MAX,
            arity == 0 ==> old(top).is_some() && callee < (*old(top)).unwrap()
                <= old(registers)@.len() + extent,
            arity != 0 ==> callee + arity <= old(registers)@.len() + extent,
        ensures ({
            let end = if arity == 0 { (*old(top)).unwrap() as int } else { callee + arity };
            let slots = expanded_call_slots(old(registers)@, buffer@, prefix, holes, extent, nil).take(end);
            let values = failure_values(slots);
            let show = matching_suffix && label.is_some() && old(forwarded)@.len() > 0;
            &&& final(registers)@ == slots
            &&& final(registers)@.len() == end
            &&& final(registers)@[callee as int] == old(registers)@[callee as int]
            &&& old(forwarded)@.len() == 0 ==> row@ == values
            &&& old(forwarded)@.len() > 0 ==> ({
                &&& row@ == (if show { values.push(label.unwrap()) } else { values })
                    .push(old(forwarded)@.last())
                &&& show ==> row@[end] == label.unwrap() && row@[end + 1] == old(forwarded)@.last()
                &&& !show ==> row@[end] == old(forwarded)@.last()
            })
        }),
    {
        capture_failed_arguments(registers, buffer, prefix, holes, extent, nil, top, callee, arity);
        callable_failure_row(registers.as_slice(), forwarded, label, matching_suffix)
    }

    #[derive(Clone, Copy, PartialEq, Eq, Structural)]
    struct ParkedLua {
        id: u64,
        mark: Option<usize>,
        exposed: bool,
    }

    spec fn parked(frame: ParkedLua, expose: bool) -> ParkedLua {
        ParkedLua { id: frame.id, mark: None, exposed: frame.exposed || expose }
    }

    // A root lane is one append-only Roots component. Restoring a mark
    // truncates that lane; the same argument applies to every component.
    fn park_heap_bridge(
        source: &mut Vec<ParkedLua>, saved: &mut Vec<ParkedLua>, root: &mut usize,
        floor: usize,
    )
        requires
            *old(root) >= floor,
            old(source)@.len() + old(saved)@.len() <= usize::MAX,
            forall |i:int| 0 <= i < old(source)@.len() ==>
                #[trigger] old(source)@[i].mark.is_some() ==>
                old(source)@[i].mark.unwrap() >= floor,
        ensures
            final(source)@.len() == 0,
            final(saved)@.len() == old(saved)@.len() + old(source)@.len(),
            forall |i:int| 0 <= i < final(saved)@.len() ==>
                #[trigger] final(saved)@[i] == if i < old(saved)@.len() { old(saved)@[i] } else {
                    parked(old(source)@[final(saved)@.len() - 1 - i], i == 0)
                },
            floor <= *final(root) <= *old(root),
            forall |i:int| 0 <= i < old(source)@.len() ==>
                #[trigger] old(source)@[i].mark.is_some() ==>
                *final(root) <= old(source)@[i].mark.unwrap(),
    {
        let ghost initial = source@;
        let ghost prefix = saved@;
        while source.len() > 0
            invariant
                source@ == initial.take(source@.len() as int),
                source@.len() <= initial.len(),
                saved@.len() + source@.len() == prefix.len() + initial.len(),
                prefix.len() + initial.len() <= usize::MAX,
                forall |i:int| 0 <= i < saved@.len() ==>
                    #[trigger] saved@[i] == if i < prefix.len() { prefix[i] } else {
                        parked(initial[prefix.len() + initial.len() - 1 - i], i == 0)
                    },
                floor <= *root <= *old(root),
                forall |i:int| 0 <= i < initial.len() ==> #[trigger] initial[i].mark.is_some()
                    ==> initial[i].mark.unwrap() >= floor,
                forall |i:int| source@.len() <= i < initial.len() ==>
                    #[trigger] initial[i].mark.is_some() ==> *root <= initial[i].mark.unwrap(),
            decreases source@.len(),
        {
            let mut frame = source.pop().unwrap();
            assert(frame == initial[source@.len() as int]);
            if let Some(mark) = frame.mark.take() {
                *root = (*root).min(mark);
            }
            if saved.is_empty() {
                frame.exposed = true;
            }
            saved.push(frame);
        }
    }

    spec fn reversed_slots(slots: Seq<u64>) -> Seq<u64> {
        Seq::new(slots.len(), |i:int| slots[slots.len() - 1 - i])
    }

    spec fn explicit_heap_slots(stack: Seq<Seq<u64>>) -> Seq<u64>
        decreases stack.len(),
    {
        if stack.len() == 0 {
            Seq::empty()
        } else {
            reversed_slots(stack.last()) + explicit_heap_slots(stack.drop_last())
        }
    }

    // The explicit error row is already represented independently.
    // Reverse the heap walk, then reverse each local registration list.
    // An ineligible capture leaves both the resource owner and order intact.
    fn explicit_heap_closers(
        stack: &mut Vec<Vec<u64>>, pending: &mut Vec<u64>, eligible: bool,
        Ghost(before): Ghost<Seq<Seq<u64>>>,
    )
        requires
            before.len() == old(stack)@.len(),
            forall |i:int| 0 <= i < before.len() ==> #[trigger] old(stack)@[i]@ == before[i],
            old(pending)@.len() + explicit_heap_slots(before).len() <= usize::MAX,
        ensures
            final(stack)@.len() == before.len(),
            if eligible {
                &&& final(pending)@ == old(pending)@ + explicit_heap_slots(before)
                &&& forall |i:int| 0 <= i < before.len() ==> #[trigger] final(stack)@[i]@.len() == 0
            } else {
                &&& final(pending)@ == old(pending)@
                &&& final(stack)@ == old(stack)@
            },
    {
        if !eligible {
            return;
        }
        let ghost prefix = pending@;
        let mut i = stack.len();
        assert(before.take(i as int) =~= before);
        while i > 0
            invariant
                stack@.len() == before.len(), i <= before.len(),
                forall |j:int| 0 <= j < before.len() ==> #[trigger] stack@[j]@ ==
                    if j < i { before[j] } else { Seq::empty() },
                pending@ + explicit_heap_slots(before.take(i as int)) ==
                    prefix + explicit_heap_slots(before),
                prefix.len() + explicit_heap_slots(before).len() <= usize::MAX,
            decreases i,
        {
            let ghost prev = pending@;
            proof {
                assert(before.take(i as int).last() == before[i - 1]);
                assert(before.take(i as int).drop_last() =~= before.take(i - 1));
            }
            i -= 1;
            let mut count = stack[i].len();
            while count > 0
                invariant
                    stack@.len() == before.len(), i < before.len(),
                    forall |j:int| 0 <= j < before.len() ==> #[trigger] stack@[j]@ ==
                        if j <= i { before[j] } else { Seq::empty() },
                    count <= before[i as int].len(),
                    pending@ == prev + reversed_slots(before[i as int]).take(before[i as int].len() - count),
                    prev + reversed_slots(before[i as int]) + explicit_heap_slots(before.take(i as int)) ==
                        prefix + explicit_heap_slots(before),
                    prefix.len() + explicit_heap_slots(before).len() <= usize::MAX,
                decreases count,
            {
                count -= 1;
                pending.push(stack[i][count]);
                assert(reversed_slots(before[i as int]).take(before[i as int].len() - count) =~=
                    reversed_slots(before[i as int]).take(before[i as int].len() - count - 1)
                        .push(before[i as int][count as int]));
            }
            assert(reversed_slots(before[i as int]).take(before[i as int].len() as int) =~= reversed_slots(before[i as int]));
            stack.set(i, Vec::new());
        }
    }

    // At reset the explicit prefix is fed to unwind in reverse; pop
    // order is the original prefix followed by ordinary close processing.
    proof fn explicit_heap_reset_order(
        earlier: Seq<u64>, heap: Seq<Seq<u64>>, later: Seq<u64>, step: int,
    )
        requires 0 <= step < earlier.len() + explicit_heap_slots(heap).len(),
        ensures ({
            let captured = earlier + explicit_heap_slots(heap);
            let pending = captured + later;
            let unwind_input = reversed_slots(pending.take(captured.len() as int));
            &&& pending.skip(captured.len() as int) == later
            &&& unwind_input[unwind_input.len() - 1 - step]
                == if step < earlier.len() { earlier[step] }
                   else { explicit_heap_slots(heap)[step - earlier.len()] }
        }),
    {
        let captured = earlier + explicit_heap_slots(heap);
        let pending = captured + later;
        assert(pending.take(captured.len() as int) =~= captured);
        assert(pending.skip(captured.len() as int) =~= later);
    }

    // The reset walk and reverse debugger lookup share this ordering.
    // For an implicit bridge the debugger's C lookup uses the same
    // level unchanged: Lua indices cannot select a C continuation.
    proof fn implicit_bridge_close_order(
        outer: Seq<BridgeActivation>, calls: Seq<u64>, leaves: Seq<u64>, step: int,
    )
        requires leaves.len() > 0, 0 <= step < leaves.len() + calls.len() + outer.len(),
        ensures ({
            let stack = outer + reversed_peer_frames(calls) + reversed_lua_frames(leaves);
            let position = stack.len() - 1 - step;
            &&& 0 <= position < stack.len()
            &&& step < leaves.len() ==> stack[position] == BridgeActivation::Lua(leaves[step])
            &&& leaves.len() <= step < leaves.len() + calls.len() ==>
                stack[position] == BridgeActivation::Api(calls[step - leaves.len()])
            &&& leaves.len() + calls.len() <= step ==> stack[position] == outer[position]
        }),
    {
        let peers = reversed_peer_frames(calls);
        let lua = reversed_lua_frames(leaves);
        let below = outer + peers;
        let stack = below + lua;
        let position = stack.len() - 1 - step;
        if step < leaves.len() {
            assert(stack[position] == lua[position - below.len()]);
        } else {
            assert(stack[position] == below[position]);
            if step < leaves.len() + calls.len() {
                assert(below[position] == peers[position - outer.len()]);
            }
        }
    }

    // Model the fallback reverse lookup after the parked-boundary
    // search finds no frame. A Lua activation cannot be mistaken for
    // an API row, and levels beyond it keep their original index.
    fn implicit_parent_lookup(
        stack: &[BridgeActivation], level: usize, leaf_count: usize,
        failed: bool, direct: bool,
        Ghost(outer): Ghost<Seq<BridgeActivation>>,
        Ghost(calls): Ghost<Seq<u64>>,
        Ghost(leaves): Ghost<Seq<u64>>,
    ) -> (parent: Option<u64>)
        requires
            leaves.len() > 0, leaf_count == leaves.len(),
            stack@ == outer + reversed_peer_frames(calls) + reversed_lua_frames(leaves),
        ensures
            level < leaf_count ==> parent.is_none(),
            leaf_count <= level < leaf_count + calls.len() ==>
                parent == if failed && direct { Some(calls[level - leaf_count]) } else { None },
    {
        if level == 0 || !failed || !direct {
            return None;
        }
        let translated = bridge_parent_level(level, Some(leaf_count), true).unwrap();
        if translated >= stack.len() {
            return None;
        }
        let position = stack.len() - 1 - translated;
        proof {
            implicit_bridge_close_order(outer, calls, leaves, level as int);
        }
        match stack[position] {
            BridgeActivation::Api(id) => Some(id),
            BridgeActivation::Lua(_) => None,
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
//     if peer && self.debug_state.require_bridge.is_some() {
//         // The full trace already contains the failed C caller.
//         if let Some(frame) = &mut self.threads.peer_failure {
//             frame.failed_calls.clear();
//         }
//     } else if peer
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

// BEGIN native_subcall_transfer
// fn native_subcall_transfer(
//     &mut self,
//     target: Value,
//     args: Values,
//     transfer: bool,
// ) -> Result<Values> {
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
//     let result = self.invoke_named_with_transfer(target, args, None, transfer);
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
//             if self.debug_state.require_bridge.is_none() {
//                 trace.clear();
//             }
//             failure.require_peer = true;
//         }
//     }
//     result
// }
// END native_subcall_transfer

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
//             self.host_forget_frames();
//             self.host_quota_error()?;
//         }
//     }
//     s.values = args;
//     s.registry = Table(self.registry);
//     s.upvalues = self.callback_slots[&id].clone();
//     let [levels, peak] = self.host_call_levels();
//     let mut entry = [0; 24];
//     for (field, value) in
//         entry
//             .as_chunks_mut::<8>()
//             .0
//             .iter_mut()
//             .zip([self.threads.current, levels, peak])
//     {
//         field.copy_from_slice(&(value as i64).to_le_bytes());
//     }
//     send(Reply::Call, handle, &entry)?;
//     // An unprotected lua_call starts a fresh Lua segment. Only
//     // inspect helpers above that C caller; a pcall changes retry depth.
//     let depth = self.debug_state.stack.len().saturating_sub(1);
//     #[cfg(target_os = "linux")]
//     let entry = self.debug_state.bridge_entry;
//     #[cfg(not(target_os = "linux"))]
//     let entry = self.debug_state.require_base;
//     let saved = if !self.debug_state.stack.is_empty()
//         && let Some(base) = self.debug_state.require_base
//         && depth > base + 1
//         && self.debug_state.retry_depth == Some(self.native_depth)
//         && self.debug_state.failed.as_ref().is_some_and(Vec::is_empty)
//         && let start = entry.unwrap_or(base)
//         && start < depth
//         && self.debug_state.stack[start..depth]
//             .iter()
//             .enumerate()
//             .all(|(i, f)| {
//                 self.host_require_target(f)
//                     || ((i > 0 || entry.is_some())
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
//     // Each request now traces the current row, including any edits.
//     self.roots.restore(caller);
//     self.roots.value(&Function(id));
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
//         // Publish only after this callback committed its own row.
//         // A transport error can bypass this finish entirely.
//         #[cfg(target_os = "linux")]
//         if !resetting
//             && failure.unprotected != failure.resume_prefix
//             && self.debug_state.require_bridge.is_some()
//         {
//             self.debug_state
//                 .loader_callers
//                 .push(super::debug::LoaderCaller {
//                     debug_index: failure.unprotected,
//                     api_index: failure.deferred.len() - 1,
//                     close_prefix: self.debug_state.require_closers.len(),
//                 });
//         }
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

// BEGIN require_bridge_dispatch
// #[cfg(target_os = "linux")]
// let bridge = op == "call"
//     && f == "pcall"
//     && self.debug_state.require_base.is_some()
//     && self.debug_state.retry_depth == Some(self.native_depth)
//     && self.debug_state.failed.as_ref().is_some_and(Vec::is_empty)
//     && self.threads.peer_failure.as_ref().is_some_and(|frame| {
//         frame.id == self.threads.current
//             && frame.unprotected == self.debug_state.stack.len()
//             && frame.deferred.is_empty()
//     })
//     && matches!(args.first(), Some(Function(id)) if self.byte_functions.contains_key(id)
//         || self.functions.get(*id).is_some_and(Option::is_some));
// #[cfg(not(target_os = "linux"))]
// let bridge = false;
// // The prefix is the caller's only visible part of this request.
// // Select the handler by its absolute slot, even if two slots
// // initially hold the same function.
// let call = |vm: &mut Self, slots: Option<&super::locals::Bindings>| {
//     if bridge {
//         return vm.native_protected("call", args, None, None);
//     }
//     let slot = handler_index.and_then(|i| slots?.get(i).map(|(_, slot)| slot.clone()));
//     if slot.is_some() {
//         vm.native_protected(f, args, None, slot)
//     } else {
//         vm.native(f, args)
//     }
// };
// let result = if s.values.is_empty() {
//     // All request operands have moved into the protected call.
//     self.roots.clear_host_stack(s);
//     call(self, None)
// } else {
//     self.with_host_slot_view(s, call)
// };
// END require_bridge_dispatch

// BEGIN require_bridge_capture
// self.native_depth -= 1;
// #[cfg(all(feature = "c-host", target_os = "linux"))]
// if name == "call" {
//     self.debug_state.retry_depth = Some(self.native_depth);
//     self.debug_state.bridge_entry = previous_bridge;
//     if self.debug_state.require_bridge.is_some()
//         && matches!(&result, Ok(values) if matches!(values.first(), Some(Value::Bool(false))))
//     {
//         return result;
//     }
//     if let Some(failure) = &self.threads.peer_failure
//         && !failure.bridge_frames.is_empty()
//     {
//         // The saved register frames own their guards and locals.
//         self.debug_state.require_bridge = Some((failure.bridge_frames.len(), 0));
//         return result;
//     }
//     if let Ok(values) = &result
//         && let [Value::Bool(false), error] = values.as_slice()
//         && self.debug_state.nested_base_throw()
//         && let Some(trace) = &self.debug_state.failed
//         && let Some(failure) = &mut self.threads.peer_failure
//         && failure.deferred.is_empty()
//     {
//         let mut slots: Values =
//             self.debug_state.require_prefix.take().into_iter().collect();
//         slots.push(error.clone());
//         let api = test_stack::ApiStack::new(&[], slots)?;
//         failure
//             .deferred
//             .push(test_api::ApiContinuation::peer(api, vec![], None));
//         self.debug_state.require_bridge =
//             Some((trace.len(), self.debug_state.require_closers.len()));
//         return result;
//     }
// }
// END require_bridge_capture

// BEGIN require_bridge_close
// #[cfg(all(feature = "c-host", target_os = "linux"))]
// let initial_prefix = markers.len();
// #[cfg(all(feature = "c-host", target_os = "linux"))]
// if let Some((_, count)) = self.debug_state.require_bridge.take() {
//     // The nested Lua scope sits above the C caller's own slots.
//     let inner = markers.drain(..count).rev().collect();
//     outcome = self.unwind(inner, outcome);
// }
// #[cfg(all(feature = "c-host", target_os = "linux"))]
// let mut callers = std::mem::take(&mut self.debug_state.loader_callers)
//     .into_iter()
//     .peekable();
// #[cfg(all(feature = "c-host", target_os = "linux"))]
// let mut api_index = 0;
// END require_bridge_close

// BEGIN require_bridge_level
// // Lua helpers can separate two failed C callbacks.
// // Their debug levels do not count C records alone.
// #[cfg(target_os = "linux")]
// if failed
//     && let Some(debug) = self.debug.get(&id)
//     && debug.loader_callers.len() > 1
// {
//     let row = debug
//         .loader_callers
//         .iter()
//         .find(|row| row.debug_index.checked_add(1) == Some(target))?;
//     return stack
//         .iter_mut()
//         .rev()
//         .filter_map(|activation| match activation {
//             Activation::Api(frame) if frame.direct => Some(frame.peer_values()),
//             _ => None,
//         })
//         .nth(row.api_index);
// }
// let level = if let Some((inner, _)) =
//     self.debug.get(&id).and_then(|debug| debug.require_bridge)
// {
//     if matches!(stack.last(), Some(Activation::Lua(_))) {
//         level
//     } else {
//         level.checked_sub(inner)?.checked_add(1)?
//     }
// } else {
//     level
// };
// END require_bridge_level

// BEGIN bridge_entry
// pub(super) fn bridge_entry(&self) -> bool {
//     #[cfg(target_os = "linux")]
//     if let Some(base) = self.debug_state.bridge_entry {
//         return self.debug_state.stack.len() > base
//             && self.debug_state.retry_depth == Some(self.native_depth)
//             && self.debug_state.failed.as_ref().is_some_and(|trace| {
//                 self.threads
//                     .peer_failure
//                     .as_ref()
//                     .is_some_and(|failure| failure.bridge_frames.len() == trace.len())
//             });
//     }
//     false
// }
// END bridge_entry

// BEGIN bridge_error_slots
// pub(super) fn bridge_error_slots(&self, error: Option<&Value>) -> Values {
//     let mut slots: Values = self.regs.iter().map(|slot| slot.borrow().clone()).collect();
//     if let Some(Value::Bytes(message)) = error
//         && let Some(label) = self.operand_label()
//         && message.ends_with(label.as_bytes())
//     {
//         slots.push(super::bytes(&label));
//     }
//     slots
// }
// END bridge_error_slots

// BEGIN operand_label
// fn operand_label(&self) -> Option<String> {
//     let pc = self.pc.checked_sub(1)?;
//     let proto = &self.function.proto;
//     let ins = Instruction(*proto.code.get(pc)?);
//     let op = ins.opcode().ok()?;
//     let reg = match op {
//         Opcode::Mmbin => {
//             if matches!(self.read(ins.a()).ok()?, Value::Int(_) | Value::Float(_)) {
//                 ins.b()
//             } else {
//                 ins.a()
//             }
//         }
//         Opcode::Mmbini
//         | Opcode::Mmbink
//         | Opcode::Settable
//         | Opcode::Seti
//         | Opcode::Setfield
//         | Opcode::Call
//         | Opcode::Tailcall => ins.a(),
//         Opcode::Gettable
//         | Opcode::Geti
//         | Opcode::Getfield
//         | Opcode::SelfOp
//         | Opcode::Unm
//         | Opcode::Bnot
//         | Opcode::Len => ins.b(),
//         Opcode::Concat if ins.b() == 2 => {
//             if matches!(
//                 self.read(ins.a()).ok()?,
//                 Value::Int(_) | Value::Float(_) | Value::Bytes(_)
//             ) {
//                 ins.a() + 1
//             } else {
//                 ins.a()
//             }
//         }
//         _ => return None,
//     };
//     let (key, kind) = super::symbols::register(proto, pc, reg)?;
//     Some(format!(" ({kind} '{}')", String::from_utf8_lossy(key)))
// }
// END operand_label

// BEGIN require_bridge_entry
// self.native_depth += 1;
// #[cfg(all(feature = "c-host", target_os = "linux"))]
// let previous_bridge = self.debug_state.bridge_entry;
// #[cfg(all(feature = "c-host", target_os = "linux"))]
// if name == "call" {
//     self.debug_state.failed = Some(Vec::new());
//     self.debug_state.retry_depth = Some(self.native_depth);
//     self.debug_state.bridge_entry = Some(self.debug_state.stack.len());
// }
// END require_bridge_entry

// BEGIN require_bridge_leaf
// #[cfg(all(feature = "c-host", target_os = "linux"))]
// if result.is_err()
//     && self.bridge_entry()
//     && self.pending_error.is_none()
//     && owner.is_some()
//     && !frame.normal_close()
//     && !self.threads.closing_self()
//     && let Some(failure) = &mut self.threads.peer_failure
//     && failure.id == self.threads.current
//     && failure.deferred.is_empty()
// {
//     frame.park_bridge(&mut self.roots, failure.bridge_frames.is_empty());
//     failure.bridge_frames.push(frame);
//     return result;
// }
// END require_bridge_leaf

// BEGIN require_bridge_resume_slots
// #[cfg(target_os = "linux")]
// if let Some(leaf) = frame.bridge_frames.first()
//     && let Some(caller) = frame.deferred.first_mut()
// {
//     // The C caller forwarded the leaf's diagnostic. Expose
//     // the real Lua register row and remove that duplicate.
//     let error = caller.peer_values().pop();
//     slots = leaf.bridge_error_slots(error.as_ref());
//     slots.extend(error);
// }
// if !self.threads.closing_self()
//     && frame.bridge_frames.is_empty()
//     && let Some(inner) = frame.deferred.first_mut()
// {
//     inner.swap_peer_slots(&mut slots);
//     if matches!(self.pending_error, Some(Value::Nil))
//         && let Some(top) = slots.last_mut()
//     {
//         // luaG_errormsg substitutes only after the handler.
//         // A failed substitution leaves the original nil.
//         let replacement = self.generated_diagnostic("<no error object>");
//         *top = if self.host_allocation_error(&replacement) {
//             Value::Nil
//         } else {
//             replacement.clone()
//         };
//         self.pending_error = Some(replacement);
//     }
//     // The outer callback remains in the debug stack.
//     // Native call boundaries popped the failed callees.
//     for function in frame.failed_calls.into_iter().rev() {
//         self.debug_state.push(function);
//     }
// } else if !self.threads.closing_self()
//     && frame.bridge_frames.is_empty()
//     && self.pending_error.is_none()
//     && let Some(Activation::Lua(inner)) = stack.last_mut()
//     && let Some(registers) = inner.host_error_slots(&mut self.debug_state, message)
// {
//     slots = registers;
//     let error = self.generated_diagnostic(message);
//     if !self.host_allocation_error(&error) {
//         slots.push(error.clone());
//     }
//     self.pending_error = Some(error);
// }
// END require_bridge_resume_slots

// BEGIN require_bridge_resume_stack
// // C callbacks exited innermost first. Rebuild their stack
// // order so finish_close passes each error to the next slot.
// for pending in frame.deferred.into_iter().rev() {
//     pending.trace(|v| self.roots.value(v));
//     stack.push(Activation::Api(Box::new(pending)));
// }
// #[cfg(target_os = "linux")]
// for leaf in frame.bridge_frames.into_iter().rev() {
//     stack.push(Activation::Lua(Box::new(leaf)));
// }
// END require_bridge_resume_stack

// BEGIN require_bridge_roots
// for frame in &failure.bridge_frames {
//     frame.trace(&mut visit);
// }
// END require_bridge_roots

// BEGIN failed_callable_arguments
// let end = r.end(a + 1, b)?;
// let callee = r.read(a)?;
// if !matches!(callee, Value::Native(_) | Value::Function(_)) {
//     self.check_callable(&callee).map_err(|err| {
//         // Lua sets top to the end of the arguments before
//         // resolving __call. An error appends the operand
//         // description and diagnostic at that exact top.
//         #[cfg(feature = "c-host")]
//         if self.bridge_entry() || self.direct_loader_frame() {
//             r.materialize_spill();
//             Rc::make_mut(&mut r.regs).truncate(end);
//         }
//         self.register_error(r, a, err)
//     })?;
// }
// END failed_callable_arguments

// BEGIN failed_call_end
// fn end(&mut self, start: usize, count: usize) -> Result<usize> {
//     result_end(&mut self.top, start, count).ok_or_else(|| "missing open result list".into())
// }
// END failed_call_end

// BEGIN failed_call_register_label
// fn register_error(&mut self, r: &Frame, reg: usize, err: String) -> String {
//     let prefix = self.instruction_prefix(r);
//     let label = super::symbols::register(&r.function.proto, r.pc - 1, reg);
//     self.operand_error(prefix, err, label)
// }
// END failed_call_register_label

// BEGIN failed_call_operand_error
// pub(super) fn operand_error(
//     &mut self,
//     prefix: Option<Vec<u8>>,
//     message: String,
//     label: Option<(&[u8], &'static str)>,
// ) -> String {
//     let mut raw = prefix.unwrap_or_default();
//     let original = self.debug_state.operand_bytes(&message);
//     let body = original.as_deref().unwrap_or(message.as_bytes());
//     let conversion = message == "number has no integer representation";
//     if let Some((name, kind)) = label
//         && (conversion || message.ends_with(" value"))
//     {
//         let (start, end) = if conversion {
//             body.split_at("number".len())
//         } else {
//             (body, &b""[..])
//         };
//         raw.extend_from_slice(start);
//         raw.extend_from_slice(b" (");
//         raw.extend_from_slice(kind.as_bytes());
//         raw.extend_from_slice(b" '");
//         raw.extend_from_slice(crate::stdlib::option_name(name));
//         raw.extend_from_slice(b"')");
//         raw.extend_from_slice(end);
//     } else if raw.is_empty() && original.is_none() {
//         return message;
//     } else {
//         raw.extend_from_slice(body);
//     }
//     self.diagnostic_bytes(raw)
// }
// END failed_call_operand_error

// BEGIN require_bridge_park
// pub(super) fn park_bridge(&mut self, roots: &mut super::gc::Roots, leaf: bool) {
//     if let Some(mark) = self.mark.take() {
//         roots.restore(mark);
//     }
//     if leaf {
//         self.exposed_error = Some(std::cell::Cell::new(self.regs.len()));
//     }
// }
// END require_bridge_park

// BEGIN require_bridge_heap_guard
// let park_bridge = self.bridge_entry()
//     && !self.threads.closing_self()
//     && self.pending_error.is_none()
//     && result
//         .as_ref()
//         .is_err_and(|message| message != STACK_OVERFLOW)
//     && !stack.is_empty()
//     && stack.iter().all(|activation| {
//         matches!(activation, Activation::Lua(f)
//         if f.owner.is_some() && !f.normal_close() && f.last_instruction().is_some())
//     });
// END require_bridge_heap_guard

// BEGIN require_bridge_heap_save
// if park_bridge
//     && let Some(failure) = &mut self.threads.peer_failure
//     && failure.id == self.threads.current
//     && failure.deferred.is_empty()
// {
//     for activation in stack.into_iter().rev() {
//         if let Activation::Lua(mut frame) = activation {
//             frame.park_bridge(&mut self.roots, failure.bridge_frames.is_empty());
//             failure.bridge_frames.push(*frame);
//         }
//     }
//     return result;
// }
// END require_bridge_heap_save

// BEGIN require_bridge_explicit_heap
// if self.debug_state.bridge_entry.is_some()
//     && self.pending_error.is_some()
//     && (self.debug_state.sole_base_throw() || self.debug_state.nested_base_throw())
//     && stack
//         .iter()
//         .all(|entry| matches!(entry, Activation::Lua(frame) if !frame.normal_close()))
// {
//     for entry in stack.iter_mut().rev() {
//         if let Activation::Lua(frame) = entry {
//             frame.retain_throw_closers(self);
//         }
//     }
// }
// END require_bridge_explicit_heap

// BEGIN require_bridge_explicit_helper
// pub(super) fn retain_throw_closers(&mut self, vm: &mut Lua) {
//     vm.retain_loader_closers(&mut self.closers.values);
// }
// END require_bridge_explicit_helper

// BEGIN require_bridge_retain_closers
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
// END require_bridge_retain_closers

// BEGIN require_bridge_base_throw
// pub(super) fn sole_base_throw(&self) -> bool {
//     self.failed.as_ref().is_some_and(|trace| {
//         trace.len() == 1
//             && matches!(
//                 trace[0].activation.as_deref().map(|frame| &frame.function),
//                 Some(Value::Native("error" | "assert"))
//             )
//     })
// }
//
// #[cfg(feature = "c-host")]
// pub(super) fn nested_base_throw(&self) -> bool {
//     self.failed.as_ref().is_some_and(|trace| {
//         trace.len() > 1
//             && matches!(
//                 trace[0].activation.as_deref().map(|frame| &frame.function),
//                 Some(Value::Native("error" | "assert"))
//             )
//     })
// }
// END require_bridge_base_throw

// BEGIN require_bridge_root_restore
// pub(super) fn restore(&mut self, mark: Mark) {
//     self.slots.truncate(mark.slots);
//     self.extras.truncate(mark.extras);
//     self.objects.truncate(mark.objects);
//     #[cfg(feature = "c-host")]
//     self.host_stacks.truncate(mark.host_stacks);
// }
// END require_bridge_root_restore

// BEGIN heap_boundary_fresh_stack
// let mut stack = self
//     .test_heap
//     .as_mut()
//     .map(|m| std::mem::take(&mut m.frames.spare))
//     .unwrap_or_default();
// let result = match self.run_protected_stack(&mut stack, ByteExit::TailCall(target, args)) {
// END heap_boundary_fresh_stack

// BEGIN heap_boundary_push_lua
// let mut frame = Frame::new(f, args)?;
// if let Value::Function(id) = target {
//     frame.owner = Some(id);
// }
// stack.push(Activation::Lua(Box::new(frame)));
// END heap_boundary_push_lua

// BEGIN heap_boundary_step_lua
// let Some(Activation::Lua(frame)) = stack.last_mut() else {
//     return Err("missing coroutine frame".into());
// };
// action = match self.step_frame(frame)? {
// END heap_boundary_step_lua

// BEGIN heap_boundary_fresh_mark
// native_dispatch: false,
// concat: None,
// closers: CloseStack::default(),
// closing: None,
// mark: None,
// regs: Rc::new(regs),
// END heap_boundary_fresh_mark

// BEGIN heap_boundary_step_refresh
// fn step_frame_inner(&mut self, r: &mut Frame) -> Result<Step> {
//     r.refresh(self);
// END heap_boundary_step_refresh

// BEGIN heap_boundary_refresh_trace
// pub(super) fn activate(&mut self, vm: &mut Lua) {
//     self.mark = None;
//     self.refresh(vm);
// }
//
// // An owner traces the live closure and its current upvalues.
// // Tracing its original snapshot too would retain detached values
// // after upvaluejoin, including while the frame is suspended.
// fn direct_captures(&self) -> &[Slot] {
//     if self.owner.is_some() {
//         &[]
//     } else {
//         &self.function.upvalues
//     }
// }
//
// fn refresh(&mut self, vm: &mut Lua) {
//     self.mark = Some(
//         vm.roots
//             .frame(self.mark, &self.regs, self.direct_captures()),
//     );
//     if let Some(id) = self.owner {
//         vm.roots.value(&Value::Function(id));
//     }
//     if let Some(extra) = &self.varargs {
//         vm.roots.extra(extra);
//     }
//     for cell in &self.closers.values {
//         vm.roots.slot(cell);
//     }
// }
//
// pub(super) fn trace(&self, visit: &mut impl FnMut(&Value)) {
//     if let Some(id) = self.owner {
//         visit(&Value::Function(id));
//     }
//     for cell in self.regs.iter().chain(self.direct_captures()) {
//         visit(&cell.borrow());
//     }
//     if let Some(extra) = &self.varargs {
//         extra.borrow().iter().for_each(&mut *visit);
//     }
//     for cell in &self.closers.values {
//         visit(&cell.borrow());
//     }
// }
// END heap_boundary_refresh_trace

// BEGIN heap_boundary_close_restore
// pub(super) fn close<T>(self, vm: &mut Lua, outcome: Result<T>) -> Result<T> {
//     let result = vm.unwind(self.closers.values, outcome);
//     if let Some(mark) = self.mark {
//         vm.roots.restore(mark);
//     }
//     result
// }
// END heap_boundary_close_restore

// BEGIN heap_boundary_thread_seed
// let caller = self.threads.enter(id, self.depth, &mut self.debug_state);
// let mark = self.roots.mark();
// self.roots.value(&Value::Thread(id));
// self.activate_stack(&mut stack);
// let depth = self.threads.yield_depth.replace(self.depth + 1);
// END heap_boundary_thread_seed

// BEGIN heap_boundary_active_queue
// queue.extend(self.roots.objects.iter().copied());
// #[cfg(feature = "c-host")]
// for stack in &self.roots.host_stacks {
//     queue.extend(stack.objects.iter().copied());
// }
// for extra in &self.roots.extras {
//     queue.extend(extra.borrow().iter().filter_map(Object::from_value));
// }
// for slot in &self.roots.slots {
//     queue.extend(Object::from_value(&slot.borrow()));
// }
// END heap_boundary_active_queue

// BEGIN heap_boundary_parked_queue
// Object::Thread(id) => {
//     #[cfg(feature = "c-host")]
//     if !stop_before_atomic && let Some(frame) = self.threads.failed_lua(id) {
//         frame.clear_error_tail();
//     }
//     self.threads
//         .trace(id, |v| queue.extend(Object::from_value(v)));
// }
// END heap_boundary_parked_queue

// BEGIN heap_boundary_failed_thread
// let stack = match self.states.get(&id) {
//     Some(State::New(f)) => return visit(f),
//     Some(State::Failed(stack, e, _)) => {
//         visit(e);
//         stack
//     }
//     Some(State::Suspended(stack)) => stack,
//     _ => return,
// };
// for activation in stack {
//     match activation {
//         Activation::Lua(f) => f.trace(&mut visit),
//         Activation::Api(f) => f.trace(&mut visit),
//         Activation::Substitution(f) => f.trace(&mut visit),
//         Activation::Closing(handler, _) => visit(handler),
//         Activation::Protected(Some(handler), _) => handler.trace(&mut visit),
//         Activation::Pairs(row) => {
//             for (_, slot) in row.0.iter() {
//                 visit(&slot.borrow());
//             }
//         }
//         Activation::Forward | Activation::Protected(None, _) => {}
//         #[cfg(feature = "c-host")]
//         Activation::Call(_) => {}
//     }
// }
// END heap_boundary_failed_thread

// BEGIN resume_transfer_root
// pub(super) fn transfer_resume(&mut self, id: usize, caller: super::gc::Mark) {
//     let direct = match self.threads.states.get(&id) {
//         Some(State::New(Value::Function(f))) => {
//             self.byte_functions.contains_key(f)
//                 || self.functions.get(*f).is_some_and(Option::is_some)
//         }
//         Some(State::Suspended(stack)) => {
//             matches!(stack.last(), Some(Activation::Lua(frame)) if !frame.paused_hook())
//         }
//         _ => false,
//     };
//     if direct {
//         self.roots.restore(caller);
//         self.roots.value(&Value::Thread(id));
//     }
// }
// END resume_transfer_root

// BEGIN resume_active_peer_failure
// let saved = self.peer.as_ref().map(|_| {
//     self.threads.peer_failure.replace(FailedCallback {
//         id,
//         ..FailedCallback::default()
//     })
// });
// END resume_active_peer_failure

// BEGIN resume_state_publication
// self.threads.yield_depth = depth;
// self.roots.restore(mark);
// self.threads.leave(caller, &mut self.debug_state);
// let (state, result) = match outcome {
//     Ok(Stop::Yield(values)) => {
//         // Ordinary coroutine yields need no continuation scan.
//         if self.test_heap.is_some() {
//             for activation in &mut stack {
//                 if let Activation::Api(frame) = activation {
//                     frame.suspended = true;
//                 }
//             }
//         }
//         (State::Suspended(stack), Ok(values))
//     }
//     Ok(Stop::Return(values)) => (State::Dead, Ok(values)),
//     Err(msg) => {
//         let memory_error = self.pending_error.is_none() && msg == "not enough memory";
//         let error = self.take_protected_error(&msg);
//         #[cfg(feature = "c-host")]
//         if closing_self && self.peer.is_some() {
//             // Reset leaves the close error at the base before
//             // lua_resume pushes its own error result.
//             self.threads.test_slots.insert(id, vec![error.clone()]);
//         }
//         #[cfg(feature = "c-host")]
//         let memory_error = memory_error || self.host_allocation_error(&error);
//         let kind = if memory_error {
//             Failure::Memory
//         } else {
//             Failure::Runtime
//         };
//         (State::Failed(stack, error.clone(), kind), Err(error))
//     }
// };
// self.threads.states.insert(id, state);
// END resume_state_publication

// BEGIN thread_object_from_value
// fn from_value(value: &Value) -> Option<Self> {
//     match value {
//         Value::Table(id) | Value::Userdata(id) => Some(Self::Table(*id)),
//         Value::Function(id) => Some(Self::Function(*id)),
//         Value::Thread(id) => Some(Self::Thread(*id)),
//         _ => None,
//     }
// }
// END thread_object_from_value

// BEGIN thread_object_registrar
// pub(super) fn value(&mut self, value: &Value) {
//     if let Some(object) = Object::from_value(value) {
//         self.objects.push(object);
//     }
// }
// END thread_object_registrar

// BEGIN thread_wrapper_lookup
// pub(super) fn wrapper(&self, id: usize) -> Option<usize> {
//     self.wrappers.get(&id).copied()
// }
// END thread_wrapper_lookup

// BEGIN gc_exposed_failed_lua
// pub(super) fn failed_lua(&self, id: usize) -> Option<&Frame> {
//     let State::Failed(stack, ..) = self.states.get(&id)? else {
//         return None;
//     };
//     let Activation::Lua(frame) = stack.last()? else {
//         return None;
//     };
//     frame.exposed_error.is_some().then_some(frame.as_ref())
// }
// END gc_exposed_failed_lua

// BEGIN gc_exposed_slot_sync
// pub(super) fn sync_error_slots(&self, slots: &mut [Value], loaded: &[Value]) {
//     if let Some(top) = &self.exposed_error {
//         top.set(slots.len());
//     }
//     // A call or setupvalue on the failed thread itself can update
//     // an open cell while the API prefix still holds its old image.
//     // Import new or edited slots and leave untouched aliases live.
//     for (i, (cell, value)) in self.regs.iter().zip(slots).enumerate() {
//         let next = std::mem::replace(value, Value::Nil);
//         if loaded
//             .get(i)
//             .is_none_or(|old| !super::host_api::unchanged(old, &next))
//         {
//             cell.replace(next);
//         }
//     }
// }
// END gc_exposed_slot_sync

// BEGIN gc_exposed_tail_clear
// pub(super) fn clear_error_tail(&self) {
//     // lua_settop can leave open upvalues above top until the next
//     // atomic traversal. Clear the actual cells shared by closures.
//     if let Some(top) = &self.exposed_error {
//         for cell in self.regs.iter().skip(top.get()) {
//             cell.replace(Value::Nil);
//         }
//     }
// }
// END gc_exposed_tail_clear

// BEGIN gc_exposed_atomic_entry
// fn mark_live(&mut self, full: bool) {
//     self.trace_live(full, false)
// }
// END gc_exposed_atomic_entry

// BEGIN gc_exposed_atomic_probe
// "T.gcstate" if arg == super::bytes("enteratomic") => {
//     self.sweep(usize::MAX);
//     self.trace_live(true, true);
// }
// "T.gcstate" if arg == super::bytes("sweepallgc") => {
//     self.sweep(usize::MAX);
//     self.collector
//         .observations
//         .get_or_insert_with(Default::default)
//         .before_sweep();
//     self.mark_live(true);
// }
// END gc_exposed_atomic_probe

verus! {
    enum HeapHookParent {
        Lua,
        ProtectedLua,
        Pairs,
        Forward,
        Base,
        Other,
    }

    spec fn can_trace_heap(parent: HeapHookParent) -> bool {
        parent is Lua || parent is ProtectedLua || parent is Pairs || parent is Forward
    }

    // A row is the identity of the corresponding function/site/locals
    // triple. Hook edits can change that row's contents, so they are
    // deliberately not part of its identity.
    type HookRow = u64;
    type HookSlot = (usize, HookRow);

    spec fn hook_slots(
        slots: Seq<HookSlot>, rows: Seq<HookRow>, caller: Seq<HookRow>,
    ) -> bool {
        &&& rows.len() == caller.len() + slots.len()
        &&& rows.take(caller.len() as int) == caller
        &&& forall |i:int| 0 <= i < slots.len() ==>
            #[trigger] slots[i].0 > 0 && rows[caller.len() + i] == slots[i].1
        &&& forall |i:int,j:int| 0 <= i < j < slots.len() ==>
            #[trigger] slots[i].0 < #[trigger] slots[j].0
    }

    spec fn hooks_fit_heap(slots: Seq<HookSlot>, heap_depth: int) -> bool {
        slots.len() == 0 || slots.last().0 < heap_depth
    }

    // The resumable path publishes its normal debugger row without a
    // synchronous ledger entry. An empty synchronous heap is already
    // represented by the enclosing dispatcher.
    fn trace_heap_slots(
        slots: &mut Vec<HookSlot>, rows: &mut Vec<HookRow>,
        parent: HeapHookParent, depth: usize, resumable: bool, enabled: bool, busy: bool,
        row: HookRow, Ghost(caller): Ghost<Seq<HookRow>>,
    ) -> (publish: bool)
        requires
            hook_slots(old(slots)@, old(rows)@, caller),
            !resumable && enabled && !busy && can_trace_heap(parent) ==> ({
                &&& depth > 0 && old(rows)@.len() < usize::MAX
                &&& hooks_fit_heap(old(slots)@, depth as int)
            }),
        ensures
            hook_slots(final(slots)@, final(rows)@, caller),
            publish == (resumable || (enabled && !busy && can_trace_heap(parent))),
            ({
                let synchronous = !resumable && publish;
                &&& final(slots)@ == if synchronous { old(slots)@.push((depth, row)) } else { old(slots)@ }
                &&& final(rows)@ == if synchronous { old(rows)@.push(row) } else { old(rows)@ }
                &&& (synchronous ==> hooks_fit_heap(final(slots)@, depth + 1))
            }),
    {
        if resumable {
            return true;
        }
        if !enabled || busy || !matches!(
            parent, HeapHookParent::Lua | HeapHookParent::ProtectedLua
                | HeapHookParent::Pairs | HeapHookParent::Forward
        ) {
            return false;
        }
        let ghost before = slots@;
        slots.push((depth, row));
        rows.push(row);
        proof {
            assert(rows@.take(caller.len() as int) =~= caller);
            assert forall |i:int,j:int| 0 <= i < j < slots@.len() implies
                #[trigger] slots@[i].0 < #[trigger] slots@[j].0 by {
                if j == before.len() && i != j - 1 {
                    assert(before[i].0 < before[j - 1].0);
                }
            }
        }
        true
    }

    fn pop_heap_slot(
        slots: &mut Vec<HookSlot>, rows: &mut Vec<HookRow>, Ghost(caller): Ghost<Seq<HookRow>>,
    )
        requires hook_slots(old(slots)@, old(rows)@, caller), old(slots)@.len() > 0,
        ensures
            hook_slots(final(slots)@, final(rows)@, caller),
            final(slots)@ == old(slots)@.drop_last(),
            final(rows)@ == old(rows)@.drop_last(),
    {
        slots.pop();
        rows.pop();
        assert(rows@.take(caller.len() as int) =~= caller);
    }

    // A completed tracked return pops its ownership record even if
    // the hook disabled itself. A failing hook leaves the record for
    // the recovery loop or the wrapper cleanup. Returning a tail call
    // skips the return hook and supplies ok=true for the pop.
    fn traced_heap_return(
        slots: &mut Vec<HookSlot>, rows: &mut Vec<HookRow>, depth: usize, ok: bool,
        Ghost(caller): Ghost<Seq<HookRow>>,
    ) -> (matched: bool)
        requires
            hook_slots(old(slots)@, old(rows)@, caller),
            hooks_fit_heap(old(slots)@, depth + 1),
        ensures
            hook_slots(final(slots)@, final(rows)@, caller),
            matched == (old(slots)@.len() > 0 && old(slots)@.last().0 == depth),
            ok ==> hooks_fit_heap(final(slots)@, depth as int),
            if matched && ok {
                &&& final(slots)@ == old(slots)@.drop_last()
                &&& final(rows)@ == old(rows)@.drop_last()
            } else {
                &&& final(slots)@ == old(slots)@
                &&& final(rows)@ == old(rows)@
            },
    {
        let matched = match slots.last() {
            Some(slot) => slot.0 == depth,
            None => false,
        };
        if matched && ok {
            let ghost before = slots@;
            pop_heap_slot(slots, rows, Ghost(caller));
            proof {
                if slots@.len() > 0 {
                    assert(slots@.last() == before[before.len() - 2]);
                    assert(before[before.len() - 2].0 < before.last().0);
                }
            }
        }
        matched
    }

    // Recovery visits the failing debug slots only after the message
    // handler, then removes the suffix above the protected activation
    // before running closers. The protected row survives to its return.
    fn recover_heap_slots(
        slots: &mut Vec<HookSlot>, rows: &mut Vec<HookRow>, index: usize,
        Ghost(caller): Ghost<Seq<HookRow>>,
    )
        requires hook_slots(old(slots)@, old(rows)@, caller),
        ensures
            hook_slots(final(slots)@, final(rows)@, caller),
            hooks_fit_heap(final(slots)@, index + 1),
            final(slots)@ == old(slots)@.take(final(slots)@.len() as int),
            final(rows)@ == old(rows)@.take(final(rows)@.len() as int),
            forall |i:int| 0 <= i < old(slots)@.len() ==>
                (i < final(slots)@.len()) == (#[trigger] old(slots)@[i].0 <= index),
    {
        let ghost before = slots@;
        let ghost initial_rows = rows@;
        loop
            invariant
                hook_slots(slots@, rows@, caller),
                before == old(slots)@, initial_rows == old(rows)@,
                slots@.len() <= before.len(), rows@.len() <= initial_rows.len(),
                slots@ == before.take(slots@.len() as int),
                rows@ == initial_rows.take(rows@.len() as int),
                forall |i:int| slots@.len() <= i < before.len() ==>
                    #[trigger] before[i].0 > index,
            decreases slots@.len(),
        {
            match slots.last() {
                Some(slot) if slot.0 > index => {
                    let ghost depth = slot.0;
                    assert(before[slots@.len() - 1].0 == depth);
                    pop_heap_slot(slots, rows, Ghost(caller));
                    assert(slots@ =~= before.take(slots@.len() as int));
                    assert(rows@ =~= initial_rows.take(rows@.len() as int));
                },
                _ => {
                    proof {
                        assert forall |i:int| 0 <= i < slots@.len() implies #[trigger] before[i].0 <= index by {
                            if i < slots@.len() - 1 {
                                assert(slots@[i].0 < slots@.last().0);
                            }
                        }
                    }
                    assert(slots@ == old(slots)@.take(slots@.len() as int));
                    assert(rows@ == old(rows)@.take(rows@.len() as int));
                    assert forall |i:int| 0 <= i < old(slots)@.len() implies
                        (i < slots@.len()) == (#[trigger] old(slots)@[i].0 <= index) by {};
                    return;
                },
            }
        }
    }

    // A terminal return/error discards every synchronous debug record
    // still owned by this dispatch. A resumable dispatch starts with
    // an empty synchronous ledger and uses its separate restore path.
    fn finish_heap_slots(
        slots: &mut Vec<HookSlot>, rows: &mut Vec<HookRow>, Ghost(caller): Ghost<Seq<HookRow>>,
    )
        requires hook_slots(old(slots)@, old(rows)@, caller),
        ensures final(slots)@.len() == 0, final(rows)@ == caller,
    {
        while slots.len() > 0
            invariant hook_slots(slots@, rows@, caller),
            decreases slots@.len(),
        {
            pop_heap_slot(slots, rows, Ghost(caller));
        }
        assert(rows@.take(caller.len() as int) =~= rows@);
    }
}

// BEGIN heap_hook_entry_guard
// fn trace_heap_entry(
//     &self,
//     stack: &[Activation],
//     traced: &mut Vec<usize>,
//     synchronous_library: bool,
// ) -> bool {
//     if self.threads.yield_depth == Some(self.depth + 1) {
//         return true;
//     }
//     if synchronous_library {
//         traced.push(stack.len());
//         return true;
//     }
//     if !self.debug_state.hook_enabled
//         || self.debug_state.busy
//         || !matches!(
//             stack.last(),
//             Some(
//                 Activation::Lua(_)
//                     | Activation::Protected(_, None)
//                     | Activation::Pairs(_)
//                     | Activation::Forward
//             )
//         )
//     {
//         return false;
//     }
//     traced.push(stack.len());
//     true
// }
// END heap_hook_entry_guard

// BEGIN heap_hook_dofile_entry
// ByteExit::TailCall(Value::Native("dofile"), mut args) => {
//     if self.trace_heap_entry(stack, traced, synchronous_library) {
//         self.debug_state.push(Value::Native("dofile"));
//         self.transfer_hook("call", &mut args)?;
//     }
//     // This resumable entry skips call_named. Capture a
//     // rejected filename at the current depth instead.
//     #[cfg(feature = "c-host")]
//     let capture = self.threads.peer_failure.is_some()
//         && self.debug_state.require_base.is_none()
//         && protected_boundary(stack).is_none();
//     #[cfg(feature = "c-host")]
//     if capture {
//         self.threads.peer_failure.as_mut().unwrap().base_error_depth =
//             Some(self.depth);
//     }
//     let result = self.dofile_chunk(args);
//     #[cfg(feature = "c-host")]
//     if capture {
//         self.threads.peer_failure.as_mut().unwrap().base_error_depth = None;
//     }
//     let target = result?;
//     stack.push(Activation::Forward);
//     action = ByteExit::TailCall(target, vec![]);
//     continue;
// }
// END heap_hook_dofile_entry

// BEGIN heap_hook_pairs_entry
// ByteExit::TailCall(target @ Value::Native("pairs"), mut args)
//     if !args.is_empty() =>
// {
//     let visible = self.trace_heap_entry(stack, traced, synchronous_library);
//     if visible {
//         self.debug_state.push(target.clone());
//         self.transfer_hook("call", &mut args)?;
//     }
//     if !tail
//         && redirects == 0
//         && let Some(Activation::Lua(caller)) = stack.last()
//     {
//         caller.release_arguments(self, &target, &args);
//     }
//     let value = args[0].clone();
//     let method = self.metamethod(&value, "__pairs");
//     let bindings = if visible {
//         self.debug_state.retain_native(args.into_iter());
//         self.debug_state.locals.last().unwrap().bindings.clone()
//     } else {
//         Rc::new(
//             args.into_iter()
//                 .map(|value| (Rc::from("(C temporary)"), Slot::new(value.into())))
//                 .collect(),
//         )
//     };
//     for (_, slot) in bindings.iter() {
//         self.roots.slot(slot);
//     }
//     let charged = method.is_some();
//     if charged {
//         if super::native_call_full(self.native_depth, self.sync_dispatches) {
//             return Err("C stack overflow".into());
//         }
//         self.native_depth += 1;
//     }
//     stack.push(Activation::Pairs(PairsSlots(bindings, charged)));
//     action = if let Some(method) = method {
//         ByteExit::TailCall(method, vec![value])
//     } else {
//         ByteExit::Return(vec![Value::Native("next"), value, Value::Nil, Value::Nil])
//     };
//     continue;
// }
// END heap_hook_pairs_entry

// BEGIN heap_hook_protected_entry
// if self.trace_heap_entry(stack, traced, synchronous_library) {
//     self.debug_state.push(Value::Native(name));
//     self.transfer_hook("call", &mut args)?;
//     if name == "xpcall" {
//         self.debug_state.retain_native(args.iter().take(2).cloned());
//     }
// }
// // A call hook may have replaced the message handler.
// if name == "xpcall" && !Self::valid_protection(name, &args) {
//     return self
//         .base_argument(name, args, 2, Some("function"))
//         .map(Stop::Return);
// }
// END heap_hook_protected_entry

// BEGIN heap_hook_protected_immediate
// if stack.len() == limit {
//     let message = if recovering {
//         "error in error handling"
//     } else {
//         STACK_OVERFLOW
//     };
//     let error = match handler {
//         Some(handler) => self.with_overflow_stack(stack, |vm| {
//             vm.apply_handler(handler, message)
//         }),
//         None => bytes(message),
//     };
//     self.native_depth -= 1;
//     let mut values = vec![Value::Bool(false), error];
//     let traced_return = traced.last() == Some(&stack.len());
//     if self.threads.yield_depth == Some(self.depth + 1) || traced_return {
//         self.transfer_hook("return", &mut values)?;
//         self.debug_state.pop();
//         if traced_return {
//             traced.pop();
//         }
//     }
//     action = ByteExit::Return(values);
//     continue;
// }
// END heap_hook_protected_immediate

// BEGIN heap_hook_lua_entry
// if let Some(f) = f {
//     if self.trace_heap_entry(stack, traced, synchronous_library) {
//         self.debug_state.push(target.clone());
//         self.debug_state.set_call_name(name.take());
//         if let Some(locals) = self.debug_state.locals.last_mut() {
//             locals.redirects = redirects;
//             locals.tail_call = tail;
//         }
//         self.transfer_hook(if tail { "tail call" } else { "call" }, &mut args)?;
//     }
// END heap_hook_lua_entry

// BEGIN heap_hook_native_return
// Some(
//     Activation::Pairs(_) | Activation::Forward | Activation::Protected(_, _),
// ) => {
//     let _pairs = match stack.pop() {
//         Some(Activation::Pairs(row)) => {
//             if row.1 && self.native_depth > native_floor {
//                 self.native_depth -= 1;
//             }
//             values.resize(4, Value::Nil);
//             Some(row)
//         }
//         Some(Activation::Protected(_, base)) => {
//             if self.native_depth > native_floor
//                 && charged_boundary(stack.len(), base)
//             {
//                 self.native_depth -= 1;
//             }
//             values.insert(0, Value::Bool(true));
//             if base.is_some() {
//                 action = ByteExit::Return(values);
//                 continue;
//             }
//             None
//         }
//         _ => None,
//     };
//     let traced_return = traced.last() == Some(&stack.len());
//     if self.threads.yield_depth == Some(self.depth + 1) || traced_return {
//         self.transfer_hook("return", &mut values)?;
//         self.debug_state.pop();
//         if traced_return {
//             traced.pop();
//         }
//     }
//     action = ByteExit::Return(values);
//     continue;
// }
// END heap_hook_native_return

// BEGIN heap_hook_lua_return
// if traced.last() == Some(&stack.len()) {
//     if let ByteExit::Return(values) = &mut exit {
//         self.transfer_hook("return", values)?;
//     }
//     self.debug_state.pop();
//     traced.pop();
// } else if self.debug_state.return_slots()
//     && self.threads.yield_depth != Some(self.depth + 1)
//     && let ByteExit::Return(values) = &mut exit
// {
//     self.heap_return_hook(stack, &frame, values)?;
// }
// frame.close(self, Ok(exit))?
// END heap_hook_lua_return

// BEGIN heap_hook_fallback_return
// fn heap_return_hook(
//     &mut self,
//     stack: &[Activation],
//     frame: &Frame,
//     values: &mut Values,
// ) -> Result<()> {
//     let Some((owner, (func, pc))) = frame.owner.zip(frame.last_instruction()) else {
//         return Ok(());
//     };
//     if stack.is_empty() || !stack.iter().all(|a| {
//         matches!(a, Activation::Lua(f) if f.owner.is_some() && f.last_instruction().is_some())
//     }) {
//         return Ok(());
//     }
//     let Some(current) = self.debug_state.locals.last_mut() else {
//         return Ok(());
//     };
//     let returning = std::mem::take(current);
//     for (i, activation) in stack.iter().enumerate() {
//         let Activation::Lua(parent) = activation else {
//             unreachable!()
//         };
//         if i != 0 {
//             self.debug_state
//                 .push(Value::Function(parent.owner.unwrap()));
//         }
//         let (f, pos) = parent.last_instruction().unwrap();
//         self.debug_state.byte_line(f, pos);
//         *self.debug_state.locals.last_mut().unwrap() = parent.failed_locals(pos);
//     }
//     self.debug_state.push(Value::Function(owner));
//     self.debug_state.byte_line(func, pc);
//     *self.debug_state.locals.last_mut().unwrap() = returning;
//     let result = self.transfer_hook("return", values);
//     for _ in stack {
//         self.debug_state.pop();
//     }
//     result
// }
// END heap_hook_fallback_return

// BEGIN heap_hook_finish
// fn resume_protected(
//     &mut self,
//     stack: &mut Stack,
//     action: ByteExit,
//     native_floor: usize,
//     coroutine_resume: bool,
// ) -> Result<Stop> {
//     // Preserve traced callers across inner pcall recovery. Unwind
//     // only the slots owned by this synchronous dispatch at exit.
//     let mut traced = Vec::new();
//     let result = self.resume_traced(
//         stack,
//         action,
//         native_floor,
//         coroutine_resume,
//         &mut traced,
//         false,
//     );
//     for _ in traced {
//         self.debug_state.pop();
//     }
//     result
// }
// END heap_hook_finish

// BEGIN heap_hook_protected_recovery
// let Some((index, base)) = protected_boundary(stack) else {
//     return Err(message);
// };
// // xpcall inspects the failing frames before unwinding. A
// // successful __close resumes an already transformed error.
// #[cfg(feature = "c-host")]
// let resumed_error = resumed_error
//     || self
//         .pending_error
//         .as_ref()
//         .is_some_and(|e| self.host_allocation_error(e));
// if let Some(handler) = recovery_handler(&stack[index], resumed_error) {
//     // API protection has no Lua xpcall frame of its own.
//     let (handler, slot) = handler.resolve();
//     let slot = slot.or_else(|| {
//         if base.is_none()
//             && (synchronous_library || self.threads.yield_depth == Some(self.depth + 1))
//         {
//             self.debug_state.handler_slot()
//         } else {
//             None
//         }
//     });
//     let outer = self.native_depth;
//     if !coroutine_resume {
//         self.native_depth += normal_close_depth(stack);
//     }
//     self.pending_error = Some(if synchronous_library {
//         self.with_dispatch_depth(|vm| vm.retry_handler(handler, slot, &message))
//     } else {
//         self.retry_handler(handler, slot, &message)
//     });
//     self.native_depth = outer;
// }
// // lua_resume catches the throw outside the native calls. The
// // message handler saw the failing depth, while recovery runs
// // from the resumer's saved level, even without an earlier yield.
// if coroutine_resume {
//     self.native_depth = native_floor;
//     for entry in stack.iter_mut() {
//         if let Activation::Pairs(row) = entry {
//             row.1 = false;
//         }
//     }
// } else {
//     for entry in &mut stack[index + 1..] {
//         if let Activation::Substitution(frame) = entry
//             && std::mem::take(&mut frame.charged)
//         {
//             self.sync_dispatches -= 1;
//         }
//         let charged = match entry {
//             Activation::Lua(frame) => std::mem::take(&mut frame.native_dispatch),
//             Activation::Pairs(row) => std::mem::take(&mut row.1),
//             _ => false,
//         };
//         if charged && self.native_depth > native_floor {
//             self.native_depth -= 1;
//         }
//     }
// }
// // Keep the register frames for pending closers, but remove
// // failed activations from the debugger before entering __close.
// while traced.last().is_some_and(|slot| *slot > index) {
//     traced.pop();
//     self.debug_state.pop();
// }
// if let Some(depth) = base {
//     while self.debug_state.stack.len() > depth {
//         self.debug_state.pop()
//     }
// } else if self.threads.yield_depth == Some(self.depth + 1) {
//     drop(self.debug_state.suspend_failed());
// }
// self.detach_failed_region(stack, index + 1);
// END heap_hook_protected_recovery

// BEGIN heap_hook_row_push
// pub(super) fn push(&mut self, f: Value) {
//     self.stack.push(f);
//     #[cfg(feature = "c-host")]
//     {
//         self.call_peak = self.call_peak.max(self.stack.len());
//     }
//     self.sites.push(CallSite::default());
//     let bindings = self.initial_bindings(0);
//     self.locals.push(super::locals::Locals::empty(bindings));
// }
// END heap_hook_row_push

// BEGIN heap_hook_row_pop
// pub(super) fn pop(&mut self) {
//     // A failed dispatch may have stopped before binding the table.
//     if self.hook_vararg.is_some() {
//         let _ = self.take_hook_vararg();
//     }
//     self.stack.pop();
//     #[cfg(feature = "c-host")]
//     if self.require_base == Some(self.stack.len()) {
//         self.require_base = None;
//     }
//     self.sites.pop();
//     self.locals.pop();
// }
// END heap_hook_row_pop

// BEGIN require_bridge_retry_scope
// #[cfg(all(feature = "c-host", target_os = "linux"))]
// let bridge_depth = if matches!(target, Value::Native("error" | "assert"))
//     && self.debug_state.bridge_entry.is_some()
//     && let Some(depth) = self.debug_state.retry_depth
//     && depth < self.native_depth
//     && stack.iter().all(|entry| matches!(entry, Activation::Lua(_)))
//     && stack.iter().filter(|entry| {
//         matches!(entry, Activation::Lua(f) if f.native_dispatch)
//     }).count() == self.native_depth - depth
// {
//     self.debug_state.retry_depth.replace(self.native_depth)
// } else {
//     None
// };
// // An unprotected native entry has not pushed its
// // own function yet. A continuation below already has.
// #[cfg(feature = "c-host")]
// let saved_prefix = if capture
//     && let Value::Function(id) = &target
//     && matches!(self.callbacks.get(id), Some(super::Callback::Peer(h)) if *h > 0)
//     && let Some(failure) = &mut self.threads.peer_failure
// {
//     let prefix = self.debug_state.stack.len();
//     Some(failure.replace_prefix((prefix, prefix)))
// } else {
//     None
// };
// let result = if !tail
//     && redirects == 0
//     && name.is_none()
//     && matches!(
//         target,
//         Value::Native(
//             "coroutine.resume"
//                 | "string.gsub"
//                 | "string.format"
//                 | "print"
//                 | "tostring"
//                 | "ipairsaux"
//         ) | Value::Function(_)
//     )
//     && let Some(Activation::Lua(caller)) = stack.last()
//     && caller.release_arguments(self, &target, &args)
// {
//     let outcome = self.invoke_transferred(target.clone(), args);
//     if let Ok(values) = &outcome {
//         self.roots.values(values);
//     }
//     outcome
// } else {
//     let label = name
//         .take()
//         .map(|(n, k): (&str, &'static str)| (n.as_bytes(), k));
//     let outcome = self.invoke_scoped(target.clone(), args, label, false);
//     if let Ok(values) = &outcome {
//         self.roots.values(values);
//     }
//     outcome
// };
// #[cfg(feature = "c-host")]
// if let Some(saved) = saved_prefix
//     && let Some(failure) = &mut self.threads.peer_failure
// {
//     failure.replace_prefix(saved);
// }
// #[cfg(all(feature = "c-host", target_os = "linux"))]
// if let Some(depth) = bridge_depth {
//     self.debug_state.retry_depth = Some(depth);
// }
// #[cfg(feature = "c-host")]
// let restored =
//     trace_nested && self.finish_require_trace(result.is_err(), stack);
// END require_bridge_retry_scope

// BEGIN require_bridge_retry_capture
// pub(in crate::vm) fn captures_failures(&self) -> bool {
//     // A retry runs one level deeper than the original protected call.
//     // pcall and finalizers remove the trace for their own dispatch.
//     self.debug_state.retry_depth == Some(self.native_depth)
//         || self.close_handler.as_ref().is_some_and(|h| {
//             h.thread == self.threads.current && h.depth == self.native_depth && !h.transformed
//         })
// }
// END require_bridge_retry_capture

// BEGIN require_bridge_retry_error_prefix
// fn raise_base_error(&mut self, mut value: Value, level: i32) -> Result<Values> {
//     #[cfg(feature = "c-host")]
//     if self.debug_state.require_base.is_some()
//         && self.debug_state.retry_depth == Some(self.native_depth)
//         && self.debug_state.failed.is_some()
//     {
//         self.debug_state.require_prefix =
//             (level > 0 && matches!(value, Value::Bytes(_))).then(|| value.clone());
//     }
// END require_bridge_retry_error_prefix

// BEGIN heap_marker_fresh_spare
// debug_assert!(stack.is_empty());
// stack.clear();
// memory.frames.spare = stack;
// END heap_marker_fresh_spare

// BEGIN heap_marker_accept
// Some(Activation::Lua(frame)) => {
//     if std::mem::take(&mut frame.native_dispatch)
//         && self.native_depth > native_floor
//     {
//         self.native_depth -= 1;
//     }
//     frame.accept(values)?;
// }
// END heap_marker_accept

// BEGIN heap_marker_named_step
// let Some(Activation::Lua(frame)) = stack.last_mut() else {
//     return Err("missing coroutine frame".into());
// };
// action = match self.step_frame(frame)? {
//     Step::HookYield => return Ok(Stop::Yield(vec![])),
//     Step::Call(target, args, call_name) => {
//         // Lua enters metamethods and generic iterators through
//         // luaD_call. Ordinary CALL (including __call redirects)
//         // continues in the interpreter without that native level.
//         if call_name.is_some() {
//             if super::native_call_full(self.native_depth, self.sync_dispatches) {
//                 if let Some((f, pc)) = frame.last_instruction() {
//                     self.debug_state.byte_line(f, pc);
//                 }
//                 let mut site = self.error_location(0);
//                 if site.is_none()
//                     && frame
//                         .last_instruction()
//                         .is_some_and(|(f, _)| f.proto.source.is_none())
//                 {
//                     site = Some(b"?:?: ".to_vec());
//                 }
//                 return Err(self.operand_error(site, "C stack overflow".into(), None));
//             }
//             self.native_depth += 1;
//             frame.native_dispatch = true;
//         }
//         name = call_name;
//         ByteExit::TailCall(target, args)
//     }
//     Step::End(mut exit) => {
//         let Some(Activation::Lua(frame)) = stack.pop() else {
//             return Err("missing coroutine frame".into());
//         };
// END heap_marker_named_step

// BEGIN heap_marker_repay_recovery
// if coroutine_resume {
//     self.native_depth = native_floor;
//     for entry in stack.iter_mut() {
//         if let Activation::Pairs(row) = entry {
//             row.1 = false;
//         }
//     }
// } else {
//     for entry in &mut stack[index + 1..] {
//         if let Activation::Substitution(frame) = entry
//             && std::mem::take(&mut frame.charged)
//         {
//             self.sync_dispatches -= 1;
//         }
//         let charged = match entry {
//             Activation::Lua(frame) => std::mem::take(&mut frame.native_dispatch),
//             Activation::Pairs(row) => std::mem::take(&mut row.1),
//             _ => false,
//         };
//         if charged && self.native_depth > native_floor {
//             self.native_depth -= 1;
//         }
//     }
// }
// END heap_marker_repay_recovery

// BEGIN heap_marker_sync_floor
// fn run_protected_stack(&mut self, stack: &mut Stack, action: ByteExit) -> Result<Stop> {
//     // A fresh synchronous entry includes the host protection record.
//     // Only this native invocation pays for it.
//     let outer = self.native_depth;
//     self.native_depth += charged_depth(stack);
//     let result = self.resume_protected(stack, action, outer, false);
//     self.native_depth = outer;
//     result
// }
// END heap_marker_sync_floor

verus! {
    #[derive(Clone, Copy)]
    struct LoaderCaller {
        debug_index: usize,
        api_index: usize,
        close_prefix: usize,
    }

    // Capture unwinds C callers from inside out. Deferred records and
    // close markers append in that order, while debug positions fall.
    spec fn ordered_loader_callers(rows: Seq<LoaderCaller>) -> bool {
        forall |i:int,j:int| 0 <= i < j < rows.len() ==> {
            let inner = #[trigger] rows[i];
            let outer = #[trigger] rows[j];
            inner.debug_index > outer.debug_index && inner.api_index < outer.api_index
                && inner.close_prefix <= outer.close_prefix
        }
    }

    fn record_loader_caller(
        rows: &mut Vec<LoaderCaller>, debug_index: usize, ordinal: usize, close_prefix: usize,
    )
        requires
            ordered_loader_callers(old(rows)@), old(rows)@.len() < usize::MAX,
            old(rows)@.len() > 0 ==> ({
                let inner = old(rows)@.last();
                &&& inner.debug_index > debug_index
                &&& inner.api_index < ordinal
                &&& inner.close_prefix <= close_prefix
            }),
        ensures
            ordered_loader_callers(final(rows)@),
            final(rows)@ == old(rows)@.push(LoaderCaller {
                debug_index, api_index: ordinal, close_prefix,
            }),
    {
        let row = LoaderCaller { debug_index, api_index: ordinal, close_prefix };
        let ghost before = rows@;
        rows.push(row);
        assert forall |i:int,j:int| 0 <= i < j < rows@.len() implies {
            let inner = #[trigger] rows@[i];
            let outer = #[trigger] rows@[j];
            inner.debug_index > outer.debug_index && inner.api_index < outer.api_index
                && inner.close_prefix <= outer.close_prefix
        } by {
            if j == before.len() && i < j - 1 {
                assert(before[i].debug_index > before[j - 1].debug_index);
                assert(before[i].api_index < before[j - 1].api_index);
                assert(before[i].close_prefix <= before[j - 1].close_prefix);
            }
        }
    }

    // Bridge metadata is emitted at the append site, after its own
    // RetainFrame send succeeds if needed. Older
    // deferred records, including synthetic Lua error rows, cannot
    // become the API index for this callback.
    fn finish_callback_record(
        rows: &mut Vec<LoaderCaller>, deferred: &mut Vec<u64>, failed_calls: &mut Vec<u64>,
        identity: u64, function: Option<u64>, failed: bool, resetting: bool,
        finalizing: bool, owner: bool, stack_len: usize, unprotected: usize, resume_prefix: usize,
        has_record: bool, has_closers: bool, retain_delivered: bool, bridge: bool, close_prefix: usize,
    ) -> (ordinal: Option<usize>)
        requires
            unprotected < usize::MAX,
            old(deferred)@.len() < usize::MAX, old(failed_calls)@.len() < usize::MAX,
            old(rows)@.len() < usize::MAX, ordered_loader_callers(old(rows)@),
            failed && !resetting && !finalizing && owner && stack_len == unprotected + 1
                && (!has_record || retain_delivered) && unprotected != resume_prefix && bridge
                ==> forall |i:int| 0 <= i < old(rows)@.len() ==> ({
                    let inner = #[trigger] old(rows)@[i];
                    &&& inner.debug_index > unprotected
                    &&& inner.api_index < old(deferred)@.len()
                    &&& inner.close_prefix <= close_prefix
                }),
        ensures
            ordered_loader_callers(final(rows)@),
            ({
                let publish = failed && (resetting || !finalizing) && owner
                    && (resetting || stack_len == unprotected + 1);
                let committed = publish && (resetting || !has_record || retain_delivered);
                let append = committed && (!resetting || has_closers);
                let debug = committed && !resetting && unprotected != resume_prefix && function.is_some();
                let metadata = append && !resetting && unprotected != resume_prefix && bridge;
                &&& ordinal == if append { Some(old(deferred).len()) } else { None }
                &&& final(deferred)@ == if append { old(deferred)@.push(identity) } else { old(deferred)@ }
                &&& final(failed_calls)@ == if debug {
                    old(failed_calls)@.push(function.unwrap())
                } else { old(failed_calls)@ }
                &&& final(rows)@ == if metadata {
                    old(rows)@.push(LoaderCaller {
                        debug_index: unprotected, api_index: old(deferred).len(), close_prefix,
                    })
                } else { old(rows)@ }
                &&& metadata ==> ({
                    let row = final(rows)@.last();
                    &&& row.debug_index + 1 == stack_len
                    &&& row.api_index == final(deferred)@.len() - 1
                    &&& final(deferred)@[row.api_index as int] == identity
                })
            }),
    {
        let (retain, note_function, append) = finish_host_failure(
            failed, resetting, finalizing, owner, stack_len, unprotected, resume_prefix,
            has_record, function.is_some(), has_closers,
        );
        if retain && !retain_delivered {
            return None;
        }
        if note_function {
            failed_calls.push(function.unwrap());
        }
        if append {
            deferred.push(identity);
            let ordinal = deferred.len() - 1;
            if !resetting && unprotected != resume_prefix && bridge {
                record_loader_caller(rows, unprotected, ordinal, close_prefix);
            }
            Some(ordinal)
        } else {
            None
        }
    }

    // The offset is a stack position, so recursive callbacks of the
    // same function still have distinct indices. Balanced nesting
    // restores the outer prefix before its own finish.
    proof fn nested_callback_debug_depth(outer: Seq<u64>, added: Seq<u64>)
        requires outer.len() > 0, added.len() > 0,
        ensures
            (outer + added).len() - 1 > outer.len() - 1,
            (outer + added).take(outer.len() as int) == outer,
    {
        assert((outer + added).take(outer.len() as int) =~= outer);
    }

    // Pair the actual finish transitions for nested invocations.
    // The debug push raises the child's index even for the same
    // function. The completed child appends first, then its caller.
    fn finish_nested_callback_pair(
        rows: &mut Vec<LoaderCaller>, deferred: &mut Vec<u64>, failed_calls: &mut Vec<u64>,
        outer_len: usize, added: usize, resume_prefix: usize, function: u64,
        child: u64, outer: u64, inner_prefix: usize, outer_prefix: usize,
    )
        requires
            old(rows)@.len() == 0,
            old(deferred)@.len() + 2 <= usize::MAX,
            old(failed_calls)@.len() + 2 <= usize::MAX,
            outer_len + added <= usize::MAX, added > 0,
            resume_prefix < outer_len - 1,
            inner_prefix <= outer_prefix,
        ensures
            ordered_loader_callers(final(rows)@), final(rows)@.len() == 2,
            final(deferred)@ == old(deferred)@.push(child).push(outer),
            final(failed_calls)@ == old(failed_calls)@.push(function).push(function),
            final(rows)@[0].debug_index == outer_len + added - 1,
            final(rows)@[1].debug_index == outer_len - 1,
            final(rows)@[0].api_index == old(deferred)@.len(),
            final(rows)@[1].api_index == old(deferred)@.len() + 1,
    {
        let child_len = outer_len + added;
        let child_depth = child_len - 1;
        let outer_depth = outer_len - 1;
        finish_callback_record(
            rows, deferred, failed_calls, child, Some(function), true, false, false, true,
            child_len, child_depth, resume_prefix, true, false, true, true, inner_prefix,
        );
        finish_callback_record(
            rows, deferred, failed_calls, outer, Some(function), true, false, false, true,
            outer_len, outer_depth, resume_prefix, true, false, true, true, outer_prefix,
        );
    }

    // Even after a finish packet arrives, a failed retain send must
    // leave both previously recorded rows and their metadata intact.
    fn interrupted_callback_finish(
        rows: &mut Vec<LoaderCaller>, deferred: &mut Vec<u64>, failed_calls: &mut Vec<u64>,
        stack_len: usize, identity: u64, close_prefix: usize,
    )
        requires
            stack_len > 0, old(rows)@.len() < usize::MAX,
            old(deferred)@.len() < usize::MAX, old(failed_calls)@.len() < usize::MAX,
            ordered_loader_callers(old(rows)@),
        ensures
            final(rows)@ == old(rows)@,
            final(deferred)@ == old(deferred)@,
            final(failed_calls)@ == old(failed_calls)@,
    {
        let _ = finish_callback_record(
            rows, deferred, failed_calls, identity, Some(identity), true, false, false, true,
            stack_len, stack_len - 1, 0, true, false, false, true, close_prefix,
        );
    }

    spec fn former_loader_publish(
        saved: bool, failed: bool, deferred: nat, failed_calls: nat, bridge: bool,
    ) -> bool {
        saved && failed && deferred > 0 && failed_calls > 0 && bridge
    }

    // The former post-session check could observe an earlier direct
    // record after an interrupted outer callback. It used the last
    // ordinal again even though the outer finish never appended.
    proof fn outer_error_cannot_prove_own_append(
        earlier: Seq<u64>, failed_calls: Seq<u64>, child: LoaderCaller,
        outer_debug_index: usize, outer_close_prefix: usize,
    )
        requires
            earlier.len() > 0, failed_calls.len() > 0, child.api_index == earlier.len() - 1,
            outer_debug_index < child.debug_index, child.close_prefix <= outer_close_prefix,
        ensures former_loader_publish(true, true, earlier.len(), failed_calls.len(), true), ({
            let mistaken_outer = LoaderCaller {
                debug_index: outer_debug_index,
                api_index: (earlier.len() - 1) as usize,
                close_prefix: outer_close_prefix,
            };
            !ordered_loader_callers(seq![child, mistaken_outer])
        }),
    {
        let mistaken_outer = LoaderCaller {
            debug_index: outer_debug_index,
            api_index: (earlier.len() - 1) as usize,
            close_prefix: outer_close_prefix,
        };
        let rows = seq![child, mistaken_outer];
        assert(rows[0].api_index == rows[1].api_index);
    }

    // None projects a Lua activation or a non-direct API activation.
    // The reverse walk counts only direct API records.
    spec fn reverse_direct(stack: Seq<Option<u64>>) -> Seq<u64>
        decreases stack.len(),
    {
        if stack.len() == 0 {
            Seq::empty()
        } else if stack.last().is_some() {
            seq![stack.last().unwrap()] + reverse_direct(stack.drop_last())
        } else {
            reverse_direct(stack.drop_last())
        }
    }

    fn direct_api_at(stack: &[Option<u64>], ordinal: usize) -> (value: Option<u64>)
        ensures
            value == if ordinal < reverse_direct(stack@).len() {
                Some(reverse_direct(stack@)[ordinal as int])
            } else { None },
    {
        let mut remaining = ordinal;
        let mut i = stack.len();
        assert(stack@.take(i as int) =~= stack@);
        while i > 0
            invariant
                i <= stack.len(),
                (if remaining < reverse_direct(stack@.take(i as int)).len() {
                    Some(reverse_direct(stack@.take(i as int))[remaining as int])
                } else { None }) == if ordinal < reverse_direct(stack@).len() {
                    Some(reverse_direct(stack@)[ordinal as int])
                } else { None },
            decreases i,
        {
            proof {
                assert(stack@.take(i as int).drop_last() =~= stack@.take(i - 1));
                assert(stack@.take(i as int).last() == stack@[i - 1]);
            }
            i -= 1;
            if let Some(value) = stack[i] {
                if remaining == 0 {
                    return Some(value);
                }
                remaining -= 1;
            }
        }
        None
    }

    spec fn restored_direct_rows(deferred: Seq<u64>) -> Seq<Option<u64>> {
        Seq::new(deferred.len(), |i:int| Some(deferred[deferred.len() - 1 - i]))
    }

    proof fn reverse_direct_join(outer: Seq<Option<u64>>, inner: Seq<Option<u64>>)
        ensures reverse_direct(outer + inner) == reverse_direct(inner) + reverse_direct(outer),
        decreases inner.len(),
    {
        if inner.len() == 0 {
            assert(outer + inner =~= outer);
        } else {
            assert((outer + inner).last() == inner.last());
            assert((outer + inner).drop_last() =~= outer + inner.drop_last());
            reverse_direct_join(outer, inner.drop_last());
        }
    }

    proof fn reverse_deferred_rows(deferred: Seq<u64>)
        ensures reverse_direct(restored_direct_rows(deferred)) == deferred,
        decreases deferred.len(),
    {
        if deferred.len() > 0 {
            let rows = restored_direct_rows(deferred);
            assert(rows.last() == Some(deferred.first()));
            assert(rows.drop_last() =~= restored_direct_rows(deferred.drop_first()));
            reverse_deferred_rows(deferred.drop_first());
            assert(seq![deferred.first()] + deferred.drop_first() =~= deferred);
        }
    }

    proof fn reverse_parked_lua_rows(count: nat)
        ensures reverse_direct(Seq::new(count, |_:int| None::<u64>)).len() == 0,
        decreases count,
    {
        if count > 0 {
            let lua = Seq::new(count, |_:int| None::<u64>);
            assert(lua.drop_last() =~= Seq::new((count - 1) as nat, |_:int| None::<u64>));
            reverse_parked_lua_rows((count - 1) as nat);
        }
    }

    // resume restores deferred records in reverse, then the parked
    // Lua rows. The direct scan sees every deferred record at its
    // original failure-time ordinal, before older API frames.
    proof fn restored_loader_api_ordinal(
        outer: Seq<Option<u64>>, deferred: Seq<u64>, lua_count: nat, ordinal: int,
    )
        requires 0 <= ordinal < deferred.len(),
        ensures ({
            let stack = outer + restored_direct_rows(deferred) + Seq::new(lua_count, |_:int| None::<u64>);
            &&& ordinal < reverse_direct(stack).len()
            &&& reverse_direct(stack)[ordinal] == deferred[ordinal]
        }),
    {
        let lua = Seq::new(lua_count, |_:int| None::<u64>);
        let api = restored_direct_rows(deferred);
        reverse_direct_join(outer + api, lua);
        reverse_direct_join(outer, api);
        reverse_deferred_rows(deferred);
        reverse_parked_lua_rows(lua_count);
    }

    // Physical debug rows are restored in reverse capture order.
    // A record stores a zero-based physical index, while the public
    // level is relative to the top and selects a one-based target.
    proof fn loader_debug_position(
        prefix: Seq<Frame>, trace: Seq<Option<Frame>>, restored: Seq<Frame>,
        record: LoaderCaller, frame: Frame, level: int,
    )
        requires
            extension(prefix, trace, restored),
            prefix.len() <= record.debug_index,
            0 < level, record.debug_index + 1 + level == restored.len(),
            trace[restored.len() - 1 - record.debug_index] == Some(frame),
        ensures
            restored[record.debug_index as int] == frame,
            restored.len() - level == record.debug_index + 1,
    {}

    // Resolves the new fallback only. Other paths either use the
    // protected-window lookup or the existing single-bridge logic.
    fn nested_loader_debug_row(
        rows: &[LoaderCaller], stack: &[Option<u64>], failed: bool, protected_window: bool,
        depth: usize, level: usize,
    ) -> (value: Option<u64>)
        requires ordered_loader_callers(rows@),
        ensures
            (!failed || protected_window || rows@.len() <= 1 || level == 0 || level > depth)
                ==> value.is_none(),
            forall |i:int| 0 <= i < rows@.len()
                && failed && !protected_window && rows@.len() > 1 && level > 0
                && #[trigger] rows@[i].debug_index + 1 + level == depth
                ==> value == if rows@[i].api_index < reverse_direct(stack@).len() {
                    Some(reverse_direct(stack@)[rows@[i].api_index as int])
                } else { None },
            value.is_some() ==> exists |i:int| 0 <= i < rows@.len()
                && #[trigger] rows@[i].debug_index + 1 + level == depth,
    {
        if !failed || protected_window || rows.len() <= 1 || level == 0 {
            return None;
        }
        let Some(target) = depth.checked_sub(level) else { return None; };
        let mut i = 0;
        while i < rows.len()
            invariant
                i <= rows.len(), failed, !protected_window, rows@.len() > 1,
                level > 0, level <= depth, target + level == depth, ordered_loader_callers(rows@),
                forall |j:int| 0 <= j < i ==> #[trigger] rows@[j].debug_index + 1 != target,
            decreases rows.len() - i,
        {
            let row = rows[i];
            if row.debug_index.checked_add(1) == Some(target) {
                proof {
                    assert forall |j:int| 0 <= j < rows@.len() && j != i implies
                        #[trigger] rows@[j].debug_index != row.debug_index by {};
                }
                return direct_api_at(stack, row.api_index);
            }
            i += 1;
        }
        None
    }

    // close_prefix is an absolute count in the original marker vector.
    // A previously drained prefix (including the initial bridge drain
    // or the legacy boundary) does not get run again.
    fn nested_loader_close_chunk(
        initial: usize, remaining: usize, close_prefix: usize,
    ) -> (chunk: (usize, usize))
        requires remaining <= initial, close_prefix <= initial,
        ensures
            chunk.0 == initial - remaining,
            chunk.0 <= chunk.1 <= initial, close_prefix <= chunk.1,
            chunk.1 == if close_prefix > chunk.0 { close_prefix } else { chunk.0 },
    {
        let already_closed = initial - remaining;
        let count = close_prefix.saturating_sub(already_closed).min(remaining);
        (already_closed, already_closed + count)
    }

    // The same ordinal drives both debug and close. Unrecorded direct
    // API frames advance the ordinal, but consume none of this prefix.
    fn visit_loader_close(
        callers: &[LoaderCaller], next: usize, api_index: usize, initial: usize, remaining: usize,
    ) -> (out: (usize, usize))
        requires
            ordered_loader_callers(callers@), next <= callers.len(), remaining <= initial,
            api_index < usize::MAX,
            next < callers.len() ==> callers@[next as int].api_index >= api_index,
            forall |i:int| 0 <= i < callers@.len() ==> #[trigger] callers@[i].close_prefix <= initial,
        ensures
            out.0 < callers.len() ==> callers@[out.0 as int].api_index >= api_index + 1,
            ({
                let matches = next < callers@.len() && callers@[next as int].api_index == api_index;
                let closed = initial - remaining;
                &&& out.0 == if matches { next + 1 } else { next as int }
                &&& out.1 >= closed && out.1 <= initial
                &&& matches ==> out.1 >= callers@[next as int].close_prefix
                &&& matches && closed >= callers@[next as int].close_prefix ==> out.1 == closed
                &&& !matches ==> out.1 == closed
            }),
    {
        if next < callers.len() && callers[next].api_index == api_index {
            let (_, end) = nested_loader_close_chunk(initial, remaining, callers[next].close_prefix);
            if next + 1 < callers.len() {
                assert(callers@[next as int].api_index < callers@[next + 1].api_index);
            }
            (next + 1, end)
        } else {
            (next, initial - remaining)
        }
    }

    proof fn run_loader_close_chunk(
        markers: Seq<u64>, start: int, end: int, i: int,
    )
        requires 0 <= start <= end <= markers.len(), 0 <= i < end - start,
        ensures ({
            let drained = markers.subrange(start, end);
            let unwind = Seq::new(drained.len(), |j:int| drained[drained.len() - 1 - j]);
            &&& unwind[unwind.len() - 1 - i] == markers[start + i]
            &&& markers.skip(start) == drained + markers.skip(end)
        }),
    {
        let drained = markers.subrange(start, end);
        assert(drained[i] == markers[start + i]);
        assert(markers.skip(start) =~= drained + markers.skip(end));
    }

}
