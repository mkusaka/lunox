//! Result count in lua_resume. An entry refusal leaves *nresults
//! untouched. Once entered, yields expose a suffix, all other stops
//! count the entire visible frame.
use vstd::prelude::*;

verus! {
    fn resume_count(entered: bool, yielded: bool, top: usize, n: usize) -> (out: Option<i64>)
        ensures
            !entered ==> out == Some(-1i64),
            entered && yielded ==> (out.is_some() == (n <= top && n <= i32::MAX)),
            entered && !yielded ==> (out.is_some() == (top <= i32::MAX)),
            entered && out.is_some() ==> 0 <= out.unwrap() <= i32::MAX,
            entered && out.is_some() ==> out.unwrap() <= top,
            entered && out.is_some() && yielded ==> out.unwrap() == n,
            entered && out.is_some() && !yielded ==> out.unwrap() == top,
    {
        // START RUST
        if !entered {
            return Some(-1);
        }
        let count = if yielded { n } else { top };
        if count > i32::MAX as usize || count > top {
            None
        } else {
            Some(count as i64)
        }
        // END RUST
    }
}

// Project API values to opaque identities. Each suspended caller retains
// an independent saved row while the public row can be edited by a child.
verus! {
    type Slots = Map<usize, Seq<int>>;

    spec fn publish(rows:Slots, caller:usize, child:usize, visible:Seq<int>) -> Slots {
        rows.insert(caller,visible).insert(child,Seq::empty())
    }

    spec fn finish(rows:Slots, caller:usize, child:usize, saved:Seq<int>,
                   returned:Seq<int>) -> Slots {
        rows.insert(child,returned).insert(caller,saved)
    }

    proof fn direct_handoff(rows:Slots, caller:usize, child:usize, visible:Seq<int>)
        requires caller!=child,
        ensures
            publish(rows,caller,child,visible)[caller]==visible,
            publish(rows,caller,child,visible)[child].len()==0,
            forall |i:usize| rows.dom().contains(i) && i!=caller && i!=child ==>
                #[trigger] publish(rows,caller,child,visible)[i]==rows[i],
    {}

    // An arbitrary sequence of reentrant writes can change both the
    // caller and unrelated slots. Returning the child cannot overwrite
    // the updated caller before the swap, even if the child failed.
    proof fn restore_handoff(rows:Slots, caller:usize, child:usize,
                             saved:Seq<int>, returned:Seq<int>)
        requires caller!=child, rows.dom().contains(caller),
        ensures
            rows.insert(child,returned)[caller]==rows[caller],
            finish(rows,caller,child,saved,returned)[caller]==saved,
            finish(rows,caller,child,saved,returned)[child]==returned,
            forall |i:usize| rows.dom().contains(i) && i!=caller && i!=child ==>
                #[trigger] finish(rows,caller,child,saved,returned)[i]==rows[i],
    {}

    // A child calls back into the parent, changes its stack and returns.
    // The original thread's backing row is restored independently of
    // the new visible contents. Both rows include any error payloads.
    proof fn round_trip(rows:Slots, caller:usize, child:usize, visible:Seq<int>,
                        active:Seq<int>, edits:Seq<int>, results:Seq<int>)
        requires caller!=child, rows.dom().contains(caller),
        ensures ({
            let outer=publish(rows,caller,child,visible);
            let inner=publish(outer,child,caller,active);
            let back=finish(inner,child,caller,outer[child],edits);
            let done=finish(back,caller,child,rows[caller],results);
            outer[caller]==visible && inner[child]==active &&
            back.insert(child,results)[caller]==edits &&
            done[caller]==rows[caller] && done[child]==results
        }),
    {}
}

// Represent a close list or a parked (status, upvalue identities) pair
// by an opaque sequence. Track absence separately from an empty record.
verus! {
    spec fn enter(rows:Slots, caller:usize, child:usize, live:Seq<int>) -> Slots {
        rows.insert(caller,live).remove(child)
    }

    spec fn restore_key(rows:Slots, saved:Slots, id:usize) -> Slots {
        if saved.dom().contains(id) { rows.insert(id,saved[id]) }
        else { rows.remove(id) }
    }

    proof fn suspend_metadata(rows:Slots, a:usize, b:usize, live:Seq<int>)
        requires a!=b,
        ensures ({
            let pushed=rows.insert(a,live);
            let paused=enter(rows,a,b,live);
            &&& pushed.dom().contains(b)==rows.dom().contains(b)
            &&& rows.dom().contains(b) ==> pushed[b]==rows[b]
            &&& paused.dom().contains(a) && paused[a]==live
            &&& !paused.dom().contains(b)
            &&& forall |k:usize| k!=a && k!=b ==>
                #[trigger] paused.dom().contains(k)==rows.dom().contains(k) &&
                (rows.dom().contains(k) ==> paused[k]==rows[k])
        }),
    {}

    // The child publishes its final close list even if it began empty.
    // Loading the edited parent list must not consume the saved backing row.
    proof fn close_return(saved:Slots, edits:Slots, a:usize, b:usize, child:Seq<int>)
        requires a!=b,
        ensures ({
            let published=edits.insert(b,child);
            let done=restore_key(published.remove(a),saved,a);
            &&& published.dom().contains(a)==edits.dom().contains(a)
            &&& edits.dom().contains(a) ==> published[a]==edits[a]
            &&& done.dom().contains(a)==saved.dom().contains(a)
            &&& saved.dom().contains(a) ==> done[a]==saved[a]
            &&& done.dom().contains(b) && done[b]==child
            &&& forall |k:usize| k!=a && k!=b ==>
                #[trigger] done.dom().contains(k)==edits.dom().contains(k) &&
                (edits.dom().contains(k) ==> done[k]==edits[k])
        }),
    {}

    // A nested request may rewrite any suspended frame but preserves
    // the parked key set. Prove the induction step for arbitrary depth.
    proof fn parked_return(saved:Slots, edits:Slots, a:usize, b:usize,
                           live:Seq<int>, child:Seq<int>)
        requires a!=b, !saved.dom().contains(a),
            edits.dom()==enter(saved,a,b,live).dom(),
        ensures ({
            let rest=edits.remove(a);
            let done=if saved.dom().contains(b) { rest.insert(b,child) } else { rest };
            &&& edits.dom().contains(a)
            &&& done.dom()==saved.dom()
            &&& saved.dom().contains(b) ==> done[b]==child
            &&& forall |k:usize| saved.dom().contains(k) && k!=b ==>
                #[trigger] done[k]==edits[k]
        }),
    {
        let rest=edits.remove(a);
        let done=if saved.dom().contains(b) { rest.insert(b,child) } else { rest };
        assert(done.dom() =~= saved.dom());
    }
}


// A parked frame stores cell identities, not a snapshot of their values.
// Close markers share the same thread key but have an independent backing
// row. The initially running caller has no entry in the parked map.
verus! {
    type Frame = (int, Seq<usize>);
    type Parked = Map<usize, Frame>;

    spec fn park(p: Parked, caller: usize, target: usize, frame: Frame) -> Parked {
        p.insert(caller, frame).remove(target)
    }

    spec fn unpark(p: Parked, caller: usize, target: usize,
                   borrowed: bool, returned: Frame) -> Parked {
        if borrowed { p.remove(caller).insert(target, returned) }
        else { p.remove(caller) }
    }

    proof fn nested_frame_edit(p: Parked, a: usize, b: usize, parent: Frame,
                               child: Frame, edited: Frame, returned: Frame)
        requires a != b, !p.dom().contains(a),
        ensures ({
            let outer = park(p, a, b, parent);
            let inner = park(outer, b, a, child);
            let back = unpark(inner, b, a, outer.dom().contains(a), edited);
            let done = unpark(back, a, b, p.dom().contains(b), returned);
            outer.dom().contains(a) && outer[a] == parent &&
            inner.dom().contains(b) && inner[b] == child &&
            back.dom().contains(a) && back[a] == edited &&
            (done.dom() =~= p.dom()) &&
            (p.dom().contains(b) ==> done[b] == returned) &&
            (forall |t: usize| t != b && p.dom().contains(t) ==> #[trigger] done[t] == p[t])
        }),
    {
        let outer = park(p, a, b, parent);
        let inner = park(outer, b, a, child);
        let back = unpark(inner, b, a, outer.dom().contains(a), edited);
        let done = unpark(back, a, b, p.dom().contains(b), returned);
        assert(done.dom() =~= p.dom());
    }

    // Each cell addresses shared storage. Even a second upvalue position
    // that aliases the edited one must observe the latest write.
    proof fn edit_parked_cell(cells: Map<usize, int>, frame: Frame,
                              written: int, read: int, value: int)
        requires
            0 <= written < frame.1.len(), 0 <= read < frame.1.len(),
            cells.dom().contains(frame.1[written]),
            cells.dom().contains(frame.1[read]),
        ensures ({
            let after = cells.insert(frame.1[written], value);
            after[frame.1[read]] == if frame.1[read] == frame.1[written] {
                value
            } else { cells[frame.1[read]] }
        }),
    {}

    spec fn restore_markers(m: Slots, caller: usize, target: usize,
                            saved: Option<Seq<int>>, markers: Seq<int>) -> Slots {
        let rows = m.insert(target, markers).remove(caller);
        match saved {
            Some(original) => rows.insert(caller, original),
            None => rows,
        }
    }

    proof fn marker_exchange(m: Slots, caller: usize, target: usize,
                             saved: Option<Seq<int>>, markers: Seq<int>)
        requires caller != target, m.dom().contains(caller),
        ensures ({
            let done = restore_markers(m, caller, target, saved, markers);
            m.insert(target, markers)[caller] == m[caller] &&
            done[target] == markers && done.dom().contains(target) &&
            done.dom().contains(caller) == saved.is_some() &&
            (saved.is_some() ==> done[caller] == saved.unwrap()) &&
            (forall |t: usize| t != caller && t != target && m.dom().contains(t)
                ==> #[trigger] done[t] == m[t])
        }),
    {}
}
