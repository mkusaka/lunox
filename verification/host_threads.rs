//! Result count in lua_resume. An entry refusal leaves *nresults
//! untouched. Once entered, yields expose a suffix, all other stops
//! count the entire visible frame.
use vstd::prelude::*;

verus! {
    fn continuation_boundary(status: i64, protected: bool, recovered: bool) -> (out: bool)
        ensures
            status==0 ==> out==recovered,
            status==1 ==> out,
            status!=0 && status!=1 ==> out==protected,
    {
        // START RUST
        status == 1 || if status == 0 { recovered } else { protected }
        // END RUST
    }

    // Innermost first. A thrown error bypasses callk until a pcallk
    // catches it. If each invoked continuation returns normally, all
    // remaining parents run too, irrespective of their protection bit.
    fn unroll_recovery(parents: &[bool], thrown: i64) -> (out: (Option<usize>, usize))
        requires thrown>=2,
        ensures
            out.1<=parents.len(),
            out.0.is_none() ==> out.1==0,
            out.0.is_some() ==> out.0.unwrap()<parents.len()
                && parents@[out.0.unwrap() as int]
                && out.1+out.0.unwrap()==parents.len(),
            forall |j:int| 0<=j<parents.len() && #[trigger] parents@[j]
                ==> out.0.is_some() && out.0.unwrap()<=j,
    {
        let mut caught:Option<usize> = None;
        let mut calls:usize=0;
        let mut i:usize=0;
        while i<parents.len()
            invariant
                i<=parents.len(), calls<=i, thrown>=2,
                caught.is_none() ==> calls==0,
                caught.is_some() ==> caught.unwrap()<i
                    && parents@[caught.unwrap() as int] && calls+caught.unwrap()==i,
                forall |j:int| 0<=j<i && #[trigger] parents@[j]
                    ==> caught.is_some() && caught.unwrap()<=j,
            decreases parents.len()-i,
        {
            let status=if caught.is_some() {0} else {thrown};
            if continuation_boundary(status,parents[i],caught.is_some()) {
                if caught.is_none() {
                    caught=Some(i);
                }
                calls+=1;
            }
            i+=1;
        }
        (caught,calls)
    }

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

    // The generated diagnostic is already present in a failed base
    // unless its allocation failed. lua_resume adds one result in both
    // cases. All earlier receiver tokens are part of the argument vector.
    fn direct_failure(mut prefix:Vec<u64>,target:u64,mut args:Vec<u64>,
                      error:u64,allocation_error:bool) -> (out:(Vec<u64>,Option<i64>))
        requires
            prefix.len()+args.len()+(if allocation_error {2int} else {3int})<=usize::MAX,
        ensures ({
            let base=prefix@.push(target)+args@;
            let visible=if allocation_error {base.push(error)} else {base.push(error).push(error)};
            &&& out.0@==visible
            &&& out.1.is_some()==(visible.len()<=i32::MAX)
            &&& (out.1.is_some() ==> out.1.unwrap()==visible.len())
        }),
    {
        prefix.push(target);
        prefix.append(&mut args);
        if !allocation_error { prefix.push(error); }
        prefix.push(error);
        let count=resume_count(true,false,prefix.len(),prefix.len());
        (prefix,count)
    }

    // The caller has matched the failing thread and unprotected depth.
    // A transport slot is identified by the jump path, never by its text.
    fn retain_callback(deferred:&mut Vec<Vec<u64>>,mut frame:Vec<u64>,results:i64,
                       resetting:bool,closing:bool)
        requires results<0,old(deferred).len()<usize::MAX,
        ensures ({
            let n=old(deferred).len();
            let discard=!resetting && (n>0 || results == -5);
            let kept=if discard && frame.len()>0 {frame@.drop_last()} else {frame@};
            &&& final(deferred).len()==n+if resetting && !closing {0int} else {1int}
            &&& forall |i:int| 0<=i<n ==> (#[trigger] final(deferred)@[i])@==old(deferred)@[i]@
            &&& (final(deferred).len()>n ==> final(deferred)@[n as int]@==kept)
        }),
    {
        let allocation_failed=results == -5;
        let expose=!resetting && deferred.is_empty();
        if !resetting {
            if !expose || allocation_failed {
                frame.pop();
            }
        }
        if !resetting || closing {
            deferred.push(frame);
        }
    }

    // On ordinary failure resume_target exchanges only the first frame.
    // host_resume appends its one error result after that exchange.
    fn expose_callback(deferred:&mut [Vec<u64>],mut base:Vec<u64>,error:u64)
        -> (out:(Vec<u64>,Option<i64>))
        requires old(deferred).len()>0,old(deferred)@[0].len()<usize::MAX,
        ensures
            final(deferred).len()==old(deferred).len(),
            final(deferred)@[0]@==base@,
            forall |i:int| 0<i<old(deferred).len() ==>
                (#[trigger] final(deferred)@[i])@==old(deferred)@[i]@,
            out.0@==old(deferred)@[0]@.push(error),
            out.1.is_some()==(out.0.len()<=i32::MAX),
            out.1.is_some() ==> out.1.unwrap()==out.0.len(),
    {
        if let Some(inner)=deferred.first_mut() {
            std::mem::swap(inner,&mut base);
        }
        base.push(error);
        let count=resume_count(true,false,base.len(),base.len());
        (base,count)
    }

    // A direct lua_error always takes jump 1. A failed request can
    // instead take jump 4, even with the same token on top. Model one
    // innermost callback with a handler installed and no intervening edits.
    fn callback_result(mut base:Vec<u64>,error:u64,direct:bool,memory:bool)
        -> (out:(Vec<u64>,Option<i64>))
        requires base.len()+2<=usize::MAX,
        ensures ({
            let visible=if !direct && memory {base@.push(error)}
                else {base@.push(error).push(error)};
            &&& out.0@==visible
            &&& out.1.is_some()==(visible.len()<=i32::MAX)
            &&& (out.1.is_some() ==> out.1.unwrap()==visible.len())
        }),
    {
        let status=if memory {4i64} else {0i64};
        let jump=if !direct && status==4 {4i64} else {1i64};
        let result=if jump==4 {-5i64} else {-1i64};
        let ghost previous=base@;
        base.push(error);
        let mut deferred=Vec::new();
        retain_callback(&mut deferred,base,result,false,false);
        assert(deferred.len()==1);
        assert(previous.push(error).drop_last() =~= previous);
        assert(deferred@[0]@==if !direct && memory {previous} else {previous.push(error)});
        expose_callback(deferred.as_mut_slice(),Vec::new(),error)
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
                done[k]==#[trigger] edits[k]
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

// Project Rc::ptr_eq to equality of cell identities. The input markers
// are a strictly ordered subsequence of the leaving bindings.
verus! {
    spec fn close_indices(pos: Seq<int>, base: int, end: int) -> bool {
        &&& 0 <= base <= end
        &&& forall |k:int| 0 <= k < pos.len() ==> base <= #[trigger] pos[k] < end
        &&& forall |k:int,l:int| 0 <= k < l < pos.len() ==>
            #[trigger] pos[k] < #[trigger] pos[l]
    }

    spec fn cursor(pos: Seq<int>, i: int, j: int) -> bool {
        &&& 0 <= j <= pos.len()
        &&& forall |k:int| 0 <= k < pos.len() ==>
            ((#[trigger] pos[k] < i) == (k < j))
    }

    // One successful Env::bind, followed by the optional registration at
    // this exact position. A shadowing declaration gets its own identity.
    proof fn bind_marker(ids: Seq<int>, pos: Seq<int>, base:int, cell:int, mark:bool)
        requires ids.no_duplicates(), !ids.contains(cell),
            close_indices(pos,base,ids.len() as int),
        ensures ids.push(cell).no_duplicates(),
            close_indices(if mark {pos.push(ids.len() as int)} else {pos},
                          base, ids.len() as int+1),
            ids.push(cell)[ids.len() as int]==cell,
    {
        let more=ids.push(cell);
        assert forall |i:int,j:int| 0<=i<more.len() && 0<=j<more.len() && i!=j
            implies #[trigger] more[i]!=#[trigger] more[j] by {
            if i<ids.len() { assert(ids.contains(ids[i])); }
            if j<ids.len() { assert(ids.contains(ids[j])); }
        }
        let end=ids.len() as int;
        let next=if mark {pos.push(end)} else {pos};
        assert forall |i:int| 0<=i<next.len() implies base<=#[trigger] next[i]<end+1 by {
            if i<pos.len() { assert(next[i]==pos[i]); }
        }
        assert forall |i:int,j:int| 0<=i<j<next.len() implies
            #[trigger] next[i]<#[trigger] next[j] by {
            assert(next[i]==pos[i]);
            if j<pos.len() { assert(next[j]==pos[j]); }
        }
    }

    // A backward jump restores the saved pair (cut, depth). The marker
    // suffix is passed to detach_scope and the prefix survives the pop.
    proof fn split_markers(ids:Seq<int>, pos:Seq<int>, base:int, cut:int, depth:int)
        requires ids.no_duplicates(), close_indices(pos,base,ids.len() as int),
            base<=cut<=ids.len(), cursor(pos,cut,depth),
        ensures close_indices(pos.skip(depth),cut,ids.len() as int),
            close_indices(pos.take(depth),base,cut), ids.take(cut).no_duplicates(),
            cursor(pos.skip(depth),cut,0),
    {
        let tail=pos.skip(depth);
        let head=pos.take(depth);
        assert forall |i:int| 0<=i<tail.len() implies cut<=#[trigger] tail[i]<ids.len() by {
            assert(tail[i]==pos[depth+i]);
        }
        assert forall |i:int,j:int| 0<=i<j<tail.len() implies
            #[trigger] tail[i]<#[trigger] tail[j] by {
            assert(pos[depth+i]<pos[depth+j]);
        }
        assert forall |i:int| 0<=i<head.len() implies base<=#[trigger] head[i]<cut by {
            assert(head[i]==pos[i]);
        }
        assert forall |i:int,j:int| 0<=i<j<head.len() implies
            #[trigger] head[i]<#[trigger] head[j] by {
            assert(pos[i]<pos[j]);
        }
        let kept=ids.take(cut);
        assert forall |i:int,j:int| 0<=i<kept.len() && 0<=j<kept.len() && i!=j
            implies #[trigger] kept[i]!=#[trigger] kept[j] by {
            assert(ids[i]!=ids[j]);
        }
        detach_start(tail,cut,ids.len() as int);
    }

    proof fn retain_checkpoint(pos:Seq<int>,cut:int,depth:int,end:int,mark:bool)
        requires cursor(pos,cut,depth), cut<=end,
        ensures cursor(if mark {pos.push(end)} else {pos},cut,depth),
    {
        let next=if mark {pos.push(end)} else {pos};
        assert forall |i:int| 0<=i<next.len() implies
            ((#[trigger] next[i]<cut)==(i<depth)) by {
            if i<pos.len() { assert(next[i]==pos[i]); }
        }
    }

    // The depth saved just before the first declaration at a label
    // initially includes every registered marker.
    proof fn save_checkpoint(pos:Seq<int>, base:int, cut:int)
        requires close_indices(pos,base,cut),
        ensures cursor(pos,cut,pos.len() as int),
    {}

    // A nested rewind cannot invalidate an older saved depth.
    proof fn retain_earlier(pos:Seq<int>, old:int, old_depth:int, cut:int, depth:int)
        requires cursor(pos,old,old_depth), cursor(pos,cut,depth), old<=cut,
        ensures old_depth<=depth, cursor(pos.take(depth),old,old_depth),
    {
        if old_depth>depth {
            assert(pos[depth]<old);
            assert(pos[depth]>=cut);
        }
        let kept=pos.take(depth);
        assert forall |k:int| 0<=k<kept.len() implies
            ((#[trigger] kept[k]<old)==(k<old_depth)) by {
            assert(kept[k]==pos[k]);
        }
    }

    // At a backward goto the first undone binding is exactly the first
    // saved program counter at or beyond the target. Ordered records
    // and the partition predicate determine one split, even when several
    // names share the same declaration.
    proof fn split_point(pcs:Seq<int>, target:int, n:int, m:int)
        requires 0<=n<=pcs.len(), 0<=m<=pcs.len(),
            forall |k:int| 0<=k<pcs.len() ==> ((#[trigger] pcs[k]<target)==(k<n)),
            forall |k:int| 0<=k<pcs.len() ==> ((#[trigger] pcs[k]<target)==(k<m)),
        ensures n==m,
    {
        if n<m { assert(pcs[n]<target); }
        if m<n { assert(pcs[m]<target); }
    }

    // The caller has one record for each binding created after the first
    // label. Model the library partition_point contract on the ordered PCs.
    spec fn pc_order(pcs:Seq<int>) -> bool {
        forall |i:int,j:int| 0<=i<j<pcs.len() ==> #[trigger] pcs[i]<=#[trigger] pcs[j]
    }

    // The lower-bound search keeps a classified prefix and suffix.
    // This also covers an empty table and a target beyond the last label.
    proof fn partition_exists(pcs:Seq<int>, target:int, lo:int, hi:int) -> (n:int)
        requires pc_order(pcs), 0<=lo<=hi<=pcs.len(),
            forall |i:int| 0<=i<lo ==> #[trigger] pcs[i]<target,
            forall |i:int| hi<=i<pcs.len() ==> #[trigger] pcs[i]>=target,
        ensures lo<=n<=hi,
            forall |i:int| 0<=i<pcs.len() ==> ((#[trigger] pcs[i]<target)==(i<n)),
        decreases hi-lo,
    {
        if lo==hi {
            assert forall |i:int| 0<=i<pcs.len() implies
                ((#[trigger] pcs[i]<target)==(i<lo)) by {}
            lo
        } else {
            let mid=lo+(hi-lo)/2;
            assert(lo<=mid<hi);
            if pcs[mid]<target {
                assert forall |i:int| 0<=i<mid+1 implies #[trigger] pcs[i]<target by {
                    if i<mid { assert(pcs[i]<=pcs[mid]); }
                }
                partition_exists(pcs,target,mid+1,hi)
            } else {
                assert forall |i:int| mid<=i<pcs.len() implies #[trigger] pcs[i]>=target by {
                    if i>mid { assert(pcs[mid]<=pcs[i]); }
                }
                partition_exists(pcs,target,lo,mid)
            }
        }
    }


    proof fn append_pc(pcs:Seq<int>, pc:int)
        requires pc_order(pcs), pcs.len()>0 ==> pcs.last()<=pc,
        ensures pc_order(pcs.push(pc)),
    {
        let next=pcs.push(pc);
        assert forall |i:int,j:int| 0<=i<j<next.len() implies
            #[trigger] next[i]<=#[trigger] next[j] by {
            assert(next[i]==pcs[i]);
            if j==pcs.len() {
                if i<pcs.len()-1 { assert(pcs[i]<=pcs[pcs.len()-1]); }
            } else { assert(next[j]==pcs[j]); }
        }
    }

    // Every name in a declaration saves the depth before any of the
    // names bind. If a closer is not last, a later name's saved depth
    // need not count every marker before its own index. Only the first
    // name at each instruction can be a partition boundary.
    proof fn jump_binding_cut(pcs:Seq<int>, pos:Seq<int>, depths:Seq<int>,
                              ids:Seq<int>, first:int, base:int, target:int, at:int)
        requires pc_order(pcs), 0<=base<=first, ids.len()==first+pcs.len(),
            ids.no_duplicates(), close_indices(pos,base,ids.len() as int),
            depths.len()==pcs.len(),
            forall |i:int| 0<=i<pcs.len() && (i==0 || pcs[i-1]<pcs[i]) ==>
                cursor(pos,first+i,#[trigger] depths[i]),
            0<=at<pcs.len(),
            forall |i:int| 0<=i<pcs.len() ==> ((#[trigger] pcs[i]<target)==(i<at)),
        ensures ({
            let cut=ids.len()-(pcs.len()-at);
            let d=depths[at];
            &&& cut==first+at
            &&& base<=cut<=ids.len()
            &&& close_indices(pos.skip(d),cut,ids.len() as int)
            &&& close_indices(pos.take(d),base,cut)
            &&& ids.take(cut).no_duplicates()
            &&& pc_order(pcs.take(at))
            &&& forall |i:int| 0<=i<at ==>
                 (pcs[i]<target && ((i==0 || pcs[i-1]<pcs[i]) ==>
                     cursor(pos.take(d),first+i,#[trigger] depths[i])))
        }),
    {
        let d=depths[at];
        if at>0 {
            assert(pcs[at-1]<target);
            assert(pcs[at]>=target);
        }
        assert(cursor(pos,first+at,d));
        split_markers(ids,pos,base,first+at,d);
        let kept=pcs.take(at);
        assert forall |i:int,j:int| 0<=i<j<kept.len() implies
            #[trigger] kept[i]<=#[trigger] kept[j] by {
            assert(pcs[i]<=pcs[j]);
        }
        assert forall |i:int| 0<=i<at implies
            (pcs[i]<target && ((i==0 || pcs[i-1]<pcs[i]) ==>
                     cursor(pos.take(d),first+i,#[trigger] depths[i]))) by {
            if i==0 || pcs[i-1]<pcs[i] {
                retain_earlier(pos,first+i,depths[i],first+at,d);
            }
        }
    }

    proof fn detach_start(pos: Seq<int>, base: int, end: int)
        requires close_indices(pos,base,end),
        ensures cursor(pos,base,0),
    {}

    // The pending iterator consumes a marker precisely when the copied
    // cell is its original cell. No later marker can match that position.
    proof fn detach_step(ids: Seq<int>, pos: Seq<int>, base: int, i:int, j:int)
        requires ids.no_duplicates(), close_indices(pos,base,ids.len() as int),
                 base <= i < ids.len(), cursor(pos,i,j),
        ensures ({
            let hit = j < pos.len() && ids[pos[j]] == ids[i];
            (hit == (j < pos.len() && pos[j] == i)) &&
            cursor(pos,i+1,if hit {j+1} else {j})
        }),
    {
        let hit = j < pos.len() && ids[pos[j]] == ids[i];
        if j < pos.len() {
            assert(i <= pos[j] < ids.len());
            if i != pos[j] { assert(ids[pos[j]] != ids[i]); }
        }
        let next = if hit {j+1} else {j};
        assert forall |k:int| 0 <= k < pos.len() implies
            ((#[trigger] pos[k] < i+1) == (k < next)) by {
            if k > j { assert(pos[j] < pos[k]); }
        }
    }

    proof fn detach_end(pos: Seq<int>, base: int, end: int, j:int)
        requires close_indices(pos,base,end), cursor(pos,end,j),
        ensures j == pos.len(),
    {
        if j < pos.len() { assert(pos[j] < end); }
    }

    // The debugger and marker use the same new suffix cell. Captures
    // still use the old one, and outer locals keep sharing their cells.
    proof fn detached_writes(heap:Map<int,int>, old_id:int, new_id:int,
                             outer:int, captured:int, debug:int)
        requires old_id != new_id, outer != old_id, outer != new_id,
            heap.dom().contains(old_id), heap.dom().contains(outer),
            !heap.dom().contains(new_id),
        ensures ({
            let copy = heap.insert(new_id,heap[old_id]);
            let closure = copy.insert(old_id,captured);
            let done = closure.insert(new_id,debug);
            closure[new_id] == heap[old_id] && done[old_id] == captured &&
            done[new_id] == debug && done[outer] == heap[outer]
        }),
    {}
}

// One failed native call with an arbitrary chain of unprotected callers.
// Callers are supplied outermost first, without the forwarded error slot.
verus! {
fn failed_callbacks(mut inner:Vec<u64>,mut callers:Vec<Vec<u64>>,base:Vec<u64>,
                    error:u64,transport:bool)
    -> (out:(Vec<u64>,Option<i64>,Vec<Vec<u64>>))
    requires
        inner.len()+2<=usize::MAX,
        callers.len()<usize::MAX,
        forall |i:int| 0<=i<callers.len() ==> (#[trigger] callers@[i]).len()<usize::MAX,
    ensures ({
        let live=if transport {inner@} else {inner@.push(error)};
        &&& out.0@==live.push(error)
        &&& out.1.is_some()==(live.len()<i32::MAX)
        &&& (out.1.is_some() ==> out.1.unwrap()==live.len()+1)
        &&& out.2.len()==callers.len()+1
        &&& out.2@[0]@==base@
        &&& forall |i:int| 1<=i<=callers.len() ==>
            (#[trigger] out.2@[i])@==callers@[callers.len()-i]@
    }),
{
    let ghost source=callers@;
    let ghost prefix=inner@;
    let ghost live=if transport {prefix} else {prefix.push(error)};
    let mut deferred=Vec::new();
    inner.push(error);
    assert(inner@.drop_last() =~= prefix);
    retain_callback(&mut deferred,inner,if transport {-5} else {-1},false,true);
    while !callers.is_empty()
        invariant
            source.len()<usize::MAX,
            forall |i:int| 0<=i<source.len() ==> (#[trigger] source[i]).len()<usize::MAX,
            callers@==source.take(callers.len() as int),
            deferred.len()+callers.len()==source.len()+1,
            deferred.len()>0,
            deferred@[0]@==live,
            forall |i:int| 1<=i<deferred.len() ==>
                (#[trigger] deferred@[i])@==source[source.len()-i]@,
        decreases callers.len(),
    {
        let ghost prev=deferred@;
        let mut row=callers.pop().unwrap();
        assert(callers@ =~= source.take(callers.len() as int));
        assert(row@==source[callers.len() as int]@);
        row.push(error);
        assert(row@.drop_last() =~= source[callers.len() as int]@);
        retain_callback(&mut deferred,row,-1,false,true);
        assert forall |i:int| 1<=i<deferred.len() implies
            (#[trigger] deferred@[i])@==source[source.len()-i]@ by {
            if i<prev.len() {assert(prev[i]@==source[source.len()-i]@);}
        }
    }
    let ghost saved=deferred@;
    let (visible,count)=expose_callback(deferred.as_mut_slice(),base,error);
    assert forall |i:int| 1<=i<=source.len() implies
        (#[trigger] deferred@[i])@==source[source.len()-i]@ by {
        assert(saved[i]@==source[source.len()-i]@);
    }
    (visible,count,deferred)
}
}

verus! {
// Absolute depths in a resumed, unprotected C callback. The first
// active_len debug frames remain installed while nested calls unwind.
// As in failed_callbacks, u64 values are opaque identities, not addresses.
fn resumed_calls(mut stack: Vec<u64>, active_len: usize)
    -> (out: (Vec<u64>, usize))
    requires 0 < active_len <= stack.len(),
    ensures out.0@ == stack@, out.1 == stack.len() - active_len,
{
    let ghost original = stack@;
    let resume_prefix = active_len.saturating_sub(1);
    let mut unprotected = stack.len() - 1;
    let mut saved = Vec::new();
    while unprotected != resume_prefix
        invariant
            0 < active_len <= stack.len() <= original.len() <= usize::MAX,
            resume_prefix + 1 == active_len,
            unprotected + 1 == stack.len(),
            stack.len() + saved.len() == original.len(),
            forall |i: int| 0 <= i < stack.len() ==> #[trigger] stack@[i] == original[i],
            forall |i: int| 0 <= i < saved.len() ==>
                #[trigger] saved@[i] == original[original.len()-1-i],
        decreases unprotected
    {
        let ghost prior = saved@;
        assert(stack@[stack.len() as int-1] == original[stack.len() as int-1]);
        let function = stack.pop().unwrap();
        assert(function == original[stack.len() as int]);
        saved.push(function);
        assert forall |i: int| 0 <= i < saved.len() implies
            #[trigger] saved@[i] == original[original.len()-1-i] by {
            if i < prior.len() { assert(saved@[i] == prior[i]); }
        }
        unprotected -= 1;
    }
    assert(stack.len() == active_len);
    let count = saved.len();
    while !saved.is_empty()
        invariant
            0 < active_len <= stack.len() <= original.len() <= usize::MAX,
            count + active_len == original.len(),
            stack.len() + saved.len() == original.len(),
            forall |i: int| 0 <= i < stack.len() ==> #[trigger] stack@[i] == original[i],
            forall |i: int| 0 <= i < saved.len() ==>
                #[trigger] saved@[i] == original[original.len()-1-i],
        decreases saved.len()
    {
        let ghost prior = stack@;
        assert(saved@[saved.len() as int-1] == original[stack.len() as int]);
        let function = saved.pop().unwrap();
        assert(function == original[stack.len() as int]);
        stack.push(function);
        assert forall |i: int| 0 <= i < stack.len() implies
            #[trigger] stack@[i] == original[i] by {
            if i < prior.len() { assert(stack@[i] == prior[i]); }
        }
    }
    assert(stack@ =~= original);
    (stack, count)
}
}
