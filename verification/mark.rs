//! Least fixed point of abstract strong-edge and ephemeron propagation.
//! Each round can use only objects marked in the preceding round.
use vstd::prelude::*;

#[path = "fragments/gc_graph.rs"]
mod gc_graph;
#[path = "fragments/bootstrap.rs"]
mod bootstrap;
#[path = "fragments/queue_step.rs"]
mod queue_step;
use gc_graph::{Heap,enqueues,outgoing,Edges,precise,ids,round,least};

verus! {
    spec fn reach(h:Heap, n:nat) -> ISet<int>
        decreases n
    {
        if n==0 {h.roots} else {round(h,reach(h,(n-1) as nat))}
    }

    proof fn monotone(h:Heap,a:ISet<int>,b:ISet<int>)
        requires a.subset_of(b),
        ensures round(h,a).subset_of(round(h,b)),
    {
        assert forall |v:int| round(h,a).contains(v) implies round(h,b).contains(v) by {
            if a.contains(v) {
                assert(b.contains(v));
            } else if exists |u:int| h.edges.contains((u,v)) && a.contains(u) {
                let u=choose |u:int| h.edges.contains((u,v)) && a.contains(u);
                assert(b.contains(u));
            } else {
                let (t,k)=choose |t:int,k:int| h.weak_keys.contains((t,k,v))
                    && a.contains(t) && a.contains(k);
                assert(b.contains(t) && b.contains(k));
            }
        }
    }

    proof fn bounded(h:Heap,n:nat,closed:ISet<int>)
        requires h.roots.subset_of(closed),round(h,closed)==closed,
        ensures reach(h,n).subset_of(closed),
        decreases n
    {
        if n>0 {
            bounded(h,(n-1) as nat,closed);
            monotone(h,reach(h,(n-1) as nat),closed);
        }
    }

    proof fn keeps_roots(h:Heap,n:nat)
        ensures h.roots.subset_of(reach(h,n)),
        decreases n
    {
        if n>0 {
            keeps_roots(h,(n-1) as nat);
            let m=reach(h,(n-1) as nat);
            assert forall |v:int| m.contains(v) implies round(h,m).contains(v) by {}
        }
    }

    proof fn stable_is_least(h:Heap,n:nat,closed:ISet<int>)
        requires
            reach(h,n+1)==reach(h,n),
            h.roots.subset_of(closed),
            round(h,closed)==closed,
        ensures
            h.roots.subset_of(reach(h,n)),
            round(h,reach(h,n))==reach(h,n),
            reach(h,n).subset_of(closed),
    {
        keeps_roots(h,n);
        bounded(h,n,closed);
    }

    // Count unmarked positions in a finite enumeration. Duplicates are
    // permitted, so the bound need not assume dense or unique object IDs.
    spec fn missing(xs:Seq<int>, m:ISet<int>) -> nat
        decreases xs.len()
    {
        if xs.len()==0 {0} else {
            missing(xs.drop_last(),m) + if m.contains(xs.last()) {0nat} else {1nat}
        }
    }

    proof fn count_change(xs:Seq<int>, a:ISet<int>, b:ISet<int>, v:int)
        requires a.subset_of(b),
        ensures
            missing(xs,a) <= xs.len(),
            missing(xs,b) <= missing(xs,a),
            xs.contains(v) && !a.contains(v) && b.contains(v)
                ==> missing(xs,b) < missing(xs,a),
        decreases xs.len()
    {
        if xs.len()>0 {
            count_change(xs.drop_last(),a,b,v);
            if xs.contains(v) && xs.last()!=v {
                let i=choose |i:int| 0<=i<xs.len() && xs[i]==v;
                assert(xs.drop_last()[i]==v);
                assert(xs.drop_last().contains(v));
            }
        }
    }

    proof fn converge(h:Heap,xs:Seq<int>,closed:ISet<int>,n:nat)
        requires
            h.roots.subset_of(closed), round(h,closed)==closed,
            forall |v:int| closed.contains(v) ==> xs.contains(v),
        ensures
            exists |j:nat| n<=j<=n+missing(xs,reach(h,n)) &&
                #[trigger] reach(h,j)==reach(h,j+1),
        decreases missing(xs,reach(h,n))
    {
        let a=reach(h,n);
        let b=reach(h,n+1);
        if a==b {
            assert(reach(h,n)==reach(h,n+1));
        } else {
            bounded(h,n+1,closed);
            assert forall |v:int| a.contains(v) implies b.contains(v) by {}
            assert(exists |v:int| b.contains(v) && !a.contains(v)) by {
                if !(exists |v:int| b.contains(v) && !a.contains(v)) {
                    assert(a =~= b);
                }
            }
            let v=choose |v:int| b.contains(v) && !a.contains(v);
            assert(closed.contains(v));
            count_change(xs,a,b,v);
            converge(h,xs,closed,n+1);
            let j=choose |j:nat| n+1<=j<=n+1+missing(xs,reach(h,n+1))
                && #[trigger] reach(h,j)==reach(h,j+1);
            assert(n<=j<=n+missing(xs,reach(h,n)));
        }
    }

    proof fn finite_heap_fixpoint(h:Heap,xs:Seq<int>,heap:ISet<int>,other:ISet<int>)
        requires h.roots.subset_of(heap), round(h,heap)==heap,
            forall |v:int| heap.contains(v) ==> xs.contains(v),
            h.roots.subset_of(other), round(h,other)==other,
        ensures exists |j:nat| j<=xs.len() && #[trigger] reach(h,j)==reach(h,j+1)
            && reach(h,j).subset_of(other) && h.roots.subset_of(reach(h,j)),
    {
        converge(h,xs,heap,0);
        count_change(xs,reach(h,0),reach(h,0),0);
        let j=choose |j:nat| 0<=j<=0+missing(xs,reach(h,0)) && #[trigger] reach(h,j)==reach(h,j+1);
        stable_is_least(h,j,other);
        assert(j<=xs.len());
    }
}

// The runtime wakes pending ephemerons by key. This models the queue
// as a set of discovered objects. The Vec may contain duplicates, but a
// pop of an already marked object does not perform a second expansion.
verus! {
    spec fn awake(h:Heap,m:ISet<int>,u:int,v:int) -> bool {
        h.edges.contains((u,v))
        || (exists |t:int| #[trigger] h.weak_keys.contains((t,u,v)) && m.contains(t))
        || (exists |k:int| #[trigger] h.weak_keys.contains((u,k,v)) && (m.contains(k) || k==u))
    }

    spec fn expand(h:Heap,m:ISet<int>,q:ISet<int>,u:int) -> ISet<int> {
        ISet::new(|v:int| q.contains(v) || awake(h,m,u,v))
    }

    // All roots have been queued, every discovered object belongs to
    // every closed superset of the roots, and every edge ready now has
    // been queued. m is the set of objects expanded so far and q the
    // set ever queued (including objects already processed).
    spec fn valid(h:Heap,m:ISet<int>,q:ISet<int>,closed:ISet<int>) -> bool {
        h.roots.subset_of(q) && q.subset_of(closed) && round(h,m).subset_of(q)
    }

    proof fn queue_initial(h:Heap,closed:ISet<int>)
        requires h.roots.subset_of(closed),
        ensures valid(h,ISet::empty(),h.roots,closed),
    {
        assert forall |v:int| round(h,ISet::empty()).contains(v) implies h.roots.contains(v) by {}
    }

    proof fn queue_step(h:Heap,m:ISet<int>,q:ISet<int>,closed:ISet<int>,u:int)
        requires valid(h,m,q,closed), round(h,closed)==closed, q.contains(u),
        ensures valid(h,m.insert(u),expand(h,m,q,u),closed),
    {
        let next = expand(h,m,q,u);
        let done = m.insert(u);
        assert forall |v:int| h.roots.contains(v) implies next.contains(v) by {}
        assert forall |v:int| next.contains(v) implies closed.contains(v) by {
            if !q.contains(v) {
                assert(closed.contains(u));
                if h.edges.contains((u,v)) {
                    assert(round(h,closed).contains(v));
                } else if exists |t:int| #[trigger] h.weak_keys.contains((t,u,v)) && m.contains(t) {
                    let t = choose |t:int| h.weak_keys.contains((t,u,v)) && m.contains(t);
                    assert(round(h,m).contains(t));
                    assert(q.contains(t) && closed.contains(t));
                    assert(round(h,closed).contains(v));
                } else {
                    let k = choose |k:int| h.weak_keys.contains((u,k,v)) && (m.contains(k) || k==u);
                    if k != u {
                        assert(round(h,m).contains(k));
                        assert(q.contains(k) && closed.contains(k));
                    }
                    assert(round(h,closed).contains(v));
                }
            }
        }
        assert forall |v:int| round(h,done).contains(v) implies next.contains(v) by {
            if done.contains(v) {
                if v!=u { assert(round(h,m).contains(v)); }
            } else if exists |s:int| h.edges.contains((s,v)) && done.contains(s) {
                let s=choose |s:int| h.edges.contains((s,v)) && done.contains(s);
                if s!=u { assert(round(h,m).contains(v)); }
            } else {
                let (t,k)=choose |t:int,k:int| h.weak_keys.contains((t,k,v))
                    && done.contains(t) && done.contains(k);
                if t==u {
                    assert(h.weak_keys.contains((u,k,v)));
                    assert(m.contains(k) || k==u);
                    assert(awake(h,m,u,v));
                } else if k==u {
                    assert(h.weak_keys.contains((t,u,v)));
                    assert(m.contains(t));
                    assert(awake(h,m,u,v));
                } else {
                    assert(round(h,m).contains(v));
                }
            }
        }
    }

    // Replay any finite order of expansions, including duplicate pops.
    // A step may pop only an object previously queued.
    spec fn replay(h:Heap,s:Seq<int>) -> (bool,ISet<int>,ISet<int>)
        decreases s.len()
    {
        if s.len()==0 {
            (true,ISet::empty(),h.roots)
        } else {
            let (ok,m,q)=replay(h,s.drop_last());
            let u=s.last();
            (ok && q.contains(u),m.insert(u),expand(h,m,q,u))
        }
    }

    proof fn queue_invariant(h:Heap,s:Seq<int>,closed:ISet<int>)
        requires h.roots.subset_of(closed), round(h,closed)==closed, replay(h,s).0,
        ensures valid(h,replay(h,s).1,replay(h,s).2,closed),
        decreases s.len()
    {
        if s.len()==0 {
            queue_initial(h,closed);
        } else {
            let (ok,m,q)=replay(h,s.drop_last());
            queue_invariant(h,s.drop_last(),closed);
            queue_step(h,m,q,closed,s.last());
        }
    }

    proof fn queue_drained(h:Heap,s:Seq<int>,n:nat)
        requires replay(h,s).0, replay(h,s).1 == replay(h,s).2, reach(h,n+1)==reach(h,n),
        ensures replay(h,s).1 == reach(h,n), round(h,replay(h,s).1) == replay(h,s).1,
    {
        let q = replay(h,s).1;
        keeps_roots(h,n);
        queue_invariant(h,s,reach(h,n));
        assert forall |v:int| q.contains(v) implies round(h,q).contains(v) by {}
        assert(q =~= round(h,q));
        stable_is_least(h,n,q);
        assert(q =~= reach(h,n));
    }
}

// The pending map retains a vector per as-yet unexpanded key, including
// repeated values. Its domain may contain empty buckets. Object identity
// is represented by an integer injective across the VM's object variants.
verus! {
    type Pending = Map<int,Seq<int>>;

    spec fn bucket(p:Pending,k:int) -> Seq<int> {
        if p.dom().contains(k) { p[k] } else { Seq::empty() }
    }

    spec fn waiting(p:Pending,k:int,v:int) -> bool { bucket(p,k).contains(v) }

    spec fn indexed(h:Heap,m:ISet<int>,p:Pending) -> bool {
        forall |k:int,v:int| #[trigger] waiting(p,k,v) ==
            (!m.contains(k) && exists |t:int| m.contains(t) && #[trigger] h.weak_keys.contains((t,k,v)))
    }

    spec fn append_all(p:Pending,list:Seq<(int,int)>) -> Pending
        decreases list.len(),
    {
        if list.len()==0 { p }
        else {
            let before=append_all(p,list.drop_last());
            let (key,val)=list.last();
            before.insert(key,bucket(before,key).push(val))
        }
    }

    proof fn push_membership<T>(xs:Seq<T>,x:T,y:T)
        ensures xs.push(x).contains(y)==(xs.contains(y)||x==y),
    {
        if xs.contains(y) {
            let i=choose |i:int| 0<=i<xs.len() && xs[i]==y;
            assert(xs.push(x)[i]==y);
        } else if x==y {
            assert(xs.push(x)[xs.len() as int]==y);
        } else if xs.push(x).contains(y) {
            let i=choose |i:int| 0<=i<xs.push(x).len() && xs.push(x)[i]==y;
            assert(i<xs.len());
            assert(xs[i]==y);
        }
    }

    proof fn append_lookup(p:Pending,list:Seq<(int,int)>,k:int,v:int)
        ensures waiting(append_all(p,list),k,v)==(waiting(p,k,v)||list.contains((k,v))),
        decreases list.len(),
    {
        if list.len()!=0 {
            let rest=list.drop_last();
            let before=append_all(p,rest);
            let (key,val)=list.last();
            append_lookup(p,rest,k,v);
            assert(rest.push(list.last()) =~= list);
            push_membership(rest,list.last(),(k,v));
            if k==key {
                push_membership(bucket(before,key),val,v);
            }
        }
    }

    spec fn consume(p:Pending,u:int,list:Seq<(int,int)>) -> Pending {
        append_all(p.remove(u),list)
    }

    proof fn index_step(h:Heap,m:ISet<int>,u:int,p:Pending,list:Seq<(int,int)>)
        requires indexed(h,m,p), !m.contains(u), enqueues(h,m,u,list),
        ensures
            indexed(h,m.insert(u),consume(p,u,list)),
            forall |v:int| ! #[trigger] waiting(consume(p,u,list),u,v),
    {
        let next=consume(p,u,list);
        assert forall |k:int,v:int| #[trigger] waiting(next,k,v) ==
            (!m.insert(u).contains(k) && exists |t:int|
                m.insert(u).contains(t) && #[trigger] h.weak_keys.contains((t,k,v))) by {
            append_lookup(p.remove(u),list,k,v);
            assert(waiting(p.remove(u),k,v)==(k!=u && waiting(p,k,v)));
            if waiting(next,k,v) {
                if list.contains((k,v)) {
                    assert(h.weak_keys.contains((u,k,v)));
                } else {
                    let t=choose |t:int| m.contains(t) && h.weak_keys.contains((t,k,v));
                    assert(m.insert(u).contains(t));
                    assert(h.weak_keys.contains((t,k,v)));
                }
            } else if !m.insert(u).contains(k) && exists |t:int|
                    m.insert(u).contains(t) && h.weak_keys.contains((t,k,v)) {
                let t=choose |t:int| m.insert(u).contains(t) && h.weak_keys.contains((t,k,v));
                if t==u { assert(list.contains((k,v))); }
                else { assert(m.contains(t)); assert(waiting(p,k,v)); }
            }
        }
    }

    spec fn wake(h:Heap,m:ISet<int>,q:ISet<int>,p:Pending,u:int) -> ISet<int> {
        ISet::new(|v:int| q.contains(v) || waiting(p,u,v) || outgoing(h,m,u,v))
    }

    proof fn wake_equivalent(h:Heap,m:ISet<int>,q:ISet<int>,p:Pending,u:int)
        requires indexed(h,m,p), !m.contains(u),
        ensures wake(h,m,q,p,u)==expand(h,m,q,u),
    {
        assert(wake(h,m,q,p,u) =~= expand(h,m,q,u));
    }

    proof fn pending_step(h:Heap,m:ISet<int>,q:ISet<int>,p:Pending,u:int,
                          list:Seq<(int,int)>,closed:ISet<int>)
        requires
            valid(h,m,q,closed), round(h,closed)==closed, q.contains(u),
            indexed(h,m,p), !m.contains(u), enqueues(h,m,u,list),
        ensures
            valid(h,m.insert(u),wake(h,m,q,p,u),closed),
            indexed(h,m.insert(u),consume(p,u,list)),
            forall |v:int| #[trigger] waiting(p,u,v) ==> wake(h,m,q,p,u).contains(v),
    {
        queue_step(h,m,q,closed,u);
        index_step(h,m,u,p,list);
        wake_equivalent(h,m,q,p,u);
    }
}


// Replay successful object expansions with the actual waiting lists.
// A redundant pop cannot add edges or wake a key a second time.
verus! {
    type Work = (bool,ISet<int>,ISet<int>,Pending);
    type Visits = Seq<(int,Seq<(int,int)>)>;

    spec fn initial(h:Heap) -> Work {
        (true,ISet::empty(),h.roots,Map::empty())
    }

    spec fn progress(h:Heap,init:Work,visits:Visits) -> Work
        decreases visits.len(),
    {
        if visits.len()==0 { init }
        else {
            let (ok,m,q,p)=progress(h,init,visits.drop_last());
            let (u,list)=visits.last();
            if m.contains(u) { (ok,m,q,p) }
            else {
                (ok && q.contains(u) && enqueues(h,m,u,list),
                    m.insert(u),wake(h,m,q,p,u),consume(p,u,list))
            }
        }
    }

    spec fn invariant_at(h:Heap,s:Work,closed:ISet<int>) -> bool {
        valid(h,s.1,s.2,closed) && indexed(h,s.1,s.3)
    }

    proof fn run(h:Heap,init:Work,visits:Visits,closed:ISet<int>)
        requires
            round(h,closed)==closed, invariant_at(h,init,closed), progress(h,init,visits).0,
        ensures invariant_at(h,progress(h,init,visits),closed),
        decreases visits.len(),
    {
        if visits.len()>0 {
            let (ok,m,q,p)=progress(h,init,visits.drop_last());
            let (u,list)=visits.last();
            run(h,init,visits.drop_last(),closed);
            if !m.contains(u) {
                pending_step(h,m,q,p,u,list,closed);
            }
        }
    }

    spec fn drained(s:Work) -> bool { s.0 && s.1==s.2 }

    proof fn drained_is_least(h:Heap,s:Work,n:nat)
        requires drained(s), invariant_at(h,s,reach(h,n)), reach(h,n+1)==reach(h,n),
        ensures s.1==reach(h,n), round(h,s.1)==s.1, h.roots.subset_of(s.1),
    {
        let q=s.1;
        assert forall |v:int| q.contains(v) implies round(h,q).contains(v) by {}
        assert(q =~= round(h,q));
        stable_is_least(h,n,q);
        assert(q =~= reach(h,n));
    }

    spec fn resume(s:Work,extra:ISet<int>) -> Work {
        (true,s.1,s.1.union(extra),s.3)
    }

    spec fn augmented(h:Heap,extra:ISet<int>) -> Heap {
        Heap{roots:h.roots.union(extra),edges:h.edges,weak_keys:h.weak_keys}
    }

    // Retain the first marked set and pending map. Only the new roots
    // need to be put on the physical queue. The discovered set also
    // includes already popped objects.
    proof fn restart(h:Heap,s:Work,extra:ISet<int>,closed:ISet<int>)
        requires
            drained(s), indexed(h,s.1,s.3), round(h,s.1)==s.1,
            h.roots.subset_of(s.1), s.1.subset_of(closed), extra.subset_of(closed),
        ensures invariant_at(augmented(h,extra),resume(s,extra),closed),
    {
        let h2=augmented(h,extra);
        assert(round(h2,s.1) =~= round(h,s.1));
        assert(h2.roots.subset_of(s.1.union(extra)));
        assert(s.1.union(extra).subset_of(closed));
        assert(indexed(h2,s.1,s.3));
    }

    spec fn batch(registered:ISet<int>,marked:ISet<int>) -> ISet<int> {
        ISet::new(|v:int| registered.contains(v) && !marked.contains(v))
    }

    // The second pass computes exactly the same marks as a fresh mark
    // from the ordinary roots and all pending finalizers at once.
    proof fn atomic(h:Heap,registered:ISet<int>,first:Visits,second:Visits,n:nat,k:nat)
        requires ({
            let a=progress(h,initial(h),first);
            let extra=batch(registered,a.1);
            let h2=augmented(h,extra);
            &&& drained(a)
            &&& drained(progress(h2,resume(a,extra),second))
            &&& reach(h,n+1)==reach(h,n)
            &&& reach(h2,k+1)==reach(h2,k)
        }),
        ensures ({
            let a=progress(h,initial(h),first);
            let extra=batch(registered,a.1);
            let h2=augmented(h,extra);
            let b=progress(h2,resume(a,extra),second);
            &&& a.1==reach(h,n)
            &&& b.1==reach(h2,k)
            &&& a.1.subset_of(b.1)
            &&& registered.subset_of(b.1)
            &&& indexed(h2,b.1,b.3)
            &&& round(h2,b.1)==b.1
        }),
    {
        let a=progress(h,initial(h),first);
        let extra=batch(registered,a.1);
        let h2=augmented(h,extra);
        let b=progress(h2,resume(a,extra),second);
        keeps_roots(h,n);
        queue_initial(h,reach(h,n));
        assert(indexed(h,ISet::empty(),Map::empty()));
        run(h,initial(h),first,reach(h,n));
        drained_is_least(h,a,n);
        keeps_roots(h2,k);
        assert(h.roots.subset_of(reach(h2,k)));
        assert(extra.subset_of(reach(h2,k)));
        assert(round(h,reach(h2,k)) =~= round(h2,reach(h2,k)));
        bounded(h,n,reach(h2,k));
        restart(h,a,extra,reach(h2,k));
        run(h2,resume(a,extra),second,reach(h2,k));
        drained_is_least(h2,b,k);
        assert forall |v:int| registered.contains(v) implies b.1.contains(v) by {
            if !a.1.contains(v) { assert(extra.contains(v)); }
        }
    }

    proof fn resurrected_key(h:Heap,registered:ISet<int>,a:ISet<int>,b:ISet<int>,
                             table:int,key:int,value:int)
        requires
            a.subset_of(b), registered.subset_of(b),
            round(augmented(h,batch(registered,a)),b)==b,
            registered.contains(key), !a.contains(key), a.contains(table),
            h.weak_keys.contains((table,key,value)),
        ensures
            batch(registered,a).contains(key),
            b.contains(key), b.contains(value),
    {
        assert(round(augmented(h,batch(registered,a)),b).contains(value));
    }
}


// The abstract queue never forgets a pop. Recover it from the concrete
// LIFO stack by taking the union with the set already marked.
verus! {
    spec fn discovered(m:ISet<int>, stack:Seq<int>) -> ISet<int> {
        ISet::new(|v:int| m.contains(v) || stack.contains(v))
    }

    proof fn appended(a:Seq<int>, b:Seq<int>, v:int)
        ensures (a+b).contains(v) == (a.contains(v) || b.contains(v)),
    {
        if (a+b).contains(v) {
            let i=choose |i:int| 0<=i<(a+b).len() && (a+b)[i]==v;
            if i<a.len() { assert(a[i]==v); }
            else { assert(b[i-a.len()]==v); }
        }
        if a.contains(v) {
            let i=choose |i:int| 0<=i<a.len() && a[i]==v;
            assert((a+b)[i]==v);
        }
        if b.contains(v) {
            let i=choose |i:int| 0<=i<b.len() && b[i]==v;
            assert((a+b)[a.len()+i]==v);
        }
    }

    spec fn lifo(h:Heap,m:ISet<int>,stack:Seq<int>,p:Pending,ready:Seq<int>) -> Seq<int>
        recommends stack.len()>0,
    {
        let u=stack.last();
        if m.contains(u) { stack.drop_last() }
        else { stack.drop_last()+bucket(p,u)+ready }
    }

    proof fn lifo_refines(h:Heap,m:ISet<int>,stack:Seq<int>,p:Pending,
                          ready:Seq<int>,list:Seq<(int,int)>)
        requires
            stack.len()>0,
            !m.contains(stack.last()) ==> enqueues(h,m,stack.last(),list),
            !m.contains(stack.last()) ==> (forall |v:int| #[trigger] ready.contains(v)
                == outgoing(h,m,stack.last(),v)),
        ensures ({
            let u=stack.last();
            let state=progress(h,(true,m,discovered(m,stack),p),seq![(u,list)]);
            state == (true,m.insert(u),discovered(m.insert(u),lifo(h,m,stack,p,ready)),
                      if m.contains(u) { p } else { consume(p,u,list) })
        }),
    {
        let u=stack.last();
        let q=discovered(m,stack);
        reveal_with_fuel(progress,2);
        let tail=stack.drop_last();
        assert(tail.push(u) =~= stack);
        push_membership(tail,u,u);
        assert(q.contains(u));
        let next=discovered(m.insert(u),lifo(h,m,stack,p,ready));
        if m.contains(u) {
            assert(m.insert(u) =~= m);
            assert(next =~= q) by {
                assert forall |v:int| next.contains(v)==q.contains(v) by {
                    push_membership(tail,u,v);
                }
            }
        } else {
            assert forall |v:int| next.contains(v)==wake(h,m,q,p,u).contains(v) by {
                push_membership(tail,u,v);
                appended(tail,bucket(p,u),v);
                appended(tail+bucket(p,u),ready,v);
            }
            assert(next =~= wake(h,m,q,p,u));
        }
        assert(seq![(u,list)].drop_last() =~= Seq::<(int,Seq<(int,int)>)>::empty());
    }

    proof fn empty_stack(m:ISet<int>,p:Pending)
        ensures drained((true,m,discovered(m,Seq::empty()),p)),
    {
        assert(discovered(m,Seq::empty()) =~= m);
    }
}

// Relate the source-checked pop to the integer identities used by progress.
// The abstract map may distinguish empty buckets from absent ones; both
// give the same sequence. Key injectivity is needed when removing a bucket.
verus! {
    spec fn reflects<K>(code:spec_fn(K)->int,k:K,m:ISet<int>,p:Pending,
                        seen:Set<K>,wait:Map<K,Vec<K>>) -> bool {
        &&& m.contains(code(k))==seen.contains(k)
        &&& bucket(p,code(k))==(if wait.contains_key(k) { ids(code,wait[k]@) }
                                else { Seq::empty() })
    }

    proof fn ids_concat<K>(code:spec_fn(K)->int,a:Seq<K>,b:Seq<K>)
        ensures ids(code,a+b)==ids(code,a)+ids(code,b),
    {
        let joined=ids(code,a+b);
        let parts=ids(code,a)+ids(code,b);
        assert(joined =~= parts) by {
            assert forall |i:int| 0<=i<joined.len() implies joined[i]==parts[i] by {
                if i<a.len() {
                    assert((a+b)[i]==a[i]);
                } else {
                    assert((a+b)[i]==b[i-a.len()]);
                }
            }
        }
    }

    proof fn pop_refines<K>(
        code:spec_fn(K)->int, m:ISet<int>,p:Pending,
        stack:Seq<K>,seen:Set<K>,wait:Map<K,Vec<K>>,
        out:Option<(K,bool)>,next:Seq<K>,visited:Set<K>,left:Map<K,Vec<K>>,
        h:Heap,ready:Seq<int>,list:Seq<(int,int)>,
    )
        requires
            stack.len()>0,
            queue_step::popped(stack,seen,wait,out,next,visited,left),
            forall |k:K| #[trigger] reflects(code,k,m,p,seen,wait),
            forall |k:K| #[trigger] code(k)==code(stack.last()) ==> k==stack.last(),
            !m.contains(code(stack.last())) ==> enqueues(h,m,code(stack.last()),list),
            !m.contains(code(stack.last())) ==> (forall |v:int| #[trigger] ready.contains(v)
                == outgoing(h,m,code(stack.last()),v)),
        ensures ({
            let u=code(stack.last());
            let fresh=!m.contains(u);
            let q=discovered(m,ids(code,stack));
            let after=if fresh { ids(code,next)+ready } else { ids(code,next) };
            &&& out==Some((stack.last(),fresh))
            &&& fresh ==> (forall |k:K| #[trigger] reflects(code,k,m.insert(u),p.remove(u),visited,left))
            &&& !fresh ==> (forall |k:K| #[trigger] reflects(code,k,m.insert(u),p,visited,left))
            &&& progress(h,(true,m,q,p),seq![(u,list)])==
                (true,m.insert(u),discovered(m.insert(u),after),
                 if fresh { consume(p,u,list) } else { p })
        }),
    {
        let top=stack.last();
        let u=code(top);
        let fresh=!m.contains(u);
        let xs=ids(code,stack);
        assert(reflects(code,top,m,p,seen,wait));
        assert(xs.last()==u);
        assert(ids(code,stack.drop_last()) =~= xs.drop_last());
        assert forall |k:K| #[trigger] reflects(code,k,m.insert(u),p.remove(u),visited,left)
            || !fresh by {
            assert(reflects(code,k,m,p,seen,wait));
            if k!=top { assert(code(k)!=u); }
        }
        assert forall |k:K| #[trigger] reflects(code,k,m.insert(u),p,visited,left)
            || fresh by {
            assert(reflects(code,k,m,p,seen,wait));
            if k!=top { assert(code(k)!=u); }
        }
        if fresh {
            if wait.contains_key(top) {
                ids_concat(code,stack.drop_last(),wait[top]@);
            } else {
                assert(xs.drop_last()+Seq::<int>::empty() =~= xs.drop_last());
            }
            assert(ids(code,next)==xs.drop_last()+bucket(p,u));
        }
        lifo_refines(h,m,xs,p,ready,list);
    }
}

// A record gives the pre-insertion map and the key and value in a Wait
// event. Model defer_value by the new bucket's content,
// leaving its capacity and the map's internal node representation free.
verus! {
    type WaitTrace<K> = Seq<(Map<K,Vec<K>>,K,K)>;

    spec fn values_for<K>(wait:Map<K,Vec<K>>,key:K) -> Seq<K> {
        if wait.contains_key(key) { wait[key]@ } else { Seq::empty() }
    }

    spec fn wait_steps<K>(start:Map<K,Vec<K>>,steps:WaitTrace<K>,end:Map<K,Vec<K>>) -> bool
        decreases steps.len(),
    {
        if steps.len()==0 { start==end }
        else {
            let (prior,key,value)=steps.last();
            &&& wait_steps(start,steps.drop_last(),prior)
            &&& queue_step::deferred(prior,key,value,end)
        }
    }

    spec fn wait_labels<K>(code:spec_fn(K)->int,steps:WaitTrace<K>) -> Seq<(int,int)>
        decreases steps.len(),
    {
        if steps.len()==0 { Seq::empty() }
        else {
            let (_,key,value)=steps.last();
            wait_labels(code,steps.drop_last()).push((code(key),code(value)))
        }
    }

    spec fn wait_pairs<K>(steps:WaitTrace<K>) -> Seq<(K,K)>
        decreases steps.len(),
    {
        if steps.len()==0 { Seq::empty() }
        else {
            let (_,key,value)=steps.last();
            wait_pairs(steps.drop_last()).push((key,value))
        }
    }

    proof fn wait_encoding<K>(code:spec_fn(K)->int,steps:WaitTrace<K>)
        ensures gc_graph::pair_ids(code,wait_pairs(steps))==wait_labels(code,steps),
        decreases steps.len(),
    {
        let pairs=wait_pairs(steps);
        if steps.len()>0 {
            let rest=steps.drop_last();
            let (_,key,value)=steps.last();
            wait_encoding(code,rest);
            assert(pairs.len()>0);
            assert(pairs.drop_last() =~= wait_pairs(rest));
            assert(pairs.last()==(key,value));
        }
    }

    proof fn wait_refines<K>(code:spec_fn(K)->int,m:ISet<int>,p:Pending,seen:Set<K>,
                             start:Map<K,Vec<K>>,steps:WaitTrace<K>,end:Map<K,Vec<K>>,k:K)
        requires
            wait_steps(start,steps,end),
            reflects(code,k,m,p,seen,start),
            forall |other:K| #[trigger] code(other)==code(k) ==> other==k,
        ensures
            reflects(code,k,m,append_all(p,wait_labels(code,steps)),seen,end),
        decreases steps.len(),
    {
        if steps.len()>0 {
            let (prior,key,value)=steps.last();
            let rest=steps.drop_last();
            wait_refines(code,m,p,seen,start,rest,prior,k);
            let labels=wait_labels(code,rest);
            let before=append_all(p,labels);
            let list=wait_labels(code,steps);
            assert(list.len()>0);
            assert(list.drop_last() =~= labels);
            assert(list.last()==(code(key),code(value)));
            let after=append_all(p,list);
            assert(after==before.insert(code(key),bucket(before,code(key)).push(code(value))));
            if key==k {
                let old_values=values_for(prior,k);
                assert(bucket(before,code(k))==ids(code,old_values)) by {
                    if !prior.contains_key(k) {
                        assert(ids(code,old_values) =~= Seq::<int>::empty());
                    }
                }
                assert(ids(code,end[k]@) =~= ids(code,old_values).push(code(value)));
            } else {
                assert(code(key)!=code(k));
                assert(end.remove(key).contains_key(k)==prior.remove(key).contains_key(k));
                if prior.contains_key(k) { assert(end.remove(key)[k]==prior.remove(key)[k]); }
                assert(bucket(after,code(k))==bucket(before,code(k)));
            }
        }
    }

    proof fn waiting_after_scan<K>(
        code:spec_fn(K)->int,m:ISet<int>,u:int,p:Pending,seen:Set<K>,
        start:Map<K,Vec<K>>,steps:WaitTrace<K>,end:Map<K,Vec<K>>,
    )
        requires
            wait_steps(start,steps,end),
            forall |k:K| #[trigger] reflects(code,k,m.insert(u),p.remove(u),seen,start),
            forall |k:K,j:K| #![trigger code(k),code(j)] code(k)==code(j) ==> k==j,
        ensures
            forall |k:K| #[trigger] reflects(code,k,m.insert(u),
                consume(p,u,wait_labels(code,steps)),seen,end),
    {
        assert forall |k:K| #[trigger] reflects(code,k,m.insert(u),
            consume(p,u,wait_labels(code,steps)),seen,end) by {
            assert(reflects(code,k,m.insert(u),p.remove(u),seen,start));
            assert forall |other:K| #[trigger] code(other)==code(k) implies other==k by {}
            wait_refines(code,m.insert(u),p.remove(u),seen,start,steps,end,k);
        }
    }
}

verus! {
    type State = (ISet<int>,Seq<int>,Pending);
    type Trace = Seq<(State,Seq<int>,Seq<(int,int)>)>;

    spec fn view(s:State) -> Work {
        (true,s.0,discovered(s.0,s.1),s.2)
    }

    // Each record contains the pre-pop state and the two edge streams.
    // Only a first visit reads either stream.
    spec fn stack_trace(h:Heap,start:State,steps:Trace,end:State) -> bool
        decreases steps.len(),
    {
        if steps.len()==0 { start==end }
        else {
            let (s,ready,list)=steps.last();
            let (m,stack,p)=s;
            &&& stack_trace(h,start,steps.drop_last(),s)
            &&& stack.len()>0
            &&& ({
                let u=stack.last();
                &&& end.0==m.insert(u)
                &&& end.1==lifo(h,m,stack,p,ready)
                &&& end.2==(if m.contains(u) { p } else { consume(p,u,list) })
                &&& !m.contains(u) ==> enqueues(h,m,u,list)
                &&& !m.contains(u) ==> (forall |v:int| #[trigger] ready.contains(v)
                    == outgoing(h,m,u,v))
            })
        }
    }

    proof fn preserves(h:Heap,start:State,steps:Trace,end:State,closed:ISet<int>)
        requires stack_trace(h,start,steps,end), invariant_at(h,view(start),closed),
                 round(h,closed)==closed,
        ensures invariant_at(h,view(end),closed),
        decreases steps.len(),
    {
        if steps.len()>0 {
            let (s,ready,list)=steps.last();
            let (m,stack,p)=s;
            preserves(h,start,steps.drop_last(),s,closed);
            lifo_refines(h,m,stack,p,ready,list);
            run(h,view(s),seq![(stack.last(),list)],closed);
        }
    }

    proof fn collect(h:Heap,roots:Seq<int>,steps:Trace,m:ISet<int>,p:Pending,n:nat)
        requires
            forall |v:int| #[trigger] roots.contains(v)==h.roots.contains(v),
            stack_trace(h,(ISet::empty(),roots,Map::empty()),steps,(m,Seq::empty(),p)),
            reach(h,n+1)==reach(h,n),
        ensures m==reach(h,n), indexed(h,m,p), round(h,m)==m, h.roots.subset_of(m),
    {
        keeps_roots(h,n);
        queue_initial(h,reach(h,n));
        assert(indexed(h,ISet::empty(),Map::empty()));
        assert(discovered(ISet::empty(),roots) =~= h.roots);
        let end=(m,Seq::<int>::empty(),p);
        preserves(h,(ISet::empty(),roots,Map::empty()),steps,end,reach(h,n));
        empty_stack(m,p);
        drained_is_least(h,view(end),n);
    }
}

verus! {
    // Fresh pops reduce the number of unmarked identities even if they
    // queue many edges. Duplicate pops strictly shorten the stack.
    proof fn decreases_rank(h:Heap,universe:Seq<int>,heap:ISet<int>,s:State,
                            ready:Seq<int>,list:Seq<(int,int)>,t:State)
        requires
            forall |v:int| heap.contains(v) ==> universe.contains(v),
            invariant_at(h,view(s),heap),
            stack_trace(h,s,seq![(s,ready,list)],t),
        ensures
            missing(universe,t.0)<missing(universe,s.0)
            || (missing(universe,t.0)==missing(universe,s.0) && t.1.len()<s.1.len()),
    {
        let u=s.1.last();
        assert(s.1.contains(u)) by { assert(s.1[s.1.len()-1]==u); }
        assert(heap.contains(u));
        if s.0.contains(u) {
            assert(t.0 =~= s.0);
        } else {
            assert(s.0.subset_of(t.0));
            count_change(universe,s.0,t.0,u);
        }
    }

    // A finite heap removes the need to supply a stabilization index.
    proof fn finite_collection(h:Heap,universe:Seq<int>,heap:ISet<int>,
                               roots:Seq<int>,steps:Trace,m:ISet<int>,p:Pending)
        requires
            h.roots.subset_of(heap), round(h,heap)==heap,
            forall |v:int| heap.contains(v) ==> universe.contains(v),
            forall |v:int| #[trigger] roots.contains(v)==h.roots.contains(v),
            stack_trace(h,(ISet::empty(),roots,Map::empty()),steps,(m,Seq::empty(),p)),
        ensures
            round(h,m)==m, h.roots.subset_of(m), indexed(h,m,p),
            forall |c:ISet<int>| h.roots.subset_of(c) && #[trigger] round(h,c)==c
                ==> m.subset_of(c),
    {
        converge(h,universe,heap,0);
        let j=choose |j:nat| 0<=j<=0+missing(universe,reach(h,0))
            && #[trigger] reach(h,j)==reach(h,j+1);
        collect(h,roots,steps,m,p,j);
        assert forall |c:ISet<int>| h.roots.subset_of(c) && #[trigger] round(h,c)==c
            implies m.subset_of(c) by {
            stable_is_least(h,j,c);
        }
    }
}

verus! {
    // Consume a concrete stack using the supplied finite edge streams.
    // No bound on the number of duplicates or traversal depth is needed.
    proof fn finish(h:Heap,universe:Seq<int>,heap:ISet<int>,edges:Edges,
                    start:State,steps:Trace,s:State)
        requires
            forall |v:int| heap.contains(v) ==> universe.contains(v),
            round(h,heap)==heap, precise(h,heap,edges),
            invariant_at(h,view(s),heap), stack_trace(h,start,steps,s),
        ensures exists |trace:Trace,m:ISet<int>,p:Pending|
            stack_trace(h,start,trace,(m,Seq::empty(),p)),
        decreases missing(universe,s.0), s.1.len(),
    {
        let (m,stack,p)=s;
        if stack.len()==0 {
            assert(stack =~= Seq::<int>::empty());
            assert(stack_trace(h,start,steps,(m,Seq::empty(),p)));
        } else {
            let u=stack.last();
            assert(stack.contains(u)) by { assert(stack[stack.len()-1]==u); }
            assert(heap.contains(u));
            assert forall |v:int| m.contains(v) implies heap.contains(v) by {
                assert(discovered(m,stack).contains(v));
            }
            assert(m.subset_of(heap));
            let (ready,list)=if m.contains(u) { (Seq::empty(),Seq::empty()) } else { edges(m,u) };
            let record=(s,ready,list);
            let t=(m.insert(u),lifo(h,m,stack,p,ready),
                if m.contains(u) { p } else { consume(p,u,list) });
            assert(steps.push(record).drop_last() =~= steps);
            assert(stack_trace(h,start,steps.push(record),t));
            assert(seq![record].drop_last() =~= Trace::empty());
            reveal_with_fuel(stack_trace,2);
            assert(stack_trace(h,s,seq![record],t));
            decreases_rank(h,universe,heap,s,ready,list,t);
            preserves(h,s,seq![record],t,heap);
            finish(h,universe,heap,edges,start,steps.push(record),t);
        }
    }
}

verus! {
    // The first fixed point supplies the next generation. The second can
    // retain more objects for finalization without making them old.
    proof fn tenure_after_atomic(h:Heap,old_set:ISet<int>,ordinary:ISet<int>,
        registered:ISet<int>,retained:ISet<int>,full:bool,generational:bool,minor:bool)
        requires
            least(h,ordinary), ordinary.subset_of(retained),
            minor ==> !full && generational && old_set.subset_of(h.roots),
        ensures ({
            let next=gc_graph::tenured(full,generational,ordinary);
            &&& next.subset_of(retained)
            &&& minor ==> old_set.subset_of(next)
            &&& !full && generational ==> round(h,next)==next
            &&& forall |v:int| #[trigger] batch(registered,ordinary).contains(v)
                ==> !next.contains(v)
        }),
    {
        if minor {
            assert forall |v:int| old_set.contains(v) implies ordinary.contains(v) by {
                assert(h.roots.contains(v));
            }
        }
    }

    // A stable major and the following minors have the same fixed point.
    // Assume unchanged roots and edge relation, with all registrations rooted.
    proof fn stable_string_pass(h:Heap,old_set:ISet<int>,registered:ISet<int>,minor:bool)
        requires least(h,old_set), registered.subset_of(h.roots),
        ensures
            least(if minor {augmented(h,old_set)} else {h},old_set),
            batch(registered,old_set)==ISet::<int>::empty(),
            gc_graph::tenured(false,true,old_set)==old_set,
    {
        assert(batch(registered,old_set) =~= ISet::<int>::empty()) by {
            assert forall |v:int| #[trigger] batch(registered,old_set).contains(v) implies false by {
                if registered.contains(v) {
                    assert(h.roots.contains(v));
                    assert(old_set.contains(v));
                }
            }
        }
        if minor {
            let next=augmented(h,old_set);
            assert(next.roots =~= old_set);
            assert(round(next,old_set) =~= round(h,old_set));
            assert(least(next,old_set));
        }
    }

    proof fn complete_pass(h:Heap,universe:Seq<int>,heap:ISet<int>,edges:Edges,start:State)
        requires
            forall |v:int| heap.contains(v) ==> universe.contains(v),
            h.roots.subset_of(heap), round(h,heap)==heap, precise(h,heap,edges),
            forall |c:ISet<int>| h.roots.subset_of(c) && #[trigger] round(h,c)==c
                ==> invariant_at(h,view(start),c),
        ensures
            exists |trace:Trace,m:ISet<int>,p:Pending|
                #[trigger] stack_trace(h,start,trace,(m,Seq::empty(),p))
                    && least(h,m) && indexed(h,m,p),
    {
        finish(h,universe,heap,edges,start,Trace::empty(),start);
        let (trace,m,p)=choose |trace:Trace,m:ISet<int>,p:Pending|
            stack_trace(h,start,trace,(m,Seq::empty(),p));
        converge(h,universe,heap,0);
        let j=choose |j:nat| 0<=j<=0+missing(universe,reach(h,0))
            && #[trigger] reach(h,j)==reach(h,j+1);
        keeps_roots(h,j);
        let end=(m,Seq::<int>::empty(),p);
        preserves(h,start,trace,end,reach(h,j));
        empty_stack(m,p);
        drained_is_least(h,view(end),j);
        assert forall |c:ISet<int>| h.roots.subset_of(c) && #[trigger] round(h,c)==c
            implies m.subset_of(c) by { stable_is_least(h,j,c); }
        assert(least(h,m));
    }

    proof fn from_roots(h:Heap,universe:Seq<int>,heap:ISet<int>,edges:Edges,roots:Seq<int>)
        requires
            forall |v:int| heap.contains(v) ==> universe.contains(v),
            h.roots.subset_of(heap), round(h,heap)==heap, precise(h,heap,edges),
            forall |v:int| #[trigger] roots.contains(v)==h.roots.contains(v),
        ensures
            exists |trace:Trace,m:ISet<int>,p:Pending|
                #[trigger] stack_trace(h,(ISet::empty(),roots,Map::empty()),trace,(m,Seq::empty(),p))
                    && least(h,m) && indexed(h,m,p),
    {
        let start=(ISet::<int>::empty(),roots,Map::<int,Seq<int>>::empty());
        assert(discovered(ISet::empty(),roots) =~= h.roots);
        assert(indexed(h,ISet::empty(),Map::empty()));
        assert forall |c:ISet<int>| h.roots.subset_of(c) && #[trigger] round(h,c)==c
            implies invariant_at(h,view(start),c) by { queue_initial(h,c); }
        complete_pass(h,universe,heap,edges,start);
    }
}

verus! {
    // Atomic marking reuses the old buckets. A previously unmarked key
    // may now release values in a table visited only in the first pass.
    proof fn from_finalizers(h:Heap,universe:Seq<int>,heap:ISet<int>,edges:Edges,
                             m:ISet<int>,p:Pending,registered:ISet<int>,roots:Seq<int>)
        requires
            forall |v:int| heap.contains(v) ==> universe.contains(v),
            h.roots.subset_of(heap), round(h,heap)==heap, precise(h,heap,edges),
            least(h,m), indexed(h,m,p), registered.subset_of(heap),
            forall |v:int| #[trigger] roots.contains(v)==batch(registered,m).contains(v),
        ensures ({
            let h2=augmented(h,batch(registered,m));
            exists |trace:Trace,b:ISet<int>,pending:Pending|
                #[trigger] stack_trace(h2,(m,roots,p),trace,(b,Seq::empty(),pending))
                    && least(h2,b) && indexed(h2,b,pending)
                    && m.subset_of(b) && registered.subset_of(b)
        }),
    {
        let extra=batch(registered,m);
        let h2=augmented(h,extra);
        let start=(m,roots,p);
        assert(extra.subset_of(heap));
        assert(h2.roots.subset_of(heap));
        assert(round(h2,heap) =~= round(h,heap));
        assert(precise(h2,heap,edges));
        assert(discovered(m,roots) =~= m.union(extra));
        assert forall |c:ISet<int>| h2.roots.subset_of(c) && #[trigger] round(h2,c)==c
            implies invariant_at(h2,view(start),c) by {
            assert(round(h,c) =~= round(h2,c));
            assert(h.roots.subset_of(c));
            assert(extra.subset_of(c));
            restart(h,(true,m,m,p),extra,c);
        }
        complete_pass(h2,universe,heap,edges,start);
        let (trace,b,pending)=choose |trace:Trace,b:ISet<int>,pending:Pending|
            #[trigger] stack_trace(h2,start,trace,(b,Seq::empty(),pending))
                && least(h2,b) && indexed(h2,b,pending);
        assert(round(h,b) =~= round(h2,b));
        assert(h.roots.subset_of(b));
        assert(m.subset_of(b));
        assert forall |v:int| registered.contains(v) implies b.contains(v) by {
            if !m.contains(v) { assert(extra.contains(v)); }
        }
    }
}

// A runtime trace records the actual collection views before each pop,
// immediately after waking a key and at the end of the scan. The marked
// identities and integer pending map are ghost state, initially empty.
verus! {
    struct Snapshot<K> {
        stack:Seq<K>,
        seen:Set<K>,
        wait:Map<K,Vec<K>>,
        marked:ISet<int>,
        pending:Pending,
    }

    struct Visit<K> {
        before:Snapshot<K>,
        fresh:bool,
        woken:Seq<K>,
        left:Map<K,Vec<K>>,
        ready:Seq<K>,
        deferred:WaitTrace<K>,
    }

    spec fn work_view<K>(code:spec_fn(K)->int,s:Snapshot<K>) -> Work {
        (true,s.marked,discovered(s.marked,ids(code,s.stack)),s.pending)
    }

    spec fn aligned<K>(code:spec_fn(K)->int,s:Snapshot<K>) -> bool {
        forall |k:K| #[trigger] reflects(code,k,s.marked,s.pending,s.seen,s.wait)
    }

    spec fn pop_scan<K>(h:Heap,code:spec_fn(K)->int,v:Visit<K>,end:Snapshot<K>) -> bool {
        let s=v.before;
        let top=s.stack.last();
        let u=code(top);
        let list=wait_labels(code,v.deferred);
        &&& s.stack.len()>0
        &&& queue_step::popped(s.stack,s.seen,s.wait,Some((top,v.fresh)),v.woken,end.seen,v.left)
        &&& end.marked==s.marked.insert(u)
        &&& if v.fresh {
            &&& gc_graph::scan(h,s.marked,code,top,v.ready,wait_pairs(v.deferred))
            &&& end.stack==v.woken+v.ready
            &&& wait_steps(v.left,v.deferred,end.wait)
            &&& end.pending==consume(s.pending,u,list)
        } else {
            &&& end.stack==v.woken
            &&& end.wait==v.left
            &&& end.pending==s.pending
        }
    }

    proof fn preserve_scan<K>(h:Heap,code:spec_fn(K)->int,v:Visit<K>,end:Snapshot<K>,closed:ISet<int>)
        requires
            forall |k:K,j:K| #![trigger code(k),code(j)] code(k)==code(j) ==> k==j,
            round(h,closed)==closed,
            aligned(code,v.before),
            invariant_at(h,work_view(code,v.before),closed),
            pop_scan(h,code,v,end),
        ensures aligned(code,end), invariant_at(h,work_view(code,end),closed),
    {
        let s=v.before;
        let top=s.stack.last();
        let u=code(top);
        let list=wait_labels(code,v.deferred);
        let out=Some((top,v.fresh));
        assert(reflects(code,top,s.marked,s.pending,s.seen,s.wait));
        assert(v.fresh==!s.marked.contains(u));
        wait_encoding(code,v.deferred);
        assert forall |k:K| #[trigger] code(k)==code(top) implies k==top by {}
        pop_refines(code,s.marked,s.pending,s.stack,s.seen,s.wait,out,v.woken,end.seen,v.left,
                    h,ids(code,v.ready),list);
        if v.fresh {
            ids_concat(code,v.woken,v.ready);
            waiting_after_scan(code,s.marked,u,s.pending,end.seen,v.left,v.deferred,end.wait);
        }
        assert forall |k:K| #[trigger] reflects(code,k,end.marked,end.pending,end.seen,end.wait) by {
            if v.fresh {
                assert(reflects(code,k,s.marked.insert(u),consume(s.pending,u,list),end.seen,end.wait));
            } else {
                assert(reflects(code,k,s.marked.insert(u),s.pending,end.seen,v.left));
            }
        }
        let visits=seq![(u,list)];
        assert(progress(h,work_view(code,s),visits)==work_view(code,end));
        run(h,work_view(code,s),visits,closed);
    }

    spec fn pass_trace<K>(h:Heap,code:spec_fn(K)->int,roots:Seq<K>,
                          steps:Seq<Visit<K>>,end:Snapshot<K>) -> bool
        decreases steps.len(),
    {
        if steps.len()==0 {
            &&& end.stack==roots
            &&& end.seen==Set::empty()
            &&& end.wait==Map::empty()
            &&& end.marked==ISet::empty()
            &&& end.pending==Map::empty()
        } else {
            &&& pass_trace(h,code,roots,steps.drop_last(),steps.last().before)
            &&& pop_scan(h,code,steps.last(),end)
        }
    }

    proof fn pass_invariant<K>(h:Heap,code:spec_fn(K)->int,roots:Seq<K>,
                               steps:Seq<Visit<K>>,end:Snapshot<K>,closed:ISet<int>)
        requires
            forall |k:K,j:K| #![trigger code(k),code(j)] code(k)==code(j) ==> k==j,
            gc_graph::seeded(h,code,roots),
            pass_trace(h,code,roots,steps,end),
            round(h,closed)==closed,
            h.roots.subset_of(closed),
        ensures aligned(code,end), invariant_at(h,work_view(code,end),closed),
        decreases steps.len(),
    {
        if steps.len()==0 {
            assert forall |k:K| #[trigger] reflects(code,k,end.marked,end.pending,end.seen,end.wait) by {}
            assert(discovered(end.marked,ids(code,roots)) =~= h.roots);
            queue_initial(h,closed);
            assert(indexed(h,end.marked,end.pending));
        } else {
            pass_invariant(h,code,roots,steps.drop_last(),steps.last().before,closed);
            preserve_scan(h,code,steps.last(),end,closed);
        }
    }

    proof fn drained_pass<K>(h:Heap,code:spec_fn(K)->int,roots:Seq<K>,
                             steps:Seq<Visit<K>>,end:Snapshot<K>,n:nat)
        requires
            forall |k:K,j:K| #![trigger code(k),code(j)] code(k)==code(j) ==> k==j,
            gc_graph::seeded(h,code,roots),
            pass_trace(h,code,roots,steps,end),
            end.stack.len()==0,
            reach(h,n+1)==reach(h,n),
        ensures
            gc_graph::marked_exact(code,end.seen,reach(h,n)),
    {
        keeps_roots(h,n);
        pass_invariant(h,code,roots,steps,end,reach(h,n));
        assert(ids(code,end.stack) =~= Seq::<int>::empty());
        empty_stack(end.marked,end.pending);
        drained_is_least(h,work_view(code,end),n);
        assert forall |k:K| #[trigger] end.seen.contains(k)==reach(h,n).contains(code(k)) by {
            assert(reflects(code,k,end.marked,end.pending,end.seen,end.wait));
        }
    }
}

// The second traversal starts with exactly the first pass's visited set
// and waiting map, including keys which were not ordinary roots.
verus! {
    spec fn resumed_trace<K>(h:Heap,code:spec_fn(K)->int,start:Snapshot<K>,
                             steps:Seq<Visit<K>>,end:Snapshot<K>) -> bool
        decreases steps.len(),
    {
        if steps.len()==0 { start==end }
        else {
            &&& resumed_trace(h,code,start,steps.drop_last(),steps.last().before)
            &&& pop_scan(h,code,steps.last(),end)
        }
    }

    proof fn resumed_invariant<K>(h:Heap,code:spec_fn(K)->int,start:Snapshot<K>,
                                  steps:Seq<Visit<K>>,end:Snapshot<K>,closed:ISet<int>)
        requires
            forall |k:K,j:K| #![trigger code(k),code(j)] code(k)==code(j) ==> k==j,
            round(h,closed)==closed,
            aligned(code,start),
            invariant_at(h,work_view(code,start),closed),
            resumed_trace(h,code,start,steps,end),
        ensures aligned(code,end), invariant_at(h,work_view(code,end),closed),
        decreases steps.len(),
    {
        if steps.len()>0 {
            resumed_invariant(h,code,start,steps.drop_last(),steps.last().before,closed);
            preserve_scan(h,code,steps.last(),end,closed);
        }
    }

    proof fn atomic_trace<K>(h:Heap,code:spec_fn(K)->int,roots:Seq<K>,registered:ISet<int>,
        first:Seq<Visit<K>>,a:Snapshot<K>,start:Snapshot<K>,second:Seq<Visit<K>>,b:Snapshot<K>,
        n:nat,k:nat)
        requires
            forall |i:K,j:K| #![trigger code(i),code(j)] code(i)==code(j) ==> i==j,
            gc_graph::seeded(h,code,roots),
            pass_trace(h,code,roots,first,a),
            a.stack.len()==0, reach(h,n+1)==reach(h,n),
            start.seen==a.seen, start.wait==a.wait,
            start.marked==a.marked, start.pending==a.pending,
            forall |x:int| #[trigger] ids(code,start.stack).contains(x)
                ==batch(registered,a.marked).contains(x),
            ({
                let h2=augmented(h,batch(registered,a.marked));
                &&& resumed_trace(h2,code,start,second,b)
                &&& b.stack.len()==0
                &&& reach(h2,k+1)==reach(h2,k)
            }),
        ensures ({
            let h2=augmented(h,batch(registered,reach(h,n)));
            &&& a.marked==reach(h,n)
            &&& b.marked==reach(h2,k)
            &&& indexed(h2,b.marked,b.pending)
            &&& registered.subset_of(b.marked)
            &&& a.marked.subset_of(b.marked)
            &&& forall |i:K| #[trigger] b.seen.contains(i)==reach(h2,k).contains(code(i))
        }),
    {
        keeps_roots(h,n);
        pass_invariant(h,code,roots,first,a,reach(h,n));
        assert(ids(code,a.stack) =~= Seq::<int>::empty());
        empty_stack(a.marked,a.pending);
        drained_is_least(h,work_view(code,a),n);
        let extra=batch(registered,a.marked);
        let h2=augmented(h,extra);
        keeps_roots(h2,k);
        assert(h.roots.subset_of(reach(h2,k)));
        assert(extra.subset_of(reach(h2,k)));
        assert(round(h,reach(h2,k)) =~= round(h2,reach(h2,k)));
        bounded(h,n,reach(h2,k));
        restart(h,work_view(code,a),extra,reach(h2,k));
        assert(discovered(start.marked,ids(code,start.stack)) =~= a.marked.union(extra));
        assert(work_view(code,start)==resume(work_view(code,a),extra));
        resumed_invariant(h2,code,start,second,b,reach(h2,k));
        assert(ids(code,b.stack) =~= Seq::<int>::empty());
        empty_stack(b.marked,b.pending);
        drained_is_least(h2,work_view(code,b),k);
        assert forall |x:int| registered.contains(x) implies b.marked.contains(x) by {
            if !a.marked.contains(x) { assert(extra.contains(x)); }
        }
        assert forall |i:K| #[trigger] b.seen.contains(i)==reach(h2,k).contains(code(i)) by {
            assert(reflects(code,i,b.marked,b.pending,b.seen,b.wait));
        }
    }
}

#[path = "fragments/finalizer_batch.rs"]
mod finalizer_batch;
use finalizer_batch::partition;
use gc_graph::tables;

verus! {
    // Map the scheduler's usize table indices into the same identity
    // namespace as the stack. No assumption that registrations are unique.
    proof fn scheduled_batch<K>(code:spec_fn(K)->int,table:spec_fn(usize)->K,
        indices:Seq<usize>,live:Seq<bool>,m:ISet<int>,n:nat,x:int)
        requires
            n<=indices.len(),live.len()==indices.len(),
            forall |i:int| 0<=i<indices.len() ==> #[trigger] live[i]==m.contains(code(table(indices[i]))),
        ensures ({
            let pending=partition(indices,live,n,false);
            ids(code,tables(table,pending)).contains(x)==
                (ids(code,tables(table,indices.take(n as int))).contains(x) && !m.contains(x))
        }),
        decreases n,
    {
        if n>0 {
            let j=(n-1) as nat;
            scheduled_batch(code,table,indices,live,m,j,x);
            let v=code(table(indices[j as int]));
            let prior=ids(code,tables(table,indices.take(j as int)));
            let full=ids(code,tables(table,indices.take(n as int)));
            assert(full =~= prior.push(v));
            push_membership(prior,v,x);
            let old=partition(indices,live,j,false);
            let pending=partition(indices,live,n,false);
            if !live[j as int] {
                let prev=ids(code,tables(table,old));
                assert(ids(code,tables(table,pending)) =~= prev.push(v));
                push_membership(prev,v,x);
            }
        }
    }
}

// Clearing weak values can delete a strong key from an already-scanned
// table. The traversal does not read that row again, even if a cycle
// puts the same table back on the stack during resurrection.
verus! {
    spec fn unvisited_rows<K>(h:Heap,post:Heap,code:spec_fn(K)->int,visited:Set<K>) -> bool {
        forall |o:K| #![trigger code(o)] !visited.contains(o) ==> {
            let u=code(o);
            &&& forall |x:int| #[trigger] post.edges.contains((u,x))==h.edges.contains((u,x))
            &&& forall |x:int,y:int| #[trigger] post.weak_keys.contains((u,x,y))==
                h.weak_keys.contains((u,x,y))
        }
    }

    proof fn unchanged_scan<K>(h:Heap,post:Heap,code:spec_fn(K)->int,visited:Set<K>,
                               o:K,m:ISet<int>,ready:Seq<K>,pairs:Seq<(K,K)>)
        requires
            unvisited_rows(h,post,code,visited), !visited.contains(o),
            gc_graph::scan(post,m,code,o,ready,pairs),
        ensures gc_graph::scan(h,m,code,o,ready,pairs),
    {
        let u=code(o);
        let list=gc_graph::pair_ids(code,pairs);
        assert forall |k:int,v:int| #[trigger] list.contains((k,v)) ==
            (h.weak_keys.contains((u,k,v)) && !m.contains(k) && k!=u) by {
            assert(post.weak_keys.contains((u,k,v))==h.weak_keys.contains((u,k,v)));
        }
        assert forall |x:int| #[trigger] ids(code,ready).contains(x)==outgoing(h,m,u,x) by {
            assert(post.edges.contains((u,x))==h.edges.contains((u,x)));
            if outgoing(post,m,u,x) && !post.edges.contains((u,x)) {
                let k=choose |k:int| post.weak_keys.contains((u,k,x)) && m.insert(u).contains(k);
                assert(h.weak_keys.contains((u,k,x)));
            }
            if outgoing(h,m,u,x) && !h.edges.contains((u,x)) {
                let k=choose |k:int| h.weak_keys.contains((u,k,x)) && m.insert(u).contains(k);
                assert(post.weak_keys.contains((u,k,x)));
            }
        }
    }

    proof fn after_clearing<K>(h:Heap,post:Heap,code:spec_fn(K)->int,start:Snapshot<K>,
                               steps:Seq<Visit<K>>,end:Snapshot<K>)
        requires
            unvisited_rows(h,post,code,start.seen),
            resumed_trace(post,code,start,steps,end),
        ensures
            start.seen.subset_of(end.seen),
            resumed_trace(h,code,start,steps,end),
        decreases steps.len(),
    {
        if steps.len()>0 {
            let v=steps.last();
            let s=v.before;
            after_clearing(h,post,code,start,steps.drop_last(),s);
            let o=s.stack.last();
            assert(end.seen==s.seen.insert(o));
            if v.fresh {
                assert(!s.seen.contains(o));
                unchanged_scan(h,post,code,start.seen,o,s.marked,v.ready,wait_pairs(v.deferred));
            }
            assert(pop_scan(h,code,v,end));
        }
    }
}

// Consume the scheduler's actual partition postcondition and the trace
// of scans on the heap after weak-value clearing. Neither exact membership
// of the second stack nor preservation of every visited row is assumed.
verus! {
    proof fn atomic_pass<K>(
        h:Heap,post:Heap,code:spec_fn(K)->int,table:spec_fn(usize)->K,
        roots:Seq<K>,first:Seq<Visit<K>>,a:Snapshot<K>,registered:ISet<int>,
        indices:Seq<usize>,live:Seq<bool>,selected:Seq<usize>,start:Snapshot<K>,
        second:Seq<Visit<K>>,b:Snapshot<K>,n:nat,j:nat,
    )
        requires
            forall |k:K,r:K| #![trigger code(k),code(r)] code(k)==code(r) ==> k==r,
            gc_graph::seeded(h,code,roots),
            pass_trace(h,code,roots,first,a), a.stack.len()==0,
            reach(h,n+1)==reach(h,n),
            indices.len()==live.len(),
            forall |i:int| 0<=i<indices.len() ==> #[trigger] live[i]==
                a.marked.contains(code(table(indices[i]))),
            forall |x:int| #[trigger] registered.contains(x)==ids(code,tables(table,indices)).contains(x),
            selected==partition(indices,live,indices.len(),false),
            start.stack==tables(table,selected),
            start.seen==a.seen, start.wait==a.wait,
            start.marked==a.marked, start.pending==a.pending,
            unvisited_rows(h,post,code,start.seen),
            resumed_trace(post,code,start,second,b), b.stack.len()==0,
            ({
                let h2=augmented(h,batch(registered,a.marked));
                reach(h2,j+1)==reach(h2,j)
            }),
        ensures ({
            let h2=augmented(h,batch(registered,reach(h,n)));
            &&& gc_graph::marked_exact(code,a.seen,reach(h,n))
            &&& gc_graph::marked_exact(code,b.seen,reach(h2,j))
            &&& a.marked==reach(h,n)
            &&& b.marked==reach(h2,j)
            &&& a.marked.subset_of(b.marked)
            &&& a.seen.subset_of(b.seen)
            &&& registered.subset_of(b.marked)
            &&& indexed(h2,b.marked,b.pending)
        }),
    {
        drained_pass(h,code,roots,first,a,n);
        let extra=batch(registered,a.marked);
        let h2=augmented(h,extra);
        assert(indices.take(indices.len() as int) =~= indices);
        assert forall |x:int| #[trigger] ids(code,start.stack).contains(x)==extra.contains(x) by {
            scheduled_batch(code,table,indices,live,a.marked,indices.len(),x);
            assert(registered.contains(x)==ids(code,tables(table,indices)).contains(x));
        }
        assert(unvisited_rows(h2,post,code,start.seen));
        after_clearing(h2,post,code,start,second,b);
        atomic_trace(h,code,roots,registered,first,a,start,second,b,n,j);
    }
}

verus! {
    // Rooting just the previously unmarked registrations computes the
    // same final closure as rooting every registration at once.
    proof fn all_registered(h:Heap,registered:ISet<int>,ordinary:ISet<int>,marked:ISet<int>)
        requires
            least(augmented(h,batch(registered,ordinary)),marked),
            registered.subset_of(marked),
        ensures least(augmented(h,registered),marked),
    {
        let both=augmented(h,registered);
        let selected=augmented(h,batch(registered,ordinary));
        assert(round(both,marked) =~= round(selected,marked));
        assert(selected.roots.subset_of(both.roots));
        assert(both.roots.subset_of(marked));
        assert forall |c:ISet<int>| both.roots.subset_of(c) && #[trigger] round(both,c)==c
            implies marked.subset_of(c) by {
            assert(selected.roots.subset_of(c));
            assert(round(selected,c) =~= round(both,c));
            assert(marked.subset_of(c));
        }
    }

}

// The two physical passes need no stabilization index as an input.
// A finite closed arena suffices. The snapshot after the second drain
// has precisely the membership required by bitmap::sweep_from_mark.
verus! {
    proof fn finite_atomic<K>(h:Heap,post:Heap,universe:Seq<int>,heap:ISet<int>,
        code:spec_fn(K)->int,table:spec_fn(usize)->K,roots:Seq<K>,
        registrations:Seq<usize>,live:Seq<bool>,registered:ISet<int>,
        first:Seq<Visit<K>>,a:Snapshot<K>,start:Snapshot<K>,second:Seq<Visit<K>>,b:Snapshot<K>)
        requires
            forall |i:K,j:K| #![trigger code(i),code(j)] code(i)==code(j) ==> i==j,
            forall |x:int| heap.contains(x) ==> universe.contains(x),
            round(h,heap)==heap, h.roots.subset_of(heap), registered.subset_of(heap),
            gc_graph::seeded(h,code,roots),
            pass_trace(h,code,roots,first,a), a.stack.len()==0,
            forall |x:int| #[trigger] ids(code,tables(table,registrations)).contains(x)
                ==registered.contains(x),
            live.len()==registrations.len(),
            forall |i:int| 0<=i<registrations.len() ==> #[trigger] live[i]==
                a.seen.contains(table(registrations[i])),
            start.seen==a.seen, start.wait==a.wait,
            start.marked==a.marked, start.pending==a.pending,
            start.stack==tables(table,partition(registrations,live,registrations.len(),false)),
            unvisited_rows(h,post,code,a.seen),
            resumed_trace(post,code,start,second,b), b.stack.len()==0,
        ensures
            least(h,a.marked), least(augmented(h,batch(registered,a.marked)),b.marked),
            gc_graph::marked_exact(code,a.seen,a.marked),
            gc_graph::marked_exact(code,b.seen,b.marked),
            registered.subset_of(b.marked), a.marked.subset_of(b.marked),
            b.marked.subset_of(heap),
            gc_graph::completed(augmented(h,registered),heap,code,b.seen),
            b.marked==gc_graph::reachable(augmented(h,registered)),
    {
        converge(h,universe,heap,0);
        let n=choose |j:nat| 0<=j<=0+missing(universe,reach(h,0)) &&
            #[trigger] reach(h,j)==reach(h,j+1);
        drained_pass(h,code,roots,first,a,n);
        keeps_roots(h,n);
        pass_invariant(h,code,roots,first,a,reach(h,n));
        assert(ids(code,a.stack) =~= Seq::<int>::empty());
        empty_stack(a.marked,a.pending);
        drained_is_least(h,work_view(code,a),n);
        assert forall |i:int| 0<=i<registrations.len() implies #[trigger] live[i]==
            a.marked.contains(code(table(registrations[i]))) by {
            assert(a.seen.contains(table(registrations[i]))==
                reach(h,n).contains(code(table(registrations[i]))));
        }
        let extra=batch(registered,a.marked);
        let h2=augmented(h,extra);
        assert(h2.roots.subset_of(heap));
        assert(round(h2,heap) =~= round(h,heap));
        converge(h2,universe,heap,0);
        let k=choose |j:nat| 0<=j<=0+missing(universe,reach(h2,0)) &&
            #[trigger] reach(h2,j)==reach(h2,j+1);
        atomic_pass(h,post,code,table,roots,first,a,registered,registrations,live,
            partition(registrations,live,registrations.len(),false),start,second,b,n,k);
        keeps_roots(h2,k);
        bounded(h2,k,heap);
        assert forall |c:ISet<int>| h.roots.subset_of(c) && #[trigger] round(h,c)==c
            implies a.marked.subset_of(c) by { bounded(h,n,c); }
        assert forall |c:ISet<int>| h2.roots.subset_of(c) && #[trigger] round(h2,c)==c
            implies b.marked.subset_of(c) by { bounded(h2,k,c); }
        assert(least(h2,b.marked));
        all_registered(h,registered,a.marked,b.marked);
        gc_graph::identify(augmented(h,registered),b.marked);
    }
}

verus! {
    // The path starts at a collector seed and ends at the target
    // thread. Main and active resume seeds give a singleton path.
    // A reachable wrapper adds one ordinary strong object edge.
    spec fn rooted_path(h: Heap, path: Seq<int>) -> bool {
        &&& path.len() > 0
        &&& h.roots.contains(path[0])
        &&& forall |i:int| 0 < i < path.len() ==>
            #[trigger] h.edges.contains((path[i - 1], path[i]))
    }

    proof fn retain_path(h: Heap, closed: ISet<int>, path: Seq<int>)
        requires
            rooted_path(h, path), h.roots.subset_of(closed), round(h, closed) == closed,
        ensures closed.contains(path.last()),
        decreases path.len(),
    {
        if path.len() > 1 {
            let earlier = path.drop_last();
            assert forall |i:int| 0 < i < earlier.len() implies
                #[trigger] h.edges.contains((earlier[i - 1], earlier[i])) by {
                assert(earlier[i] == path[i]);
                assert(earlier[i - 1] == path[i - 1]);
            }
            retain_path(h, closed, earlier);
            let prior = earlier.last();
            assert(h.edges.contains((prior, path.last())));
        }
    }

    // Once the thread has been discovered, the first visit adds the
    // currently traceable frame row. This is the ordinary strong-edge
    // part of collector traversal, including an in-flight peer
    // failure row or a published failed/suspended thread row.
    proof fn mark_resumed_thread_row<K>(
        h: Heap, code: spec_fn(K) -> int, roots: Seq<K>, steps: Seq<Visit<K>>,
        end: Snapshot<K>, n: nat, thread: K, path: Seq<int>,
        row: Seq<K>,
    )
        requires
            forall |a:K,b:K| #![trigger code(a),code(b)] code(a) == code(b) ==> a == b,
            gc_graph::seeded(h, code, roots),
            pass_trace(h, code, roots, steps, end), end.stack.len() == 0,
            reach(h, n + 1) == reach(h, n),
            rooted_path(h, path), path.last() == code(thread),
            forall |i:int| 0 <= i < row.len() ==>
                #[trigger] h.edges.contains((code(thread), code(row[i]))),
        ensures
            end.seen.contains(thread),
            forall |i:int| 0 <= i < row.len() ==> end.seen.contains(#[trigger] row[i]),
    {
        let marked = reach(h, n);
        keeps_roots(h, n);
        retain_path(h, marked, path);
        drained_pass(h, code, roots, steps, end, n);
        assert forall |i:int| 0 <= i < row.len() implies end.seen.contains(#[trigger] row[i]) by {
            assert(h.edges.contains((code(thread), code(row[i]))));
            assert(round(h, marked).contains(code(row[i])));
        }
    }

    // Push an explicit thread object after the incoming roots. Nested
    // resumes and frame refreshes operate beyond this root. When the
    // child returns, truncating its slice leaves the older seed intact.
    fn nested_resume_seeds(
        roots: &mut Vec<usize>, caller: usize, child: usize, retained: &[usize],
    )
        requires old(roots)@.len() + retained.len() + 2 <= usize::MAX,
        ensures
            final(roots)@ == old(roots)@.push(caller) + retained@,
            final(roots)@.contains(caller),
    {
        let caller_base = roots.len();
        roots.push(caller);
        roots.extend_from_slice(retained);
        let ghost caller_roots = roots@;
        let child_base = roots.len();
        roots.push(child);
        assert(roots@[child_base as int] == child);
        roots.truncate(child_base);
        assert(roots@ =~= caller_roots);
        assert(roots@[caller_base as int] == caller);
    }

    // The wrapper is scanned solely when the collector reaches its
    // function object. A wrapper ID is no unconditional thread root.
    proof fn resume_thread_path(h: Heap, thread: int, wrapper: Option<int>)
        requires match wrapper {
            None => h.roots.contains(thread),
            Some(function) => h.roots.contains(function) && h.edges.contains((function, thread)),
        },
        ensures exists |path:Seq<int>| #[trigger] rooted_path(h, path) && path.last() == thread,
    {
        let path = if wrapper.is_some() { seq![wrapper.unwrap(), thread] } else { seq![thread] };
        assert forall |i:int| 0 < i < path.len() implies #[trigger] h.edges.contains((path[i-1],path[i])) by {
            assert(i == 1);
        }
        assert(rooted_path(h, path));
    }
}
