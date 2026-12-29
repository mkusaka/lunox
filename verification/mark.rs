//! Least fixed point of abstract strong-edge and ephemeron propagation.
//! Each round can use only objects marked in the preceding round.
use vstd::prelude::*;

verus! {
    struct Heap {
        roots: ISet<int>,
        edges: ISet<(int,int)>,
        weak_keys: ISet<(int,int,int)>,
    }

    spec fn round(h:Heap, m:ISet<int>) -> ISet<int> {
        ISet::new(|v:int|
            m.contains(v)
            || (exists |u:int| h.edges.contains((u,v)) && m.contains(u))
            || (exists |t:int,k:int| h.weak_keys.contains((t,k,v))
                && m.contains(t) && m.contains(k)))
    }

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
