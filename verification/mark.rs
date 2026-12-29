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
}
