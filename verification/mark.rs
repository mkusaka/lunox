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
