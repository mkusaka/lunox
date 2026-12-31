//! Shared graph interface of the collector and the queue simulation.
use vstd::prelude::*;

verus! {
    // Nodes are integers in the simulations and collector objects in
    // reachability.rs. Both use the one definition of reachable below.
    #[verifier::reject_recursive_types(N)]
    pub struct Heap<N=int> {
        pub roots: ISet<N>,
        pub edges: ISet<(N,N)>,
        pub weak_keys: ISet<(N,N,N)>,
    }

    // The supplied list is the projection of this object's entries onto
    // Target::Wait, in arbitrary order, after marking u. The self-key case
    // must be ready immediately and cannot be appended to the bucket.
    pub open spec fn enqueues(h:Heap,m:ISet<int>,u:int,list:Seq<(int,int)>) -> bool {
        forall |k:int,v:int| #[trigger] list.contains((k,v)) ==
            (h.weak_keys.contains((u,k,v)) && !m.contains(k) && k!=u)
    }

    pub open spec fn outgoing(h:Heap,m:ISet<int>,u:int,v:int) -> bool {
        h.edges.contains((u,v))
            || (exists |k:int| #[trigger] h.weak_keys.contains((u,k,v)) && m.insert(u).contains(k))
    }

    // The scan and mark models use the same object-level streams. A
    // metatable, if any, is the first object in the ready sequence.
    pub open spec fn ids<K>(code:spec_fn(K)->int, xs:Seq<K>) -> Seq<int> {
        Seq::new(xs.len(),|i:int| code(xs[i]))
    }

    pub open spec fn seeded<K>(h:Heap,code:spec_fn(K)->int,roots:Seq<K>) -> bool {
        forall |x:int| #[trigger] ids(code,roots).contains(x)==h.roots.contains(x)
    }

    pub open spec fn tenured(full:bool,generational:bool,ordinary:ISet<int>) -> ISet<int> {
        if !full && generational {ordinary} else {ISet::empty()}
    }

    pub open spec fn marked_exact<K>(code:spec_fn(K)->int,seen:Set<K>,live:ISet<int>) -> bool {
        forall |k:K| #[trigger] seen.contains(k)==live.contains(code(k))
    }

    pub open spec fn round<N>(h:Heap<N>, m:ISet<N>) -> ISet<N> {
        ISet::new(|v:N|
            m.contains(v)
            || (exists |u:N| h.edges.contains((u,v)) && m.contains(u))
            || (exists |t:N,k:N| h.weak_keys.contains((t,k,v))
                && m.contains(t) && m.contains(k)))
    }

    pub open spec fn least(h:Heap,m:ISet<int>) -> bool {
        &&& round(h,m)==m
        &&& h.roots.subset_of(m)
        &&& forall |c:ISet<int>| h.roots.subset_of(c) && #[trigger] round(h,c)==c
            ==> m.subset_of(c)
    }

    // Reachability is membership in every closed superset of the
    // supplied roots. It is independent of discovery order and of the
    // actual marks emitted by a queue implementation.
    pub open spec fn reachable<N>(h:Heap<N>) -> ISet<N> {
        ISet::new(|x:N| forall |c:ISet<N>| h.roots.subset_of(c) && #[trigger] round(h,c)==c
            ==> c.contains(x))
    }

    pub proof fn identify(h:Heap,m:ISet<int>)
        requires least(h,m),
        ensures m==reachable(h),
    {
        assert forall |x:int| m.contains(x) implies reachable(h).contains(x) by {
            assert forall |c:ISet<int>| h.roots.subset_of(c) && #[trigger] round(h,c)==c
                implies c.contains(x) by { assert(m.subset_of(c)); }
        }
        assert forall |x:int| reachable(h).contains(x) implies m.contains(x) by {
            assert(round(h,m)==m);
        }
        assert(m =~= reachable(h));
    }

    pub open spec fn completed<K>(h:Heap,arena:ISet<int>,code:spec_fn(K)->int,seen:Set<K>) -> bool {
        &&& least(h,reachable(h))
        &&& reachable(h).subset_of(arena)
        &&& marked_exact(code,seen,reachable(h))
    }

    // No ordinary root, surviving strong reference or enabled
    // ephemeron can observe a new occupant of this old slot.
    pub open spec fn isolated(h:Heap,v:int) -> bool {
        &&& !h.roots.contains(v)
        &&& forall |u:int| #[trigger] h.edges.contains((u,v)) ==> !reachable(h).contains(u)
        &&& forall |u:int,k:int| #[trigger] h.weak_keys.contains((u,k,v))
            ==> !(reachable(h).contains(u) && reachable(h).contains(k))
    }

    pub proof fn separate(h:Heap,v:int)
        requires least(h,reachable(h)),!reachable(h).contains(v),
        ensures isolated(h,v),
    {
        let m=reachable(h);
        assert(!round(h,m).contains(v));
        assert forall |u:int| #[trigger] h.edges.contains((u,v)) implies !m.contains(u) by {
            if m.contains(u) {
                assert(exists |t:int| h.edges.contains((t,v)) && m.contains(t));
            }
        }
        assert forall |u:int,k:int| #[trigger] h.weak_keys.contains((u,k,v))
            implies !(m.contains(u) && m.contains(k)) by {
            if m.contains(u) && m.contains(k) {
                assert(exists |t:int,j:int| h.weak_keys.contains((t,j,v))
                    && m.contains(t) && m.contains(j));
            }
        }
    }

    pub open spec fn tables<K>(table:spec_fn(usize)->K,indices:Seq<usize>) -> Seq<K> {
        Seq::new(indices.len(),|i:int| table(indices[i]))
    }

    pub open spec fn pair_ids<K>(code:spec_fn(K)->int,pairs:Seq<(K,K)>) -> Seq<(int,int)>
        decreases pairs.len(),
    {
        if pairs.len()==0 { Seq::empty() }
        else {
            let (key,value)=pairs.last();
            pair_ids(code,pairs.drop_last()).push((code(key),code(value)))
        }
    }

    pub open spec fn scan<K>(h:Heap,m:ISet<int>,code:spec_fn(K)->int,
                             top:K,ready:Seq<K>,pairs:Seq<(K,K)>) -> bool {
        &&& enqueues(h,m,code(top),pair_ids(code,pairs))
        &&& forall |x:int| #[trigger] ids(code,ready).contains(x)==outgoing(h,m,code(top),x)
    }

    pub type Edges = spec_fn(ISet<int>,int) -> (Seq<int>,Seq<(int,int)>);

    pub open spec fn precise(h:Heap,heap:ISet<int>,edges:Edges) -> bool {
        forall |m:ISet<int>,u:int| m.subset_of(heap) && heap.contains(u) && !m.contains(u)
            ==> ({
                let (ready,list)=#[trigger] edges(m,u);
                &&& enqueues(h,m,u,list)
                &&& forall |v:int| #[trigger] ready.contains(v)==outgoing(h,m,u,v)
            })
    }
}
