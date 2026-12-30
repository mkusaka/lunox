//! Shared graph interface of the collector and the queue simulation.
use vstd::prelude::*;

verus! {
    pub struct Heap {
        pub roots: ISet<int>,
        pub edges: ISet<(int,int)>,
        pub weak_keys: ISet<(int,int,int)>,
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
