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
}
