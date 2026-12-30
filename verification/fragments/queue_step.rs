//! Shared postcondition of the runtime pop and abstract LIFO simulation.
use vstd::prelude::*;

verus! {
    pub open spec fn popped<K>(
        stack:Seq<K>, seen:Set<K>, wait:Map<K,Vec<K>>,
        out:Option<(K,bool)>, next:Seq<K>, visited:Set<K>, left:Map<K,Vec<K>>,
    ) -> bool {
        if stack.len()==0 {
            out==None::<(K,bool)> && next==stack && visited==seen && left==wait
        } else {
            let u=stack.last();
            let rest=stack.drop_last();
            let fresh=!seen.contains(u);
            &&& out==Some((u,fresh))
            &&& visited==seen.insert(u)
            &&& left==(if fresh { wait.remove(u) } else { wait })
            &&& next==(if fresh && wait.contains_key(u) { rest+wait[u]@ } else { rest })
        }
    }
}
