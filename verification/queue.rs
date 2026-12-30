//! The collector's work stack, visited set and buckets of deferred values.
use std::collections::{BTreeMap, BTreeSet};
use vstd::laws_cmp::{obeys_cmp, obeys_cmp_concrete_eq};
use vstd::prelude::*;
use vstd::std_specs::btree::{
    borrowed_key_ordering_matches, btree_map_inv, btree_set_inv,
};

#[path = "fragments/queue_step.rs"]
mod queue_step;

verus! {
    fn pop_mark<K: Copy + Ord>(
        queue: &mut Vec<K>,
        marked: &mut BTreeSet<K>,
        pending: &mut BTreeMap<K, Vec<K>>,
    ) -> (out: Option<(K, bool)>)
        requires
            obeys_cmp::<K>(),
            obeys_cmp_concrete_eq::<K>(),
            borrowed_key_ordering_matches::<K, K>(),
            btree_set_inv(old(marked)),
            btree_map_inv(old(pending)),
        ensures
            queue_step::popped(old(queue)@,old(marked)@,old(pending)@,
                               out,final(queue)@,final(marked)@,final(pending)@),
    {
        // START RUST
        let obj = queue.pop()?;
        if !marked.insert(obj) {
            return Some((obj, false));
        }
        if let Some(mut values) = pending.remove(&obj) {
            queue.append(&mut values);
        }
        Some((obj, true))
        // END RUST
    }
}

verus! {
    fn defer_value<K: Copy + Ord>(pending: &mut BTreeMap<K, Vec<K>>, key: K, value: K) -> (out: ())
        requires
            obeys_cmp::<K>(),
            obeys_cmp_concrete_eq::<K>(),
            borrowed_key_ordering_matches::<K, K>(),
            btree_map_inv(old(pending)),
        ensures
            final(pending)@.contains_key(key),
            final(pending)@[key]@ ==
                (if old(pending)@.contains_key(key) {old(pending)@[key]@}
                 else {Seq::<K>::empty()}).push(value),
            final(pending)@==old(pending)@.insert(key,final(pending)@[key]),
    {
        // START RUST
        if let Some(values) = pending.get_mut(&key) {
            values.push(value);
        } else {
            pending.insert(key, vec![value]);
        }
        // END RUST
    }
}

// Package the three executable postconditions for the trace simulation.
verus! {
    proof fn insertion_contract<K>(before:Map<K,Vec<K>>,key:K,value:K,after:Map<K,Vec<K>>)
        requires
            after.contains_key(key),
            after[key]@ == (if before.contains_key(key) {before[key]@}
                            else {Seq::<K>::empty()}).push(value),
            after==before.insert(key,after[key]),
        ensures queue_step::deferred(before,key,value,after),
    {
        assert(after.remove(key) =~= before.remove(key));
    }
}

// The C peer queues a release before a slot can be reused. A later
// publication can precede delivery of that release to the C client.
// The object key abstracts the tagged table/function identity.
type Result<T> = std::result::Result<T, &'static str>;

verus! {
struct Peer<K: Ord> {
    identities: BTreeMap<K, i64>,
    next_identity: i64,
    released_identities: Vec<i64>,
}

spec fn below<K>(map:Map<K,i64>,pending:Seq<i64>,counter:i64) -> bool {
    &&& counter>=4
    &&& forall |k:K| #[trigger] map.contains_key(k) ==> 3<=map[k]<=counter
    &&& forall |i:int| #![trigger pending[i]] 0<=i<pending.len() ==> 3<=pending[i]<=counter
}

spec fn retired<K>(map:Map<K,i64>,pending:Seq<i64>,obj:K) -> Seq<i64> {
    if map.contains_key(obj) { pending.push(map[obj]) } else { pending }
}

// A wire belongs to at most one live object or one pending release.
spec fn distinct_wires<K>(map:Map<K,i64>,queue:Seq<i64>) -> bool {
    &&& queue.no_duplicates()
    &&& forall |k:K| #[trigger] map.contains_key(k) ==> !queue.contains(map[k])
    &&& forall |k:K,j:K| #![trigger map.contains_key(k),map.contains_key(j)]
        map.contains_key(k) && map.contains_key(j) && k!=j ==> map[k]!=map[j]
}

proof fn init_wires<K>(registry:K,globals:K)
    requires registry!=globals,
    ensures
        below(Map::<K,i64>::empty().insert(registry,3).insert(globals,4),Seq::empty(),4),
        distinct_wires(Map::<K,i64>::empty().insert(registry,3).insert(globals,4),Seq::empty()),
{
    let map=Map::<K,i64>::empty().insert(registry,3).insert(globals,4);
    assert forall |k:K| #[trigger] map.contains_key(k) implies
        (k==registry && map[k]==3 || k==globals && map[k]==4) by {}
}

proof fn unique_push(queue:Seq<i64>,id:i64)
    requires queue.no_duplicates(), !queue.contains(id),
    ensures queue.push(id).no_duplicates(),
{
    let ys=queue.push(id);
    assert forall |i:int,j:int| 0<=i<ys.len() && 0<=j<ys.len() && i!=j
        implies ys[i]!=ys[j] by {
        if i==queue.len() { assert(queue[j]!=id); }
        else if j==queue.len() { assert(queue[i]!=id); }
        else { assert(queue[i]!=queue[j]); }
    }
}

// Declining a constructor removes the mapping without queuing a
// release. Normal retirement queues the old wire exactly once.
proof fn withdraw<K>(map:Map<K,i64>,queue:Seq<i64>,n:i64,obj:K,notify:bool)
    requires below(map,queue,n),distinct_wires(map,queue),
    ensures
        below(map.remove(obj),if notify { retired(map,queue,obj) } else { queue },n),
        distinct_wires(map.remove(obj),if notify { retired(map,queue,obj) } else { queue }),
{
    let left=map.remove(obj);
    let pending=if notify { retired(map,queue,obj) } else { queue };
    if notify && map.contains_key(obj) { unique_push(queue,map[obj]); }
    assert forall |i:int| #![trigger pending[i]] 0<=i<pending.len() implies 3<=pending[i]<=n by {
        if i<queue.len() { assert(pending[i]==queue[i]); }
        else { assert(map.contains_key(obj)); assert(pending[i]==map[obj]); }
    }
    assert forall |k:K| #[trigger] left.contains_key(k) implies
        3<=left[k]<=n && !pending.contains(left[k]) by {
        assert(k!=obj && map.contains_key(k) && left[k]==map[k]);
        if notify && map.contains_key(obj) {
            assert(map[k]!=map[obj]);
            vstd::seq_lib::lemma_seq_contains_after_push(queue,map[obj],map[k]);
        }
    }
    assert forall |k:K,j:K| #![trigger left.contains_key(k),left.contains_key(j)]
        left.contains_key(k) && left.contains_key(j) && k!=j implies left[k]!=left[j] by {
        assert(map.contains_key(k) && map.contains_key(j));
        assert(map[k]!=map[j]);
    }
}

proof fn issue<K>(map:Map<K,i64>,queue:Seq<i64>,n:i64,obj:K,id:i64)
    requires below(map,queue,n),distinct_wires(map,queue),!map.contains_key(obj),id==n+1,
    ensures below(map.insert(obj,id),queue,id),distinct_wires(map.insert(obj,id),queue),
{
    let next=map.insert(obj,id);
    if queue.contains(id) {
        let i=choose |i:int| 0<=i<queue.len() && queue[i]==id;
        assert(queue[i]<=n);
    }
    assert forall |k:K| #[trigger] next.contains_key(k) implies
        3<=next[k]<=id && !queue.contains(next[k]) by {
        if k!=obj { assert(map.contains_key(k) && next[k]==map[k]); }
    }
    assert forall |k:K,j:K| #![trigger next.contains_key(k),next.contains_key(j)]
        next.contains_key(k) && next.contains_key(j) && k!=j implies next[k]!=next[j] by {
        if k!=obj { assert(map.contains_key(k) && next[k]==map[k]); }
        if j!=obj { assert(map.contains_key(j) && next[j]==map[j]); }
        if k!=obj && j!=obj { assert(map[k]!=map[j]); }
    }
}

proof fn delivered<K>(map:Map<K,i64>,queue:Seq<i64>,n:i64)
    requires below(map,queue,n),distinct_wires(map,queue),
    ensures below(map,Seq::empty(),n),distinct_wires(map,Seq::empty()),
{}

impl<K: Copy + Ord> Peer<K> {
    fn identity(&mut self, object: K) -> (out: Result<i64>)
        requires
            obeys_cmp::<K>(),obeys_cmp_concrete_eq::<K>(),
            borrowed_key_ordering_matches::<K,K>(),
            btree_map_inv(&old(self).identities),
        ensures
            btree_map_inv(&final(self).identities),
            final(self).released_identities@==old(self).released_identities@,
            ({
                let m=old(self).identities@;
                let n=old(self).next_identity;
                if m.contains_key(object) {
                    &&& out==Ok(m[object])
                    &&& final(self).next_identity==n && final(self).identities@==m
                } else if n==i64::MAX {
                    &&& out is Err
                    &&& final(self).next_identity==n && final(self).identities@==m
                } else {
                    &&& final(self).next_identity==n+1
                    &&& out==Ok(final(self).next_identity)
                    &&& final(self).identities@==m.insert(object,final(self).next_identity)
                }
            }),
    {
        // START RUST
        if let Some(&id) = self.identities.get(&object) {
            return Ok(id);
        }
        let id = self
            .next_identity
            .checked_add(1)
            .ok_or("too many C identities")?;
        self.next_identity = id;
        self.identities.insert(object, id);
        Ok(id)
        // END RUST
    }

    fn retire(&mut self, object: K) -> (out: ())
        requires
            obeys_cmp::<K>(),obeys_cmp_concrete_eq::<K>(),
            borrowed_key_ordering_matches::<K,K>(),
            btree_map_inv(&old(self).identities),
        ensures
            btree_map_inv(&final(self).identities),
            final(self).next_identity==old(self).next_identity,
            final(self).identities@==old(self).identities@.remove(object),
            final(self).released_identities@==
                retired(old(self).identities@,old(self).released_identities@,object),
    {
        if let Some(id) = self.identities.remove(&object) {
            self.released_identities.push(id);
        }
    }

    fn reuse(&mut self, object: K) -> (out: Result<i64>)
        requires
            obeys_cmp::<K>(),obeys_cmp_concrete_eq::<K>(),
            borrowed_key_ordering_matches::<K,K>(),
            btree_map_inv(&old(self).identities),
            below(old(self).identities@,old(self).released_identities@,old(self).next_identity),
        ensures
            btree_map_inv(&final(self).identities),
            below(final(self).identities@,final(self).released_identities@,final(self).next_identity),
            final(self).released_identities@==
                retired(old(self).identities@,old(self).released_identities@,object),
            distinct_wires(old(self).identities@,old(self).released_identities@) ==>
                distinct_wires(final(self).identities@,final(self).released_identities@),
            (out is Err)==(old(self).next_identity==i64::MAX),
            match out {
                Ok(id) => {
                    &&& id==old(self).next_identity+1
                    &&& final(self).next_identity==id
                    &&& final(self).identities@==old(self).identities@.insert(object,id)
                    &&& !final(self).released_identities@.contains(id)
                    &&& forall |k:K| #[trigger] old(self).identities@.contains_key(k)
                        ==> old(self).identities@[k]<id
                }
                Err(_) => {
                    &&& final(self).next_identity==i64::MAX
                    &&& final(self).identities@==old(self).identities@.remove(object)
                }
            },
    {
        let ghost map=self.identities@;
        let ghost pending=self.released_identities@;
        let ghost last=self.next_identity;
        self.retire(object);
        assert(!self.identities@.contains_key(object));
        let result=self.identity(object);
        proof {
            let retired_ids=self.released_identities@;
            if distinct_wires(map,pending) {
                withdraw(map,pending,last,object,true);
                if let Ok(id)=result {
                    issue(map.remove(object),retired_ids,last,object,id);
                }
            }
            assert forall |i:int| #![trigger retired_ids[i]] 0<=i<retired_ids.len() implies 3<=retired_ids[i]<=last by {
                if i<pending.len() { assert(retired_ids[i]==pending[i]); }
                else { assert(map.contains_key(object)); assert(retired_ids[i]==map[object]); }
            }
            if let Ok(id)=result {
                assert(self.identities@ =~= map.insert(object,id));
                if retired_ids.contains(id) {
                    let j=choose |j:int| 0<=j<retired_ids.len() && retired_ids[j]==id;
                    assert(retired_ids[j]<=last);
                }
            }
            assert forall |k:K| #[trigger] self.identities@.contains_key(k)
                implies 3<=self.identities@[k]<=self.next_identity by {
                if k!=object { assert(map.contains_key(k)); assert(self.identities@[k]==map[k]); }
            }
        }
        result
    }
}
}

// Project a client bucket to its linked order. Addresses are stable
// tokens and remain attached to their original signed wire identities.
verus! {
#[derive(Clone,Copy)]
struct ClientNode {
    id:i64,
    address:usize,
}

spec fn matches_wire(node:ClientNode,wire:i64) -> bool {
    node.id==wire || node.id as int + wire as int==0
}

// Negative signed IDs denote a FunctionAddress in this chain. The
// request's wire ID is positive and therefore safe to negate.
fn identity_slot(nodes:&[ClientNode],wire:i64) -> (slot:usize)
    requires wire>=3,
    ensures
        slot<=nodes.len(),
        slot<nodes.len() ==> matches_wire(nodes@[slot as int],wire),
        forall |j:int| #![trigger nodes@[j]] 0<=j<slot ==> !matches_wire(nodes@[j],wire),
{
    let mut i=0usize;
    while i<nodes.len() && nodes[i].id!=wire && nodes[i].id != -wire
        invariant
            i<=nodes.len(),wire>=3,
            forall |j:int| #![trigger nodes@[j]] 0<=j<i ==> !matches_wire(nodes@[j],wire),
        decreases nodes.len()-i,
    {
        i+=1;
    }
    i
}

proof fn other_node(nodes:Seq<ClientNode>,slot:int,wire:i64,fresh:ClientNode)
    requires
        0<=slot<nodes.len(),matches_wire(nodes[slot],wire),
        nodes.contains(fresh),!matches_wire(fresh,wire),
    ensures nodes.remove(slot).contains(fresh),
{
    let i=choose |i:int| 0<=i<nodes.len() && nodes[i]==fresh;
    assert(i!=slot);
    nodes.remove_ensures(slot);
    if i<slot {
        assert(nodes.remove(slot)[i]==fresh);
    } else {
        assert(nodes.remove(slot)[i-1]==fresh);
    }
}

fn release_identity(nodes:&mut Vec<ClientNode>,wire:i64,Ghost(fresh):Ghost<ClientNode>)
    requires wire>=3,old(nodes)@.contains(fresh),!matches_wire(fresh,wire),
    ensures
        final(nodes)@.contains(fresh),
        final(nodes)@==old(nodes)@ || (exists |i:int| 0<=i<old(nodes).len()
            && matches_wire(#[trigger] old(nodes)@[i],wire)
            && final(nodes)@==old(nodes)@.remove(i)),
{
    let slot=identity_slot(nodes.as_slice(),wire);
    if slot<nodes.len() {
        proof { other_node(nodes@,slot as int,wire,fresh); }
        nodes.remove(slot);
        assert(matches_wire(old(nodes)@[slot as int],wire));
    }
}

// A delayed release cannot unlink any still-published node, including
// an older live ID that collides with a more recently retired one.
fn deliver<K:Ord>(peer:&Peer<K>,current:i64,nodes:&mut Vec<ClientNode>,Ghost(fresh):Ghost<ClientNode>)
    requires
        below(peer.identities@,peer.released_identities@,peer.next_identity),
        current>=3,!peer.released_identities@.contains(current),
        matches_wire(fresh,current),old(nodes)@.contains(fresh),
    ensures final(nodes)@.contains(fresh),
{
    let mut i=0usize;
    while i<peer.released_identities.len()
        invariant
            i<=peer.released_identities.len(),nodes@.contains(fresh),
            below(peer.identities@,peer.released_identities@,peer.next_identity),
            current>=3,!peer.released_identities@.contains(current),
            matches_wire(fresh,current),
        decreases peer.released_identities.len()-i,
    {
        let wire=peer.released_identities[i];
        assert(peer.released_identities@.contains(wire));
        assert(3<=wire && wire!=current);
        if wire%8==current%8 {
            release_identity(nodes,wire,Ghost(fresh));
        }
        i+=1;
    }
}
}

// The child is registered before the native closure. The holder of a
// thread ID is released at the next handle drain if no state was
// published. The main state always exists even without a map entry.
verus! {
spec fn failed_handles(handles:Set<usize>,states:Set<usize>) -> Set<usize> {
    handles.filter(|id:usize| id != 0 && !states.contains(id))
}

proof fn wrapper_handles(handles:Set<usize>,states:Set<usize>,child:usize,
                         thread_ok:bool,closure_ok:bool)
    requires child>0,!handles.contains(child),!states.contains(child),
    ensures ({
        let registered=if thread_ok {handles.insert(child)} else {handles};
        let published=if thread_ok && closure_ok {states.insert(child)} else {states};
        let dead=failed_handles(registered,published);
        &&& !dead.contains(0)
        &&& dead.contains(child)==(thread_ok && !closure_ok)
        &&& registered.difference(dead).contains(child)==(thread_ok && closure_ok)
        &&& dead.remove(child)==failed_handles(handles,states)
        &&& failed_handles(registered.difference(dead),published)==Set::<usize>::empty()
    }),
{
    let registered=if thread_ok {handles.insert(child)} else {handles};
    let published=if thread_ok && closure_ok {states.insert(child)} else {states};
    let dead=failed_handles(registered,published);
    assert(dead.remove(child) =~= failed_handles(handles,states));
    assert(failed_handles(registered.difference(dead),published) =~= Set::<usize>::empty());
}

impl<K: Copy + Ord> Peer<K> {
    // The two flags project the allocator acknowledgements. A negative
    // thread acknowledgement never enters the closure constructor.
    fn publish_wrapper(&mut self, object:K, child:usize, thread_ok:bool, closure_ok:bool,
                      Ghost(handles):Ghost<Set<usize>>, Ghost(states):Ghost<Set<usize>>)
        -> (out:Result<i64>)
        requires
            obeys_cmp::<K>(),obeys_cmp_concrete_eq::<K>(),
            borrowed_key_ordering_matches::<K,K>(),
            btree_map_inv(&old(self).identities),
            below(old(self).identities@,old(self).released_identities@,old(self).next_identity),
            distinct_wires(old(self).identities@,old(self).released_identities@),
            !old(self).identities@.contains_key(object),
            child>0,!handles.contains(child),!states.contains(child),
        ensures
            btree_map_inv(&final(self).identities),
            final(self).released_identities@==old(self).released_identities@,
            below(final(self).identities@,final(self).released_identities@,final(self).next_identity),
            distinct_wires(final(self).identities@,final(self).released_identities@),
            (out is Ok)==(thread_ok && closure_ok && old(self).next_identity<i64::MAX),
            final(self).next_identity==old(self).next_identity+
                if thread_ok && old(self).next_identity<i64::MAX {1int} else {0int},
            match out {
                Ok(id) => id==final(self).next_identity
                    && final(self).identities@==old(self).identities@.insert(object,id),
                Err(_) => final(self).identities@==old(self).identities@,
            },
            ({
                let registered=if thread_ok {handles.insert(child)} else {handles};
                let published=if (out is Ok) {states.insert(child)} else {states};
                let dead=failed_handles(registered,published);
                &&& dead.contains(child)==(thread_ok && (out is Err))
                &&& registered.difference(dead).contains(child)==(out is Ok)
                &&& dead.remove(child)==failed_handles(handles,states)
                &&& failed_handles(registered.difference(dead),published)==Set::<usize>::empty()
            }),
    {
        proof {
            wrapper_handles(handles,states,child,thread_ok,closure_ok && self.next_identity<i64::MAX);
        }
        if !thread_ok {return Err("thread refused");}
        let ghost before=self.identities@;
        let ghost queue=self.released_identities@;
        let ghost counter=self.next_identity;
        let id=match self.identity(object) {
            Ok(id)=>id,
            Err(e)=>return Err(e),
        };
        proof { issue(before,queue,counter,object,id); }
        if !closure_ok {
            proof { withdraw(self.identities@,queue,id,object,false); }
            self.identities.remove(&object);
            assert(self.identities@ =~= before);
            return Err("closure refused");
        }
        Ok(id)
    }
}
}
