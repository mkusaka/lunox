//! Kernels proved by verification/reachability.rs.
#[cfg(verus_keep_ghost)]
use super::*;
#[cfg(not(verus_keep_ghost))]
use crate::collectable::Collectable;
#[cfg(not(verus_keep_ghost))]
use crate::kernels::edges::{Object, Target, endpoint_live, entry_edges};
#[cfg(not(verus_keep_ghost))]
use crate::kernels::queue::{defer_value, pop_mark};
#[cfg(not(verus_keep_ghost))]
use std::collections::{BTreeMap, BTreeSet};

/// Every source of roots. The collector matches on this without a
/// wildcard and the proof of `seed` fails if a variant is not visited.
#[derive(Clone, Copy)]
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) enum Lane {
    Exported,
    Values,
    HostStacks,
    Varargs,
    Cells,
    PendingError,
    Debug,
    Globals,
    Primitives,
    MainThread,
    Streams,
    Registry,
    Modules,
    Deferred,
    // Empty except in a minor cycle.
    Tenured,
}

#[inline]
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires lawful(), btree_set_inv(marked), btree_map_inv(old(pending)),
    ensures
        btree_map_inv(final(pending)),
        forall |x:Object| #[trigger] final(queue)@.contains(x) ==
            (old(queue)@.contains(x) || entry_ready(weak,key,value,marked@,x)),
        forall |k:Object,v:Object| #[trigger] waiting(final(pending)@,k,v) ==
            (waiting(old(pending)@,k,v)
                || entry_ephemeron(weak,key,value,k,v) && !marked@.contains(k)),
))]
pub(crate) fn admit_entry(
    weak: (bool, bool),
    key: Option<Object>,
    value: Option<Object>,
    marked: &BTreeSet<Object>,
    queue: &mut Vec<Object>,
    pending: &mut BTreeMap<Object, Vec<Object>>,
) {
    #[cfg(verus_keep_ghost)]
    proof! { pushed(); }
    let (strong, target) = entry_edges(
        weak.0,
        weak.1,
        key,
        value,
        #[cfg_attr(verus_keep_ghost, verus_spec(out: bool => ensures out==marked@.contains(k)))]
        |k: Object| marked.contains(&k),
    );
    if let Some(k) = strong {
        queue.push(k);
    }
    match target {
        Target::Skip => {}
        Target::Ready(v) => queue.push(v),
        Target::Wait(k, v) => defer_value(pending, k, v),
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(
    ensures forall |x:Object| #[trigger] final(queue)@.contains(x) ==
        (old(queue)@.contains(x) || roots(heap).contains(x)),
))]
pub(crate) fn seed<H: Collectable>(heap: &H, queue: &mut Vec<Object>) {
    heap.lane(Lane::Exported, queue);
    heap.lane(Lane::Values, queue);
    heap.lane(Lane::HostStacks, queue);
    heap.lane(Lane::Varargs, queue);
    heap.lane(Lane::Cells, queue);
    heap.lane(Lane::PendingError, queue);
    heap.lane(Lane::Debug, queue);
    heap.lane(Lane::Globals, queue);
    heap.lane(Lane::Primitives, queue);
    heap.lane(Lane::MainThread, queue);
    heap.lane(Lane::Streams, queue);
    heap.lane(Lane::Registry, queue);
    heap.lane(Lane::Modules, queue);
    heap.lane(Lane::Deferred, queue);
    heap.lane(Lane::Tenured, queue);
}

// Marks grow or the stack shrinks at every step.
// The proof needs the state before each pop.
#[allow(clippy::while_let_loop)]
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires
        lawful(), bounded(old(heap)), btree_set_inv(old(marked)), btree_map_inv(old(pending)),
        settled(old(heap),old(marked)@,old(queue)@,old(pending)@),
        forall |x:Object| old(marked)@.contains(x) || #[trigger] old(queue)@.contains(x)
            ==> old(heap).arena().contains(x),
        forall |x:Object| #[trigger] old(marked)@.contains(x) ==> old(heap).arena().contains(x),
    ensures
        same_graph(old(heap),final(heap)), btree_set_inv(final(marked)), btree_map_inv(final(pending)),
        final(queue).len()==0,
        settled(final(heap),final(marked)@,final(queue)@,final(pending)@),
        forall |x:Object| #[trigger] final(marked)@.contains(x) ==
            reachable(started(old(heap),old(marked)@,old(queue)@)).contains(x),
))]
pub(crate) fn propagate<H: Collectable>(
    heap: &mut H,
    queue: &mut Vec<Object>,
    marked: &mut BTreeSet<Object>,
    pending: &mut BTreeMap<Object, Vec<Object>>,
) {
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost graph = started(heap,marked@,queue@);
        let ghost first = *heap;
    }
    #[cfg(verus_keep_ghost)]
    proof! { start(heap,marked@,queue@); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            lawful(), bounded(&first), same_graph(&first,heap),
            graph.edges==first.edges(), graph.weak_keys==first.weak_keys(),
            btree_set_inv(marked), btree_map_inv(pending),
            settled(heap,marked@,queue@,pending@),
            forall |x:Object| reachable(graph).contains(x) ==> #[trigger] first.arena().contains(x),
            forall |x:Object| graph.roots.contains(x) ==>
                (#[trigger] marked@.contains(x) || queue@.contains(x)),
            forall |x:Object| #[trigger] marked@.contains(x) ==> reachable(graph).contains(x),
            forall |x:Object| #[trigger] queue@.contains(x) ==> reachable(graph).contains(x),
        ensures queue.len()==0,
        decreases first.arena().difference(marked@).len(), queue.len(),
    ))]
    loop {
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost before = (marked@, queue@, pending@);
        }
        let Some((object, fresh)) = pop_mark(queue, marked, pending) else {
            break;
        };
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost popped = (queue@, marked@, pending@);
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(before.1.contains(before.1.last()));
            assert(object == before.1.last());
        }
        if fresh {
            heap.scan(object, marked, queue, pending);
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            step(graph, &first, before.0, before.1, before.2, object, fresh,
                popped.0, popped.1, popped.2, queue@, pending@);
        }
    }
    #[cfg(verus_keep_ghost)]
    proof! { finished(graph,heap,marked@,queue@,pending@); }
}

/// Whether an entry of a weak table stays.
#[inline]
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    requires lawful(), btree_set_inv(marked),
    ensures out == (present(key,marked@) && present(value,marked@)),
))]
pub(crate) fn survives(
    key: Option<Object>,
    value: Option<Object>,
    marked: &BTreeSet<Object>,
) -> bool {
    endpoint_live(
        key,
        #[cfg_attr(verus_keep_ghost, verus_spec(out: bool => ensures out==marked@.contains(k)))]
        |k: Object| marked.contains(&k),
    ) && endpoint_live(
        value,
        #[cfg_attr(verus_keep_ghost, verus_spec(out: bool => ensures out==marked@.contains(v)))]
        |v: Object| marked.contains(&v),
    )
}

/// One atomic mark. Returns the marks and the objects to finalize, which
/// are marked again together with everything they reach.
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    requires lawful(), bounded(old(heap)),
    ensures
        collected(old(heap),final(heap),out.0@,out.1@), btree_set_inv(&out.0),
))]
pub(crate) fn collect<H: Collectable>(heap: &mut H) -> (BTreeSet<Object>, Vec<usize>) {
    let mut queue = Vec::new();
    let mut marked = BTreeSet::new();
    let mut pending = BTreeMap::new();
    seed(heap, &mut queue);
    #[cfg(verus_keep_ghost)]
    proof! { seeded(heap,queue@); }
    propagate(heap, &mut queue, &mut marked, &mut pending);
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost first = marked@;
    }
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost traced = *heap;
    }
    let dead = heap.separate(&marked);
    #[cfg(verus_keep_ghost)]
    proof! {
        shrunk(&traced,heap,first);
        separated(old(heap),heap,first,dead@);
    }
    if !dead.is_empty() {
        heap.clear_values(&marked);
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i<=dead.len(), queue.len()==i,
                forall |j:int| 0<=j<i ==> queue@[j]==Object::Table(#[trigger] dead@[j]),
            decreases dead.len()-i,
        ))]
        while i < dead.len() {
            queue.push(Object::Table(dead[i]));
            i += 1;
        }
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost cleared = *heap;
            let ghost stack = queue@;
        }
        #[cfg(verus_keep_ghost)]
        proof! { restartable(old(heap),&cleared,first,dead@,stack,pending@); }
        propagate(heap, &mut queue, &mut marked, &mut pending);
        #[cfg(verus_keep_ghost)]
        proof! { resurrected(old(heap),&cleared,first,dead@,stack,marked@); }
    }
    (marked, dead)
}
