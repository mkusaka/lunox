//! Kernels proved by verification/reachability.rs.
#[cfg(verus_keep_ghost)]
use super::*;
#[cfg(not(verus_keep_ghost))]
use crate::collectable::{
    Arena, Cells, Collectable, Finalizing, Marks, Rows, Sweeping, ThreadParts,
};
#[cfg(not(verus_keep_ghost))]
use crate::kernels::edges::{Object, Target, endpoint_live, entry_edges};
#[cfg(not(verus_keep_ghost))]
use crate::kernels::finalization::pend_finalizer;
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

/// Admits every row that `rows` yields.
#[inline]
#[allow(clippy::while_let_loop)]
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires lawful(), btree_set_inv(marked), btree_map_inv(old(pending)),
    ensures
        btree_map_inv(final(pending)), final(rows).rest().len()==0,
        forall |x:Object| #[trigger] final(queue)@.contains(x) ==
            (old(queue)@.contains(x) || rows_ready(weak,old(rows).rest(),marked@,x)),
        forall |k:Object,v:Object| #[trigger] waiting(final(pending)@,k,v) ==
            (waiting(old(pending)@,k,v)
                || rows_ephemeron(weak,old(rows).rest(),k,v) && !marked@.contains(k)),
))]
pub(crate) fn admit_rows<R: Rows>(
    weak: (bool, bool),
    rows: &mut R,
    marked: &BTreeSet<Object>,
    queue: &mut Vec<Object>,
    pending: &mut BTreeMap<Object, Vec<Object>>,
) {
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost all = rows.rest();
        let ghost mut n: int = 0;
    }
    #[cfg(verus_keep_ghost)]
    proof! { assert(all.skip(0) =~= all); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            lawful(), btree_set_inv(marked), btree_map_inv(pending),
            0<=n<=all.len(), rows.rest()==all.skip(n),
            forall |x:Object| #[trigger] queue@.contains(x) ==
                (old(queue)@.contains(x) || rows_ready(weak,all.take(n),marked@,x)),
            forall |k:Object,v:Object| #[trigger] waiting(pending@,k,v) ==
                (waiting(old(pending)@,k,v)
                    || rows_ephemeron(weak,all.take(n),k,v) && !marked@.contains(k)),
        ensures rows.rest().len()==0, n==all.len(),
        decreases all.len()-n,
    ))]
    loop {
        let Some((key, value)) = rows.next_row() else {
            break;
        };
        #[cfg(verus_keep_ghost)]
        proof! {
            rows_step(weak,all,marked@,n);
            assert(all.skip(n).skip(1) =~= all.skip(n+1));
            n = n + 1;
        }
        admit_entry(weak, key, value, marked, queue, pending);
    }
    #[cfg(verus_keep_ghost)]
    proof! { assert(all.take(n) =~= all); }
}

/// Admits one object a root lane or a thread refers to.
#[inline]
#[cfg_attr(verus_keep_ghost, verus_spec(
    ensures forall |x:Object| #[trigger] final(queue)@.contains(x) ==
        (old(queue)@.contains(x) || object == Some(x)),
))]
pub(crate) fn queue_object(object: Option<Object>, queue: &mut Vec<Object>) {
    #[cfg(verus_keep_ghost)]
    proof! { pushed(); }
    if let Some(object) = object {
        queue.push(object);
    }
}

/// Admits every object that `cells` yields: a root container or the captured
/// cells of a function.
#[inline]
#[allow(clippy::while_let_loop)]
#[cfg_attr(verus_keep_ghost, verus_spec(
    ensures
        final(cells).rest().len()==0,
        forall |x:Object| #[trigger] final(queue)@.contains(x) ==
            (old(queue)@.contains(x) || old(cells).rest().contains(Some(x))),
))]
pub(crate) fn admit_cells<C: Cells>(cells: &mut C, queue: &mut Vec<Object>) {
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost all = cells.rest();
        let ghost mut n: int = 0;
    }
    #[cfg(verus_keep_ghost)]
    proof! { assert(all.skip(0) =~= all); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0<=n<=all.len(), cells.rest()==all.skip(n),
            forall |x:Object| #[trigger] queue@.contains(x) ==
                (old(queue)@.contains(x) || all.take(n).contains(Some(x))),
        ensures cells.rest().len()==0, n==all.len(),
        decreases all.len()-n,
    ))]
    loop {
        let Some(cell) = cells.next_cell() else {
            break;
        };
        #[cfg(verus_keep_ghost)]
        proof! {
            taken_cells(all,n);
            assert(all.skip(n).skip(1) =~= all.skip(n+1));
            n = n + 1;
        }
        queue_object(cell, queue);
    }
    #[cfg(verus_keep_ghost)]
    proof! { assert(all.take(n) =~= all); }
}

/// Admits the wrapped thread of a function and every object its cells hold.
#[inline]
#[cfg_attr(verus_keep_ghost, verus_spec(
    ensures
        final(cells).rest().len()==0,
        forall |x:Object| #[trigger] final(queue)@.contains(x) ==
            (old(queue)@.contains(x) || wraps(wrapper,x) || old(cells).rest().contains(Some(x))),
))]
pub(crate) fn admit_function<C: Cells>(
    wrapper: Option<usize>,
    cells: &mut C,
    queue: &mut Vec<Object>,
) {
    #[cfg(verus_keep_ghost)]
    proof! { pushed(); }
    if let Some(thread) = wrapper {
        queue.push(Object::Thread(thread));
    }
    admit_cells(cells, queue);
}

/// Admits the metatable of one table and the rows of its storage. A table
/// whose storage was never opened has no rows.
#[inline]
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires lawful(), btree_set_inv(marked), btree_map_inv(old(pending)),
    ensures
        btree_map_inv(final(pending)),
        forall |x:Object| #[trigger] final(queue)@.contains(x) ==
            (old(queue)@.contains(x) || wraps_table(metatable,x)
                || rows is Some && rows_ready(weak,rows->0.rest(),marked@,x)),
        forall |k:Object,v:Object| #[trigger] waiting(final(pending)@,k,v) ==
            (waiting(old(pending)@,k,v)
                || rows is Some && rows_ephemeron(weak,rows->0.rest(),k,v) && !marked@.contains(k)),
))]
pub(crate) fn scan_table<R: Rows>(
    metatable: Option<usize>,
    weak: (bool, bool),
    rows: Option<R>,
    marked: &BTreeSet<Object>,
    queue: &mut Vec<Object>,
    pending: &mut BTreeMap<Object, Vec<Object>>,
) {
    #[cfg(verus_keep_ghost)]
    proof! { pushed(); }
    if let Some(metatable) = metatable {
        queue.push(Object::Table(metatable));
    }
    if let Some(mut rows) = rows {
        admit_rows(weak, &mut rows, marked, queue, pending);
    }
}

/// Every source of values of a thread. The reader matches on this without a
/// wildcard and the proof of `scan_thread` fails if one is not visited.
#[derive(Clone, Copy)]
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) enum ThreadPart {
    /// Slots below a resumed function.
    Prefix,
    /// Frames that failed with no recovery point.
    Unwound,
    /// The host's stack.
    Slots,
    Debug,
    /// The entry function, or the parked and failed frames.
    State,
}

#[inline]
#[cfg_attr(verus_keep_ghost, verus_spec(
    ensures forall |x:Object| #[trigger] final(thread).visited().contains(x) ==
        (old(thread).visited().contains(x)
            || exists |part:ThreadPart| #[trigger] old(thread).holds(part).contains(x)),
))]
pub(crate) fn scan_thread<T: ThreadParts>(thread: &mut T) {
    thread.part(ThreadPart::Prefix);
    thread.part(ThreadPart::Unwound);
    thread.part(ThreadPart::Slots);
    thread.part(ThreadPart::Debug);
    thread.part(ThreadPart::State);
    #[cfg(verus_keep_ghost)]
    proof! {
        let before = *old(thread);
        assert forall |x:Object| #[trigger] thread.visited().contains(x) ==
            (before.visited().contains(x)
                || exists |part:ThreadPart| #[trigger] before.holds(part).contains(x)) by {
            let held = before.holds(ThreadPart::Prefix).contains(x)
                || before.holds(ThreadPart::Unwound).contains(x)
                || before.holds(ThreadPart::Slots).contains(x)
                || before.holds(ThreadPart::Debug).contains(x)
                || before.holds(ThreadPart::State).contains(x);
            assert(thread.visited().contains(x) == (before.visited().contains(x) || held));
            if exists |part:ThreadPart| #[trigger] before.holds(part).contains(x) {
                let part=choose |part:ThreadPart| #[trigger] before.holds(part).contains(x);
                match part {
                    ThreadPart::Prefix => {}
                    ThreadPart::Unwound => {}
                    ThreadPart::Slots => {}
                    ThreadPart::Debug => {}
                    ThreadPart::State => {}
                }
                assert(held);
            }
        }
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

/// Keeps the marked registrations in order and appends the others to
/// `dead` in the same order. Uses the first mark only.
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires lawful(), btree_set_inv(marked), old(dead).len()==0,
    ensures
        final(ids)@==split(old(ids)@,marked@,true),
        final(dead)@==split(old(ids)@,marked@,false),
))]
pub(crate) fn partition(ids: &mut Vec<usize>, marked: &BTreeSet<Object>, dead: &mut Vec<usize>) {
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost all = ids@;
    }
    #[cfg(verus_keep_ghost)]
    proof! { split_start(all,marked@); }
    let count = ids.len();
    let mut kept = 0;
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            lawful(), btree_set_inv(marked),
            count==all.len(), ids.len()==count, kept<=i<=count, dead.len()<=i,
            ids@.take(kept as int)==split(all.take(i as int),marked@,true),
            dead@==split(all.take(i as int),marked@,false),
            forall |j:int| i<=j<count ==> #[trigger] ids@[j]==all[j],
        decreases count-i,
    ))]
    while i < count {
        let id = ids[i];
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost before = ids@;
        }
        #[cfg(verus_keep_ghost)]
        proof! { split_step(all,marked@,i as int); }
        if pend_finalizer(id, marked.contains(&Object::Table(id)), dead) {
            ids[kept] = id;
            #[cfg(verus_keep_ghost)]
            proof! { assert(ids@.take(kept+1) =~= before.take(kept as int).push(id)); }
            kept += 1;
        }
        i += 1;
    }
    ids.truncate(kept);
    #[cfg(verus_keep_ghost)]
    proof! { assert(all.take(count as int) =~= all); }
}

/// Partitions the registrations against the first mark.
#[cfg_attr(verus_keep_ghost, verus_spec(dead =>
    requires lawful(), btree_set_inv(marked), bounded(old(heap)),
    ensures
        old(heap).edges()==final(heap).edges(), old(heap).weak_keys()==final(heap).weak_keys(),
        old(heap).arena()==final(heap).arena(),
        old(heap).value_rows()==final(heap).value_rows(),
        old(heap).weak_list()==final(heap).weak_list(),
        forall |x:Object| #[trigger] roots(final(heap)).contains(x)
            ==> roots(old(heap)).contains(x) || marked@.contains(x),
        final(heap).registered()==split(old(heap).registered(),marked@,true),
        dead@==split(old(heap).registered(),marked@,false),
))]
pub(crate) fn separate<H: Collectable>(heap: &mut H, marked: &BTreeSet<Object>) -> Vec<usize> {
    heap.tenure(marked);
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost tenured = heap.registered();
    }
    let mut dead = Vec::new();
    if let Some(mut ids) = heap.take_registrations(marked) {
        partition(&mut ids, marked, &mut dead);
        heap.restore_registrations(ids);
    } else {
        #[cfg(verus_keep_ghost)]
        proof! { split_marked(tenured,marked@); }
    }
    dead
}

/// Drops the dead values of the weak-valued tables that have been read.
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires lawful(), btree_set_inv(marked), bounded(old(heap)),
    ensures
        cleared_values(old(heap),final(heap),marked@,old(heap).weak_list().len() as int),
))]
pub(crate) fn clear_weak_values<H: Collectable>(heap: &mut H, marked: &BTreeSet<Object>) {
    let count = heap.weak_count();
    let mut i = 0;
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost first = *heap;
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            lawful(), btree_set_inv(marked), bounded(&first), bounded(heap),
            i<=count, count==first.weak_list().len(),
            cleared_values(&first,heap,marked@,i as int),
        decreases count-i,
    ))]
    while i < count {
        let (table, weak_values) = heap.weak_table(i);
        if weak_values {
            #[cfg(verus_keep_ghost)]
            proof_decl! {
                let ghost before = *heap;
            }
            heap.drop_dead_values(table, marked);
            #[cfg(verus_keep_ghost)]
            proof! { dropped(&first,&before,heap,marked@,i as int,table); }
        } else {
            #[cfg(verus_keep_ghost)]
            proof! { skipped(&first,heap,marked@,i as int); }
        }
        i += 1;
    }
}

/// Appends the unmarked, allocated slots in arena order.
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires
        lawful(), btree_set_inv(&marked), tables+functions<=usize::MAX,
        free_tables.len()+free_functions.len()<=usize::MAX,
        in_bounds(tables,free_tables@), in_bounds(functions,free_functions@),
        forall |x:Object| #[trigger] marked@.contains(x) ==> in_arena(tables,functions,x),
    ensures
        final(work)@==old(work)@+victims(tables,
            excluded(free_tables@,free_functions@,Seq::empty()).union(marked@),
            tables+functions),
))]
#[inline]
pub(crate) fn build_sweep_list<M: Marks>(
    tables: usize,
    functions: usize,
    free_tables: &[usize],
    free_functions: &[usize],
    marked: BTreeSet<Object>,
    work: &mut Vec<Object>,
) {
    // A short-lived large graph leaves many free slots. Re-inserting them
    // into the ordered mark set on every later cycle costs O(free * log(free)).
    if free_tables.len() + free_functions.len() > 512 {
        #[cfg(verus_keep_ghost)]
        proof_decl! { let ghost all = marked@; }
        let mut marks = M::from_set(marked);
        #[cfg(verus_keep_ghost)]
        proof! { sweep_marks(tables,functions,free_tables@,free_functions@,all,marks.rest()); }
        sweep_list_dense(
            tables,
            functions,
            free_tables,
            free_functions,
            &mut marks,
            work,
        );
    } else {
        sweep_list_sparse(tables, functions, free_tables, free_functions, marked, work);
    }
}

/// The sweep list of a large free set: one byte per slot instead of
/// inserting the free slots into the ordered mark set.
#[allow(clippy::while_let_loop)]
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires
        tables+functions<=usize::MAX,
        in_bounds(tables,free_tables@), in_bounds(functions,free_functions@),
        forall |i:int| 0<=i<old(marks).rest().len()
            ==> in_arena(tables,functions,#[trigger] old(marks).rest()[i]),
    ensures
        final(work)@==old(work)@+victims(
            tables,excluded(free_tables@,free_functions@,old(marks).rest()),tables+functions),
))]
pub(crate) fn sweep_list_dense<M: Marks>(
    tables: usize,
    functions: usize,
    free_tables: &[usize],
    free_functions: &[usize],
    marks: &mut M,
    work: &mut Vec<Object>,
) {
    let count = tables + functions;
    let mut candidates = vec![true; count];
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost all = marks.rest();
        let ghost mut seen: int = 0;
    }
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            count==tables+functions, candidates.len()==count, marks.rest()==all,
            in_bounds(tables,free_tables@), i<=free_tables.len(),
            forall |j:int| 0<=j<count ==> #[trigger] candidates@[j]
                == !free_tables@.take(i as int).contains(j as usize),
        decreases free_tables.len()-i,
    ))]
    while i < free_tables.len() {
        #[cfg(verus_keep_ghost)]
        proof! { taken(free_tables@,i as int); }
        candidates[free_tables[i]] = false;
        i += 1;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(free_tables@.take(free_tables.len() as int) =~= free_tables@);
        assert(free_functions@.take(0) =~= Seq::<usize>::empty());
    }
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            count==tables+functions, candidates.len()==count, marks.rest()==all,
            in_bounds(functions,free_functions@), i<=free_functions.len(),
            forall |j:int| 0<=j<count ==> #[trigger] candidates@[j]
                == (!free_tables@.contains(j as usize)
                    && !(j>=tables && free_functions@.take(i as int).contains((j-tables) as usize))),
        decreases free_functions.len()-i,
    ))]
    while i < free_functions.len() {
        #[cfg(verus_keep_ghost)]
        proof! { taken(free_functions@,i as int); }
        candidates[tables + free_functions[i]] = false;
        i += 1;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(all.take(0) =~= Seq::<Object>::empty());
        assert(free_functions@.take(free_functions.len() as int) =~= free_functions@);
        assert(free_tables@.take(free_tables.len() as int) =~= free_tables@);
        marked_slots(tables,functions,free_tables@,free_functions@);
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            count==tables+functions, candidates.len()==count,
            0<=seen<=all.len(), marks.rest()==all.skip(seen),
            forall |j:int| 0<=j<all.len() ==> in_arena(tables,functions,#[trigger] all[j]),
            forall |j:int| 0<=j<count ==> #[trigger] candidates@[j]
                == !excluded(free_tables@,free_functions@,all.take(seen))
                    .contains(decode(tables,j)),
        ensures seen==all.len(),
        decreases all.len()-seen,
    ))]
    loop {
        let Some(object) = marks.next_mark() else {
            break;
        };
        #[cfg(verus_keep_ghost)]
        proof! {
            marked_step(tables,functions,free_tables@,free_functions@,all,seen);
            assert(all.skip(seen).skip(1) =~= all.skip(seen+1));
            seen = seen + 1;
        }
        match object {
            Object::Table(id) => candidates[id] = false,
            Object::Function(id) => candidates[tables + id] = false,
            Object::Thread(_) => {}
        }
    }
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost dead = excluded(free_tables@,free_functions@,all);
    }
    #[cfg(verus_keep_ghost)]
    proof! { assert(all.take(seen) =~= all); }
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            candidates.len()==tables+functions,
            forall |j:int| 0<=j<tables+functions ==> #[trigger] candidates@[j]==!dead.contains(decode(tables,j)),
            tables+functions<=usize::MAX, i<=tables,
            work@==old(work)@+victims(tables,dead,i as int),
        decreases tables-i,
    ))]
    while i < tables {
        #[cfg(verus_keep_ghost)]
        proof! { victim_step(tables,dead,i as int,old(work)@); }
        if candidates[i] {
            work.push(Object::Table(i));
        }
        i += 1;
    }
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            candidates.len()==tables+functions,
            forall |j:int| 0<=j<tables+functions ==> #[trigger] candidates@[j]==!dead.contains(decode(tables,j)),
            tables+functions<=usize::MAX, i<=functions,
            work@==old(work)@+victims(tables,dead,tables+i as int),
        decreases functions-i,
    ))]
    while i < functions {
        #[cfg(verus_keep_ghost)]
        proof! { victim_step(tables,dead,tables+i as int,old(work)@); }
        if candidates[tables + i] {
            work.push(Object::Function(i));
        }
        i += 1;
    }
}

/// The only write of the old set: a mark ages its marks, and a full cycle or
/// a mode switch empties it.
#[inline]
#[cfg_attr(verus_keep_ghost, verus_spec(
    ensures
        marked is Some ==> final(old_set)@==marked->0@,
        marked is None ==> final(old_set)@==Set::<Object>::empty(),
))]
pub(crate) fn age(old_set: &mut BTreeSet<Object>, marked: Option<&BTreeSet<Object>>) {
    #[cfg(verus_keep_ghost)]
    proof! { broadcast use vstd::std_specs::btree::group_btree_axioms; }
    match marked {
        Some(marked) => *old_set = marked.clone(),
        None => old_set.clear(),
    }
}

/// Ages one mark. Only a generational cycle that is not full keeps it.
#[inline]
#[cfg_attr(verus_keep_ghost, verus_spec(
    ensures
        !full && generational ==> final(old_set)@==marked@,
        !(!full && generational) ==> final(old_set)@==Set::<Object>::empty(),
))]
pub(crate) fn age_marks(
    old_set: &mut BTreeSet<Object>,
    marked: &BTreeSet<Object>,
    full: bool,
    generational: bool,
) {
    let kept = !full && generational;
    age(old_set, if kept { Some(marked) } else { None });
}

/// Releases objects from the back of the sweep list while budget remains.
#[inline]
#[allow(clippy::while_let_loop)]
#[cfg_attr(verus_keep_ghost, verus_spec(
    ensures
        final(heap).waiting().len()<=old(heap).waiting().len(),
        final(heap).waiting()==old(heap).waiting().take(final(heap).waiting().len() as int),
        released(old(heap),final(heap),final(heap).waiting().len() as int),
        budget>0 && old(heap).waiting().len()>0
            ==> final(heap).waiting().len()<old(heap).waiting().len(),
))]
pub(crate) fn sweep_slice<H: Sweeping>(heap: &mut H, budget: usize, charge_fields: bool) {
    let mut remaining = budget;
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost start = heap.waiting();
        let ghost before = *heap;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(start.take(start.len() as int) =~= start);
        nothing_released(heap, start.len() as int);
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            start==before.waiting(),
            heap.waiting().len()<=start.len(),
            heap.waiting()==start.take(heap.waiting().len() as int),
            released(&before,heap,heap.waiting().len() as int),
            heap.waiting().len()==start.len() ==> remaining==budget,
        ensures remaining==0 || heap.waiting().len()==0,
        decreases heap.waiting().len(),
    ))]
    while remaining != 0 {
        #[cfg(verus_keep_ghost)]
        proof_decl! { let ghost prior = *heap; }
        let Some(object) = heap.next_victim() else {
            break;
        };
        remaining -= 1;
        let fields = heap.release(object);
        if charge_fields {
            remaining = remaining.saturating_sub(fields);
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            let n = heap.waiting().len() as int;
            assert(heap.waiting() =~= start.take(n));
            one_released(&before, &prior, heap, object);
        }
    }
}

/// The slot an allocation reuses.
#[inline]
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    ensures
        old(free)@.len()==0 ==> out is None && final(free)@==old(free)@,
        old(free)@.len()>0 ==> out==Some(old(free)@.last()) && final(free)@==old(free)@.drop_last(),
))]
pub(crate) fn take_slot(free: &mut Vec<usize>) -> Option<usize> {
    free.pop()
}

/// The index of an allocation: a free slot, else a new one at the end of the
/// arena. True when the slot is reused.
#[inline(always)]
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    ensures
        old(free)@.len()>0 ==> out.1 && out.0==old(free)@.last()
            && final(free)@==old(free)@.drop_last() && final(arena).size()==old(arena).size(),
        old(free)@.len()==0 ==> !out.1 && out.0==old(arena).size()
            && final(free)@==old(free)@ && final(arena).size()==old(arena).size()+1,
))]
pub(crate) fn allocate_slot<A: Arena>(free: &mut Vec<usize>, arena: &mut A) -> (usize, bool) {
    match take_slot(free) {
        Some(id) => (id, true),
        None => (arena.grow(), false),
    }
}

/// The sweep list otherwise: the free slots join the marks.
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires lawful(), btree_set_inv(&marked), tables+functions<=usize::MAX,
    ensures
        final(work)@==old(work)@+victims(tables,
            excluded(free_tables@,free_functions@,Seq::empty()).union(marked@),
            tables+functions),
))]
pub(crate) fn sweep_list_sparse(
    tables: usize,
    functions: usize,
    free_tables: &[usize],
    free_functions: &[usize],
    mut marked: BTreeSet<Object>,
    work: &mut Vec<Object>,
) {
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost first = marked@;
    }
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            lawful(), btree_set_inv(&marked), i<=free_tables.len(),
            forall |x:Object| #[trigger] marked@.contains(x) == (first.contains(x)
                || table_of(free_tables@.take(i as int),x)),
        decreases free_tables.len()-i,
    ))]
    while i < free_tables.len() {
        #[cfg(verus_keep_ghost)]
        proof! { taken(free_tables@,i as int); }
        marked.insert(Object::Table(free_tables[i]));
        i += 1;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(free_tables@.take(free_tables.len() as int) =~= free_tables@);
        assert(free_functions@.take(0) =~= Seq::<usize>::empty());
    }
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            lawful(), btree_set_inv(&marked), i<=free_functions.len(),
            forall |x:Object| #[trigger] marked@.contains(x) == (first.contains(x)
                || table_of(free_tables@,x) || function_of(free_functions@.take(i as int),x)),
        decreases free_functions.len()-i,
    ))]
    while i < free_functions.len() {
        #[cfg(verus_keep_ghost)]
        proof! {
            taken(free_functions@,i as int);
            assert(free_tables@.take(free_tables.len() as int) =~= free_tables@);
        }
        marked.insert(Object::Function(free_functions[i]));
        i += 1;
    }
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost dead = excluded(free_tables@,free_functions@,Seq::empty()).union(first);
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(free_functions@.take(free_functions.len() as int) =~= free_functions@);
        assert(free_tables@.take(free_tables.len() as int) =~= free_tables@);
        assert forall |x:Object| #[trigger] dead.contains(x)==marked@.contains(x) by {
            excluded_member(free_tables@,free_functions@,Seq::empty(),x);
        }
        assert(marked@ =~= dead);
        assert(old(work)@+victims(tables,dead,0) =~= old(work)@);
    }
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            lawful(), btree_set_inv(&marked), marked@==dead,
            tables+functions<=usize::MAX, i<=tables,
            work@==old(work)@+victims(tables,dead,i as int),
        decreases tables-i,
    ))]
    while i < tables {
        #[cfg(verus_keep_ghost)]
        proof! { victim_step(tables,dead,i as int,old(work)@); }
        if !marked.contains(&Object::Table(i)) {
            work.push(Object::Table(i));
        }
        i += 1;
    }
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            lawful(), btree_set_inv(&marked), marked@==dead,
            tables+functions<=usize::MAX, i<=functions,
            work@==old(work)@+victims(tables,dead,tables+i as int),
        decreases functions-i,
    ))]
    while i < functions {
        #[cfg(verus_keep_ghost)]
        proof! { victim_step(tables,dead,tables+i as int,old(work)@); }
        if !marked.contains(&Object::Function(i)) {
            work.push(Object::Function(i));
        }
        i += 1;
    }
}

/// Runs one batch from the back, which is reverse registration order. An
/// interrupted batch leaves its rest deferred. The rest is returned only
/// when an exit request drops it.
#[allow(clippy::while_let_loop)]
#[cfg_attr(verus_keep_ghost, verus_spec(rest =>
    ensures
        rest@.len()>0 ==> final(vm).exiting(),
        final(vm).unrun()==0,
        exists |n:int,added:Seq<usize>|
            #[trigger] batch_ran(old(vm),final(vm),pending@,rest@,n,added),
))]
pub(crate) fn run_batch<F: Finalizing>(vm: &mut F, mut pending: Vec<usize>) -> Vec<usize> {
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost all = pending@;
        let ghost first = *vm;
        let ghost mut n: int = all.len() as int;
        let ghost mut added = Seq::<usize>::empty();
        let ghost mut deferred = false;
    }
    #[cfg(verus_keep_ghost)]
    proof! { batch_start(&first,all); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0<=n<=all.len(), vm.calls()==first.calls()+all.skip(n).reverse(),
            !deferred ==> pending@==all.take(n) && vm.waiting()==added+first.waiting(),
            deferred ==> pending@.len()==0 && vm.waiting()==added+first.waiting()+all.take(n),
        ensures pending@.len()>0 ==> vm.exiting() && !deferred,
        decreases pending.len(),
    ))]
    loop {
        let Some(id) = pending.pop() else {
            break;
        };
        vm.publish(pending.len());
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost before = *vm;
        }
        // A collection inside the handler reads this and skips its mark.
        #[cfg(verus_keep_ghost)]
        proof! { assert(vm.unrun()==pending@.len()); }
        let stop = vm.run_finalizer(id);
        #[cfg(verus_keep_ghost)]
        proof! {
            batch_step(&first,&before,vm,all,n,id);
            let nested = choose |a:Seq<usize>| vm.waiting()==a+before.waiting();
            assert(nested+(added+first.waiting()) =~= (nested+added)+first.waiting());
            added = nested+added;
            n = n-1;
        }
        if stop {
            break;
        }
        if vm.interrupted() {
            vm.defer_batch(&mut pending);
            #[cfg(verus_keep_ghost)]
            proof! { deferred = true; }
        }
    }
    #[cfg(verus_keep_ghost)]
    proof! { assert(batch_ran(&first,vm,all,pending@,n,added)); }
    vm.publish(0);
    #[cfg(verus_keep_ghost)]
    proof! { assert(batch_ran(&first,vm,all,pending@,n,added)); }
    pending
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
/// are marked again together with everything they reach. None, and no change,
/// while a slot waits to be swept or a finalizer of a batch has not started:
/// the new sweep list would replace the old one and nothing roots the batch.
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    requires lawful(), bounded(old(heap)),
    ensures
        out is None <==> old(heap).unswept()>0 || old(heap).unrun()>0,
        out is None ==> *final(heap)==*old(heap),
        out matches Some(o) ==> collected(old(heap),final(heap),o.0@,o.1@)
            && btree_set_inv(&o.0),
))]
pub(crate) fn collect<H: Collectable>(heap: &mut H) -> Option<(BTreeSet<Object>, Vec<usize>)> {
    if heap.sweep_left() != 0 || heap.batch_left() != 0 {
        return None;
    }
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
    let dead = separate(heap, &marked);
    #[cfg(verus_keep_ghost)]
    proof! {
        shrunk(&traced,heap,first);
        separated(old(heap),heap,first,dead@);
    }
    if !dead.is_empty() {
        clear_weak_values(heap, &marked);
        // Weak values are gone before anything is resurrected.
        #[cfg(verus_keep_ghost)]
        proof! {
            assert forall |t:usize,v:Object| #[trigger] heap.value_rows().contains((t,v))
                && heap.weak_list().contains((t,true)) implies first.contains(v) by {
                let j=heap.weak_list().index_of((t,true));
                assert(heap.weak_list()[j]==(t,true));
            }
        }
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
    Some((marked, dead))
}
