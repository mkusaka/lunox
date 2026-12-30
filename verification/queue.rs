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
