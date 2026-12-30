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
