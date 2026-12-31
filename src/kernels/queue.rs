//! Kernels proved by verification/queue.rs.
#[cfg(verus_keep_ghost)]
use super::*;
#[cfg(not(verus_keep_ghost))]
use std::collections::BTreeMap;
#[cfg(not(verus_keep_ghost))]
use std::collections::BTreeSet;

// Only a first visit wakes the values waiting on this key.
#[inline]
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    requires
        obeys_cmp::<K>(),
        obeys_cmp_concrete_eq::<K>(),
        borrowed_key_ordering_matches::<K, K>(),
        btree_set_inv(old(marked)),
        btree_map_inv(old(pending)),
    ensures
        btree_set_inv(final(marked)),
        btree_map_inv(final(pending)),
        queue_step::popped(old(queue)@,old(marked)@,old(pending)@,
                           out,final(queue)@,final(marked)@,final(pending)@),
))]
pub(crate) fn pop_mark<K: Copy + Ord>(
    queue: &mut Vec<K>,
    marked: &mut BTreeSet<K>,
    pending: &mut BTreeMap<K, Vec<K>>,
) -> Option<(K, bool)> {
    let obj = queue.pop()?;
    if !marked.insert(obj) {
        return Some((obj, false));
    }
    if let Some(mut values) = pending.remove(&obj) {
        queue.append(&mut values);
    }
    Some((obj, true))
}

#[inline]
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    requires
        obeys_cmp::<K>(),
        obeys_cmp_concrete_eq::<K>(),
        borrowed_key_ordering_matches::<K, K>(),
        btree_map_inv(old(pending)),
    ensures
        btree_map_inv(final(pending)),
        final(pending)@.contains_key(key),
        final(pending)@[key]@ ==
            (if old(pending)@.contains_key(key) {old(pending)@[key]@}
             else {Seq::<K>::empty()}).push(value),
        final(pending)@==old(pending)@.insert(key,final(pending)@[key]),
))]
pub(crate) fn defer_value<K: Copy + Ord>(pending: &mut BTreeMap<K, Vec<K>>, key: K, value: K) {
    if let Some(values) = pending.get_mut(&key) {
        values.push(value);
    } else {
        pending.insert(key, vec![value]);
    }
}
