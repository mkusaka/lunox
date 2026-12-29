//! Logical contents of plain integer-indexed tables. A write records the
//! resolved table identity, integer key and already evaluated integer value.
//! The input order includes aliases and repeated keys. No metamethod or
//! observer runs between writes. This model says nothing about table layout,
//! allocation, guard selection or the evaluation of the right-hand sides.
use vstd::prelude::*;

verus! {
    type Address = (nat, i64);
    type Heap = Map<Address, i64>;
    type Writes = Seq<(Address, i64)>;

    spec fn execute(initial: Heap, writes: Writes) -> Heap
        decreases writes.len()
    {
        if writes.len() == 0 {
            initial
        } else {
            let last = writes.last();
            execute(initial, writes.drop_last()).insert(last.0, last.1)
        }
    }

    // Every occurrence that has no later store to its address determines
    // the final value there, even if the key was initially absent.
    proof fn last_write(initial: Heap, writes: Writes, i: int)
        requires
            0 <= i < writes.len(),
            forall|j:int| i < j < writes.len() ==> #[trigger] writes[j].0 != writes[i].0,
        ensures
            execute(initial, writes).dom().contains(writes[i].0),
            execute(initial, writes)[writes[i].0] == writes[i].1,
        decreases writes.len()
    {
        let n = writes.len() - 1;
        if i != n {
            assert(writes[n].0 != writes[i].0);
            last_write(initial, writes.drop_last(), i);
        }
    }

    proof fn untouched(initial: Heap, writes: Writes, key: Address)
        requires forall|j:int| 0 <= j < writes.len() ==> #[trigger] writes[j].0 != key,
        ensures
            execute(initial, writes).dom().contains(key) == initial.dom().contains(key),
            initial.dom().contains(key) ==> execute(initial, writes)[key] == initial[key],
        decreases writes.len()
    {
        if writes.len() > 0 {
            assert(writes[writes.len() - 1].0 != key);
            untouched(initial, writes.drop_last(), key);
        }
    }

    // Splitting at any polling boundary leaves the same visible heap
    // after the suffix, provided execution resumes with the same writes.
    proof fn segmented(initial: Heap, prefix: Writes, suffix: Writes)
        ensures execute(initial, prefix + suffix) == execute(execute(initial, prefix), suffix),
        decreases suffix.len()
    {
        if suffix.len() == 0 {
            assert(prefix + suffix =~= prefix);
        } else {
            assert((prefix + suffix).drop_last() =~= prefix + suffix.drop_last());
            assert((prefix + suffix).last() == suffix.last());
            segmented(initial, prefix, suffix.drop_last());
        }
    }
}
