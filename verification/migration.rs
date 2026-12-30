//! Table migration after a successful reservation. Integer offsets encode
//! one-based integer keys. All remaining keys have disjoint opaque identities.
use vstd::prelude::*;

verus! {
    fn migration_slot(offset: Option<usize>, capacity: usize) -> (out: Option<usize>)
        ensures
            out.is_some() <==> offset.is_some() && offset.unwrap() < capacity,
            out.is_some() ==> out == offset,
    {
        // START RUST
        match offset {
            Some(i) if i < capacity => Some(i),
            _ => None,
        }
        // END RUST
    }

    fn guest_storage(array: usize, nodes: usize) -> (out: u128)
        requires array <= u64::MAX, nodes <= u64::MAX,
        ensures out == (if array == 0 { 0int } else { 8 * array + 4 + array })
            + 24 * nodes + (if nodes < 8 { 0int } else { 8int }),
    {
        // START RUST
        let values = array as u128 * 9 + if array > 0 { 4 } else { 0 };
        let hash = nodes as u128 * 24 + if nodes >= 8 { 8 } else { 0 };
        values + hash
        // END RUST
    }

type Key = int; // nonnegative offsets, negative opaque keys
type Entry = (Key, Option<int>);
type Items = Seq<Entry>;

spec fn dense(k: Key, capacity: nat) -> bool {
    0 <= k < capacity
}

spec fn lookup(src: Items, key: Key) -> Option<int>
    decreases src.len(),
{
    if src.len() == 0 { None }
    else if src.last().0 == key && src.last().1.is_some() { src.last().1 }
    else { lookup(src.drop_last(), key) }
}

spec fn live(src: Items) -> nat
    decreases src.len(),
{
    if src.len() == 0 { 0 }
    else { live(src.drop_last()) + if src.last().1.is_some() { 1nat } else { 0nat } }
}

struct Dest {
    slots: Map<Key, int>,
    hash: Items,
    count: nat,
}

spec fn move_one(d: Dest, capacity: nat, e: Entry) -> Dest {
    if e.1.is_none() { d }
    else if dense(e.0,capacity) {
        Dest { slots: d.slots.insert(e.0,e.1.unwrap()), count: d.count+1, ..d }
    } else {
        Dest { hash: d.hash.push(e), count: d.count+1, ..d }
    }
}

spec fn migrate(src: Items, capacity: nat) -> Dest
    decreases src.len(),
{
    if src.len() == 0 {
        Dest { slots: Map::empty(), hash: Seq::empty(), count: 0 }
    } else {
        move_one(migrate(src.drop_last(),capacity), capacity, src.last())
    }
}

spec fn read(d: Dest, k: Key) -> Option<int> {
    if d.slots.dom().contains(k) { Some(d.slots[k]) } else { lookup(d.hash,k) }
}

// Every destination lookup agrees with the old entries after any prefix
// of the drain. Even a deleted hash slot shadowing a live array position
// must leave the live value intact. Count refers to nonempty source slots.
proof fn preserves(src: Items, cap: nat, k: Key)
    ensures
        read(migrate(src,cap), k) == lookup(src,k),
        migrate(src,cap).count == live(src),
        migrate(src,cap).slots.dom().contains(k) ==> dense(k,cap),
        dense(k,cap) ==> lookup(migrate(src,cap).hash,k).is_none(),
        migrate(src,cap).hash == src.filter(|e:Entry| e.1.is_some() && !dense(e.0,cap)),
    decreases src.len(),
{
    if src.len() == 0 {
        assert(src =~= Seq::<Entry>::empty());
    } else {
        let rest = src.drop_last();
        let d = migrate(rest,cap);
        let e = src.last();
        preserves(rest,cap,k);
        if e.1.is_some() && !dense(e.0,cap) {
            assert(d.hash.push(e).drop_last() =~= d.hash);
            assert(d.hash.push(e).last() == e);
        }
        reveal(Seq::filter);
    }
}
}
