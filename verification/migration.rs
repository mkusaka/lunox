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

// Layout used by Table::migrate after reservation. A hash insertion stores
// the pre-push length in the index. The array grows only as far as the
// highest migrated offset and leaves intermediate positions empty.
struct Layout {
    array: Seq<Option<int>>,
    sparse: Items,
    index: Map<Key,int>,
    live: nat,
}

spec fn write_slot(a: Seq<Option<int>>, k: int, v: Option<int>) -> Seq<Option<int>> {
    if k < a.len() { a.update(k,v) }
    else { a + Seq::new((k - a.len()) as nat, |_:int| None) + seq![v] }
}

// Runtime operations mirrored below. The checker pins this block to
// Table::migrate so changes to index insertion or padding need review.
// BEGIN MIGRATION
// if v == Value::Nil {
//     continue;
// }
// if let Some(i) = migration_slot(Self::offset(&k), capacity) {
//     // All earlier entries routed to the hash are outside
//     // this window, so padding cannot shadow a live hash key.
//     if i >= fresh.array.len() {
//         fresh.array.resize(i + 1, Value::Nil);
//     }
//     fresh.array[i] = v;
// } else {
//     debug_assert!(fresh.sparse.len() < sparse);
//     debug_assert!(index.len() < index.capacity());
//     index.insert(k.clone(), fresh.sparse.len());
//     fresh.sparse.push((k, v));
// }
// fresh.live += 1;
// END MIGRATION
spec fn drain(src: Items, cap: nat) -> Layout
    decreases src.len(),
{
    if src.len() == 0 {
        Layout { array: seq![], sparse: seq![], index: Map::empty(), live: 0 }
    } else {
        let d = drain(src.drop_last(),cap);
        let (k,v) = src.last();
        if v.is_none() { d }
        else if dense(k,cap) {
            Layout { array: write_slot(d.array,k,v), live: d.live+1, ..d }
        } else {
            Layout { sparse: d.sparse.push((k,v)), index: d.index.insert(k,d.sparse.len() as int),
                live: d.live+1, ..d }
        }
    }
}

spec fn array_read(a: Seq<Option<int>>, k: int) -> Option<int> {
    if 0 <= k < a.len() { a[k] } else { None }
}

spec fn indexed(d: Layout, k: int) -> Option<int> {
    if d.index.dom().contains(k) { d.sparse[d.index[k]].1 } else { None }
}

proof fn resize(a: Seq<Option<int>>, k: int, v: Option<int>, q: int)
    requires 0 <= k,
    ensures
        write_slot(a,k,v).len() == if k < a.len() { a.len() as int } else { k+1 },
        array_read(write_slot(a,k,v),q) == if q == k { v } else { array_read(a,q) },
{
    if k >= a.len() {
        let pad = Seq::new((k - a.len()) as nat, |_:int| Option::<int>::None);
        let head = a + pad;
        assert(write_slot(a,k,v) == head + seq![v]);
        if a.len() <= q < k {
            assert(head[q] == pad[q - a.len()]);
        }
    }
}

proof fn layout_refines(src: Items, cap: nat, q: int)
    ensures ({
        let d = drain(src,cap);
        let model = migrate(src,cap);
        &&& d.array.len() <= cap
        &&& d.live == model.count
        &&& d.sparse == model.hash
        &&& array_read(d.array,q) == if model.slots.dom().contains(q) { Some(model.slots[q]) } else { None }
        &&& (d.index.dom().contains(q) ==> (
            !dense(q,cap) && 0 <= d.index[q] < d.sparse.len() && d.sparse[d.index[q]].0 == q))
        &&& indexed(d,q) == lookup(d.sparse,q)
    }),
    decreases src.len(),
{
    if src.len() != 0 {
        let prior = src.drop_last();
        let d = drain(prior,cap);
        let (k,v) = src.last();
        layout_refines(prior,cap,q);
        if v.is_some() {
            if dense(k,cap) {
                resize(d.array,k,v,q);
            } else {
                let s = d.sparse.push((k,v));
                assert(s.drop_last() =~= d.sparse);
                assert(s.last() == (k,v));
                if k != q && d.index.dom().contains(q) {
                    assert(s[d.index[q]] == d.sparse[d.index[q]]);
                }
            }
        }
    }
}

// Only live entries must be distinct. In particular, a dead slot in the
// sparse suffix can still have the same key as a promoted array entry.
spec fn distinct_live(src: Items) -> bool
    decreases src.len(),
{
    if src.len() == 0 { true }
    else {
        distinct_live(src.drop_last()) &&
        (src.last().1.is_some() ==> lookup(src.drop_last(),src.last().0).is_none())
    }
}

// layout_refines starts from a key present in the index. Conversely,
// start from any sparse position. Its live key maps back to that exact
// position, so the next insert cannot displace an earlier live entry.
proof fn reverse_index(src: Items, cap: nat, i: int)
    requires distinct_live(src), 0 <= i < drain(src,cap).sparse.len(),
    ensures ({
        let d = drain(src,cap);
        let e = d.sparse[i];
        &&& e.1.is_some()
        &&& !dense(e.0,cap)
        &&& lookup(src,e.0) == e.1
        &&& d.index.dom().contains(e.0)
        &&& d.index[e.0] == i
    }),
    decreases src.len(),
{
    if src.len() != 0 {
        let prior = src.drop_last();
        let d = drain(prior,cap);
        let (key, val) = src.last();
        let after = drain(src,cap);
        if i < d.sparse.len() {
            reverse_index(prior,cap,i);
            let prev = d.sparse[i];
            assert(after.sparse[i] == prev);
            if val.is_some() {
                assert(lookup(prior,key).is_none());
                assert(prev.0 != key);
            }
            assert(after.index[prev.0] == d.index[prev.0]);
        } else {
            assert(val.is_some() && !dense(key,cap));
            assert(i == d.sparse.len());
            assert(after.sparse[i] == (key,val));
            assert(after.index[key] == i);
        }
    }
}

proof fn table_read_after_drain(src: Items, cap: nat, q: int)
    ensures ({
        let d = drain(src,cap);
        &&& d.live == live(src)
        &&& (if 0 <= q < d.array.len() { d.array[q] } else { indexed(d,q) }) == lookup(src,q)
    }),
{
    layout_refines(src,cap,q);
    preserves(src,cap,q);
}

// The no-histogram branch retains the original array capacity. Its
// enumerated keys are offsets, including the slots containing nil.
spec fn enumerated(a: Items) -> bool {
    forall |i:int| 0 <= i < a.len() ==> #[trigger] a[i].0 == i
}

// The original stored lookup checks array bounds before sparse lookup.
// An in-bounds nil array slot suppresses a same-key sparse tombstone.
spec fn stored(array: Items, sparse: Items, sparse_slot: Option<int>, key: Key) -> Option<int> {
    if 0 <= key < array.len() {
        array[key].1
    } else if sparse_slot.is_some() {
        sparse[sparse_slot.unwrap()].1
    } else {
        None
    }
}

proof fn array_lookup(array: Items, key: Key)
    requires enumerated(array),
    ensures lookup(array, key) == (
        if 0 <= key < array.len() { array[key].1 } else { None }
    ),
    decreases array.len(),
{
    if array.len() > 0 {
        let earlier = array.drop_last();
        let last = array.len() - 1;
        assert(array.last() == array[last]);
        assert(array.last().0 == last);
        assert forall |i:int| 0 <= i < earlier.len() implies #[trigger] earlier[i].0 == i by {
            assert(earlier[i] == array[i]);
        }
        array_lookup(earlier, key);
        if 0 <= key < earlier.len() {
            assert(earlier[key] == array[key]);
        }
    }
}

proof fn lookup_concat(first: Items, second: Items, key: Key)
    ensures lookup(first + second, key) == (
        if lookup(second, key).is_some() { lookup(second, key) } else { lookup(first, key) }
    ),
    decreases second.len(),
{
    if second.len() == 0 {
        assert(first + second =~= first);
    } else {
        assert((first + second).last() == second.last());
        assert((first + second).drop_last() =~= first + second.drop_last());
        lookup_concat(first, second.drop_last(), key);
    }
}

// The source index or scan must return the unique live matching slot.
// A missing key may have no slot or a tombstone slot.
proof fn sparse_lookup_from_slot(sparse: Items, slot: Option<int>, key: Key)
    requires
        slot.is_some() ==> 0 <= slot.unwrap() < sparse.len() && sparse[slot.unwrap()].0 == key,
        forall |i:int| 0 <= i < sparse.len() && (#[trigger] sparse[i]).0 == key
            && sparse[i].1.is_some() ==> slot == Some(i),
    ensures lookup(sparse, key) == if slot.is_some() { sparse[slot.unwrap()].1 } else { None },
    decreases sparse.len(),
{
    if sparse.len() > 0 {
        let prior = sparse.drop_last();
        let last = sparse.len() - 1;
        assert(sparse.last() == sparse[last]);
        if sparse.last().0 == key && sparse.last().1.is_some() {
            assert(slot == Some(last));
        } else {
            let earlier_slot = if slot == Some(last) { None } else { slot };
            assert forall |i:int| 0 <= i < prior.len() && (#[trigger] prior[i]).0 == key
                && prior[i].1.is_some() implies earlier_slot == Some(i) by {
                assert(prior[i] == sparse[i]);
            }
            if earlier_slot.is_some() {
                assert(prior[earlier_slot.unwrap()] == sparse[earlier_slot.unwrap()]);
            }
            sparse_lookup_from_slot(prior, earlier_slot, key);
        }
    }
}

proof fn stored_after_migration(
    array: Items, sparse: Items, sparse_slot: Option<int>, key: Key, capacity: nat,
)
    requires
        enumerated(array),
        0 <= key < array.len() ==> lookup(sparse, key).is_none(),
        sparse_slot.is_some() ==> 0 <= sparse_slot.unwrap() < sparse.len()
            && sparse[sparse_slot.unwrap()].0 == key,
        forall |i:int| 0 <= i < sparse.len() && (#[trigger] sparse[i]).0 == key
            && sparse[i].1.is_some() ==> sparse_slot == Some(i),
    ensures ({
        let fresh = drain(array + sparse, capacity);
        &&& (if 0 <= key < fresh.array.len() { fresh.array[key] } else { indexed(fresh, key) })
            == stored(array, sparse, sparse_slot, key)
        &&& fresh.live == live(array + sparse)
    }),
{
    array_lookup(array, key);
    lookup_concat(array, sparse, key);
    sparse_lookup_from_slot(sparse, sparse_slot, key);
    table_read_after_drain(array + sparse, capacity, key);
}

// The compact range has integer value i + 1 at zero-based offset i.
// The materialization builds exactly these array entries before draining.
spec fn range_entries(len: nat) -> Items {
    Seq::new(len, |i:int| (i, Some(i + 1)))
}

proof fn range_after_migration(len: nat, key: Key, capacity: nat)
    ensures ({
        let fresh = drain(range_entries(len) + Seq::<Entry>::empty(), capacity);
        &&& (if 0 <= key < fresh.array.len() { fresh.array[key] } else { indexed(fresh, key) })
            == if 0 <= key < len { Some(key + 1) } else { None }
        &&& fresh.live == len
    }),
{
    let entries = range_entries(len);
    assert forall |i:int| 0 <= i < entries.len() implies #[trigger] entries[i].0 == i by {}
    range_live_count(len);
    assert(entries + Seq::<Entry>::empty() =~= entries);
    stored_after_migration(entries, Seq::empty(), None, key, capacity);
}

proof fn range_live_count(len: nat)
    ensures live(range_entries(len)) == len,
    decreases len,
{
    if len > 0 {
        let entries = range_entries(len);
        assert(entries.drop_last() =~= range_entries((len - 1) as nat));
        assert(entries.last() == entries[len - 1]);
        range_live_count((len - 1) as nat);
    }
}

// The sparse suffix can include promoted keys and holes. Each live
// entry adds at most one sparse slot, independent of its identity.
proof fn retained_sparse_bound(a: Items, s: Items, cap: nat)
    requires enumerated(a), a.len() <= cap,
    ensures drain(a+s,cap).sparse.len() <= live(s),
    decreases s.len(), a.len(),
{
    if s.len() > 0 {
        let prior = s.drop_last();
        retained_sparse_bound(a,prior,cap);
        assert((a+s).drop_last() =~= a+prior);
        assert((a+s).last() == s.last());
    } else {
        assert(a+s =~= a);
        if a.len() > 0 {
            let prev = a.drop_last();
            assert forall |i:int| 0 <= i < prev.len() implies #[trigger] prev[i].0 == i by {
                assert(prev[i] == a[i]);
            }
            retained_sparse_bound(prev,s,cap);
            assert(prev+s =~= prev);
            assert(a.last() == a[a.len()-1]);
            assert(a.last().0 == a.len()-1);
        }
    }
}

// Sum of all histogram bins through the selected prefix (including
// the pending insertion). The runtime bin test is checked by Kani.
spec fn filled(src: Items, cap: nat) -> nat
    decreases src.len(),
{
    if src.len() == 0 { 0 }
    else {
        filled(src.drop_last(),cap)
        + if src.last().1.is_some() && dense(src.last().0,cap) { 1nat } else { 0nat }
    }
}

proof fn partition(src: Items, cap: nat)
    ensures drain(src,cap).sparse.len() + filled(src,cap) == live(src),
    decreases src.len(),
{
    if src.len() != 0 { partition(src.drop_last(),cap); }
}

// After successful exact reservation, no live sparse entry can force
// another growth while the original table is being drained. For each
// prefix bound both the slot vector and the number of index insertions.
proof fn room(src: Items, cap: nat, hint: nat, prefix: nat)
    requires
        prefix <= src.len(),
        drain(src,cap).sparse.len() <= hint,
    ensures
        drain(src.take(prefix as int),cap).sparse.len() <= hint,
        drain(src.take(prefix as int),cap).array.len() <= cap,
    decreases src.len(),
{
    layout_refines(src.take(prefix as int),cap,0);
    if prefix == src.len() {
        assert(src.take(prefix as int) =~= src);
    } else {
        assert(src.drop_last().take(prefix as int) =~= src.take(prefix as int));
        room(src.drop_last(),cap,hint,prefix);
    }
}

// Actual capacities can exceed the requested hints independently.
// Keep space for one pending hash insertion even if it lands in the array.
proof fn retained_reservation(a: Items, s: Items, cap: nat, holes: nat,
                              hint: nat, array_room: nat, slot_room: nat,
                              index_room: nat, n: nat)
    requires
        enumerated(a), a.len() <= cap,
        live(s) + holes == s.len(),
        hint + holes >= s.len() + 1,
        cap <= array_room, hint <= slot_room, hint <= index_room,
        n <= (a+s).len(),
    ensures ({
        let d = drain((a+s).take(n as int),cap);
        &&& d.array.len() <= array_room
        &&& d.sparse.len() < hint
        &&& d.sparse.len() < slot_room
        &&& d.sparse.len() < index_room
    }),
{
    retained_sparse_bound(a,s,cap);
    room(a+s,cap,live(s),n);
}

proof fn reservation_covers_drain(src: Items, pending: int, cap: nat, hint: nat, prefix: nat)
    requires
        prefix <= src.len(),
        hint + filled(src.push((pending,Some(0))),cap) >= live(src)+1,
    ensures
        drain(src.take(prefix as int),cap).sparse.len() <= hint,
        drain(src.take(prefix as int),cap).array.len() <= cap,
        hint + filled(src,cap) >= live(src) + if dense(pending,cap) { 0int } else { 1int },
{
    let all = src.push((pending,Some(0)));
    assert(all.drop_last() =~= src);
    assert(all.last() == (pending,Some(0)));
    partition(src,cap);
    room(src,cap,hint,prefix);
}
spec fn width(i:nat) -> nat
    decreases i,
{
    if i == 0 { 1 } else { 2 * width((i-1) as nat) }
}

spec fn prefix(h:Seq<usize>, n:nat) -> nat
    decreases n,
{
    if n == 0 { 0 } else { prefix(h,(n-1) as nat) + (h[n-1] as nat) }
}

spec fn histogram(h:Seq<usize>, total:usize) -> bool {
    &&& forall |i:nat| i < h.len() ==> #[trigger] width(i) <= usize::MAX
    &&& forall |n:nat| n <= h.len() ==> #[trigger] prefix(h,n) <= total
}

spec fn candidate(h:Seq<usize>, i:nat) -> bool {
    h[i as int] != 0 && width(i) <= 3 * prefix(h,i+1)
}

// Search from the widest candidate down. This specification does not
// short-circuit based on total and uses unbounded integer products.
spec fn largest(h:Seq<usize>, n:nat, total:usize) -> (usize,usize)
    decreases n,
{
    if n == 0 { (0usize,total) }
    else if candidate(h,(n-1) as nat) {
        (width((n-1) as nat) as usize,(total-prefix(h,n)) as usize)
    } else { largest(h,(n-1) as nat,total) }
}

proof fn cutoff(h:Seq<usize>, i:nat, n:nat, total:usize)
    requires histogram(h,total), i <= n <= h.len(),
        i < n ==> width(i) > 3 * total,
    ensures largest(h,n,total) == largest(h,i,total),
        i < n ==> width((n-1) as nat) > 3 * total,
    decreases n,
{
    if i < n {
        cutoff(h,i,(n-1) as nat,total);
        assert(width((n-1) as nat) > 3 * total);
        assert(prefix(h,n) <= total);
        assert(!candidate(h,(n-1) as nat));
    }
}

mod growth {
    use super::*;
    pub(super) fn sparse_remainder(
        slots: usize,
        added: usize,
        filled: usize,
        total: usize,
    ) -> (out: Option<usize>)
        ensures out == if added != 0 && slots <= 3 * filled && filled <= total {
            Some((total-filled) as usize)
        } else { None },
    {
        // START RUST
        if added == 0 || slots > filled.saturating_mul(3) {
            return None;
        }
        total.checked_sub(filled)
        // END RUST
    }

    pub(super) fn select_prefix(counts: &[usize], total: usize) -> (out: (usize, usize))
        requires histogram(counts@,total),
        ensures out == largest(counts@,counts.len() as nat,total),
    {
        // START RUST
        let mut capacity = 0;
        let mut sparse = total;
        let mut filled = 0;
        let mut slots = 1usize;
        let mut i = 0;
        while i < counts.len() && slots <= total.saturating_mul(3)
            invariant
                histogram(counts@,total),
                i <= counts.len(),
                i < counts.len() ==> slots == width(i as nat),
                filled == prefix(counts@,i as nat),
                (capacity,sparse) == largest(counts@,i as nat,total),
            decreases counts.len()-i,
        {
            proof { assert(prefix(counts@,i as nat+1) <= total); }
            let added = counts[i];
            filled += added;
            if let Some(rest) = sparse_remainder(slots, added, filled, total) {
                capacity = slots;
                sparse = rest;
            }
            slots = slots.saturating_mul(2);
            i += 1;
        }
        proof { cutoff(counts@,i as nat,counts.len() as nat,total); }
        (capacity, sparse)
        // END RUST
    }
}

// The caller supplies cumulative bucket counts for live keys including
// the pending insertion. The zero candidate covers no offsets.
proof fn empty_window(src:Items)
    ensures filled(src,0) == 0,
    decreases src.len(),
{
    if src.len() != 0 { empty_window(src.drop_last()); }
}

spec fn corresponds(h:Seq<usize>, src:Items) -> bool {
    forall |i:nat| i < h.len() && h[i as int] != 0 ==>
        #[trigger] filled(src,width(i)) == prefix(h,i+1)
}

proof fn prefix_partition(h:Seq<usize>, src:Items, total:usize, n:nat)
    requires histogram(h,total), corresponds(h,src), n <= h.len(),
    ensures ({
        let answer=largest(h,n,total);
        answer.1 + filled(src,answer.0 as nat) == total
    }),
    decreases n,
{
    if n == 0 {
        empty_window(src);
    } else {
        let i=(n-1) as nat;
        if candidate(h,i) {
            assert(width(i) <= usize::MAX);
            assert(prefix(h,i+1) <= total);
            assert(prefix(h,i+1) == filled(src,width(i)));
        } else {
            prefix_partition(h,src,total,i);
        }
    }
}

// The hash implementation is abstract here. The allocator
// only needs to reserve at least the requested number of sparse slots.
proof fn selected_reservation(src: Items, pending:int, h:Seq<usize>, total:usize,
                              hint:usize, n:nat)
    requires
        histogram(h,total), corresponds(h,src.push((pending,Some(0)))),
        total == live(src)+1,
        hint >= largest(h,h.len(),total).1,
        n <= src.len(),
    ensures ({
        let cap=largest(h,h.len(),total).0 as nat;
        &&& drain(src.take(n as int),cap).sparse.len() <= hint
        &&& drain(src.take(n as int),cap).array.len() <= cap
        &&& hint + filled(src,cap) >= live(src) + if dense(pending,cap) { 0int } else { 1int }
    }),
{
    let cap=largest(h,h.len(),total).0 as nat;
    prefix_partition(h,src.push((pending,Some(0))),total,h.len());
    reservation_covers_drain(src,pending,cap,hint as nat,n);
}

// Count live entries in one bucket. There is no bucket for offsets
// beyond the hint limit, even when the machine word is much wider.
spec fn window(n:nat, limit:nat) -> nat {
    if n == 0 { 0 }
    else if width((n-1) as nat) < limit { width((n-1) as nat) }
    else { limit }
}

spec fn population(src:Items, i:nat, limit:nat) -> nat
    decreases src.len(),
{
    if src.len()==0 { 0 }
    else {
        let (key,v)=src.last();
        population(src.drop_last(),i,limit)
            + if v.is_some() && window(i,limit) <= key < window(i+1,limit) {
                1nat
            } else { 0nat }
    }
}

proof fn bucket_partition(src:Items, i:nat, limit:nat)
    ensures
        filled(src,window(i,limit)) + population(src,i,limit) == filled(src,window(i+1,limit)),
        window(i,limit) == window(i+1,limit) ==> population(src,i,limit) == 0,
    decreases src.len(),
{
    assert(window(i,limit) <= window(i+1,limit));
    if src.len() != 0 {
        bucket_partition(src.drop_last(),i,limit);
    }
}

spec fn counted(h:Seq<usize>,src:Items,limit:nat) -> bool {
    forall |i:nat| i < h.len() ==> #[trigger] population(src,i,limit) == h[i as int]
}

proof fn cumulative(h:Seq<usize>,src:Items,n:nat,limit:nat)
    requires counted(h,src,limit), n <= h.len(),
    ensures prefix(h,n) == filled(src,window(n,limit)),
    decreases n,
{
    if n==0 {
        empty_window(src);
    } else {
        let i=(n-1) as nat;
        cumulative(h,src,i,limit);
        bucket_partition(src,i,limit);
        assert(population(src,i,limit) == h[i as int]);
    }
}

// A hint limit at a bucket boundary (2^24 in the runtime) cannot
// partially truncate the last populated bucket.
proof fn histogram_from_buckets(h:Seq<usize>,src:Items,total:usize,limit:nat)
    requires
        counted(h,src,limit), live(src)==total,
        forall |i:nat| i < h.len() ==> #[trigger] width(i) <= usize::MAX,
        forall |i:nat| i < h.len() && #[trigger] width(i) > limit ==> window(i,limit)==limit,
    ensures histogram(h,total), corresponds(h,src),
{
    assert forall |n:nat| n<=h.len() implies #[trigger] prefix(h,n) <= total by {
        cumulative(h,src,n,limit);
        partition(src,window(n,limit));
    }
    assert forall |i:nat| i<h.len() && h[i as int] != 0 implies
        #[trigger] filled(src,width(i)) == prefix(h,i+1) by {
        cumulative(h,src,i+1,limit);
        bucket_partition(src,i,limit);
        assert(population(src,i,limit) == h[i as int]);
        assert(width(i)<=limit);
        assert(window(i+1,limit)==width(i));
    }
}

// One physical counter write. The Kani bucket check relates the index
// to the zero-based prefix boundaries for every in-range machine offset.
    fn record_bucket(counts: &mut [usize], slot: usize)
        requires slot < old(counts)@.len(), old(counts)@[slot as int] < usize::MAX,
        ensures
            final(counts)@.len() == old(counts)@.len(),
            forall |j:int| 0 <= j < old(counts)@.len() ==>
                #[trigger] final(counts)@[j] == old(counts)@[j] +
                    if j == slot { 1int } else { 0int },
    {
        // BEGIN BUCKET
        let next = counts[slot] + 1;
        counts[slot] = next;
        // END BUCKET
    }

proof fn population_limit(src:Items,i:nat,limit:nat)
    ensures population(src,i,limit) <= live(src),
    decreases src.len(),
{
    if src.len() > 0 {
        population_limit(src.drop_last(),i,limit);
    }
}

proof fn empty_counts(h:Seq<usize>,limit:nat)
    requires forall |j:int| 0<=j<h.len() ==> #[trigger] h[j] == 0,
    ensures counted(h,Seq::empty(),limit),
{
    assert forall |i:nat| i<h.len() implies
        #[trigger] population(Seq::<Entry>::empty(),i,limit)==h[i as int] by {}
}

// A tombstone or out-of-window key changes no count. For an eligible
// live key, 'chosen' is the single slot supplied by growth::bucket.
proof fn tally_entry(before:Seq<usize>,after:Seq<usize>,src:Items,
                     entry:Entry,chosen:Option<usize>,limit:nat)
    requires
        counted(before,src,limit), chosen.is_some() ==> live(src)<usize::MAX,
        before.len()==after.len(),
        chosen.is_some() ==> chosen.unwrap()<before.len(),
        forall |i:nat| #![trigger window(i,limit)] i<before.len() ==> (
            (chosen.is_some() && chosen.unwrap()==i) <==>
            (entry.1.is_some() && window(i,limit)<=entry.0<window(i+1,limit))),
        forall |j:int| 0<=j<before.len() ==> #[trigger] after[j] == before[j]
            + if chosen.is_some() && chosen.unwrap()==j { 1int } else { 0int },
    ensures
        counted(after,src.push(entry),limit),
        chosen.is_some() ==> before[chosen.unwrap() as int] < usize::MAX,
{
    if chosen.is_some() {
        let k=chosen.unwrap() as nat;
        population_limit(src,k,limit);
        assert(population(src,k,limit)==before[k as int]);
    }
    assert(src.push(entry).drop_last()==src);
    assert(src.push(entry).last()==entry);
    assert forall |i:nat| i<after.len() implies
        #[trigger] population(src.push(entry),i,limit)==after[i as int] by {
        assert(population(src,i,limit)==before[i as int]);
        assert((chosen.is_some() && chosen.unwrap()==i) <==>
            (entry.1.is_some() && window(i,limit)<=entry.0<window(i+1,limit)));
    }
}

spec fn projected_slots(slots: Seq<Option<usize>>, entries: Items, width: nat, limit: nat)
    -> bool
{
    &&& slots.len() == entries.len()
    &&& forall |j:int| 0 <= j < entries.len() ==>
        (#[trigger] slots[j]).is_some() ==> slots[j].unwrap() < width
    &&& forall |j:int, bucket:nat| #![trigger slots[j], window(bucket, limit)]
        0 <= j < entries.len() && bucket < width ==>
            ((slots[j].is_some() && slots[j].unwrap() == bucket) <==>
                (entries[j].1.is_some()
                    && window(bucket, limit) <= entries[j].0 < window(bucket + 1, limit)))
}

spec fn tally_room(prior: Items, entries: Items) -> bool {
    forall |j:int| 0 <= j < entries.len() && (#[trigger] entries[j]).1.is_some() ==>
        live(prior + entries.take(j)) < usize::MAX
}

// Whole-batch tally over the projected decisions made while scanning the
// pending key and live sparse/array slots. The same checked write is used
// for every accepted offset; the caller supplies the offset-to-slot witness.
fn record_entries(
    counts: &mut [usize],
    slots: &[Option<usize>],
    Ghost(prior): Ghost<Items>,
    Ghost(entries): Ghost<Items>,
    Ghost(limit): Ghost<nat>,
)
    requires
        projected_slots(slots@, entries, old(counts)@.len(), limit),
        counted(old(counts)@, prior, limit),
        tally_room(prior, entries),
    ensures
        final(counts)@.len() == old(counts)@.len(),
        counted(final(counts)@, prior + entries, limit),
{
    let ghost width = counts@.len();
    let mut i = 0;
    proof {
        assert(prior + entries.take(0) =~= prior);
    }
    while i < slots.len()
        invariant
            i <= slots@.len(),
            counts@.len() == width,
            projected_slots(slots@, entries, width, limit),
            counted(counts@, prior + entries.take(i as int), limit),
            tally_room(prior, entries),
        decreases slots.len() - i,
    {
        let chosen = slots[i];
        let ghost before = counts@;
        let ghost source = prior + entries.take(i as int);
        if let Some(slot) = chosen {
            proof {
                let bucket = slot as nat;
                assert(chosen == slots@[i as int]);
                assert(window(bucket, limit) <= entries[i as int].0 < window(bucket + 1, limit)
                    && entries[i as int].1.is_some());
                assert(live(source) < usize::MAX);
                population_limit(source, bucket, limit);
                assert(population(source, bucket, limit) == before[slot as int]);
            }
            record_bucket(counts, slot);
        }
        proof {
            let entry = entries[i as int];
            assert forall |bucket:nat| #![trigger window(bucket, limit)] bucket < width implies
                ((chosen.is_some() && chosen.unwrap() == bucket) <==>
                    (entry.1.is_some()
                        && window(bucket, limit) <= entry.0 < window(bucket + 1, limit))) by {
                assert(chosen == slots@[i as int]);
            }
            tally_entry(before, counts@, source, entry, chosen, limit);
            assert(source.push(entry) =~= prior + entries.take(i as int + 1));
        }
        i += 1;
    }
    assert(entries.take(i as int) =~= entries);
}


proof fn population_concat(first: Items, second: Items, bucket: nat, limit: nat)
    ensures
        population(first + second, bucket, limit)
            == population(first, bucket, limit) + population(second, bucket, limit),
    decreases second.len(),
{
    if second.len() == 0 {
        assert(first + second =~= first);
    } else {
        assert((first + second).last() == second.last());
        assert((first + second).drop_last() =~= first + second.drop_last());
        population_concat(first, second.drop_last(), bucket, limit);
    }
}

// Production counts the pending key and sparse slots before the array.
// Physical migration drains array slots before sparse slots.
proof fn counts_in_drain_order(
    counts: Seq<usize>, pending: Key, sparse: Items, array: Items, limit: nat,
)
    requires counted(counts, (seq![(pending, Some(0))] + sparse) + array, limit),
    ensures counted(counts, (array + sparse).push((pending, Some(0))), limit),
{
    let pending_only = seq![(pending, Some(0int))];
    let drain = (array + sparse).push((pending, Some(0int)));
    assert(drain =~= array + sparse + pending_only);
    assert forall |bucket:nat| bucket < counts.len() implies
        #[trigger] population(drain, bucket, limit) == counts[bucket as int] by {
        population_concat(pending_only + sparse, array, bucket, limit);
        population_concat(pending_only, sparse, bucket, limit);
        population_concat(array + sparse, pending_only, bucket, limit);
        population_concat(array, sparse, bucket, limit);
        assert(population((pending_only + sparse) + array, bucket, limit)
            == counts[bucket as int]);
    }
}

fn has_bucket(counts: &[usize]) -> (out: bool)
    ensures out == exists |i:int| 0 <= i < counts@.len() && #[trigger] counts@[i] != 0,
{
    let mut i = 0;
    while i < counts.len()
        invariant
            i <= counts@.len(),
            forall |j:int| 0 <= j < i ==> #[trigger] counts@[j] == 0,
        decreases counts.len() - i,
    {
        if counts[i] != 0 {
            return true;
        }
        i += 1;
    }
    false
}

proof fn live_concat(first: Items, second: Items)
    ensures live(first + second) == live(first) + live(second),
    decreases second.len(),
{
    if second.len() == 0 {
        assert(first + second =~= first);
    } else {
        assert((first + second).last() == second.last());
        assert((first + second).drop_last() =~= first + second.drop_last());
        live_concat(first, second.drop_last());
    }
}

proof fn room_from_total(prior: Items, entries: Items)
    requires live(prior + entries) <= usize::MAX,
    ensures tally_room(prior, entries),
{
    assert forall |j:int| 0 <= j < entries.len() && (#[trigger] entries[j]).1.is_some() implies
        live(prior + entries.take(j)) < usize::MAX by {
        let prefix = entries.take(j);
        let rest = entries.skip(j + 1);
        let with_current = prefix.push(entries[j]);
        assert(entries =~= with_current + rest);
        assert(with_current.drop_last() =~= prefix);
        assert(with_current.last() == entries[j]);
        assert(live(with_current) == live(prefix) + 1);
        live_concat(with_current, rest);
        live_concat(prior, entries);
        live_concat(prior, prefix);
    }
}

// The returned pair is the array hint and the sparse entries needed before
// rounding. None represents the runtime path that retains the old capacity.
fn projected_selection(
    counts: &mut [usize],
    pending_and_sparse: &[Option<usize>],
    array_slots: &[Option<usize>],
    total: usize,
    Ghost(pending): Ghost<Key>,
    Ghost(sparse): Ghost<Items>,
    Ghost(array): Ghost<Items>,
    Ghost(limit): Ghost<nat>,
) -> (chosen: Option<(usize, usize)>)
    requires
        forall |i:int| 0 <= i < old(counts)@.len() ==> #[trigger] old(counts)@[i] == 0,
        projected_slots(pending_and_sparse@, seq![(pending, Some(0))] + sparse,
            old(counts)@.len(), limit),
        projected_slots(array_slots@, array, old(counts)@.len(), limit),
        live((array + sparse).push((pending, Some(0)))) == total,
        forall |i:nat| i < old(counts)@.len() ==> #[trigger] width(i) <= usize::MAX,
        forall |i:nat| i < old(counts)@.len() && #[trigger] width(i) > limit ==>
            window(i, limit) == limit,
    ensures
        final(counts)@.len() == old(counts)@.len(),
        chosen.is_none() ==> counted(final(counts)@, seq![(pending, Some(0))] + sparse, limit)
            && forall |i:int| 0 <= i < final(counts)@.len() ==> #[trigger] final(counts)@[i] == 0,
        chosen.is_some() ==> ({
            let all = (array + sparse).push((pending, Some(0)));
            let (capacity, sparse_needed) = chosen.unwrap();
            &&& total == live(array + sparse) + 1
            &&& histogram(final(counts)@, total)
            &&& corresponds(final(counts)@, all)
            &&& counted(final(counts)@, all, limit)
            &&& chosen.unwrap() == largest(final(counts)@, final(counts)@.len(), total)
            &&& forall |n:nat| n <= (array + sparse).len() ==>
                (#[trigger] drain((array + sparse).take(n as int), capacity as nat)).sparse.len()
                    <= sparse_needed
                    && drain((array + sparse).take(n as int), capacity as nat).array.len()
                        <= capacity
        }),
{
    let ghost first = seq![(pending, Some(0int))] + sparse;
    proof {
        empty_counts(counts@, limit);
        let pending_entry = (pending, Some(0int));
        let stored = array + sparse;
        let pending_last = stored.push(pending_entry);
        assert(pending_last =~= stored + seq![pending_entry]);
        live_concat(array, sparse);
        live_concat(stored, seq![pending_entry]);
        live_concat(seq![pending_entry], sparse);
        live_concat(first, array);
        assert(seq![pending_entry].drop_last() =~= Seq::<Entry>::empty());
        assert(seq![pending_entry].last() == pending_entry);
        reveal_with_fuel(live, 2);
        assert(live(seq![pending_entry]) == 1);
        assert(live(first + array) == total);
        assert(Seq::<Entry>::empty() + first =~= first);
        room_from_total(Seq::empty(), first);
        room_from_total(first, array);
    }
    record_entries(counts, pending_and_sparse, Ghost(Seq::empty()), Ghost(first), Ghost(limit));
    if !has_bucket(counts) {
        return None;
    }
    record_entries(counts, array_slots, Ghost(first), Ghost(array), Ghost(limit));
    proof {
        counts_in_drain_order(counts@, pending, sparse, array, limit);
        histogram_from_buckets(counts@, (array + sparse).push((pending, Some(0))), total, limit);
    }
    let chosen = growth::select_prefix(counts, total);
    proof {
        let stored = array + sparse;
        let with_pending = stored.push((pending, Some(0int)));
        assert(with_pending.drop_last() == stored);
        assert(with_pending.last() == (pending, Some(0int)));
        assert(live(with_pending) == live(stored) + 1);
        assert forall |n:nat| n <= (array + sparse).len() implies
            (#[trigger] drain((array + sparse).take(n as int), chosen.0 as nat)).sparse.len()
                <= chosen.1
                && drain((array + sparse).take(n as int), chosen.0 as nat).array.len()
                    <= chosen.0 by {
            selected_reservation(array + sparse, pending, counts@, total, chosen.1, n);
        }
    }
    Some(chosen)
}


spec fn index_slot(index: Map<Key, int>, key: Key) -> Option<int> {
    if index.dom().contains(key) { Some(index[key]) } else { None }
}

spec fn indexed_source(array: Items, sparse: Items, index: Map<Key, int>) -> bool {
    &&& enumerated(array)
    &&& forall |key:Key| (#[trigger] index.dom().contains(key)) ==>
        0 <= index[key] < sparse.len() && sparse[index[key]].0 == key
    &&& forall |i:int| 0 <= i < sparse.len() && (#[trigger] sparse[i]).1.is_some() ==>
        !(0 <= sparse[i].0 < array.len())
        && index.dom().contains(sparse[i].0) && index[sparse[i].0] == i
}

spec fn unique_positions(src: Items) -> bool {
    forall |i:int, j:int| #![trigger src[i], src[j]]
        0 <= i < j < src.len() && src[i].1.is_some() && src[j].1.is_some()
            ==> src[i].0 != src[j].0
}

proof fn live_position(src: Items, key: Key)
    ensures lookup(src, key).is_some() ==> exists |i:int| 0 <= i < src.len()
        && (#[trigger] src[i]).1.is_some() && src[i].0 == key,
    decreases src.len(),
{
    if src.len() > 0 {
        let last = src.len() - 1;
        let earlier = src.drop_last();
        assert(src.last() == src[last]);
        if src.last().1.is_none() || src.last().0 != key {
            live_position(earlier, key);
            if lookup(src, key).is_some() {
                let i = choose |i:int| 0 <= i < earlier.len()
                    && (#[trigger] earlier[i]).1.is_some() && earlier[i].0 == key;
                assert(src[i] == earlier[i]);
            }
        }
    }
}

proof fn distinct_from_positions(src: Items)
    requires unique_positions(src),
    ensures distinct_live(src),
    decreases src.len(),
{
    if src.len() > 0 {
        let prior = src.drop_last();
        let last = src.len() - 1;
        assert(src.last() == src[last]);
        assert forall |i:int, j:int| #![trigger prior[i], prior[j]]
            0 <= i < j < prior.len() && prior[i].1.is_some() && prior[j].1.is_some()
                implies prior[i].0 != prior[j].0 by {
            assert(src[i] == prior[i]);
            assert(src[j] == prior[j]);
        }
        distinct_from_positions(prior);
        let key = src[last].0;
        if src[last].1.is_some() && lookup(prior, key).is_some() {
            live_position(prior, key);
            let i = choose |i:int| 0 <= i < prior.len()
                && (#[trigger] prior[i]).1.is_some() && prior[i].0 == key;
            assert(src[i] == prior[i]);
            assert(src[i].0 != src[last].0);
        }
    }
}

proof fn indexed_source_distinct(array: Items, sparse: Items, index: Map<Key, int>)
    requires indexed_source(array, sparse, index),
    ensures distinct_live(array + sparse),
{
    let src = array + sparse;
    assert forall |i:int, j:int| #![trigger src[i], src[j]]
        0 <= i < j < src.len() && src[i].1.is_some() && src[j].1.is_some()
            implies src[i].0 != src[j].0 by {
        if j < array.len() {
            assert(src[i] == array[i] && src[j] == array[j]);
        } else if i < array.len() {
            assert(src[i] == array[i] && src[j] == sparse[j - array.len()]);
        } else {
            let u = i - array.len();
            let v = j - array.len();
            assert(src[i] == sparse[u] && src[j] == sparse[v]);
            assert(index[sparse[u].0] == u && index[sparse[v].0] == v);
        }
    }
    distinct_from_positions(src);
}

spec fn physical_array(layout: Layout) -> Items {
    Seq::new(layout.array.len(), |i:int| (i, layout.array[i]))
}

// The published layout itself can be used as the source of a later
// overwrite, retain, padding step, or migration.
proof fn migration_publishes_indexed_source(entries: Items, capacity: nat)
    requires distinct_live(entries),
    ensures ({
        let fresh = drain(entries, capacity);
        indexed_source(physical_array(fresh), fresh.sparse, fresh.index)
    }),
{
    let fresh = drain(entries, capacity);
    let array = physical_array(fresh);
    assert forall |i:int| 0 <= i < array.len() implies #[trigger] array[i].0 == i by {}
    assert forall |key:Key| (#[trigger] fresh.index.dom().contains(key)) implies
        0 <= fresh.index[key] < fresh.sparse.len() && fresh.sparse[fresh.index[key]].0 == key by {
        layout_refines(entries, capacity, key);
    }
    assert forall |i:int| 0 <= i < fresh.sparse.len() && (#[trigger] fresh.sparse[i]).1.is_some()
        implies !(0 <= fresh.sparse[i].0 < array.len())
            && fresh.index.dom().contains(fresh.sparse[i].0) && fresh.index[fresh.sparse[i].0] == i by {
        reverse_index(entries, capacity, i);
        layout_refines(entries, capacity, fresh.sparse[i].0);
    }
}

spec fn published_value(layout: Layout, key: Key) -> Option<int> {
    if 0 <= key < layout.array.len() { layout.array[key] } else { indexed(layout, key) }
}

proof fn indexed_source_lookup(
    array: Items, sparse: Items, index: Map<Key, int>, capacity: nat, key: Key,
)
    requires indexed_source(array, sparse, index),
    ensures published_value(drain(array + sparse, capacity), key)
        == stored(array, sparse, index_slot(index, key), key),
{
    let slot = index_slot(index, key);
    assert forall |i:int| 0 <= i < sparse.len() && (#[trigger] sparse[i]).0 == key
        && sparse[i].1.is_some() implies slot == Some(i) by {
        assert(index.dom().contains(sparse[i].0));
    }
    if 0 <= key < array.len() {
        sparse_lookup_from_slot(sparse, slot, key);
        if slot.is_some() {
            let i = slot.unwrap();
            assert(sparse[i].0 == key);
            assert(sparse[i].1.is_some() ==> !(0 <= sparse[i].0 < array.len()));
            assert(sparse[i].1.is_none());
        }
    }
    stored_after_migration(array, sparse, slot, key, capacity);
}

spec fn room_for_layout(layout: Layout, array_room: nat, slot_room: nat, index_room: nat) -> bool {
    &&& layout.array.len() <= array_room
    &&& layout.sparse.len() <= slot_room
    &&& layout.sparse.len() <= index_room
}

// Production either takes the prefix selected by the histogram or keeps
// the old array capacity. Rounding and a successful reservation can
// increase the room available to the drain, independently for each buffer.
proof fn reserved_indexed_migration(
    array: Items, sparse: Items, index: Map<Key, int>, pending: Key,
    choice: Option<(usize, usize)>, counts: Seq<usize>, total: usize,
    capacity: nat, retained_capacity: nat, holes: nat, sparse_hint: nat,
    array_room: nat, slot_room: nat, index_room: nat,
)
    requires
        indexed_source(array, sparse, index),
        choice.is_some() ==> ({
            &&& histogram(counts, total)
            &&& corresponds(counts, (array + sparse).push((pending, Some(0))))
            &&& total == live(array + sparse) + 1
            &&& choice.unwrap() == largest(counts, counts.len(), total)
            &&& capacity == choice.unwrap().0
            &&& capacity <= array_room
            &&& choice.unwrap().1 <= sparse_hint
        }),
        choice.is_none() ==> ({
            &&& capacity == retained_capacity
            &&& array.len() <= capacity <= array_room
            &&& live(sparse) + holes == sparse.len()
            &&& sparse_hint + holes >= sparse.len() + 1
        }),
        sparse_hint <= slot_room,
        sparse_hint <= index_room,
    ensures ({
        let old = array + sparse;
        let fresh = drain(old, capacity);
        &&& indexed_source(physical_array(fresh), fresh.sparse, fresh.index)
        &&& fresh.live == live(old)
        &&& forall |prefix:nat| prefix <= old.len() ==>
            #[trigger] room_for_layout(drain(old.take(prefix as int), capacity),
                array_room, slot_room, index_room)
        &&& forall |prefix:nat| prefix < old.len()
            && old[prefix as int].1.is_some() && !dense(old[prefix as int].0, capacity) ==>
            #[trigger] vacant_sparse_slot(drain(old.take(prefix as int), capacity),
                slot_room, index_room)
        &&& forall |key:Key| #[trigger] published_value(fresh, key)
            == stored(array, sparse, index_slot(index, key), key)
        &&& forall |i:int| 0 <= i < fresh.sparse.len() ==>
            (#[trigger] fresh.sparse[i]).1.is_some()
                && fresh.index.dom().contains(fresh.sparse[i].0)
                && fresh.index[fresh.sparse[i].0] == i
    }),
{
    let old = array + sparse;
    let fresh = drain(old, capacity);
    table_read_after_drain(old, capacity, pending);
    indexed_source_distinct(array, sparse, index);
    migration_publishes_indexed_source(old, capacity);
    assert forall |prefix:nat| prefix <= old.len() implies
        #[trigger] room_for_layout(drain(old.take(prefix as int), capacity),
            array_room, slot_room, index_room) by {
        if choice.is_some() {
            selected_reservation(old, pending, counts, total, choice.unwrap().1, prefix);
        } else {
            retained_reservation(array, sparse, capacity, holes, sparse_hint,
                array_room, slot_room, index_room, prefix);
        }
    }
    assert forall |prefix:nat| prefix < old.len()
        && old[prefix as int].1.is_some() && !dense(old[prefix as int].0, capacity) implies
        #[trigger] vacant_sparse_slot(drain(old.take(prefix as int), capacity),
            slot_room, index_room) by {
        assert(room_for_layout(drain(old.take(prefix as int + 1), capacity),
            array_room, slot_room, index_room));
        before_sparse_insert(old, capacity, prefix, slot_room, index_room);
    }
    assert forall |key:Key| #[trigger] published_value(fresh, key)
        == stored(array, sparse, index_slot(index, key), key) by {
        indexed_source_lookup(array, sparse, index, capacity, key);
    }
    assert forall |i:int| 0 <= i < fresh.sparse.len() implies
        (#[trigger] fresh.sparse[i]).1.is_some()
            && fresh.index.dom().contains(fresh.sparse[i].0)
            && fresh.index[fresh.sparse[i].0] == i by {
        reverse_index(old, capacity, i);
    }
}


// Writes into existing slots do not change either their identity or
// the position cached in the index. An in-array key can have a sparse
// tombstone, but reviving it must instead use the array path.
proof fn indexed_sparse_update(
    array: Items, sparse: Items, index: Map<Key, int>, slot: int, value: Option<int>,
)
    requires
        indexed_source(array, sparse, index),
        0 <= slot < sparse.len(),
        value.is_some() ==> (
            !(0 <= sparse[slot].0 < array.len())
            && index.dom().contains(sparse[slot].0) && index[sparse[slot].0] == slot
        ),
    ensures indexed_source(array, sparse.update(slot, (sparse[slot].0, value)), index),
{
    let next = sparse.update(slot, (sparse[slot].0, value));
    assert forall |key:Key| (#[trigger] index.dom().contains(key)) implies
        0 <= index[key] < next.len() && next[index[key]].0 == key by {
        assert(next[index[key]].0 == sparse[index[key]].0);
    }
    assert forall |i:int| 0 <= i < next.len() && (#[trigger] next[i]).1.is_some() implies
        !(0 <= next[i].0 < array.len())
        && index.dom().contains(next[i].0) && index[next[i].0] == i by {
        if i != slot { assert(next[i] == sparse[i]); }
    }
}

proof fn indexed_array_update(
    array: Items, sparse: Items, index: Map<Key, int>, offset: int, value: Option<int>,
)
    requires indexed_source(array, sparse, index), 0 <= offset < array.len(),
    ensures indexed_source(array.update(offset, (offset, value)), sparse, index),
{
    let next = array.update(offset, (offset, value));
    assert forall |i:int| 0 <= i < next.len() implies #[trigger] next[i].0 == i by {
        if i != offset { assert(next[i] == array[i]); }
    }
}

proof fn indexed_sparse_append(
    array: Items, sparse: Items, index: Map<Key, int>, key: Key, value: int,
)
    requires
        indexed_source(array, sparse, index),
        !index.dom().contains(key), !(0 <= key < array.len()),
    ensures indexed_source(array, sparse.push((key, Some(value))),
        index.insert(key, sparse.len() as int)),
{
    let next = sparse.push((key, Some(value)));
    let new_index = index.insert(key, sparse.len() as int);
    assert forall |k:Key| (#[trigger] new_index.dom().contains(k)) implies
        0 <= new_index[k] < next.len() && next[new_index[k]].0 == k by {
        if k != key { assert(next[new_index[k]] == sparse[index[k]]); }
    }
    assert forall |i:int| 0 <= i < next.len() && (#[trigger] next[i]).1.is_some() implies
        !(0 <= next[i].0 < array.len())
        && new_index.dom().contains(next[i].0) && new_index[next[i].0] == i by {
        if i < sparse.len() {
            assert(next[i] == sparse[i]);
            assert(index.dom().contains(sparse[i].0));
            assert(sparse[i].0 != key);
        }
    }
}

// A dense append first clears the matching sparse value, preserving
// the tombstone and its cursor. This also models one pad_array step.
proof fn indexed_promote(
    array: Items, sparse: Items, index: Map<Key, int>, value: Option<int>,
)
    requires indexed_source(array, sparse, index),
    ensures ({
        let key = array.len() as int;
        let next_sparse = if index.dom().contains(key) {
            sparse.update(index[key], (key, None))
        } else {
            sparse
        };
        indexed_source(array.push((key, value)), next_sparse, index)
    }),
{
    let key = array.len() as int;
    let next_array = array.push((key, value));
    let next_sparse = if index.dom().contains(key) {
        let slot = index[key];
        indexed_sparse_update(array, sparse, index, slot, None);
        sparse.update(slot, (key, None))
    } else {
        sparse
    };
    assert(indexed_source(array, next_sparse, index));
    assert forall |i:int| 0 <= i < next_array.len() implies #[trigger] next_array[i].0 == i by {
        if i < array.len() { assert(next_array[i] == array[i]); }
    }
    assert forall |i:int| 0 <= i < next_sparse.len() && (#[trigger] next_sparse[i]).1.is_some()
        implies !(0 <= next_sparse[i].0 < next_array.len())
        && index.dom().contains(next_sparse[i].0) && index[next_sparse[i].0] == i by {
        if next_sparse[i].0 == key {
            assert(index.dom().contains(key) && index[key] == i);
            assert(next_sparse[i].1.is_none());
        }
    }
}


// Compaction filters tombstones and re-enumerates the surviving entries.
// A zero-width drain performs that same sparse-only layout transition.
proof fn indexed_compact(array: Items, sparse: Items, index: Map<Key, int>)
    requires indexed_source(array, sparse, index),
    ensures indexed_source(array, drain(sparse, 0).sparse, drain(sparse, 0).index),
{
    let compacted = drain(sparse, 0);
    assert(indexed_source(Seq::empty(), sparse, index));
    indexed_source_distinct(Seq::empty(), sparse, index);
    assert(Seq::<Entry>::empty() + sparse =~= sparse);
    assert forall |key:Key| (#[trigger] compacted.index.dom().contains(key)) implies
        0 <= compacted.index[key] < compacted.sparse.len()
            && compacted.sparse[compacted.index[key]].0 == key by {
        layout_refines(sparse, 0, key);
    }
    assert forall |i:int| 0 <= i < compacted.sparse.len()
        && (#[trigger] compacted.sparse[i]).1.is_some() implies
        !(0 <= compacted.sparse[i].0 < array.len())
        && compacted.index.dom().contains(compacted.sparse[i].0)
        && compacted.index[compacted.sparse[i].0] == i by {
        reverse_index(sparse, 0, i);
        let key = compacted.sparse[i].0;
        live_position(sparse, key);
        let source = choose |j:int| 0 <= j < sparse.len()
            && (#[trigger] sparse[j]).1.is_some() && sparse[j].0 == key;
        assert(!(0 <= sparse[source].0 < array.len()));
    }
}


spec fn pad_indexed(
    array: Items, sparse: Items, index: Map<Key, int>, steps: nat,
) -> (Items, Items)
    decreases steps,
{
    if steps == 0 {
        (array, sparse)
    } else {
        let (before_array, before_sparse) = pad_indexed(array, sparse, index, (steps - 1) as nat);
        let key = before_array.len() as int;
        let slot = index_slot(index, key);
        let value = if slot.is_some() { before_sparse[slot.unwrap()].1 } else { None };
        let after_sparse = if slot.is_some() {
            before_sparse.update(slot.unwrap(), (key, None))
        } else {
            before_sparse
        };
        (before_array.push((key, value)), after_sparse)
    }
}

proof fn indexed_pad_array(array: Items, sparse: Items, index: Map<Key, int>, steps: nat)
    requires indexed_source(array, sparse, index),
    ensures ({
        let (after_array, after_sparse) = pad_indexed(array, sparse, index, steps);
        &&& indexed_source(after_array, after_sparse, index)
        &&& after_array.len() == array.len() + steps
        &&& after_sparse.len() == sparse.len()
    }),
    decreases steps,
{
    if steps > 0 {
        let prior = (steps - 1) as nat;
        indexed_pad_array(array, sparse, index, prior);
        let (before_array, before_sparse) = pad_indexed(array, sparse, index, prior);
        let key = before_array.len() as int;
        let slot = index_slot(index, key);
        let value = if slot.is_some() { before_sparse[slot.unwrap()].1 } else { None };
        indexed_promote(before_array, before_sparse, index, value);
    }
}


spec fn unique_keys(entries: Items) -> bool {
    forall |i:int, j:int| #![trigger entries[i], entries[j]]
        0 <= i < j < entries.len() ==> entries[i].0 != entries[j].0
}

spec fn enumerate_index(entries: Items) -> Map<Key, int>
    decreases entries.len(),
{
    if entries.len() == 0 {
        Map::empty()
    } else {
        enumerate_index(entries.drop_last()).insert(entries.last().0, entries.len() - 1)
    }
}

proof fn bootstrap_index(entries: Items)
    requires unique_keys(entries),
    ensures ({
        let index = enumerate_index(entries);
        &&& forall |key:Key| (#[trigger] index.dom().contains(key)) ==>
            0 <= index[key] < entries.len() && entries[index[key]].0 == key
        &&& forall |i:int| 0 <= i < entries.len() ==>
            index.dom().contains((#[trigger] entries[i]).0) && index[entries[i].0] == i
    }),
    decreases entries.len(),
{
    if entries.len() > 0 {
        let prior = entries.drop_last();
        let last = entries.len() - 1;
        let key = entries[last].0;
        let old_index = enumerate_index(prior);
        let index = enumerate_index(entries);
        assert(entries.last() == entries[last]);
        assert forall |i:int, j:int| #![trigger prior[i], prior[j]]
            0 <= i < j < prior.len() implies prior[i].0 != prior[j].0 by {
            assert(prior[i] == entries[i] && prior[j] == entries[j]);
        }
        bootstrap_index(prior);
        assert forall |k:Key| (#[trigger] index.dom().contains(k)) implies
            0 <= index[k] < entries.len() && entries[index[k]].0 == k by {
            if k != key {
                assert(old_index.dom().contains(k));
                assert(entries[index[k]] == prior[old_index[k]]);
            }
        }
        assert forall |i:int| 0 <= i < entries.len() implies
            index.dom().contains((#[trigger] entries[i]).0) && index[entries[i].0] == i by {
            if i < last {
                assert(prior[i] == entries[i] && entries[i].0 != key);
            }
        }
    }
}

proof fn ensure_bootstrap_index(array: Items, sparse: Items)
    requires
        enumerated(array),
        unique_keys(sparse),
        forall |i:int| 0 <= i < sparse.len() && (#[trigger] sparse[i]).1.is_some() ==>
            !(0 <= sparse[i].0 < array.len()),
    ensures indexed_source(array, sparse, enumerate_index(sparse)),
{
    bootstrap_index(sparse);
}

// Retain decisions preserve all keys and only clear rejected values.
// Each callback decision describes the original entry at that position.
spec fn filter_prefix(entries: Items, keep: Seq<bool>, n: nat) -> Items
    decreases n,
{
    if n == 0 {
        entries
    } else if keep[n - 1] {
        filter_prefix(entries, keep, (n - 1) as nat)
    } else {
        filter_prefix(entries, keep, (n - 1) as nat)
            .update(n - 1, (entries[n - 1].0, None))
    }
}

proof fn filter_step(entries: Items, keep: Seq<bool>, n: nat)
    requires n <= entries.len(), n <= keep.len(),
    ensures ({
        let filtered = filter_prefix(entries, keep, n);
        &&& filtered.len() == entries.len()
        &&& forall |i:int| 0 <= i < entries.len() ==> (
            (#[trigger] filtered[i]).0 == entries[i].0
            && filtered[i].1 == if i < n && !keep[i] { None } else { entries[i].1 }
        )
    }),
    decreases n,
{
    if n > 0 {
        filter_step(entries, keep, (n - 1) as nat);
        let prior = filter_prefix(entries, keep, (n - 1) as nat);
        let next = filter_prefix(entries, keep, n);
        assert forall |i:int| 0 <= i < entries.len() implies (
            (#[trigger] next[i]).0 == entries[i].0
            && next[i].1 == if i < n && !keep[i] { None } else { entries[i].1 }
        ) by {
            if i != n - 1 || keep[n - 1] { assert(next[i] == prior[i]); }
        }
    }
}

proof fn indexed_retain(
    array: Items, sparse: Items, index: Map<Key, int>,
    keep_array: Seq<bool>, keep_sparse: Seq<bool>,
)
    requires
        indexed_source(array, sparse, index),
        keep_array.len() == array.len(), keep_sparse.len() == sparse.len(),
    ensures indexed_source(
        filter_prefix(array, keep_array, array.len()),
        filter_prefix(sparse, keep_sparse, sparse.len()),
        index,
    ),
{
    filter_step(array, keep_array, array.len());
    filter_step(sparse, keep_sparse, sparse.len());
    let after_array = filter_prefix(array, keep_array, array.len());
    let after_sparse = filter_prefix(sparse, keep_sparse, sparse.len());
    assert forall |i:int| 0 <= i < after_array.len() implies #[trigger] after_array[i].0 == i by {
        assert(after_array[i].0 == array[i].0);
    }
    assert forall |key:Key| (#[trigger] index.dom().contains(key)) implies
        0 <= index[key] < after_sparse.len() && after_sparse[index[key]].0 == key by {
        assert(after_sparse[index[key]].0 == sparse[index[key]].0);
    }
    assert forall |i:int|
        0 <= i < after_sparse.len() && (#[trigger] after_sparse[i]).1.is_some() implies
            !(0 <= after_sparse[i].0 < after_array.len())
            && index.dom().contains(after_sparse[i].0) && index[after_sparse[i].0] == i by {
        assert(after_sparse[i] == sparse[i]);
    }
}


proof fn drain_index_size(entries: Items, capacity: nat)
    requires distinct_live(entries),
    ensures ({
        let layout = drain(entries, capacity);
        layout.index.dom().len() == layout.sparse.len()
    }),
    decreases entries.len(),
{
    if entries.len() > 0 {
        let prior = entries.drop_last();
        let before = drain(prior, capacity);
        let (key, value) = entries.last();
        drain_index_size(prior, capacity);
        if value.is_some() && !dense(key, capacity) {
            if before.index.dom().contains(key) {
                layout_refines(prior, capacity, key);
                reverse_index(prior, capacity, before.index[key]);
                assert(before.sparse[before.index[key]].0 == key);
                assert(lookup(prior, key).is_some());
            }
            assert(!before.index.dom().contains(key));
            let after = drain(entries, capacity);
            assert(after.index.dom() =~= before.index.dom().insert(key));
            assert(after.index.dom().len() == before.index.dom().len() + 1);
        }
    }
}

proof fn distinct_prefix(entries: Items, n: nat)
    requires distinct_live(entries), n <= entries.len(),
    ensures distinct_live(entries.take(n as int)),
    decreases entries.len(),
{
    if n < entries.len() {
        let prior = entries.drop_last();
        distinct_prefix(prior, n);
        assert(prior.take(n as int) =~= entries.take(n as int));
    } else {
        assert(entries.take(n as int) =~= entries);
    }
}

spec fn vacant_sparse_slot(layout: Layout, slot_room: nat, index_room: nat) -> bool {
    &&& layout.sparse.len() < slot_room
    &&& layout.index.dom().len() == layout.sparse.len()
    &&& layout.index.dom().len() < index_room
}

// If the next item is a sparse insertion, both the vector and its index
// have one free position before moving it. Array-routed entries and
// tombstones do not consume sparse capacity.
proof fn before_sparse_insert(
    entries: Items, capacity: nat, prefix: nat, slot_room: nat, index_room: nat,
)
    requires
        distinct_live(entries),
        prefix < entries.len(),
        entries[prefix as int].1.is_some(),
        !dense(entries[prefix as int].0, capacity),
        drain(entries.take(prefix as int + 1), capacity).sparse.len() <= slot_room,
        drain(entries.take(prefix as int + 1), capacity).sparse.len() <= index_room,
    ensures vacant_sparse_slot(drain(entries.take(prefix as int), capacity), slot_room, index_room),
{
    let prior = entries.take(prefix as int);
    let next = entries.take(prefix as int + 1);
    assert(next.drop_last() =~= prior);
    assert(next.last() == entries[prefix as int]);
    assert(drain(next, capacity).sparse.len() == drain(prior, capacity).sparse.len() + 1);
    distinct_prefix(entries, prefix);
    drain_index_size(prior, capacity);
}


// The model preserves the runtime key's variant and payload. Byte slices
// represent the contents of either borrowed or shared ByteKey storage.
enum NormalizedKey {
    Bool(bool),
    Int(i64),
    Float(u64),
    Bytes(Seq<u8>),
    Table(usize),
    Userdata(usize),
    Function(usize),
    Thread(usize),
    Native(Seq<u8>),
    UpvalueId(u64),
}

type KeyRows = Seq<(NormalizedKey, Option<int>)>;

spec fn array_key_offset(key: NormalizedKey) -> Option<usize> {
    match key {
        NormalizedKey::Int(n) if 1 <= n <= usize::MAX => Some((n - 1) as usize),
        _ => None,
    }
}

// A finite set of observed keys supplies identities for the opaque
// namespace. Equal keys share the same choice, distinct keys cannot
// select the same slot, and every opaque identity is negative.
spec fn key_supported(key: NormalizedKey, opaque: Seq<NormalizedKey>) -> bool {
    array_key_offset(key).is_some()
        || exists |i:int| 0 <= i < opaque.len() && #[trigger] opaque[i] == key
}

spec fn migration_key(key: NormalizedKey, opaque: Seq<NormalizedKey>) -> Key {
    match array_key_offset(key) {
        Some(offset) => offset as int,
        None => -1 - (choose |i:int| 0 <= i < opaque.len() && #[trigger] opaque[i] == key),
    }
}

proof fn key_projection(left: NormalizedKey, right: NormalizedKey, opaque: Seq<NormalizedKey>)
    requires key_supported(left, opaque), key_supported(right, opaque),
    ensures
        (migration_key(left, opaque) == migration_key(right, opaque)) <==> left == right,
        0 <= migration_key(left, opaque) <==> array_key_offset(left).is_some(),
{
    if array_key_offset(left).is_none() {
        let i = choose |i:int| 0 <= i < opaque.len() && #[trigger] opaque[i] == left;
        assert(opaque[i] == left);
    }
    if array_key_offset(right).is_none() {
        let j = choose |j:int| 0 <= j < opaque.len() && #[trigger] opaque[j] == right;
        assert(opaque[j] == right);
    }
}

proof fn projected_array_key(i: usize, opaque: Seq<NormalizedKey>, capacity: nat)
    requires i < i64::MAX, i < usize::MAX,
    ensures
        array_key_offset(NormalizedKey::Int((i + 1) as i64)) == Some(i),
        migration_key(NormalizedKey::Int((i + 1) as i64), opaque) == i,
        dense(migration_key(NormalizedKey::Int((i + 1) as i64), opaque), capacity) <==>
            i < capacity,
{}

spec fn supported_rows(rows: KeyRows, opaque: Seq<NormalizedKey>) -> bool {
    forall |i:int| 0 <= i < rows.len() ==> key_supported((#[trigger] rows[i]).0, opaque)
}

spec fn project_key_rows(rows: KeyRows, opaque: Seq<NormalizedKey>) -> Items {
    Seq::new(rows.len(), |i:int| (migration_key(rows[i].0, opaque), rows[i].1))
}

spec fn project_key_index(
    rows: KeyRows, index: Map<NormalizedKey, int>, opaque: Seq<NormalizedKey>,
) -> Map<Key, int>
    decreases rows.len(),
{
    if rows.len() == 0 {
        Map::empty()
    } else {
        let previous = project_key_index(rows.drop_last(), index, opaque);
        let last = rows.len() - 1;
        let key = rows.last().0;
        if index.dom().contains(key) && index[key] == last {
            previous.insert(migration_key(key, opaque), last)
        } else {
            previous
        }
    }
}

proof fn projected_key_index_sound(
    rows: KeyRows, index: Map<NormalizedKey, int>, opaque: Seq<NormalizedKey>, key: Key,
)
    ensures ({
        let projected = project_key_index(rows, index, opaque);
        projected.dom().contains(key) ==> 0 <= projected[key] < rows.len()
            && migration_key(rows[projected[key]].0, opaque) == key
            && index.dom().contains(rows[projected[key]].0)
            && index[rows[projected[key]].0] == projected[key]
    }),
    decreases rows.len(),
{
    if rows.len() > 0 {
        let last = rows.len() - 1;
        let prior = rows.drop_last();
        let row = rows.last();
        let previous = project_key_index(prior, index, opaque);
        assert(row == rows[last]);
        projected_key_index_sound(prior, index, opaque, key);
        if previous.dom().contains(key) {
            assert(rows[previous[key]] == prior[previous[key]]);
        }
    }
}

proof fn projected_key_index_complete(
    rows: KeyRows, index: Map<NormalizedKey, int>, opaque: Seq<NormalizedKey>, slot: int,
)
    requires
        supported_rows(rows, opaque),
        0 <= slot < rows.len(),
        index.dom().contains(rows[slot].0), index[rows[slot].0] == slot,
    ensures ({
        let projected = project_key_index(rows, index, opaque);
        let key = migration_key(rows[slot].0, opaque);
        projected.dom().contains(key) && projected[key] == slot
    }),
    decreases rows.len(),
{
    let last = rows.len() - 1;
    let prior = rows.drop_last();
    assert(rows.last() == rows[last]);
    if slot < last {
        assert(prior[slot] == rows[slot]);
        assert forall |i:int| 0 <= i < prior.len() implies
            key_supported((#[trigger] prior[i]).0, opaque) by {
            assert(prior[i] == rows[i]);
        }
        projected_key_index_complete(prior, index, opaque, slot);
        let current = rows[last].0;
        if index.dom().contains(current) && index[current] == last {
            assert(current != rows[slot].0);
            key_projection(current, rows[slot].0, opaque);
        }
    }
}

spec fn runtime_indexed_source(
    array: Seq<Option<int>>, sparse: KeyRows, index: Map<NormalizedKey, int>,
) -> bool {
    &&& forall |key:NormalizedKey| (#[trigger] index.dom().contains(key)) ==>
        0 <= index[key] < sparse.len() && sparse[index[key]].0 == key
    &&& forall |i:int| 0 <= i < sparse.len() && (#[trigger] sparse[i]).1.is_some() ==>
        !(array_key_offset(sparse[i].0).is_some() && array_key_offset(sparse[i].0).unwrap() < array.len())
        && index.dom().contains(sparse[i].0) && index[sparse[i].0] == i
}

// Convert the concrete array's implicit integer keys and the normalized
// sparse index to the invariant consumed by the migration theorem.
proof fn project_indexed_source(
    array: Seq<Option<int>>, sparse: KeyRows, index: Map<NormalizedKey, int>,
    opaque: Seq<NormalizedKey>,
)
    requires runtime_indexed_source(array, sparse, index), supported_rows(sparse, opaque),
    ensures indexed_source(
        Seq::new(array.len(), |i:int| (i, array[i])),
        project_key_rows(sparse, opaque),
        project_key_index(sparse, index, opaque),
    ),
{
    let a = Seq::new(array.len(), |i:int| (i, array[i]));
    let s = project_key_rows(sparse, opaque);
    let slots = project_key_index(sparse, index, opaque);
    assert forall |i:int| 0 <= i < a.len() implies (#[trigger] a[i]).0 == i by {}
    assert forall |key:Key| (#[trigger] slots.dom().contains(key)) implies
        0 <= slots[key] < s.len() && s[slots[key]].0 == key by {
        projected_key_index_sound(sparse, index, opaque, key);
    }
    assert forall |i:int| 0 <= i < s.len() && (#[trigger] s[i]).1.is_some() implies
        !(0 <= s[i].0 < a.len()) && slots.dom().contains(s[i].0) && slots[s[i].0] == i by {
        let key = sparse[i].0;
        key_projection(key, key, opaque);
        assert(sparse[i].1 == s[i].1);
        assert(index.dom().contains(key) && index[key] == i);
        projected_key_index_complete(sparse, index, opaque, i);
    }
}


proof fn normalized_index_lookup(
    rows: KeyRows, index: Map<NormalizedKey, int>, opaque: Seq<NormalizedKey>,
    key: NormalizedKey,
)
    requires
        supported_rows(rows, opaque), key_supported(key, opaque),
        index.dom().contains(key) ==> 0 <= index[key] < rows.len() && rows[index[key]].0 == key,
    ensures index_slot(project_key_index(rows, index, opaque), migration_key(key, opaque))
        == if index.dom().contains(key) { Some(index[key]) } else { None },
{
    let encoded = migration_key(key, opaque);
    let projected = project_key_index(rows, index, opaque);
    if index.dom().contains(key) {
        projected_key_index_complete(rows, index, opaque, index[key]);
    }
    if projected.dom().contains(encoded) {
        projected_key_index_sound(rows, index, opaque, encoded);
        let slot = projected[encoded];
        key_projection(rows[slot].0, key, opaque);
        assert(rows[slot].0 == key);
    }
}

spec fn runtime_stored_value(
    array: Seq<Option<int>>, sparse: KeyRows, index: Map<NormalizedKey, int>, key: NormalizedKey,
) -> Option<int> {
    match array_key_offset(key) {
        Some(offset) if offset < array.len() => array[offset as int],
        _ if index.dom().contains(key) => sparse[index[key]].1,
        _ => None,
    }
}

proof fn normalized_key_survives_migration(
    array: Seq<Option<int>>, sparse: KeyRows, index: Map<NormalizedKey, int>,
    opaque: Seq<NormalizedKey>, key: NormalizedKey, capacity: nat,
)
    requires
        runtime_indexed_source(array, sparse, index),
        supported_rows(sparse, opaque), key_supported(key, opaque),
    ensures published_value(
        drain(Seq::new(array.len(), |i:int| (i, array[i])) + project_key_rows(sparse, opaque),
            capacity),
        migration_key(key, opaque),
    ) == runtime_stored_value(array, sparse, index, key),
{
    let a = Seq::new(array.len(), |i:int| (i, array[i]));
    let s = project_key_rows(sparse, opaque);
    let slots = project_key_index(sparse, index, opaque);
    let encoded = migration_key(key, opaque);
    project_indexed_source(array, sparse, index, opaque);
    normalized_index_lookup(sparse, index, opaque, key);
    key_projection(key, key, opaque);
    indexed_source_lookup(a, s, slots, capacity, encoded);
    if 0 <= encoded < a.len() {
        assert(a[encoded].1 == array[encoded]);
    } else if index.dom().contains(key) {
        assert(s[index[key]].1 == sparse[index[key]].1);
    }
}


// No separate key inventory is required for one lookup. Use the sparse
// snapshot plus the query as the finite universe of opaque identities.
spec fn observed_keys(rows: KeyRows, query: NormalizedKey) -> Seq<NormalizedKey> {
    Seq::new(rows.len(), |i:int| rows[i].0).push(query)
}

proof fn migrated_normalized_lookup(
    array: Seq<Option<int>>, sparse: KeyRows, index: Map<NormalizedKey, int>,
    key: NormalizedKey, capacity: nat,
)
    requires runtime_indexed_source(array, sparse, index),
    ensures ({
        let universe = observed_keys(sparse, key);
        published_value(
            drain(Seq::new(array.len(), |i:int| (i, array[i])) + project_key_rows(sparse, universe),
                capacity),
            migration_key(key, universe),
        ) == runtime_stored_value(array, sparse, index, key)
    }),
{
    let universe = observed_keys(sparse, key);
    assert(universe[sparse.len() as int] == key);
    assert(key_supported(key, universe));
    assert forall |i:int| 0 <= i < sparse.len() implies
        key_supported((#[trigger] sparse[i]).0, universe) by {
        assert(universe[i] == sparse[i].0);
    }
    normalized_key_survives_migration(array, sparse, index, universe, key, capacity);
}


// Kani checks these classification inputs against the raw IEEE bits,
// and checks Table::offset on the actual key returned by Key::new.
spec fn float_key(bits: u64, nan: bool, exact_integer: Option<i64>) -> Option<NormalizedKey> {
    if nan {
        None
    } else if exact_integer.is_some() {
        Some(NormalizedKey::Int(exact_integer.unwrap()))
    } else {
        Some(NormalizedKey::Float(bits))
    }
}

spec fn numerical_offset(exact_integer: Option<i64>) -> Option<usize> {
    if exact_integer.is_some() && 1 <= exact_integer.unwrap() <= usize::MAX {
        Some((exact_integer.unwrap() - 1) as usize)
    } else {
        None
    }
}

proof fn numeric_key_offset(bits: u64, nan: bool, exact_integer: Option<i64>, integer: i64)
    requires nan ==> exact_integer.is_none(),
    ensures
        array_key_offset(NormalizedKey::Int(integer)) == numerical_offset(Some(integer)),
        float_key(bits, nan, exact_integer).is_some() == !nan,
        (if let Some(key) = float_key(bits, nan, exact_integer) {
            array_key_offset(key)
        } else {
            None
        }) == numerical_offset(exact_integer),
{}

proof fn migrated_binary64_lookup(
    array: Seq<Option<int>>, sparse: KeyRows, index: Map<NormalizedKey, int>,
    bits: u64, nan: bool, exact_integer: Option<i64>, capacity: nat,
)
    requires runtime_indexed_source(array, sparse, index), nan ==> exact_integer.is_none(),
    ensures ({
        let key = float_key(bits, nan, exact_integer);
        &&& key.is_none() == nan
        &&& key.is_some() ==> ({
            let key = key.unwrap();
            let universe = observed_keys(sparse, key);
            let encoded = migration_key(key, universe);
            let fresh = drain(
                Seq::new(array.len(), |i:int| (i, array[i])) + project_key_rows(sparse, universe),
                capacity);
            &&& published_value(fresh, encoded) == runtime_stored_value(array, sparse, index, key)
            &&& numerical_offset(exact_integer).is_some() ==> encoded == numerical_offset(exact_integer).unwrap()
            &&& numerical_offset(exact_integer).is_none() ==> encoded < 0
        })
    }),
{
    numeric_key_offset(bits, nan, exact_integer, 0);
    if let Some(key) = float_key(bits, nan, exact_integer) {
        let universe = observed_keys(sparse, key);
        assert(universe[sparse.len() as int] == key);
        assert(key_supported(key, universe));
        migrated_normalized_lookup(array, sparse, index, key, capacity);
        key_projection(key, key, universe);
    }
}

}
