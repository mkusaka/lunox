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
        counted(before,src,limit), live(src)<usize::MAX,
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
}
