//! LP64 guest costs. Inputs describe guest slots, not Rust arena bytes.
use vstd::prelude::*;

verus! {
spec fn closure_cost(c:bool, n:usize) -> int {
    if c && n == 0 { 0 }
    else if c { 16 * (n + 2) }
    else { 8 * (n + 4) }
}

spec fn string_cost(n:usize) -> int {
    let header = if n <= 40 { 24int } else { 32int };
    header + n + 1
}

    fn closure_bytes(c_function: bool, slots: usize) -> (out: u128)
        requires slots <= u64::MAX,
        ensures out == closure_cost(c_function,slots),
    {
        // START RUST
        if c_function && slots == 0 {
            return 0;
        }
        32 + slots as u128 * if c_function { 16 } else { 8 }
        // END RUST
    }

    fn userdata_bytes(payload: usize, slots: usize) -> (out: u128)
        requires payload <= u64::MAX, slots <= u64::MAX,
        ensures out == payload + 16 * (if slots == 0 { 2int } else { slots + 3 }),
    {
        // START RUST
        let prefix = if slots == 0 {
            32
        } else {
            48 + 16 * slots as u128
        };
        prefix + payload as u128
        // END RUST
    }

    fn string_bytes(len: usize, fresh: bool) -> (out: u128)
        requires len <= u64::MAX,
        ensures out == if fresh { string_cost(len) } else { 0int },
    {
        // START RUST
        if !fresh {
            return 0;
        }
        let offset = if len <= 40 { 24 } else { 32 };
        offset + len as u128 + 1
        // END RUST
    }

fn string_growth(len:usize) -> (delta:u128)
    requires 0 < len <= u64::MAX,
    ensures delta == if len == 41 { 9int } else { 1int },
{
    string_bytes(len,true) - string_bytes(len-1,true)
}

fn captured_slots(n:usize) -> (delta:(u128,u128))
    requires n < usize::MAX, n < u64::MAX,
    ensures delta.0 == 8, delta.1 == if n == 0 { 48int } else { 16int },
{
    (closure_bytes(false,n+1) - closure_bytes(false,n),
     closure_bytes(true,n+1) - closure_bytes(true,n))
}

// Tokens stand for byte equality for short strings and pointer equality
// for long strings. Separate domains allow their token numbers to overlap.
type StringRef = (usize,u64,u64);

spec fn identity(s:StringRef) -> (bool,u64) {
    if s.0 <= 40 { (true,s.1) } else { (false,s.2) }
}

spec fn seen(src:Seq<StringRef>) -> Set<(bool,u64)>
    decreases src.len(),
{
    if src.len()==0 { Set::empty() }
    else { seen(src.drop_last()).insert(identity(src.last())) }
}

spec fn census(src:Seq<StringRef>) -> int
    decreases src.len(),
{
    if src.len()==0 { 0 }
    else {
        let prev=src.drop_last();
        census(prev) + if seen(prev).contains(identity(src.last())) { 0int }
                       else { string_cost(src.last().0) }
    }
}

// Whether already present or first observed, repeated exports of a
// single allocation cannot increase the census a second time. Equal
// short strings do not require equal allocation identities.
proof fn repeated(src:Seq<StringRef>, a:StringRef, b:StringRef)
    requires a.0 == b.0, if a.0 <= 40 { a.1 == b.1 } else { a.2 == b.2 },
    ensures census(src.push(a).push(b)) == census(src.push(a)),
{
    let next=src.push(a);
    assert(next.drop_last() =~= src);
    assert(next.last()==a);
    assert(next.push(b).drop_last() =~= next);
    assert(next.push(b).last()==b);
    assert(seen(next).contains(identity(b)));
}

// Even identical long contents are charged again for a distinct,
// previously unseen allocation.
proof fn distinct_long(src:Seq<StringRef>, a:StringRef, b:StringRef)
    requires 40 < a.0 == b.0, a.1 == b.1, a.2 != b.2,
             !seen(src).contains(identity(b)),
    ensures census(src.push(a).push(b)) == census(src.push(a)) + string_cost(b.0),
{
    let next=src.push(a);
    assert(next.drop_last() =~= src);
    assert(next.last()==a);
    assert(next.push(b).drop_last() =~= next);
    assert(next.push(b).last()==b);
    assert(!seen(next).contains(identity(b)));
}

// Projection of the upvalue census. Tokens represent stable allocation
// identity, not the binding's current value. The history may contain
// duplicates, and the active environment may already be in the history.
spec fn members(ids:Seq<u64>) -> Set<u64>
    decreases ids.len(),
{
    if ids.len()==0 { Set::empty() }
    else { members(ids.drop_last()).insert(ids.last()) }
}

spec fn extra(prior:Seq<u64>, slots:Seq<u64>) -> int
    decreases slots.len(),
{
    if slots.len()==0 { 0 }
    else {
        let before=slots.drop_last();
        extra(prior,before) + if members(prior+before).contains(slots.last()) {
            0int
        } else { 40int }
    }
}

fn known(ids:&Vec<u64>, id:u64) -> (found:bool)
    ensures found == members(ids@).contains(id),
{
    let mut i=ids.len();
    assert(ids@.take(i as int) =~= ids@);
    while i>0
        invariant
            i<=ids.len(),
            members(ids@.take(i as int)).contains(id) == members(ids@).contains(id),
        decreases i,
    {
        let ghost curr=ids@.take(i as int);
        i-=1;
        assert(curr.last()==ids@[i as int]);
        assert(curr.drop_last() =~= ids@.take(i as int));
        if ids[i]==id { return true; }
    }
    false
}

// Appending all references, even already known ones, simulates the
// insert-result test against a set without modeling its tree structure.
fn account(history:&mut Vec<u64>, slots:&[u64]) -> (size:u128)
    requires old(history).len()+slots.len() <= usize::MAX, slots.len() <= u64::MAX,
    ensures
        final(history)@ == old(history)@+slots@,
        size == closure_cost(false,slots.len()) + extra(old(history)@,slots@),
{
    let mut bytes=closure_bytes(false,slots.len());
    let mut i=0usize;
    assert(old(history)@+slots@.take(0) =~= old(history)@);
    while i<slots.len()
        invariant
            i <= slots.len(), slots.len() <= u64::MAX,
            old(history).len()+slots.len() <= usize::MAX,
            history@ == old(history)@+slots@.take(i as int),
            bytes == closure_cost(false,slots.len()) + extra(old(history)@,slots@.take(i as int)),
            bytes <= closure_cost(false,slots.len()) + 40 * i,
        decreases slots.len()-i,
    {
        let ghost curr=slots@.take(i+1);
        assert(curr.last()==slots@[i as int]);
        assert(curr.drop_last() =~= slots@.take(i as int));
        assert(history@.push(curr.last()) =~= old(history)@+curr);
        let id=slots[i];
        if !known(history,id) { bytes+=40; }
        history.push(id);
        i+=1;
    }
    assert(slots@.take(i as int) =~= slots@);
    bytes
}

proof fn second_reference(history:Seq<u64>, id:u64)
    ensures extra(history.push(id),seq![id])==0,
{
    assert(history.push(id).last()==id);
    assert(seq![id].last() == id);
    assert(seq![id].drop_last() =~= Seq::<u64>::empty());
    assert(extra(history.push(id),seq![id].drop_last()) == 0);
    assert(members(history.push(id)).contains(id));
    assert(history.push(id)+seq![id].drop_last() =~= history.push(id));
}
}
