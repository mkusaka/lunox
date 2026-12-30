//! LP64 guest costs. Inputs describe guest slots, not Rust arena bytes.
use std::collections::BTreeSet;
use vstd::laws_cmp::{obeys_cmp, obeys_cmp_concrete_eq};
use vstd::prelude::*;
use vstd::std_specs::btree::{borrowed_key_ordering_matches, btree_set_inv};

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
pub(crate) type StringRef = (usize,u64,u64);

spec fn identity(s:StringRef) -> (bool,u64) {
    if s.0 <= 40 { (true,s.1) } else { (false,s.2) }
}

spec fn seen(src:Seq<StringRef>) -> Set<(bool,u64)>
    decreases src.len(),
{
    if src.len()==0 { Set::empty() }
    else { seen(src.drop_last()).insert(identity(src.last())) }
}

pub(crate) closed spec fn census(src:Seq<StringRef>) -> int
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

// A shared key carries the identity of its Vec owner as well as the
// address of its payload. Only the former indexes the external set.
pub(crate) type Occurrence = (StringRef,Option<u64>);

pub(crate) struct StringCensus {
    short:BTreeSet<u64>,
    long:BTreeSet<u64>,
    pub(crate) external:BTreeSet<u64>,
}

pub(crate) closed spec fn tracks(c:&StringCensus,h:Seq<StringRef>) -> bool {
    &&& btree_set_inv(&c.short)
    &&& btree_set_inv(&c.long)
    &&& btree_set_inv(&c.external)
    &&& forall |k:u64| #[trigger] c.short@.contains(k)==seen(h).contains((true,k))
    &&& forall |k:u64| #[trigger] c.long@.contains(k)==seen(h).contains((false,k))
}

spec fn observed(h:Seq<StringRef>,s:Occurrence,ext:Set<u64>) -> Seq<StringRef> {
    let skip=match s.1 { Some(id)=>ext.contains(id), None=>false };
    if skip {h} else {h.push(s.0)}
}

fn charge_string(c:&mut StringCensus,s:Occurrence,Ghost(h):Ghost<Seq<StringRef>>) -> (bytes:u128)
    requires
        obeys_cmp::<u64>(),obeys_cmp_concrete_eq::<u64>(),
        borrowed_key_ordering_matches::<u64,u64>(),
        tracks(old(c),h),s.0.0<=u64::MAX,
    ensures ({
        let next=observed(h,s,old(c).external@);
        &&& final(c).external@==old(c).external@
        &&& tracks(final(c),next)
        &&& bytes==census(next)-census(h)
        &&& bytes<=u64::MAX as int+33
    }),
{
    if let Some(id)=s.1 {
        if c.external.contains(&id) { return 0; }
    }
    let key=s.0;
    let ghost next=h.push(key);
    assert(next.drop_last() =~= h);
    assert(next.last()==key);
    assert(seen(next)==seen(h).insert(identity(key)));
    let len=key.0;
    let fresh=if len<=40 {
        assert(c.short@.contains(key.1)==seen(h).contains(identity(key)));
        c.short.insert(key.1)
    } else {
        assert(c.long@.contains(key.2)==seen(h).contains(identity(key)));
        c.long.insert(key.2)
    };
    assert(fresh==!seen(h).contains(identity(key)));
    assert forall |k:u64| #[trigger] c.short@.contains(k)==seen(next).contains((true,k)) by {
        assert(old(c).short@.contains(k)==seen(h).contains((true,k)));
    }
    assert forall |k:u64| #[trigger] c.long@.contains(k)==seen(next).contains((false,k)) by {
        assert(old(c).long@.contains(k)==seen(h).contains((false,k)));
    }
    string_bytes(len,fresh)
}

pub(crate) closed spec fn visited(h:Seq<StringRef>,src:Seq<Occurrence>,ext:Set<u64>) -> Seq<StringRef>
    decreases src.len(),
{
    if src.len()==0 {h}
    else {observed(visited(h,src.drop_last(),ext),src.last(),ext)}
}

// A table walk starts with the history already charged for exports.
// The count bound leaves room for every maximal string plus its header.
pub(crate) fn charge_strings(c:&mut StringCensus,src:&[Occurrence],Ghost(h):Ghost<Seq<StringRef>>) -> (sum:u128)
    requires
        obeys_cmp::<u64>(),obeys_cmp_concrete_eq::<u64>(),
        borrowed_key_ordering_matches::<u64,u64>(),
        tracks(old(c),h),src.len()<=9223372036854775807int,
        forall |i:int| 0<=i<src.len() ==> (#[trigger] src@[i]).0.0<=u64::MAX,
    ensures ({
        let next=visited(h,src@,old(c).external@);
        &&& final(c).external@==old(c).external@
        &&& tracks(final(c),next)
        &&& sum==census(next)-census(h)
    }),
{
    let ghost ext=c.external@;
    let mut sum=0u128;
    let mut i=0usize;
    while i<src.len()
        invariant
            obeys_cmp::<u64>(),obeys_cmp_concrete_eq::<u64>(),
            borrowed_key_ordering_matches::<u64,u64>(),
            i<=src.len()<=9223372036854775807int,
            forall |j:int| 0<=j<src.len() ==> (#[trigger] src@[j]).0.0<=u64::MAX,
            c.external@==ext,ext==old(c).external@,
            tracks(c,visited(h,src@.take(i as int),ext)),
            sum==census(visited(h,src@.take(i as int),ext))-census(h),
            sum<=i*(u64::MAX as int+33),
        decreases src.len()-i,
    {
        let ghost history=visited(h,src@.take(i as int),ext);
        let key=src[i];
        let delta=charge_string(c,key,Ghost(history));
        proof {
            let prefix=src@.take(i+1);
            assert(prefix.last()==key);
            assert(prefix.drop_last() =~= src@.take(i as int));
            assert(observed(history,key,ext)==visited(h,prefix,ext));
        }
        sum+=delta;
        i+=1;
    }
    assert(src@.take(i as int) =~= src@);
    sum
}

}

mod header {
use vstd::prelude::*;

verus! {
    pub(super) fn external_bytes(owned: bool) -> (out: u128)
        ensures out==if owned { 48int } else { 32int },
    {
        // START RUST
        if owned { 48 } else { 32 }
        // END RUST
    }

}
}

use header::external_bytes;

verus! {
// No external pointers have been installed while the copy cache is
// enumerated. If a weak long-string owner is gone only its length remains.
type Export = (usize,Option<Occurrence>);

spec fn exports(src:Seq<Export>,h:Seq<StringRef>,n:nat) -> (Seq<StringRef>,int)
    decreases n,
{
    if n==0 { (h,0) } else {
        let (history,standalone)=exports(src,h,(n-1) as nat);
        let (length,key)=src[n-1];
        match key {
            Some(s) => (history.push(s.0),standalone),
            None => (history,standalone+string_cost(length)),
        }
    }
}

fn charge_exports(c:&mut StringCensus,src:&[Export],Ghost(h):Ghost<Seq<StringRef>>) -> (sum:u128)
    requires
        usize::MAX<=u64::MAX,src.len()<=9223372036854775807int,
        obeys_cmp::<u64>(),obeys_cmp_concrete_eq::<u64>(),
        borrowed_key_ordering_matches::<u64,u64>(),
        tracks(old(c),h),old(c).external@==Set::<u64>::empty(),
    ensures ({
        let (history,standalone)=exports(src@,h,src@.len());
        &&& tracks(final(c),history)
        &&& final(c).external@==Set::<u64>::empty()
        &&& sum==census(history)-census(h)+standalone
    }),
{
    let mut i=0usize;
    let mut total=0u128;
    while i<src.len()
        invariant
            usize::MAX<=u64::MAX,i<=src.len()<=9223372036854775807int,
            obeys_cmp::<u64>(),obeys_cmp_concrete_eq::<u64>(),
            borrowed_key_ordering_matches::<u64,u64>(),
            tracks(c,exports(src@,h,i as nat).0),c.external@==Set::<u64>::empty(),
            total==census(exports(src@,h,i as nat).0)-census(h)+exports(src@,h,i as nat).1,
            total<=i*(u64::MAX as int+33),
        decreases src.len()-i,
    {
        let (length,key)=src[i];
        let ghost history=exports(src@,h,i as nat).0;
        let delta=match key {
            Some(s)=>{
                assert(observed(history,s,c.external@)==history.push(s.0)) by {
                    match s.1 { Some(id)=>{ assert(!c.external@.contains(id)); }, None=>{} }
                }
                charge_string(c,s,Ghost(history))
            },
            None=>string_bytes(length,true),
        };
        total+=delta;
        proof {
            let next=exports(src@,h,(i+1) as nat);
            assert(tracks(c,next.0));
            assert(total==census(next.0)-census(h)+next.1);
        }
        i+=1;
    }
    total
}

spec fn owners(src:Seq<(u64,bool)>,n:nat) -> (Set<u64>,int)
    decreases n,
{
    if n==0 { (Set::empty(),0) } else {
        let (ids,bytes)=owners(src,(n-1) as nat);
        let (ptr,owned)=src[n-1];
        (ids.insert(ptr),bytes+if owned {48int} else {32int})
    }
}

// Every external registration contributes its own header. The exclusion
// set, in contrast, records just membership for the subsequent table walk.
fn install_owners(c:&mut StringCensus,src:&[(u64,bool)],Ghost(h):Ghost<Seq<StringRef>>) -> (sum:u128)
    requires
        usize::MAX<=u64::MAX,obeys_cmp::<u64>(),obeys_cmp_concrete_eq::<u64>(),
        tracks(old(c),h),old(c).external@==Set::<u64>::empty(),
    ensures
        tracks(final(c),h),
        (final(c).external@,sum as int)==owners(src@,src@.len()),
{
    let mut i=0usize;
    let mut total=0u128;
    while i<src.len()
        invariant
            usize::MAX<=u64::MAX,i<=src.len(),
            obeys_cmp::<u64>(),obeys_cmp_concrete_eq::<u64>(),
            tracks(c,h),total<=48*i,
            (c.external@,total as int)==owners(src@,i as nat),
        decreases src.len()-i,
    {
        let (ptr,owned)=src[i];
        c.external.insert(ptr);
        total+=external_bytes(owned);
        assert((c.external@,total as int)==owners(src@,(i+1) as nat));
        i+=1;
    }
    total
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
