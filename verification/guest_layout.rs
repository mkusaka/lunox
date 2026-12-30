//! LP64 guest costs. Inputs describe guest slots, not Rust arena bytes.
#[path = "host_stack.rs"]
mod host_stack;
use self::host_stack::{StackSnapshot,stack_ok,stack_cost,charge_stacks};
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
    pub(crate) short:BTreeSet<u64>,
    pub(crate) long:BTreeSet<u64>,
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

// Sweep estimates use the shared owner address rather than the payload
// address. A borrowed key has no owner, even when longer than 40 bytes.
pub(crate) type SweepString=(usize,u64,Option<u64>);

spec fn sweep_key(s:SweepString) -> (bool,u64) {
    match s.2 {
        Some(owner) if s.0>40 => (false,owner),
        _ => (true,s.1),
    }
}

// The fixed-list catalog uses the same content tokens as borrowed
// table keys. A shared long string never consults this catalog.
spec fn sweep_insert(ids:Set<(bool,u64)>,s:SweepString,fixed:Set<u64>) -> Set<(bool,u64)> {
    if s.0<=40 && fixed.contains(s.1) {ids} else {ids.insert(sweep_key(s))}
}

pub(crate) closed spec fn sweep_set(src:Seq<SweepString>,n:int,fixed:Set<u64>) -> Set<(bool,u64)>
    decreases n
{
    if n<=0 { Set::empty() }
    else { sweep_insert(sweep_set(src,n-1,fixed),src[n-1],fixed) }
}

struct SweepKeys {
    content:BTreeSet<u64>,
    objects:BTreeSet<u64>,
}

spec fn sweep_tracks(c:&SweepKeys,ids:Set<(bool,u64)>) -> bool {
    &&& btree_set_inv(&c.content)
    &&& btree_set_inv(&c.objects)
    &&& c.content@.len()+c.objects@.len()==ids.len()
    &&& forall |k:u64| #[trigger] c.content@.contains(k)==ids.contains((true,k))
    &&& forall |k:u64| #[trigger] c.objects@.contains(k)==ids.contains((false,k))
}

// The object map is projected to its keys. Its weak handle values
// keep allocation addresses reserved and are not part of the count.
fn sweep_record(c:&mut SweepKeys,s:SweepString,fixed:&BTreeSet<u64>,Ghost(ids):Ghost<Set<(bool,u64)>>)
    requires
        obeys_cmp::<u64>(),obeys_cmp_concrete_eq::<u64>(),
        borrowed_key_ordering_matches::<u64,u64>(),
        btree_set_inv(fixed),sweep_tracks(old(c),ids),
    ensures sweep_tracks(final(c),sweep_insert(ids,s,fixed@)),
{
    broadcast use vstd::set::group_set_lemmas;
    if s.0<=40 && fixed.contains(&s.1) {return;}
    assert(sweep_insert(ids,s,fixed@)==ids.insert(sweep_key(s)));
    let owner=if s.0>40 { s.2 } else { None };
    if let Some(id)=owner {
        assert(sweep_key(s)==(false,id));
        assert(c.objects@.contains(id)==ids.contains((false,id)));
        c.objects.insert(id);
        assert(c.objects@.len()==old(c).objects@.len()+
            if ids.contains((false,id)) {0int} else {1int});
    } else {
        assert(sweep_key(s)==(true,s.1));
        assert(c.content@.contains(s.1)==ids.contains((true,s.1)));
        c.content.insert(s.1);
        assert(c.content@.len()==old(c).content@.len()+
            if ids.contains((true,s.1)) {0int} else {1int});
    }
    let ghost next=ids.insert(sweep_key(s));
    assert forall |k:u64| #[trigger] c.content@.contains(k)==next.contains((true,k)) by {
        assert(old(c).content@.contains(k)==ids.contains((true,k)));
    }
    assert forall |k:u64| #[trigger] c.objects@.contains(k)==next.contains((false,k)) by {
        assert(old(c).objects@.contains(k)==ids.contains((false,k)));
    }
    assert(c.content@.len()+c.objects@.len()==next.len());
}

pub(crate) fn sweep_identities(src:&[SweepString],fixed:&BTreeSet<u64>) -> (count:usize)
    requires obeys_cmp::<u64>(),obeys_cmp_concrete_eq::<u64>(),btree_set_inv(fixed),
        borrowed_key_ordering_matches::<u64,u64>(),
    ensures count==sweep_set(src@,src.len() as int,fixed@).len(),count<=src.len(),
{
    let mut c=SweepKeys{content:BTreeSet::new(),objects:BTreeSet::new()};
    let mut i=0usize;
    assert(sweep_tracks(&c,Set::empty()));
    while i<src.len()
        invariant
            obeys_cmp::<u64>(),obeys_cmp_concrete_eq::<u64>(),i<=src.len(),
            borrowed_key_ordering_matches::<u64,u64>(),
            btree_set_inv(fixed),sweep_tracks(&c,sweep_set(src@,i as int,fixed@)),
            sweep_set(src@,i as int,fixed@).len()<=i,
        decreases src.len()-i
    {
        let ghost ids=sweep_set(src@,i as int,fixed@);
        sweep_record(&mut c,src[i],fixed,Ghost(ids));
        proof {
            broadcast use vstd::set::group_set_lemmas;
            let key=sweep_key(src@[i as int]);
            assert(sweep_set(src@,i+1,fixed@)==sweep_insert(ids,src@[i as int],fixed@));
            assert(ids.insert(key).len()<=ids.len()+1);
        }
        i+=1;
    }
    assert(c.content.len()==c.content@.len());
    assert(c.objects.len()==c.objects@.len());
    c.content.len().saturating_add(c.objects.len())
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
// A projected active slot, vararg, suspended cell, capture or error.
// None is any non-string, and the last field identifies fixed VM strings.
type FrameValue = Option<(StringRef,u64,bool)>;

spec fn frame_after(h:Seq<StringRef>,row:FrameValue,ext:Set<u64>) -> Seq<StringRef> {
    match row {
        Some((key,id,false))=>observed(h,(key,Some(id)),ext),
        _=>h,
    }
}

spec fn frame_history(src:Seq<FrameValue>,h:Seq<StringRef>,ext:Set<u64>,n:nat)
    -> Seq<StringRef>
    decreases n,
{
    if n==0 {h} else {
        frame_after(frame_history(src,h,ext,(n-1) as nat),src[n-1],ext)
    }
}

// A census may already contain exports, constants, debug names and
// table entries. Thread that history through the whole observed stream.
fn charge_frames(c:&mut StringCensus,src:&[FrameValue],Ghost(h):Ghost<Seq<StringRef>>) -> (sum:u128)
    requires
        usize::MAX<=u64::MAX,src.len()<=9223372036854775807int,
        obeys_cmp::<u64>(),obeys_cmp_concrete_eq::<u64>(),
        borrowed_key_ordering_matches::<u64,u64>(),tracks(old(c),h),
    ensures ({
        let next=frame_history(src@,h,old(c).external@,src@.len());
        &&& final(c).external@==old(c).external@
        &&& tracks(final(c),next)
        &&& sum==census(next)-census(h)
    }),
{
    let ghost ext=c.external@;
    let mut i=0usize;
    let mut total=0u128;
    while i<src.len()
        invariant
            usize::MAX<=u64::MAX,i<=src.len()<=9223372036854775807int,
            obeys_cmp::<u64>(),obeys_cmp_concrete_eq::<u64>(),
            borrowed_key_ordering_matches::<u64,u64>(),
            c.external@==ext,
            tracks(c,frame_history(src@,h,ext,i as nat)),
            total==census(frame_history(src@,h,ext,i as nat))-census(h),
            total<=i*(u64::MAX as int+33),
        decreases src.len()-i,
    {
        let ghost prev=frame_history(src@,h,ext,i as nat);
        let row=src[i];
        let delta=match row {
            Some((key,id,false))=>charge_string(c,(key,Some(id)),Ghost(prev)),
            _=>0u128,
        };
        total+=delta;
        proof {
            let next=frame_history(src@,h,ext,(i+1) as nat);
            assert(next==frame_after(prev,row,ext));
            assert(tracks(c,next));
            assert(total==census(next)-census(h));
        }
        i+=1;
    }
    total
}

proof fn frame_alias_charge(h:Seq<StringRef>,s:StringRef,id:u64,ext:Set<u64>)
    ensures ({
        let row=Some((s,id,false));
        let first=frame_after(h,row,ext);
        let both=frame_after(first,row,ext);
        &&& census(both)==census(first)
        &&& census(first)-census(h)==if ext.contains(id) || seen(h).contains(identity(s))
            {0int} else {string_cost(s.0)}
    }),
{
    if !ext.contains(id) {
        assert(h.push(s).drop_last() =~= h);
        assert(h.push(s).last()==s);
        repeated(h,s,s);
    }
}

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

spec fn proto_bytes(v:[usize;7],fixed:bool) -> int {
    let base=128+8*v@[0]+16*(v@[1]+v@[2]+v@[3]);
    if fixed {base} else {base+4*v@[4]+v@[5]+8*v@[6]}
}

spec fn per_item_bound() -> int {128+69*(u64::MAX as int)}

    fn prototype_bytes(counts: [usize; 7], fixed: bool) -> (out: u128)
        requires usize::MAX<=u64::MAX,
        ensures
            out==proto_bytes(counts,fixed),128<=out<=per_item_bound(),
            fixed ==> out==128+8*counts@[0]+16*(counts@[1]+counts@[2]+counts@[3]),
    {
        // START RUST
        let children = counts[0];
        let constants = counts[1];
        let locals = counts[2];
        let upvalues = counts[3];
        let code = counts[4];
        let lines = counts[5];
        let absolute = counts[6];
        let base =
            128 + 8 * children as u128 + 16 * (constants as u128 + locals as u128 + upvalues as u128);
        if fixed {
            base
        } else {
            base + 4 * code as u128 + lines as u128 + 8 * absolute as u128
        }
        // END RUST
    }

// A head starts one prototype's constant and debug-name records. The
// next head ends that interval. Aliases cannot charge their body twice.
#[derive(Clone,Copy)]
enum ProtoVisit {
    Head(u64,[usize;7],bool),
    Constant(Occurrence,bool),
    Name(usize,u64,bool),
}

type ProtoState=(Set<u64>,bool,Seq<StringRef>,int);

spec fn proto_string(before:ProtoState,key:Occurrence,ext:Set<u64>) -> ProtoState {
    let next=observed(before.2,key,ext);
    (before.0,true,next,before.3+census(next)-census(before.2))
}

spec fn proto_step(before:ProtoState,item:ProtoVisit,ext:Set<u64>) -> ProtoState {
    match item {
        ProtoVisit::Head(key,counts,fixed)=>{
            let fresh=!before.0.contains(key);
            let charge=if fresh {proto_bytes(counts,fixed)} else {0int};
            (before.0.insert(key),fresh,before.2,before.3+charge)
        },
        ProtoVisit::Constant(key,fixed)=>{
            if before.1 && !fixed {proto_string(before,key,ext)} else {before}
        },
        ProtoVisit::Name(n,key,fixed)=>{
            if !before.1 {before}
            else if n>40 {(before.0,true,before.2,before.3+string_cost(n))}
            else if fixed {before}
            else {proto_string(before,((n,key,0u64),None),ext)}
        },
    }
}

// A retained long name can share its payload with a constant, another
// name, or an externally owned string. The two identities are the data
// pointer and the Vec owner, respectively.
fn debug_visit(n:usize,key:u64,fixed:bool,owner:Option<(u64,u64)>) -> (out:ProtoVisit)
    ensures out==match owner {
        Some((data,id)) if n>40=>ProtoVisit::Constant(((n,key,data),Some(id)),false),
        _=>ProtoVisit::Name(n,key,fixed),
    },
{
    if n>40 {
        if let Some((data,id))=owner {
            return ProtoVisit::Constant(((n,key,data),Some(id)),false);
        }
    }
    ProtoVisit::Name(n,key,fixed)
}

type DebugName=(usize,u64,bool);
type NameOwner=(u64,u64);

spec fn long_prefix(names:Seq<DebugName>,n:int) -> int
    decreases n
{
    if n<=0 {0int}
    else {long_prefix(names,n-1)+(if names[n-1].0>40 {1int} else {0int})}
}

spec fn name_item(names:Seq<DebugName>,owners:Seq<NameOwner>,i:int) -> ProtoVisit {
    let (n,key,fixed)=names[i];
    let slot=long_prefix(names,i);
    if n>40 && 0<=slot<owners.len() {
        let (data,id)=owners[slot];
        ProtoVisit::Constant(((n,key,data),Some(id)),false)
    } else {
        ProtoVisit::Name(n,key,fixed)
    }
}

// The decoder supplies all long owners in name order. Lowered source
// functions can have just a shared source label. Short names must not
// consume an owner, even when they are fixed or aliases of constants.
fn project_names(names:&[DebugName],owners:&[NameOwner]) -> (out:(Vec<ProtoVisit>,usize))
    ensures
        out.0.len()==names.len(),
        out.1==if long_prefix(names@,names.len() as int)<owners.len() {
            long_prefix(names@,names.len() as int)
        } else {owners.len() as int},
        forall |k:int| 0<=k<names.len() ==>
            (#[trigger] out.0@[k])==name_item(names@,owners@,k),
{
    let mut used=0usize;
    let mut i=0usize;
    let mut visits=Vec::new();
    while i<names.len()
        invariant
            visits.len()==i<=names.len(),used<=owners.len(),
            0<=long_prefix(names@,i as int)<=i,
            used==if long_prefix(names@,i as int)<owners.len() {
                long_prefix(names@,i as int)
            } else {owners.len() as int},
            forall |k:int| 0<=k<i ==>
                (#[trigger] visits@[k])==name_item(names@,owners@,k),
        decreases names.len()-i
    {
        let ghost prior=long_prefix(names@,i as int);
        let (n,key,fixed)=names[i];
        let owner=if n>40 && used<owners.len() {
            let pair=owners[used];
            used+=1;
            Some(pair)
        } else {None};
        let item=debug_visit(n,key,fixed,owner);
        assert(item==name_item(names@,owners@,i as int));
        visits.push(item);
        assert(long_prefix(names@,i+1)==prior+(if n>40 {1int} else {0int}));
        i+=1;
    }
    (visits,used)
}

// Gray prototype discovery records an occurrence even when its owner
// already appeared among the constants. A missing long owner allocates
// a fresh copy. Short names are keyed by content regardless of owner.
spec fn sweep_name(names:Seq<DebugName>,owners:Seq<NameOwner>,fallback:Seq<u64>,i:int)
    -> SweepString
{
    let (n,key,_)=names[i];
    let k=long_prefix(names,i);
    let id=if n>40 && 0<=k<owners.len() {owners[k].1} else {fallback[i]};
    (n,key,Some(id))
}

spec fn sweep_name_row(names:Seq<DebugName>,owners:Seq<NameOwner>,fallback:Seq<u64>)
    -> Seq<SweepString>
{
    Seq::new(names.len(),|i:int| sweep_name(names,owners,fallback,i))
}

fn sweep_names(mut history:Vec<SweepString>,names:&[DebugName],owners:&[NameOwner],
               fallback:&[u64],fixed:&BTreeSet<u64>) -> (out:(Vec<SweepString>,usize))
    requires
        history.len()+names.len()<=usize::MAX,names.len()==fallback.len(),
        obeys_cmp::<u64>(),obeys_cmp_concrete_eq::<u64>(),btree_set_inv(fixed),
        borrowed_key_ordering_matches::<u64,u64>(),
    ensures ({
        let row=history@+sweep_name_row(names@,owners@,fallback@);
        &&& out.0@==row
        &&& out.1==sweep_set(row,row.len() as int,fixed@).len()
        &&& out.1<=history.len()+names.len()
    }),
{
    let (visits,_)=project_names(names,owners);
    let mut extra=Vec::new();
    let mut i=0usize;
    while i<names.len()
        invariant
            i==extra.len(),i<=names.len(),visits.len()==names.len(),
            names.len()==fallback.len(),
            forall |j:int| 0<=j<names.len() ==>
                (#[trigger] visits@[j])==name_item(names@,owners@,j),
            forall |j:int| 0<=j<i ==>
                (#[trigger] extra@[j])==sweep_name(names@,owners@,fallback@,j),
        decreases names.len()-i
    {
        let (n,key,_)=names[i];
        let id=match visits[i] {
            ProtoVisit::Constant((_,Some(id)),false)=>id,
            _=>fallback[i],
        };
        let item=(n,key,Some(id));
        assert(visits@[i as int]==name_item(names@,owners@,i as int));
        assert(item==sweep_name(names@,owners@,fallback@,i as int));
        extra.push(item);
        i+=1;
    }
    assert(extra@ =~= sweep_name_row(names@,owners@,fallback@));
    history.append(&mut extra);
    let count=sweep_identities(history.as_slice(),fixed);
    (history,count)
}

proof fn shared_debug_name(before:ProtoState,n:usize,key:u64,data:u64,id:u64,ext:Set<u64>)
    requires n>40,before.1,
             ext.contains(id) || seen(before.2).contains((false,data)),
    ensures ({
        let item=ProtoVisit::Constant(((n,key,data),Some(id)),false);
        &&& proto_step(before,item,ext).3==before.3
        &&& proto_step(before,ProtoVisit::Name(n,key,false),ext).3==before.3+string_cost(n)
    }),
{
    let text=(n,key,data);
    if !ext.contains(id) {
        let next=before.2.push(text);
        assert(next.drop_last() =~= before.2);
        assert(next.last()==text);
        assert(seen(before.2).contains(identity(text)));
        assert(census(next)==census(before.2));
    }
}

// A name at slot zero may be the source label, whose cache is
// independent of the lexer. The fallback row supplies that label and
// identities of any synthetic names missing from the scanner's pool.
spec fn source_owner(names:Seq<DebugName>,label:bool,pool:Seq<Option<NameOwner>>,
                     fallback:Seq<NameOwner>,j:int) -> NameOwner {
    let key=names[j].1 as int;
    if (label && j==0) || key>=pool.len() {fallback[j]}
    else {match pool[key] {Some(pair)=>pair,None=>fallback[j]}}
}

spec fn bound_name(names:Seq<DebugName>,owners:Seq<NameOwner>,label:bool,
                   pool:Seq<Option<NameOwner>>,fallback:Seq<NameOwner>,j:int) -> bool {
    let slot=long_prefix(names,j);
    &&& 0<=slot<owners.len()
    &&& owners[slot]==source_owner(names,label,pool,fallback,j)
}

fn source_owners(names:&[DebugName],label:bool,pool:&[Option<NameOwner>],fallback:&[NameOwner])
    -> (out:Vec<NameOwner>)
    requires
        names.len()==fallback.len(),usize::MAX<=u64::MAX,
    ensures
        out.len()==long_prefix(names@,names.len() as int),
        forall |j:int| 0<=j<names.len() && names@[j].0>40 ==>
            #[trigger] bound_name(names@,out@,label,pool@,fallback@,j),
{
    let mut owners=Vec::new();
    let mut i=0usize;
    while i<names.len()
        invariant
            i<=names.len(),names.len()==fallback.len(),usize::MAX<=u64::MAX,
            owners.len()==long_prefix(names@,i as int),owners.len()<=i,
            forall |j:int| 0<=j<i && names@[j].0>40 ==>
                #[trigger] bound_name(names@,owners@,label,pool@,fallback@,j),
        decreases names.len()-i
    {
        let ghost prior=owners@;
        let (len,key,_)=names[i];
        if len>40 {
            let owner=if (label && i==0) || key>=pool.len() as u64 {
                fallback[i]
            } else {
                match pool[key as usize] {Some(pair)=>pair,None=>fallback[i]}
            };
            assert(owner==source_owner(names@,label,pool@,fallback@,i as int));
            owners.push(owner);
        }
        assert(long_prefix(names@,i+1)==prior.len()+(if len>40 {1int} else {0int}));
        assert forall |j:int| 0<=j<i+1 && names@[j].0>40 implies
            #[trigger] bound_name(names@,owners@,label,pool@,fallback@,j) by {
            if j<i {
                assert(bound_name(names@,prior,label,pool@,fallback@,j));
                assert(owners@[long_prefix(names@,j)]==prior[long_prefix(names@,j)]);
            }
        }
        i+=1;
    }
    owners
}

proof fn source_alias(names:Seq<DebugName>,owners:Seq<NameOwner>,label:bool,
                      pool:Seq<Option<NameOwner>>,fallback:Seq<NameOwner>,j:int,
                      data:u64,id:u64,before:ProtoState,ext:Set<u64>)
    requires
        0<=j<names.len(),names[j].0>40,!label || j!=0,
        names[j].1<pool.len(),pool[names[j].1 as int]==Some((data,id)),
        bound_name(names,owners,label,pool,fallback,j),
        before.1,ext.contains(id) || seen(before.2).contains((false,data)),
    ensures ({
        let item=name_item(names,owners,j);
        &&& item==ProtoVisit::Constant(((names[j].0,names[j].1,data),Some(id)),false)
        &&& proto_step(before,item,ext).3==before.3
    }),
{
    assert(source_owner(names,label,pool,fallback,j)==(data,id));
    shared_debug_name(before,names[j].0,names[j].1,data,id,ext);
}

spec fn proto_walk(src:Seq<ProtoVisit>,n:int,h:Seq<StringRef>,ext:Set<u64>) -> ProtoState
    decreases n
{
    if n<=0 {(Set::empty(),false,h,0)}
    else {proto_step(proto_walk(src,n-1,h,ext),src[n-1],ext)}
}

fn visit_prototype(c:&mut StringCensus,owners:&mut BTreeSet<u64>,active:bool,
                   item:ProtoVisit,Ghost(before):Ghost<ProtoState>) -> (out:(bool,u128))
    requires
        usize::MAX<=u64::MAX,obeys_cmp::<u64>(),obeys_cmp_concrete_eq::<u64>(),
        borrowed_key_ordering_matches::<u64,u64>(),
        btree_set_inv(old(owners)),old(owners)@==before.0,active==before.1,
        tracks(old(c),before.2),
    ensures ({
        let next=proto_step(before,item,old(c).external@);
        &&& btree_set_inv(final(owners)) && final(owners)@==next.0
        &&& out.0==next.1 && tracks(final(c),next.2)
        &&& final(c).external@==old(c).external@
        &&& out.1==next.3-before.3 && out.1<=per_item_bound()
    }),
{
    match item {
        ProtoVisit::Head(key,counts,fixed)=>{
            let fresh=owners.insert(key);
            let cost=if fresh {prototype_bytes(counts,fixed)} else {0u128};
            (fresh,cost)
        },
        ProtoVisit::Constant(key,fixed)=>{
            if active && !fixed {
                let n=charge_string(c,key,Ghost(before.2));
                (true,n)
            } else {(active,0)}
        },
        ProtoVisit::Name(n,key,fixed)=>{
            if !active {(false,0)}
            else if n>40 {(true,string_bytes(n,true))}
            else if fixed {(true,0)}
            else {
                let value=((n,key,0u64),None);
                let cost=charge_string(c,value,Ghost(before.2));
                (true,cost)
            }
        },
    }
}

fn charge_prototypes(c:&mut StringCensus,src:&[ProtoVisit],Ghost(h):Ghost<Seq<StringRef>>)
    -> (total:u128)
    requires
        usize::MAX<=u64::MAX,obeys_cmp::<u64>(),obeys_cmp_concrete_eq::<u64>(),
        borrowed_key_ordering_matches::<u64,u64>(),tracks(old(c),h),
        src.len()*per_item_bound()<=u128::MAX,
    ensures ({
        let out=proto_walk(src@,src.len() as int,h,old(c).external@);
        &&& tracks(final(c),out.2) && final(c).external@==old(c).external@
        &&& total==out.3
    }),
{
    let ghost ext=c.external@;
    let mut owners=BTreeSet::new();
    let mut active=false;
    let mut total=0u128;
    let mut i=0usize;
    while i<src.len()
        invariant
            usize::MAX<=u64::MAX,obeys_cmp::<u64>(),obeys_cmp_concrete_eq::<u64>(),
            borrowed_key_ordering_matches::<u64,u64>(),
            i<=src.len(),src.len()*per_item_bound()<=u128::MAX,
            total<=i*per_item_bound(),
            btree_set_inv(&owners),c.external@==ext,ext==old(c).external@,
            ({
                let state=proto_walk(src@,i as int,h,ext);
                &&& owners@==state.0 && active==state.1
                &&& tracks(c,state.2) && total==state.3
            }),
        decreases src.len()-i
    {
        let ghost prior=proto_walk(src@,i as int,h,ext);
        let (enabled,cost)=visit_prototype(c,&mut owners,active,src[i],Ghost(prior));
        assert(proto_walk(src@,i+1,h,ext)==proto_step(prior,src@[i as int],ext));
        proof {
            let bound=per_item_bound();
            assert(bound>0);
            assert((i+1)*bound<=src.len()*bound) by(nonlinear_arith)
                requires i+1<=src.len(),bound>0;
            assert((i+1)*bound==i*bound+bound) by(nonlinear_arith);
            assert(total+cost<=(i+1)*bound);
        }
        total+=cost;
        active=enabled;
        i+=1;
    }
    total
}

type ConstantRef=(Occurrence,bool);

spec fn constant_row(keys:Seq<ConstantRef>) -> Seq<ProtoVisit> {
    Seq::new(keys.len(),|i:int| ProtoVisit::Constant(keys[i].0,keys[i].1))
}

spec fn debug_row(names:Seq<DebugName>,owners:Seq<NameOwner>) -> Seq<ProtoVisit> {
    Seq::new(names.len(),|i:int| name_item(names,owners,i))
}

spec fn record_stream(prior:Seq<ProtoVisit>,id:u64,counts:[usize;7],fixed:bool,
                      keys:Seq<ConstantRef>,names:Seq<DebugName>,owners:Seq<NameOwner>)
    -> Seq<ProtoVisit>
{
    prior.push(ProtoVisit::Head(id,counts,fixed))+constant_row(keys)+debug_row(names,owners)
}

proof fn common_visits(a:Seq<ProtoVisit>,b:Seq<ProtoVisit>,n:int,h:Seq<StringRef>,ext:Set<u64>)
    requires
        0<=n<=a.len(),n<=b.len(),
        forall |j:int| 0<=j<n ==> (#[trigger] a[j])==b[j],
    ensures proto_walk(a,n,h,ext)==proto_walk(b,n,h,ext),
    decreases n
{
    if n>0 {
        common_visits(a,b,n-1,h,ext);
        assert(a[n-1]==b[n-1]);
    }
}

// Each body contains only constants and debug names, so a repeated
// header disables every following visit up to the next record.
proof fn repeat_record(prior:Seq<ProtoVisit>,id:u64,counts:[usize;7],fixed:bool,
                       keys:Seq<ConstantRef>,names:Seq<DebugName>,owners:Seq<NameOwner>,
                       h:Seq<StringRef>,ext:Set<u64>,n:int)
    requires
        prior.len()<n<=prior.len()+1+keys.len()+names.len(),
        proto_walk(prior,prior.len() as int,h,ext).0.contains(id),
    ensures ({
        let before=proto_walk(prior,prior.len() as int,h,ext);
        let src=record_stream(prior,id,counts,fixed,keys,names,owners);
        proto_walk(src,n,h,ext)==(before.0,false,before.2,before.3)
    }),
    decreases n
{
    let src=record_stream(prior,id,counts,fixed,keys,names,owners);
    let before=proto_walk(prior,prior.len() as int,h,ext);
    let k=n-1;
    if k==prior.len() {
        assert forall |j:int| 0<=j<k implies (#[trigger] prior[j])==src[j] by {};
        common_visits(prior,src,k,h,ext);
        assert(src[k]==ProtoVisit::Head(id,counts,fixed));
        assert(before.0.insert(id) =~= before.0);
    } else {
        repeat_record(prior,id,counts,fixed,keys,names,owners,h,ext,k);
        let j=k-prior.len()-1;
        if j<keys.len() {
            assert(src[k]==ProtoVisit::Constant(keys[j].0,keys[j].1));
        } else {
            assert(src[k]==name_item(names,owners,j-keys.len()));
        }
    }
    assert(proto_walk(src,n,h,ext)==proto_step(proto_walk(src,k,h,ext),src[k],ext));
}

fn charge_record(c:&mut StringCensus,mut prior:Vec<ProtoVisit>,id:u64,counts:[usize;7],fixed:bool,
                 keys:&[ConstantRef],names:&[DebugName],owners:&[NameOwner],Ghost(h):Ghost<Seq<StringRef>>)
    -> (total:u128)
    requires
        usize::MAX<=u64::MAX,obeys_cmp::<u64>(),obeys_cmp_concrete_eq::<u64>(),
        borrowed_key_ordering_matches::<u64,u64>(),tracks(old(c),h),
        prior.len()+1+keys.len()+names.len()<=usize::MAX,
        (prior.len()+1+keys.len()+names.len())*per_item_bound()<=u128::MAX,
    ensures ({
        let src=record_stream(prior@,id,counts,fixed,keys@,names@,owners@);
        let out=proto_walk(src,src.len() as int,h,old(c).external@);
        let before=proto_walk(prior@,prior.len() as int,h,old(c).external@);
        &&& tracks(final(c),out.2) && final(c).external@==old(c).external@
        &&& total==out.3
        &&& before.0.contains(id) ==> total==before.3 && tracks(final(c),before.2)
    }),
{
    let ghost start=prior@;
    let ghost ext=c.external@;
    let mut constants=Vec::new();
    let mut i=0usize;
    while i<keys.len()
        invariant
            constants.len()==i<=keys.len(),
            forall |j:int| 0<=j<i ==>
                (#[trigger] constants@[j])==ProtoVisit::Constant(keys@[j].0,keys@[j].1),
        decreases keys.len()-i
    {
        let (key,flag)=keys[i];
        constants.push(ProtoVisit::Constant(key,flag));
        i+=1;
    }
    assert(constants@ =~= constant_row(keys@));
    let (mut debug,_)=project_names(names,owners);
    assert(debug@ =~= debug_row(names@,owners@));
    prior.push(ProtoVisit::Head(id,counts,fixed));
    prior.append(&mut constants);
    prior.append(&mut debug);
    assert(prior@==record_stream(start,id,counts,fixed,keys@,names@,owners@));
    proof {
        if proto_walk(start,start.len() as int,h,ext).0.contains(id) {
            repeat_record(start,id,counts,fixed,keys@,names@,owners@,h,ext,prior.len() as int);
        }
    }
    charge_prototypes(c,prior.as_slice(),Ghost(h))
}

// Thread bytes are supplied by the stack census. The OOM token denotes
// the contents of the borrowed 17-byte diagnostic on the host path.
struct HostLayout {
    threads:StackSnapshot,
    extra_kib:u32,
    oom:u64,
    copies:Vec<Export>,
    external:Vec<(u64,bool)>,
}

// Both configurations charge prototypes. Only the thread, export and
// external owner prefix depends on a C host.
pub(crate) struct GuestLayout {
    peer:Option<HostLayout>,
    prototypes:Vec<ProtoVisit>,
}

pub(crate) closed spec fn seed_projection(layout:&GuestLayout) -> (Seq<StringRef>,Set<u64>,int) {
    match &layout.peer {
        None=>{
            let ids=Set::<u64>::empty();
            let protos=proto_walk(layout.prototypes@,layout.prototypes.len() as int,Seq::empty(),ids);
            (protos.2,ids,protos.3)
        },
        Some(p)=>{
            let memory=(17usize,p.oom,0u64);
            let (history,orphan)=exports(p.copies@,seq![memory],p.copies@.len());
            let (ids,headers)=owners(p.external@,p.external@.len());
            let protos=proto_walk(layout.prototypes@,layout.prototypes.len() as int,history,ids);
            (protos.2,ids,1624+128*8+stack_cost(&p.threads)+p.extra_kib*1024
                +census(history)+orphan+headers+protos.3)
        },
    }
}

pub(crate) closed spec fn seed_ready(layout:&GuestLayout) -> bool {
    &&& seed_projection(layout).2<=u128::MAX
    &&& layout.prototypes.len()*per_item_bound()<=u128::MAX
    &&& match &layout.peer {
        Some(p)=>stack_ok(&p.threads) && p.copies.len()<=9223372036854775807int,
        None=>true,
    }
}

pub(crate) fn seed_strings(layout:&GuestLayout) -> (out:(StringCensus,u128))
    requires
        usize::MAX<=u64::MAX,seed_ready(layout),
        obeys_cmp::<u64>(),obeys_cmp_concrete_eq::<u64>(),
        borrowed_key_ordering_matches::<u64,u64>(),
    ensures ({
        let (history,ids,cost)=seed_projection(layout);
        &&& tracks(&out.0,history)
        &&& out.0.external@==ids
        &&& out.1==cost
    }),
{
    let mut strings=StringCensus{
        short:BTreeSet::new(),long:BTreeSet::new(),external:BTreeSet::new(),
    };
    let ghost empty=Seq::<StringRef>::empty();
    assert(seen(empty)==Set::<(bool,u64)>::empty());
    assert(tracks(&strings,empty));
    let Some(p)=&layout.peer else {
        assert(strings.external@ =~= Set::<u64>::empty());
        let bytes=charge_prototypes(&mut strings,layout.prototypes.as_slice(),Ghost(empty));
        return (strings,bytes);
    };
    let threads=charge_stacks(&p.threads);
    let memory=(17usize,p.oom,0u64);
    let ghost initial=seq![memory];
    assert(observed(empty,(memory,None),strings.external@) =~= initial);
    let a=charge_string(&mut strings,(memory,None),Ghost(empty));
    let b=charge_exports(&mut strings,p.copies.as_slice(),Ghost(initial));
    let ghost after=exports(p.copies@,initial,p.copies@.len());
    assert(a+b==census(after.0)+after.1);
    let c=install_owners(&mut strings,p.external.as_slice(),Ghost(after.0));
    let d=charge_prototypes(&mut strings,layout.prototypes.as_slice(),Ghost(after.0));
    assert(seed_projection(layout).2==1624+128*8+threads+p.extra_kib*1024+a+b+c+d);
    let bytes=1624+128*8+threads+(p.extra_kib as u128)*1024+a+b+c+d;
    (strings,bytes)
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

    fn cell_cost(fresh: bool) -> (out: u128)
        ensures out == if fresh { 40int } else { 0int },
    {
        // START RUST
        if fresh { 40 } else { 0 }
        // END RUST
    }

// The production census uses the boolean returned by ordered-set
// insertion. Relate that result to the same history as the linear scan.
fn account_ordered(seen:&mut BTreeSet<u64>,slots:&[u64],Ghost(h):Ghost<Seq<u64>>) -> (size:u128)
    requires
        slots.len()<=u64::MAX,obeys_cmp::<u64>(),obeys_cmp_concrete_eq::<u64>(),
        btree_set_inv(old(seen)),old(seen)@==members(h),
    ensures
        btree_set_inv(final(seen)),final(seen)@==members(h+slots@),
        size==closure_cost(false,slots.len())+extra(h,slots@),
        size<=32+48*slots.len(),
{
    let mut bytes=closure_bytes(false,slots.len());
    let mut i=0usize;
    assert(h+slots@.take(0) =~= h);
    while i<slots.len()
        invariant
            i<=slots.len()<=u64::MAX,
            obeys_cmp::<u64>(),obeys_cmp_concrete_eq::<u64>(),
            btree_set_inv(seen),seen@==members(h+slots@.take(i as int)),
            bytes==closure_cost(false,slots.len())+extra(h,slots@.take(i as int)),
            bytes<=closure_cost(false,slots.len())+40*i,
        decreases slots.len()-i,
    {
        let ghost previous=h+slots@.take(i as int);
        let ghost next=slots@.take(i+1);
        assert(next.last()==slots@[i as int]);
        assert(next.drop_last() =~= slots@.take(i as int));
        assert((h+next).drop_last() =~= previous);
        assert((h+next).last()==next.last());
        let fresh=seen.insert(slots[i]);
        assert(fresh==!members(previous).contains(next.last()));
        assert(seen@==members(h+next));
        bytes+=cell_cost(fresh);
        i+=1;
    }
    assert(slots@.take(i as int) =~= slots@);
    bytes
}

spec fn closures(src:Seq<Vec<u64>>,h:Seq<u64>,n:nat) -> (Seq<u64>,int)
    decreases n,
{
    if n==0 { (h,0) } else {
        let (prior,cost)=closures(src,h,(n-1) as nat);
        let slots=src[n-1]@;
        (prior+slots,cost+closure_cost(false,slots.len() as usize)+extra(prior,slots))
    }
}

// Run first on resolved closure locals and again on bytecode captures.
// A shared ordered set carries the charged environment and earlier rows.
fn charge_closures(seen:&mut BTreeSet<u64>,rows:&[Vec<u64>],Ghost(h):Ghost<Seq<u64>>) -> (out:u128)
    requires
        usize::MAX<=u64::MAX,rows.len()<=288230376151711744int,
        obeys_cmp::<u64>(),obeys_cmp_concrete_eq::<u64>(),
        btree_set_inv(old(seen)),old(seen)@==members(h),
    ensures
        btree_set_inv(final(seen)),
        final(seen)@==members(closures(rows@,h,rows@.len()).0),
        out==closures(rows@,h,rows@.len()).1,
{
    let mut i=0usize;
    let mut total=0u128;
    while i<rows.len()
        invariant
            usize::MAX<=u64::MAX,i<=rows.len()<=288230376151711744int,
            obeys_cmp::<u64>(),obeys_cmp_concrete_eq::<u64>(),
            btree_set_inv(seen),seen@==members(closures(rows@,h,i as nat).0),
            total==closures(rows@,h,i as nat).1,
            // Every row is smaller than 2^70 bytes. Keeping the
            // coefficient literal makes the running bound linear.
            total<=i*1180591620717411303423int,
        decreases rows.len()-i,
    {
        let ghost history=closures(rows@,h,i as nat).0;
        let slots=&rows[i];
        let bytes=account_ordered(seen,slots.as_slice(),Ghost(history));
        assert(bytes<=1180591620717411303423int);
        total+=bytes;
        assert(seen@==members(closures(rows@,h,(i+1) as nat).0));
        assert(total==closures(rows@,h,(i+1) as nat).1);
        i+=1;
    }
    total
}

spec fn callback_cost(slots:Seq<usize>,n:nat) -> int
    decreases n,
{
    if n==0 { 0int }
    else { callback_cost(slots,(n-1) as nat)+closure_cost(true,slots[n-1]) }
}

fn callbacks(slots:&[usize]) -> (out:u128)
    requires usize::MAX<=u64::MAX,slots.len()<=288230376151711744int,
    ensures out==callback_cost(slots@,slots@.len()),
{
    let mut i=0usize;
    let mut total=0u128;
    while i<slots.len()
        invariant
            usize::MAX<=u64::MAX,i<=slots.len()<=288230376151711744int,
            total==callback_cost(slots@,i as nat),total<=i*1180591620717411303423int,
        decreases slots.len()-i,
    {
        let bytes=closure_bytes(true,slots[i]);
        assert(bytes<=1180591620717411303423int);
        total+=bytes;
        assert(total==callback_cost(slots@,(i+1) as nat));
        i+=1;
    }
    total
}

spec fn environment(root:Option<u64>) -> Seq<u64> {
    match root { None=>Seq::empty(),Some(id)=>seq![id] }
}

pub(crate) closed spec fn function_cost(root:Option<u64>,locals:Seq<Vec<u64>>,
                                       upvalues:Seq<Vec<u64>>,slots:Seq<usize>) -> int {
    let (history,first)=closures(locals,environment(root),locals.len());
    first+closures(upvalues,history,upvalues.len()).1+callback_cost(slots,slots.len())
}

// Seed the shared set exactly once, even if the same environment is
// later observed in a resolved closure and in several bytecode frames.
pub(crate) fn function_census(root:Option<u64>,locals:&[Vec<u64>],upvalues:&[Vec<u64>],slots:&[usize])
    -> (out:u128)
    requires
        usize::MAX<=u64::MAX,obeys_cmp::<u64>(),obeys_cmp_concrete_eq::<u64>(),
        locals.len()<=288230376151711744int,upvalues.len()<=288230376151711744int,
        slots.len()<=288230376151711744int,
        function_cost(root,locals@,upvalues@,slots@)<=u128::MAX,
    ensures out==function_cost(root,locals@,upvalues@,slots@),
{
    let mut seen=BTreeSet::<u64>::new();
    assert(btree_set_inv(&seen));
    assert(seen@==Set::<u64>::empty());
    assert(members(Seq::<u64>::empty())==Set::<u64>::empty());
    if let Some(id)=root {
        seen.insert(id);
        assert(seen@==Set::<u64>::empty().insert(id));
        assert(seq![id].last()==id);
        assert(seq![id].drop_last() =~= Seq::<u64>::empty());
        assert(members(seq![id].drop_last())==Set::<u64>::empty());
        assert(members(seq![id])==members(seq![id].drop_last()).insert(id));
        assert(seen@==members(seq![id]));
    }
    let ghost initial=environment(root);
    assert(seen@==members(initial));
    let a=charge_closures(&mut seen,locals,Ghost(initial));
    let ghost prior=closures(locals@,initial,locals@.len()).0;
    let b=charge_closures(&mut seen,upvalues,Ghost(prior));
    let c=callbacks(slots);
    assert(a+b+c==function_cost(root,locals@,upvalues@,slots@));
    a+b+c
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
