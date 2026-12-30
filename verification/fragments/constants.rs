//! Production register growth and indexed loads through the register machine.
use super::*;

verus! {
#[repr(u8)]
pub(crate) enum Wire { Loadk = 3, Loadkx = 4, Tbc = 55, Tailcall = 69, Return = 70, Return0 = 71, Return1 = 72, Tforprep = 75, Extraarg = 84 }

    fn frame_size(current: u8, dest: usize) -> (out: Option<u8>)
        ensures
            out.is_some() == (dest < 255),
            out.is_some() ==> out.unwrap() >= current && out.unwrap() > dest,
            out.is_some() ==> out.unwrap() == current || out.unwrap() == dest+1,
    {
        // START RUST
        let end = u8::try_from(dest).ok()?.checked_add(1)?;
        Some(current.max(end))
        // END RUST
    }

    fn short_constant(index: usize) -> (out: bool)
        ensures out == (index <= 255),
    {
        // START RUST
        u8::try_from(index).is_ok()
        // END RUST
    }

    const MAX_SHORT_STRING: usize = 40;

    pub(crate) fn can_emit_self(index: usize, len: usize) -> (out: bool)
        ensures
            out == (len <= 40 && index <= 255),
            !out == (len > 40 || index > 255),
    {
        // START RUST
        len <= MAX_SHORT_STRING && short_constant(index)
        // END RUST
    }

proof fn decode(dest:u32,index:u32)
    requires dest < 255, index < 33554432,
    ensures ({
        let a = dest << 7;
        let load = 3u32 | a | (index << 15);
        let long = 4u32 | a;
        let extra = 84u32 | (index << 7);
        (index < 131072 ==> tag(load) == 3 && a_of(load) == dest && bx_of(load) == index)
        && tag(long) == 4 && a_of(long) == dest && bx_of(long) == 0
        && tag(extra) == 84 && delta(extra)+16777215 == index
    }),
{
    let load = 3u32 | (dest << 7) | (index << 15);
    let long = 4u32 | (dest << 7);
    let extra = 84u32 | (index << 7);
    assert((index < 131072u32 ==> load & 127u32 == 3u32 && (load >> 7) & 255u32 == dest
        && (load >> 15) & 131071u32 == index)
        && long & 127u32 == 4u32 && (long >> 7) & 255u32 == dest && (long >> 15) & 131071u32 == 0u32
        && extra & 127u32 == 84u32 && (extra >> 7) & 33554431u32 == index)
        by(bit_vector)
        requires dest < 255u32, index < 33554432u32,
            load == 3u32 | (dest << 7) | (index << 15),
            long == 4u32 | (dest << 7),
            extra == 84u32 | (index << 7);
}

    fn constant_words(dest: usize, index: usize) -> (out: Option<(Instruction, Option<Instruction>)>)
        ensures
            out.is_some() == (dest < 255 && index < 33554432),
            out.is_some() ==> ({
                let (w,extra) = out.unwrap();
                a_of(w.0) == dest &&
                if index < 131072 {
                    tag(w.0) == 3 && bx_of(w.0) == index && extra.is_none()
                } else {
                    tag(w.0) == 4 && bx_of(w.0) == 0 && extra.is_some()
                    && tag(extra.unwrap().0) == 84 && delta(extra.unwrap().0)+16777215 == index
                }
            }),
    {
        proof {
            assert(1usize << 25 == 33554432usize) by(bit_vector);
            assert(1usize << 17 == 131072usize) by(bit_vector);
            if dest < 255 && index < 33554432 {
                decode(dest as u32,index as u32);
            }
        }
        // START RUST
        use crate::opcode::Opcode;
        if dest >= 255 || index >= (1 << 25) {
            return None;
        }
        let a = (dest as u32) << 7;
        let k = index as u32;
        if index < (1 << 17) {
            Some((Instruction(Opcode::Loadk as u32 | a | (k << 15)), None))
        } else {
            let load = Instruction(Opcode::Loadkx as u32 | a);
            let extra = Instruction(Opcode::Extraarg as u32 | (k << 7));
            Some((load, Some(extra)))
        }
        // END RUST
    }

fn load_index(r:&mut Frame,dest:usize,index:usize) -> (out:Result<()>)
    requires
        old(r).pc == old(r).code.len(), old(r).pc+2 <= usize::MAX,
        dest < 255, dest < old(r).regs.len(),
        index < 33554432, index < old(r).constants.len(),
    ensures
        out.is_ok(), final(r).constants@ == old(r).constants@,
        final(r).regs@ == old(r).regs@.update(dest as int,old(r).constants@[index as int]),
        final(r).pc == final(r).code.len(),
        final(r).pc == old(r).pc + (if index < 131072 { 1int } else { 2int }),
        final(r).code@.take(old(r).pc as int) == old(r).code@,
        ({
            let word = final(r).code@[old(r).pc as int];
            &&& a_of(word) == dest
            &&& if index < 131072 { tag(word) == 3 && bx_of(word) == index } else {
                let extra = final(r).code@[old(r).pc + 1];
                tag(word) == 4 && bx_of(word) == 0 && tag(extra) == 84
                    && delta(extra) + 16777215 == index
            }
        }),
{
    let (load, extra) = constant_words(dest,index).unwrap();
    r.code.push(load.0);
    if let Some(extra) = extra {
        r.code.push(extra.0);
    }
    assert(r.code@.take(old(r).pc as int) =~= old(r).code@);
    step(r)
}

pub(super) open spec fn integer_load_words(n: i64, index: usize) -> int {
    if -65535 <= n <= 65536 || index < 131072 { 1 } else { 2 }
}

pub(super) fn lower_integer_literal(r: &mut Frame, dest: u8, n: i64, index: usize)
    -> (out: Result<()>)
    requires
        old(r).pc == old(r).code.len(), old(r).pc + 2 <= usize::MAX,
        dest < 255, dest < old(r).regs@.len(),
        !(-65535 <= n <= 65536) ==> index < 33554432
            && index < old(r).constants@.len() && old(r).constants@[index as int] == Value::Int(n),
    ensures
        out.is_ok(), final(r).pc == final(r).code.len(),
        final(r).pc == old(r).pc + integer_load_words(n, index),
        final(r).constants@ == old(r).constants@,
        final(r).regs@ == old(r).regs@.update(dest as int, Value::Int(n)),
        final(r).code@.take(old(r).pc as int) =~= old(r).code@,
        ({
            let word = final(r).code@[old(r).pc as int];
            &&& a_of(word) == dest
            &&& if -65535 <= n <= 65536 {
                tag(word) == 1 && bx_of(word) == n + 65535
            } else if index < 131072 {
                tag(word) == 3 && bx_of(word) == index
            } else {
                let extra = final(r).code@[old(r).pc + 1];
                tag(word) == 4 && bx_of(word) == 0
                    && tag(extra) == 84 && delta(extra) + 16777215 == index
            }
        }),
{
    if -65535 <= n && n <= 65536 {
        let word = loop_words::bx_word(1, dest, (n + 65535) as usize).unwrap();
        r.code.push(word);
        step(r)
    } else {
        load_index(r, dest as usize, index)
    }
}

// Model HashMap::entry by exact key equality. Float keys contain the
// original binary64 bits. Byte keys compare by contents, not allocation.
enum Key { Nil, Bool(bool), Int(i64), Float(u64), Bytes(Seq<u8>) }
struct Pool<T> { ids:Map<T,int>, slots:Seq<T> }

spec fn coherent<T>(p:Pool<T>) -> bool {
    &&& p.ids.dom().len() == p.slots.len()
    &&& forall |k:T| #[trigger] p.ids.dom().contains(k) ==>
        0 <= p.ids[k] < p.slots.len() && p.slots[p.ids[k]] == k
    &&& forall |j:int| 0 <= j < p.slots.len() ==>
        p.ids.dom().contains(#[trigger] p.slots[j]) && p.ids[p.slots[j]] == j
}

spec fn intern<T>(p:Pool<T>,k:T) -> Pool<T> {
    if p.ids.dom().contains(k) { p }
    else {
        Pool { ids:p.ids.insert(k,p.slots.len() as int), slots:p.slots.push(k) }
    }
}

proof fn append<T>(p:Pool<T>,k:T)
    requires coherent(p),
    ensures
        coherent(intern(p,k)),
        intern(p,k).ids.dom().contains(k),
        intern(p,k).slots[intern(p,k).ids[k]] == k,
        intern(p,k).ids[k] == if p.ids.dom().contains(k) { p.ids[k] } else { p.slots.len() as int },
        forall |j:int| 0 <= j < p.slots.len() ==> #[trigger] intern(p,k).slots[j] == p.slots[j],
{
    let q = intern(p,k);
    if !p.ids.dom().contains(k) {
        assert(q.ids.dom() =~= p.ids.dom().insert(k));
        assert forall |j:int| 0 <= j < q.slots.len() implies
            q.ids.dom().contains(#[trigger] q.slots[j]) && q.ids[q.slots[j]] == j by {
            if j < p.slots.len() {
                assert(q.slots[j] == p.slots[j]);
                assert(p.slots[j] != k);
            }
        }
        assert forall |x:T| #[trigger] q.ids.dom().contains(x) implies
            0 <= q.ids[x] < q.slots.len() && q.slots[q.ids[x]] == x by {
            if x != k { assert(p.ids.dom().contains(x)); }
        }
    }
}

spec fn build<T>(src:Seq<T>) -> Pool<T>
    decreases src.len(),
{
    if src.len() == 0 { Pool {ids:Map::empty(), slots:Seq::empty()} }
    else { intern(build(src.drop_last()),src.last()) }
}

// Every occurrence, including repeats after arbitrary other insertions,
// keeps the index assigned to its first occurrence.
proof fn stable<T>(src:Seq<T>,k:T)
    ensures
        coherent(build(src)), build(src).slots.len() <= src.len(),
        build(src).ids.dom().contains(k) == src.contains(k),
        src.contains(k) ==> build(src).slots[build(src).ids[k]] == k,
        forall |j:int| 0 <= j < src.len() && #[trigger] src[j] == k
            && !src.take(j).contains(k) ==> build(src).ids[k] == build(src.take(j)).slots.len(),
    decreases src.len(),
{
    if src.len() != 0 {
        let prefix = src.drop_last();
        let p = build(prefix);
        let last = src.last();
        stable(prefix,k);
        append(p,last);
        assert(src.contains(k) == (prefix.contains(k) || last == k)) by {
            if src.contains(k) {
                let j = choose |j:int| 0 <= j < src.len() && src[j] == k;
                if j < prefix.len() { assert(prefix[j] == k); }
            }
            if prefix.contains(k) {
                let j = choose |j:int| 0 <= j < prefix.len() && prefix[j] == k;
                assert(src[j] == k);
            }
        }
        assert forall |j:int| 0 <= j < src.len() && #[trigger] src[j] == k
            && !src.take(j).contains(k) implies build(src).ids[k] == build(src.take(j)).slots.len() by {
            if j < prefix.len() {
                assert(prefix[j] == k);
                assert(prefix.take(j) =~= src.take(j));
                assert(prefix.contains(k));
            } else {
                assert(src.take(j) =~= prefix);
            }
        }
    }
}

spec fn represents(ks:Seq<Key>,vs:Seq<Value>) -> bool {
    ks.len() == vs.len() && forall |i:int| 0 <= i < ks.len() && #[trigger] ks[i] is Int ==>
        vs[i] == Value::Int(ks[i]->Int_0)
}

fn interned_integer(r:&mut Frame,dest:usize,index:usize,n:i64,Ghost(src):Ghost<Seq<Key>>)
    -> (out:Result<()>)
    requires
        old(r).pc == old(r).code.len(), old(r).pc+2 <= usize::MAX,
        dest < 255, dest < old(r).regs.len(),
        src.contains(Key::Int(n)),
        index == build(src).ids[Key::Int(n)], index < 33554432,
        represents(build(src).slots,old(r).constants@),
    ensures
        out.is_ok(), final(r).constants@ == old(r).constants@,
        final(r).regs@ == old(r).regs@.update(dest as int,Value::Int(n)),
        final(r).pc == final(r).code.len(),
{
    proof {
        stable(src,Key::Int(n));
        assert(build(src).slots[index as int] == Key::Int(n));
    }
    load_index(r,dest,index)
}

// The compiler migrates eight zero-based keys. The wire codec migrates
// twelve one-based strings. Neither promotes before a full-buffer miss.
type Bytes = Seq<u8>;
enum Catalog<T> { Inline(Seq<T>), Mapped(Map<T,int>) }

spec fn probe<T>(buf:Seq<T>,s:T,i:nat,base:int) -> Option<int>
    decreases buf.len()-i,
{
    if i >= buf.len() { None }
    else if buf[i as int] == s { Some(i as int + base) }
    else { probe(buf,s,i+1,base) }
}

proof fn find<T>(p:Pool<T>,s:T,i:nat,base:int)
    requires coherent(p), i <= p.slots.len(),
    ensures probe(p.slots,s,i,base) ==
        if p.ids.dom().contains(s) && i <= p.ids[s] { Some(p.ids[s]+base) } else { None },
    decreases p.slots.len()-i,
{
    if i < p.slots.len() {
        assert(p.ids[p.slots[i as int]] == i);
        if p.slots[i as int] != s { find(p,s,i+1,base); }
    }
}

spec fn promote<T>(buf:Seq<T>,base:int) -> Map<T,int>
    decreases buf.len(),
{
    if buf.len() == 0 { Map::empty() }
    else { promote(buf.drop_last(),base).insert(buf.last(),buf.len() as int-1+base) }
}

proof fn promoted<T>(p:Pool<T>,n:nat,base:int)
    requires coherent(p), n <= p.slots.len(),
    ensures ({
        let m = promote(p.slots.take(n as int),base);
        forall |s:T| (#[trigger] m.dom().contains(s)
             == (p.ids.dom().contains(s) && p.ids[s] < n))
             && (m.dom().contains(s) ==> m[s] == p.ids[s]+base)
    }),
    decreases n,
{
    if n > 0 {
        promoted(p,(n-1) as nat,base);
        let buf = p.slots.take(n as int);
        assert(buf.drop_last() =~= p.slots.take(n-1));
        assert(buf.last() == p.slots[n-1]);
        assert(p.ids[buf.last()] == n-1);
        let m = promote(buf,base);
        assert forall |s:T| (#[trigger] m.dom().contains(s)
             == (p.ids.dom().contains(s) && p.ids[s] < n))
             && (m.dom().contains(s) ==> m[s] == p.ids[s]+base) by {
            if s != buf.last() {
                assert(m.dom().contains(s) == promote(buf.drop_last(),base).dom().contains(s));
                if p.ids.dom().contains(s) { assert(p.ids[s] != n-1); }
            }
        }
    }
}

spec fn representation<T>(p:Pool<T>,capacity:nat,base:int) -> Catalog<T> {
    if p.slots.len() <= capacity { Catalog::Inline(p.slots) }
    else { Catalog::Mapped(promote(p.slots,base)) }
}

spec fn record<T>(c:Catalog<T>,s:T,capacity:nat,base:int) -> (Catalog<T>,Option<int>) {
    match c {
        Catalog::Inline(buf) => {
            let hit = probe(buf,s,0,base);
            if hit.is_some() { (c,hit) }
            else if buf.len() < capacity { (Catalog::Inline(buf.push(s)),None) }
            else {
                let m = promote(buf,base);
                (Catalog::Mapped(m.insert(s,m.dom().len() as int+base)),None)
            }
        },
        Catalog::Mapped(m) => {
            if m.dom().contains(s) { (c,Some(m[s])) }
            else { (Catalog::Mapped(m.insert(s,m.dom().len() as int+base)),None) }
        },
    }
}

proof fn migrate<T>(p:Pool<T>,s:T,capacity:nat,base:int)
    requires coherent(p),
    ensures
        record(representation(p,capacity,base),s,capacity,base).0 == representation(intern(p,s),capacity,base),
        record(representation(p,capacity,base),s,capacity,base).1 == if p.ids.dom().contains(s) {
            Some(p.ids[s]+base)
        } else { None },
{
    let m = promote(p.slots,base);
    promoted(p,p.slots.len(),base);
    assert(p.slots.take(p.slots.len() as int) =~= p.slots);
    assert(m.dom() =~= p.ids.dom());
    assert(m.dom().len() == p.slots.len());
    find(p,s,0,base);
    if !p.ids.dom().contains(s) {
        assert(p.slots.push(s).drop_last() =~= p.slots);
        assert(promote(p.slots.push(s),base) == m.insert(s,p.slots.len() as int+base));
    }
}


spec fn catalog(p:Pool<Bytes>) -> Catalog<Bytes> { representation(p,12,1) }

spec fn remember(c:Catalog<Bytes>,s:Bytes) -> (Catalog<Bytes>,Option<int>) {
    record(c,s,12,1)
}

proof fn string_id(p:Pool<Bytes>,s:Bytes)
    requires coherent(p),
    ensures
        remember(catalog(p),s).0 == catalog(intern(p,s)),
        remember(catalog(p),s).1 == if p.ids.dom().contains(s) {
            Some(p.ids[s]+1)
        } else { None },
{
    migrate(p,s,12,1);
}

spec fn compiler_index(p:Pool<Key>,k:Key) -> int {
    match record(representation(p,8,0),k,8,0).1 {
        Some(index) => index,
        None => p.slots.len() as int,
    }
}

proof fn compiler_pool(src:Seq<Key>,k:Key)
    ensures ({
        let p = build(src);
        let q = build(src.push(k));
        let index = compiler_index(p,k);
        record(representation(p,8,0),k,8,0).0 == representation(q,8,0)
        && 0 <= index < q.slots.len() && q.ids[k] == index
        && q.slots[index] == k
    }),
{
    stable(src,k);
    migrate(build(src),k,8,0);
    append(build(src),k);
    assert(src.push(k).drop_last() =~= src);
}

// Token boundaries are supplied by the scalar codec. A zero length
// carries an ID, whereas a positive length counts the trailing zero.
struct Token { len:nat, id:int, data:Bytes }

spec fn send(c:Catalog<Bytes>,x:Option<Bytes>) -> (Catalog<Bytes>,Token) {
    match x {
        None => (c,Token {len:0,id:0,data:Seq::empty()}),
        Some(s) => {
            let (next,id) = remember(c,s);
            match id {
                Some(i) => (next,Token {len:0,id:i,data:Seq::empty()}),
                None => (next,Token {len:s.len()+1,id:0,data:s.push(0)}),
            }
        },
    }
}

spec fn read(slots:Seq<Bytes>,t:Token) -> Option<(Seq<Bytes>,Option<Bytes>)> {
    if t.len == 0 {
        if t.id == 0 { Some((slots,None)) }
        else if 1 <= t.id <= slots.len() { Some((slots,Some(slots[t.id-1]))) }
        else { None }
    } else if t.len == t.data.len() && t.data.last() == 0 {
        let raw = t.data.drop_last();
        Some((slots.push(raw),Some(raw)))
    } else { None }
}

spec fn encode(c:Catalog<Bytes>,src:Seq<Option<Bytes>>) -> Seq<Token>
    decreases src.len(),
{
    if src.len() == 0 { Seq::empty() }
    else {
        let (next,t) = send(c,src[0]);
        seq![t] + encode(next,src.drop_first())
    }
}

spec fn decode_stream(slots:Seq<Bytes>,wire:Seq<Token>) -> Option<Seq<Option<Bytes>>>
    decreases wire.len(),
{
    if wire.len() == 0 { Some(Seq::empty()) }
    else {
        match read(slots,wire[0]) {
            None => None,
            Some((new_slots,x)) => match decode_stream(new_slots,wire.drop_first()) {
                None => None,
                Some(xs) => Some(seq![x] + xs),
            },
        }
    }
}

proof fn string_round_trip(p:Pool<Bytes>,src:Seq<Option<Bytes>>)
    requires coherent(p),
    ensures decode_stream(p.slots,encode(catalog(p),src)) == Some(src),
    decreases src.len(),
{
    if src.len() == 0 {
        assert(src =~= Seq::<Option<Bytes>>::empty());
    } else {
        let x = src[0];
        let next = if x.is_some() { intern(p,x.unwrap()) } else { p };
        let (c,t) = send(catalog(p),x);
        if let Some(s) = x {
            string_id(p,s);
            append(p,s);
            assert(s.push(0).drop_last() =~= s);
        }
        assert(c == catalog(next));
        assert(read(p.slots,t) == Some((next.slots,x)));
        let wire = encode(catalog(p),src);
        assert(wire[0] == t);
        assert(wire.drop_first() =~= encode(c,src.drop_first()));
        string_round_trip(next,src.drop_first());
        assert(seq![x] + src.drop_first() =~= src);
    }
}

// References consume the full byte budget again, even when the wire
// representation contains only a zero length and a previous index.
spec fn charge(x:Option<Bytes>) -> nat {
    if x.is_some() { x.unwrap().len() } else { 0 }
}

spec fn total(src:Seq<Option<Bytes>>) -> nat
    decreases src.len(),
{
    if src.len() == 0 { 0 }
    else { charge(src[0]) + total(src.drop_first()) }
}

spec fn checked(slots:Seq<Bytes>,wire:Seq<Token>,budget:nat) -> Option<nat>
    decreases wire.len(),
{
    if wire.len() == 0 { Some(budget) }
    else {
        let t = wire[0];
        if t.len > u64::MAX || t.id < 0 || t.id > u64::MAX { None }
        else {
            match read(slots,t) {
                None => None,
                Some((next,x)) => {
                    if charge(x) > budget { None }
                    else { checked(next,wire.drop_first(),(budget-charge(x)) as nat) }
                },
            }
        }
    }
}

proof fn checked_stream(p:Pool<Bytes>,src:Seq<Option<Bytes>>,budget:nat)
    requires
        coherent(p), budget < u64::MAX, p.slots.len()+src.len() <= u64::MAX,
    ensures
        checked(p.slots,encode(catalog(p),src),budget) ==
            if total(src) <= budget { Some((budget-total(src)) as nat) } else { None },
    decreases src.len(),
{
    if src.len() > 0 {
        let x = src[0];
        let next = if x.is_some() { intern(p,x.unwrap()) } else { p };
        let (c,t) = send(catalog(p),x);
        if let Some(s) = x {
            string_id(p,s);
            append(p,s);
            assert(s.push(0).drop_last() =~= s);
        }
        assert(c == catalog(next));
        assert(read(p.slots,t) == Some((next.slots,x)));
        let wire = encode(catalog(p),src);
        assert(wire[0] == t);
        assert(wire.drop_first() =~= encode(c,src.drop_first()));
        if charge(x) <= budget {
            assert(t.len <= u64::MAX && 0 <= t.id <= u64::MAX);
            checked_stream(next,src.drop_first(),(budget-charge(x)) as nat);
        }
    }
}

    fn string_budget(remaining: usize, len: usize) -> (left: Option<usize>)
        ensures left.is_some() == (len <= remaining),
            left.is_some() ==> left.unwrap() == remaining-len,
    {
        // START RUST
        remaining.checked_sub(len)
        // END RUST
    }

    fn string_field(n: usize) -> (value: u64)
        requires n < u64::MAX,
        ensures value == n+1, value > 0,
    {
        // START RUST
        n as u64 + 1
        // END RUST
    }

// A successful charged write uses the same length or earlier identifier
// as send. The reader charges the decoded raw value in both branches.
fn charged_token(remaining:usize,len:usize,slot:Option<usize>,Ghost(p):Ghost<Pool<Bytes>>,
                 Ghost(s):Ghost<Bytes>) -> (out:Option<(usize,u64,u64)>)
    requires
        remaining < u64::MAX, len == s.len(),
        coherent(p), p.slots.len() <= u64::MAX,
        slot.is_some() == p.ids.dom().contains(s),
        slot.is_some() ==> slot.unwrap() == p.ids[s],
    ensures
        out.is_some() == (charge(Some(s)) <= remaining),
        out.is_some() ==> ({
            let t = send(catalog(p),Some(s)).1;
            out.unwrap().0 == remaining-s.len()
                && out.unwrap().1 == t.len && out.unwrap().2 == t.id
        }),
{
    let left = string_budget(remaining,len)?;
    proof { string_id(p,s); }
    if let Some(i) = slot {
        Some((left,0,string_field(i)))
    } else {
        Some((left,string_field(len),0))
    }
}
// Start after the literal's length field. A successful reservation
// changes capacity only. The wire projection observes the bytes and
// the literal end marker, never the capacity.
fn reserved_literal_write(
    data: &mut Vec<u8>, literal: &[u8], capacity: usize, framed: bool,
) -> (out: (Option<usize>, Option<u32>))
    requires
        old(data)@.len() <= capacity,
        old(data)@.len() + literal@.len() + 1 <= 64 * 1024 * 1024,
        usize::MAX >= 64 * 1024 * 1024 + 64,
    ensures
        final(data)@ =~= old(data)@ + literal@ + seq![0u8],
        out.0 == if literal@.len() > capacity { Some((literal@.len() + 64) as usize) } else { None },
        out.1 == if framed {
            Some((final(data)@.len() as u32) | 0x8000_0000u32)
        } else { None },
{
    let request = if literal.len() > capacity { Some(literal.len() + 64) } else { None };
    let mut i = 0;
    while i < literal.len()
        invariant
            i <= literal@.len(),
            data@ =~= old(data)@ + literal@.take(i as int),
            old(data)@.len() + literal@.len() + 1 <= 64 * 1024 * 1024,
            usize::MAX >= 64 * 1024 * 1024 + 64,
        decreases literal@.len() - i,
    {
        data.push(literal[i]);
        i += 1;
    }
    data.push(0);
    let end = if framed { Some((data.len() as u32) | 0x8000_0000) } else { None };
    (request, end)
}

proof fn literal_end_payload(end: u32)
    requires end <= 64 * 1024 * 1024,
    ensures
        ((end | 0x8000_0000u32) >> 31) == 1,
        ((end | 0x8000_0000u32) & 0x7fff_ffffu32) == end,
{
    assert(end <= 0x7fff_ffffu32);
    assert(((end | 0x8000_0000u32) >> 31) == 1
        && ((end | 0x8000_0000u32) & 0x7fff_ffffu32) == end) by(bit_vector)
        requires end <= 0x7fff_ffffu32;
}

}
