//! Shared register/upvalue bindings and raw table operations. A cell
//! index represents slot identity. The append log models raw writes
//! and known metatable changes; weak keys and values are not modeled.
use vstd::prelude::*;

verus! {
use super::Value;

#[derive(Clone, Copy, Structural, PartialEq, Eq)]
struct Address { table:usize, key:Value }

#[derive(Clone, Copy)]
enum Entry {
    Write { at: Address, value: Value },
    Metatable { table: usize, meta: Option<usize> },
    Closers(Ghost<Seq<usize>>),
    OpenCells(Ghost<Set<int>>),
    DetachedCells(Ghost<Map<int,Value>>),
    CloseError(Value),
}

// No metadata observation is different from a known absent metatable.
closed spec fn no_metatable(log:Seq<Entry>,table:usize) -> bool
    decreases log.len(),
{
    if log.len()==0 { false }
    else if let Entry::Metatable {table:t,meta}=log.last() {
        if t==table {meta.is_none()} else {no_metatable(log.drop_last(),table)}
    } else { no_metatable(log.drop_last(),table) }
}

proof fn no_metatable_after(log:Seq<Entry>,e:Entry,table:usize)
    ensures no_metatable(log.push(e),table)==match e {
        Entry::Metatable {table:t,meta} if t==table => meta.is_none(),
        _ => no_metatable(log,table),
    },
{
    assert(log.push(e).drop_last() =~= log);
}

// A snapshot and its source Store share the close stack. Raw table
// reads skip its entries, and only TBC/CLOSE may change the stack.
#[verifier::opaque]
spec fn close_slots(log: Seq<Entry>) -> Seq<usize>
    decreases log.len(),
{
    if log.len() == 0 { Seq::empty() }
    else if let Entry::Closers(slots) = log.last() { slots@ }
    else { close_slots(log.drop_last()) }
}

proof fn close_slots_after(log: Seq<Entry>, entry: Entry)
    ensures close_slots(log.push(entry)) == match entry { Entry::Closers(s) => s@, _ => close_slots(log) },
{
    reveal_with_fuel(close_slots, 1);
    assert(log.push(entry).drop_last() =~= log);
}

struct Layout {
    strings:Vec<Vec<u8>>,
    descriptors:Vec<Vec<capture::Descriptor>>,
    bodies:Vec<crate::Frame>,
    arity:Vec<usize>,
    budget:Vec<usize>,
    hidden:bool,
    fixed:usize,
    args:Vec<Value>,
    n_token:u64,
    regs:Vec<usize>,
    up:Vec<usize>,
    constants:Vec<Value>,
}

struct State {
    next:usize,
    cells:Vec<Value>,
    log:Vec<Entry>,
}

#[derive(Clone, Copy)]
enum Source { Reg(usize), Up(usize), Constant(usize), Immediate(u8) }

#[derive(Clone, Copy)]
enum Action {
    Copy(usize,usize,bool),
    Load(usize,Source,Source,bool),
    Store(Source,Source,Source),
}

spec fn decode_spec(word:u32) -> Action {
    let a = ((word >> 7) & 255u32) as usize;
    let b = ((word >> 16) & 255u32) as usize;
    let c = ((word >> 24) & 255u32) as usize;
    let val = if word & 32768u32 == 0 { Source::Reg(c) } else { Source::Constant(c) };
    match word & 127u32 {
        9 => Action::Copy(a,b,false),
        10 => Action::Copy(a,b,true),
        11 => Action::Load(a,Source::Up(b),Source::Constant(c),false),
        12 => Action::Load(a,Source::Reg(b),Source::Reg(c),false),
        13 => Action::Load(a,Source::Reg(b),Source::Immediate(c as u8),false),
        14 => Action::Load(a,Source::Reg(b),Source::Constant(c),false),
        15 => Action::Store(Source::Up(a),Source::Constant(b),val),
        16 => Action::Store(Source::Reg(a),Source::Reg(b),val),
        17 => Action::Store(Source::Reg(a),Source::Immediate(b as u8),val),
        18 => Action::Store(Source::Reg(a),Source::Constant(b),val),
        _ => Action::Load(a,Source::Reg(b),Source::Constant(c),true),
    }
}

spec fn supported(w:u32) -> bool { 9 <= (w & 127u32) <= 18 || (w & 127u32)==20 }

fn decode(word:u32) -> (out:Action)
    requires supported(word),
    ensures out == decode_spec(word),
{
    let a = ((word >> 7) & 255) as usize;
    let b = ((word >> 16) & 255) as usize;
    let c = ((word >> 24) & 255) as usize;
    let tag = word & 127;
    match tag {
        9 | 10 => Action::Copy(a,b,tag==10),
        15 | 16 | 17 | 18 => {
            let base = if tag==15 { Source::Up(a) } else { Source::Reg(a) };
            let key = match tag {
                16 => Source::Reg(b),
                17 => Source::Immediate(b as u8),
                _ => Source::Constant(b),
            };
            let value = if word & 32768 != 0 { Source::Constant(c) } else { Source::Reg(c) };
            Action::Store(base,key,value)
        }
        _ => {
            let base = if tag==11 { Source::Up(b) } else { Source::Reg(b) };
            let key = match tag {
                12 => Source::Reg(c),
                13 => Source::Immediate(c as u8),
                _ => Source::Constant(c),
            };
            Action::Load(a,base,key,tag==20)
        }
    }
}

spec fn readable(l:&Layout, cells:Seq<Value>, src:Source) -> bool {
    match src {
        Source::Reg(i) => i<l.regs.len() && l.regs@[i as int]<cells.len(),
        Source::Up(i) => i<l.up.len() && l.up@[i as int]<cells.len(),
        Source::Constant(i) => i<l.constants.len(),
        Source::Immediate(_) => true,
    }
}

spec fn read(l:&Layout, cells:Seq<Value>, src:Source) -> Value {
    match src {
        Source::Reg(i) => cells[l.regs@[i as int] as int],
        Source::Up(i) => cells[l.up@[i as int] as int],
        Source::Constant(i) => l.constants@[i as int],
        Source::Immediate(i) => Value::Int(i as i64),
    }
}

fn resolve(l:&Layout, cells:&Vec<Value>, src:Source) -> (v:Value)
    requires readable(l,cells@,src),
    ensures v == read(l,cells@,src),
{
    match src {
        Source::Reg(i) => cells[l.regs[i]],
        Source::Up(i) => cells[l.up[i]],
        Source::Constant(i) => l.constants[i],
        Source::Immediate(i) => Value::Int(i as i64),
    }
}

// Exact integer binary64 keys alias integer keys, including both zeros.
pub(super) open spec fn float_key(bits:u64) -> Option<Value> {
    let mag=bits & 0x7fff_ffff_ffff_ffffu64;
    let e=mag >> 52u64;
    let sig=(mag & 0x000f_ffff_ffff_ffffu64) | (1u64 << 52u64);
    let neg=bits>>63u64!=0;
    if mag>0x7ff0_0000_0000_0000u64 { None }
    else if mag==0 { Some(Value::Int(0)) }
    else if !(1023<=e<=1086) { Some(Value::FloatBits(bits)) }
    else {
        let n=if e<=1075 { sig >> ((1075-e) as u64) } else { sig << ((e-1075) as u64) };
        if (e<=1075 && (n << ((1075-e) as u64))!=sig) || (!neg && n>i64::MAX as u64)
            || (neg && n>(1u64<<63u64)) { Some(Value::FloatBits(bits)) }
        else { Some(Value::Int(if neg { (-(n as int)) as i64 } else { n as i64 })) }
    }
}

pub(super) open spec fn table_key(v:Value) -> Option<Value> {
    match v {
        Value::Nil => None,
        Value::FloatBits(bits) => float_key(bits),
        Value::FloatImmediate(n) => Some(Value::Int(n)),
        _ => Some(v),
    }
}

fn normalize_key(v:Value) -> (out:Option<Value>)
    ensures out==table_key(v),
{
    match v {
        Value::Nil => None,
        Value::FloatImmediate(n) => Some(Value::Int(n)),
        Value::FloatBits(bits) => {
            let mag=bits & 0x7fff_ffff_ffff_ffffu64;
            if mag>0x7ff0_0000_0000_0000u64 { return None; }
            if mag==0 { return Some(Value::Int(0)); }
            let e=mag >> 52u64;
            if !(1023<=e && e<=1086) { return Some(v); }
            let sig=(mag & 0x000f_ffff_ffff_ffffu64) | (1u64 << 52u64);
            let n=if e<=1075 {
                let shift=1075-e;
                let n=sig >> shift;
                if (n << shift)!=sig { return Some(v); }
                n
            } else { sig << (e-1075) };
            let neg=bits>>63u64!=0;
            if (!neg && n>i64::MAX as u64) || (neg && n>(1u64<<63u64)) { return Some(v); }
            Some(Value::Int(if neg { (-(n as i128)) as i64 } else { n as i64 }))
        },
        _ => Some(v),
    }
}

spec fn same_address(a:Address,b:Address) -> bool {
    a.table==b.table && table_key(a.key).is_some() && table_key(a.key)==table_key(b.key)
}

// A nil write shadows every earlier binding, including a non-nil one.
spec fn raw(log:Seq<Entry>, addr:Address) -> Value
    decreases log.len()
{
    if log.len()==0 { Value::Nil } else {
        match log.last() {
            Entry::Write { at, value } if same_address(at, addr) => value,
            _ => raw(log.drop_last(),addr),
        }
    }
}

fn lookup(log:&Vec<Entry>, addr:Address) -> (v:Value)
    ensures v==raw(log@,addr),
{
    let key=normalize_key(addr.key);
    let mut n=log.len();
    assert(log@.take(n as int) =~= log@);
    while n > 0
        invariant n<=log.len(), key==table_key(addr.key), raw(log@.take(n as int),addr)==raw(log@,addr),
        decreases n,
    {
        let ghost prefix = log@.take(n as int);
        n-=1;
        let e=log[n];
        assert(prefix.last()==e);
        if let Entry::Write { at, value } = e {
            let hit=at.table==addr.table && key.is_some() && normalize_key(at.key)==key;
            assert(hit == same_address(at,addr));
            if hit { return value; }
        }
        assert(prefix.drop_last() =~= log@.take(n as int));
    }
    Value::Nil
}

proof fn last_write(log:Seq<Entry>, entry:Entry, addr:Address)
    ensures raw(log.push(entry),addr) == match entry {
        Entry::Write { at, value } if same_address(at,addr) => value, _ => raw(log,addr),
    },
{
    assert(log.push(entry).drop_last() =~= log);
}

spec fn supported_key(v:Value) -> bool { table_key(v).is_some() }

spec fn valid(l:&Layout, cells:Seq<Value>, action:Action) -> bool {
    match action {
        Action::Copy(a,b,_) => readable(l,cells,Source::Reg(a)) && readable(l,cells,Source::Up(b)),
        Action::Load(a,base,key,copy) =>
            readable(l,cells,base) && read(l,cells,base) is Table
            && readable(l,cells,key)
            && readable(l,cells,Source::Reg(a))
            && (!copy || (a < usize::MAX && readable(l,cells,Source::Reg((a+1) as usize)))),
        Action::Store(base,key,value) =>
            readable(l,cells,base) && read(l,cells,base) is Table
            && readable(l,cells,key) && supported_key(read(l,cells,key))
            && readable(l,cells,value),
    }
}

spec fn writes(l:&Layout, cells:Seq<Value>, log:Seq<Entry>, action:Action) -> Seq<Value> {
    match action {
        Action::Copy(a,b,to_up) => {
            let i=l.regs@[a as int] as int;
            let j=l.up@[b as int] as int;
            if to_up { cells.update(j,cells[i]) } else { cells.update(i,cells[j]) }
        },
        Action::Load(a,base,key,copy) => {
            let table=read(l,cells,base);
            let addr=Address{table:table->Table_0,key:read(l,cells,key)};
            let before=if copy { cells.update(l.regs@[a+1] as int,table) } else { cells };
            before.update(l.regs@[a as int] as int,raw(log,addr))
        },
        Action::Store(_,_,_) => cells,
    }
}

spec fn stores(l:&Layout, cells:Seq<Value>, log:Seq<Entry>, action:Action) -> Seq<Entry> {
    match action {
        Action::Store(base,key,value) => {
            let addr=Address{table:read(l,cells,base)->Table_0,key:read(l,cells,key)};
            log.push(Entry::Write {at:addr,value:read(l,cells,value)})
        },
        _ => log,
    }
}

proof fn stores_keep_registrations(l:&Layout,cells:Seq<Value>,log:Seq<Entry>,action:Action)
    ensures close_slots(stores(l,cells,log,action)) == close_slots(log),
        capture::open_slots(stores(l,cells,log,action))==capture::open_slots(log),
{
    if let Action::Store(base,key,value) = action {
        let at = Address{table:read(l,cells,base)->Table_0,key:read(l,cells,key)};
        let entry=Entry::Write {at,value:read(l,cells,value)};
        close_slots_after(log,entry);
        capture::open_after(log,entry);
    }
}

fn step(l:&Layout, s:&mut State, word:u32)
    requires supported(word), valid(l,old(s).cells@,decode_spec(word)),
    ensures
        final(s).next == old(s).next,
        final(s).cells@ == writes(l,old(s).cells@,old(s).log@,decode_spec(word)),
        final(s).log@ == stores(l,old(s).cells@,old(s).log@,decode_spec(word)),
{
    match decode(word) {
        Action::Copy(a,b,to_up) => {
            let (dst,src) = if to_up { (l.up[b],l.regs[a]) } else { (l.regs[a],l.up[b]) };
            let v=s.cells[src];
            s.cells.set(dst,v);
        }
        Action::Load(a,base,key,copy) => {
            let table=resolve(l,&s.cells,base);
            let k=resolve(l,&s.cells,key);
            if let Value::Table(t)=table {
                if copy { s.cells.set(l.regs[a+1],table); }
                let v=lookup(&s.log,Address{table:t,key:k});
                s.cells.set(l.regs[a],v);
            }
        }
        Action::Store(base,key,value) => {
            let table=resolve(l,&s.cells,base);
            let k=resolve(l,&s.cells,key);
            let v=resolve(l,&s.cells,value);
            if let Value::Table(t)=table {
                s.log.push(Entry::Write {at:Address{table:t,key:k},value:v});
            }
        }
    }
}

// The next instruction may read the same cell through another binding.
proof fn effect_of_copy(l:&Layout,cells:Seq<Value>,log:Seq<Entry>,
                         a:usize,b:usize,to_up:bool,i:int)
    requires valid(l,cells,Action::Copy(a,b,to_up)), 0 <= i < cells.len(),
    ensures ({
        let reg = l.regs@[a as int] as int;
        let up = l.up@[b as int] as int;
        let dst = if to_up {up} else {reg};
        let src = if to_up {reg} else {up};
        writes(l,cells,log,Action::Copy(a,b,to_up))[i]
           == if i==dst {cells[src]} else {cells[i]}
    }),
{}

// A read following a store can use a different source for the same
// table and key. Deleting the binding makes this lookup return nil.
proof fn store_then_read(l:&Layout,cells:Seq<Value>,log:Seq<Entry>,
                         base:Source,key:Source,value:Source,
                         dst:usize,other_base:Source,other_key:Source)
    requires
        valid(l,cells,Action::Store(base,key,value)),
        valid(l,cells,Action::Load(dst,other_base,other_key,false)),
        read(l,cells,base)==read(l,cells,other_base),
        read(l,cells,key)==read(l,cells,other_key),
    ensures ({
        let next=stores(l,cells,log,Action::Store(base,key,value));
        let result=writes(l,cells,next,Action::Load(dst,other_base,other_key,false));
        result[l.regs@[dst as int] as int] == read(l,cells,value)
    }),
{
    let addr=Address{table:read(l,cells,base)->Table_0,key:read(l,cells,key)};
    last_write(log,Entry::Write {at:addr,value:read(l,cells,value)},addr);
}

spec fn trace(l:&Layout,cells:Seq<Value>,log:Seq<Entry>,code:Seq<u32>)
    -> Option<(Seq<Value>,Seq<Entry>)>
    decreases code.len()
{
    if code.len()==0 { Some((cells,log)) }
    else {
        let op=decode_spec(code[0]);
        if supported(code[0]) && valid(l,cells,op) {
            trace(l,writes(l,cells,log,op),stores(l,cells,log,op),code.drop_first())
        } else { None }
    }
}

fn execute(l:&Layout,s:&mut State,code:&Vec<u32>)
    requires trace(l,old(s).cells@,old(s).log@,code@).is_some(),
    ensures trace(l,old(s).cells@,old(s).log@,code@)
        == Some((final(s).cells@,final(s).log@)),
{
    let mut pc = 0usize;
    let ghost expected = trace(l,s.cells@,s.log@,code@);
    assert(code@.skip(0) =~= code@);
    while pc < code.len()
        invariant
            pc <= code.len(), expected.is_some(),
            trace(l,s.cells@,s.log@,code@.skip(pc as int)) == expected,
        decreases code.len()-pc,
    {
        let ghost rest = code@.skip(pc as int);
        assert(rest[0]==code@[pc as int]);
        assert(rest.drop_first() =~= code@.skip(pc+1));
        step(l,s,code[pc]);
        pc+=1;
    }
}
}

#[path = "interleave.rs"]
mod interleave;
pub(crate) use interleave::expression::Proto as LoweringProto;

#[path = "variadic.rs"]
mod variadic;

#[path = "capture.rs"]
mod capture;

#[path = "constructor.rs"]
mod constructor;

#[path = "calls.rs"]
mod calls;

#[path = "numeric.rs"]
mod numeric;

#[path = "strings.rs"]
mod strings;

#[path = "fallback.rs"]
mod fallback;

#[path = "exchange.rs"]
pub(crate) mod exchange;
