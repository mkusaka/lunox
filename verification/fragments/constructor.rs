//! Successful fresh table allocation and fixed-count raw list writes.
//! IDs are supplied in increasing order. The write log gives an
//! extensional table view, independent of array/hash storage.
use super::{Address,Entry,Layout,State,raw,last_write};
use crate::{Instruction,Value,tag,a_of,delta};
use vstd::prelude::*;

#[path = "../../src/kernels/constructor.rs"]
mod kernels;
pub(crate) use kernels::*;

verus! {
pub(super) open spec fn supported(w:u32) -> bool {
    tag(w) == 19 || tag(w) == 78
}

pub(super) open spec fn extended(w:u32) -> bool {
    tag(w) == 19 || w & (1u32 << 15) != 0
}

pub(super) open spec fn high(w:u32,code:Seq<u32>,pc:int) -> int {
    if extended(w) { delta(code[pc+1])+16777215 } else { 0 }
}

pub(super) open spec fn count(w:u32) -> int { ((w >> 16) & 63u32) as int }
pub(super) open spec fn offset(w:u32,hi:int) -> int { ((w >> 22) & 1023u32) as int + hi*1024 }

spec fn older(e: Entry, id: usize) -> bool {
    !(e matches Entry::Write { at, .. } && at.table >= id)
        && !(e matches Entry::Metatable { table, meta } && (table>=id || meta.is_some() && meta.unwrap()>=id))
}

spec fn unused(log:Seq<Entry>,id:usize) -> bool {
    forall |i:int| 0 <= i < log.len() ==> #[trigger] older(log[i], id)
}

spec fn prior(values:Seq<Value>,id:usize) -> bool {
    forall |i:int| 0 <= i < values.len() && #[trigger] values[i] is Table
        ==> values[i]->Table_0 < id
}

pub(super) closed spec fn fresh(l:&Layout,cells:Seq<Value>,log:Seq<Entry>,id:usize) -> bool {
    &&& id < usize::MAX
    &&& prior(cells,id) && prior(l.constants@,id) && prior(l.args@,id)
    &&& unused(log,id)
    &&& forall |i:int| 0 <= i < log.len() ==> match #[trigger] log[i] {
        Entry::Write { at, value } => (at.key is Table ==> at.key->Table_0 < id)
            && (value is Table ==> value->Table_0 < id),
        Entry::CloseError(v) => v is Table ==> v->Table_0 < id,
        Entry::Closers(_) | Entry::OpenCells(_) => true,
        Entry::DetachedCells(cells) => forall |i:int| cells@.dom().contains(i) && #[trigger] cells@[i] is Table
            ==> cells@[i]->Table_0<id,
        _ => true,
    }
}

pub(super) proof fn fresh_next(l:&Layout,cells:Seq<Value>,log:Seq<Entry>,id:usize)
    requires fresh(l,cells,log,id), id+1<usize::MAX,
    ensures fresh(l,cells,log,(id+1) as usize),
{
    let next=(id+1) as usize;
    assert forall |i:int| 0<=i<log.len() implies #[trigger] older(log[i],next) by {
        assert(older(log[i],id));
    }
    assert forall |i:int| 0<=i<cells.len() && #[trigger] cells[i] is Table implies cells[i]->Table_0<next by {
        assert(prior(cells,id));
    }
    assert forall |i:int| 0<=i<l.constants.len() && #[trigger] l.constants@[i] is Table implies l.constants@[i]->Table_0<next by {
        assert(prior(l.constants@,id));
    }
    assert forall |i:int| 0<=i<l.args.len() && #[trigger] l.args@[i] is Table implies l.args@[i]->Table_0<next by {
        assert(prior(l.args@,id));
    }
}

pub(super) proof fn fresh_empty(l:&Layout,cells:Seq<Value>,id:usize)
    requires id<usize::MAX, l.constants@.len()==0, l.args@.len()==0,
        forall |i:int| 0<=i<cells.len() && #[trigger] cells[i] is Table ==> cells[i]->Table_0<id,
    ensures fresh(l,cells,Seq::empty(),id),
{}

pub(super) proof fn fresh_append(l:&Layout,cells:Seq<Value>,log:Seq<Entry>,e:Entry,id:usize)
    requires fresh(l,cells,log,id), match e {
        Entry::Write {at,value} => at.table<id && (at.key is Table ==> at.key->Table_0<id)
            && (value is Table ==> value->Table_0<id),
        Entry::Metatable {table,meta} => table<id && (meta.is_some() ==> meta.unwrap()<id),
        _ => false,
    },
    ensures fresh(l,cells,log.push(e),id),
{
    assert forall |i:int| 0<=i<log.push(e).len() implies #[trigger] older(log.push(e)[i],id) by {
        if i<log.len() { assert(log.push(e)[i]==log[i]); }
        else { assert(log.push(e)[i]==e); }
    }
}

// Derive emptiness from address separation, without assuming the raw
// lookup result or adding artificial initialization writes.
proof fn empty(log:Seq<Entry>,id:usize,key:Value)
    requires unused(log,id),
    ensures raw(log,Address{table:id,key}) == Value::Nil,
    decreases log.len(),
{
    if log.len() != 0 {
        assert(older(log.last(), id));
        assert forall |i:int| 0 <= i < log.drop_last().len()
            implies #[trigger] older(log.drop_last()[i], id) by {
            assert(log.drop_last()[i] == log[i]);
        }
        empty(log.drop_last(),id,key);
    }
}

pub(super) proof fn fresh_refs(l:&Layout,cells:Seq<Value>,log:Seq<Entry>,id:usize)
    requires fresh(l,cells,log,id),
    ensures !cells.contains(Value::Table(id)), !l.args@.contains(Value::Table(id)),
        forall |i:int| 0<=i<log.len() ==> match #[trigger] log[i] {
            Entry::Write {at,value} => at.key!=Value::Table(id) && value!=Value::Table(id),
            Entry::Metatable {meta,..} => meta!=Some(id),
            Entry::CloseError(value) => value!=Value::Table(id),
            _ => true,
        },
{
    if cells.contains(Value::Table(id)) {
        let i=choose |i:int| 0<=i<cells.len() && cells[i]==Value::Table(id);
        assert(cells[i]->Table_0<id);
    }
    if l.args@.contains(Value::Table(id)) {
        let i=choose |i:int| 0<=i<l.args.len() && l.args@[i]==Value::Table(id);
        assert(l.args@[i]->Table_0<id);
    }
    assert forall |i:int| 0<=i<log.len() implies match #[trigger] log[i] {
        Entry::Write {at,value} => at.key!=Value::Table(id) && value!=Value::Table(id),
        Entry::Metatable {meta,..} => meta!=Some(id),
        Entry::CloseError(value) => value!=Value::Table(id),
        _ => true,
    } by { assert(older(log[i],id)); }
}

pub(super) proof fn fresh_owners(l:&Layout,cells:Seq<Value>,log:Seq<Entry>,id:usize)
    requires fresh(l,cells,log,id),
    ensures id<usize::MAX, forall |i:int| 0<=i<log.len() ==> match #[trigger] log[i] {
        Entry::Write {at,..} => at.table!=id,
        Entry::Metatable {table,..} => table!=id,
        _ => true,
    },
{
    assert forall |i:int| 0<=i<log.len() implies match #[trigger] log[i] {
        Entry::Write {at,..} => at.table!=id,
        Entry::Metatable {table,..} => table!=id,
        _ => true,
    } by { assert(older(log[i],id)); }
}

pub(super) proof fn fresh_fields(l:&Layout,cells:Seq<Value>,log:Seq<Entry>,id:usize)
    requires fresh(l,cells,log,id),
    ensures forall |key:Value| #[trigger] raw(log,Address {table:id,key})==Value::Nil,
{
    assert forall |key:Value| #[trigger] raw(log,Address {table:id,key})==Value::Nil by {
        empty(log,id,key);
    }
}

spec fn stores(log:Seq<Entry>,cells:Seq<Value>,a:int,base:int,n:nat) -> Seq<Entry>
    decreases n,
{
    if n == 0 { log }
    else {
        let at = Address{table:cells[a]->Table_0,key:Value::Int((base+n) as i64)};
        stores(log,cells,a,base,(n-1) as nat).push(Entry::Write {at,value:cells[a+n]})
    }
}

proof fn stores_keep_registrations(log:Seq<Entry>,cells:Seq<Value>,a:int,base:int,n:nat)
    ensures super::close_slots(stores(log,cells,a,base,n)) == super::close_slots(log),
        super::capture::open_slots(stores(log,cells,a,base,n))==super::capture::open_slots(log),
    decreases n,
{
    if n > 0 {
        let prefix = stores(log,cells,a,base,(n-1) as nat);
        let entry = Entry::Write { at: Address{table:cells[a]->Table_0,key:Value::Int((base+n) as i64)}, value:cells[a+n] };
        stores_keep_registrations(log,cells,a,base,(n-1) as nat);
        super::close_slots_after(prefix,entry);
        super::capture::open_after(prefix,entry);
    }
}

pub(super) proof fn effect_keeps_registrations(cells:Seq<Value>,log:Seq<Entry>,id:usize,w:u32,hi:int)
    requires supported(w),
    ensures super::close_slots(effect(cells,log,id,w,hi).1) == super::close_slots(log),
        super::capture::open_slots(effect(cells,log,id,w,hi).1)==super::capture::open_slots(log),
{
    if tag(w) == 78 {
        stores_keep_registrations(log,cells,a_of(w),offset(w,hi),count(w) as nat);
    }
}

// Source publication of a batch, in list order, without reference to registers.
pub(super) closed spec fn publish_values(log:Seq<Entry>,id:usize,base:int,values:Seq<Value>,n:nat) -> Seq<Entry>
    decreases n,
{
    if n==0 { log }
    else {
        let at=Address{table:id,key:Value::Int((base+n) as i64)};
        publish_values(log,id,base,values,(n-1) as nat).push(Entry::Write {at,value:values[n-1]})
    }
}

pub(super) proof fn publish_keeps_registrations(log:Seq<Entry>,id:usize,base:int,values:Seq<Value>,n:nat)
    ensures super::close_slots(publish_values(log,id,base,values,n))==super::close_slots(log),
        super::capture::open_slots(publish_values(log,id,base,values,n))==super::capture::open_slots(log),
    decreases n,
{
    if n>0 {
        let prefix=publish_values(log,id,base,values,(n-1) as nat);
        let record=Entry::Write {at:Address{table:id,key:Value::Int((base+n) as i64)},value:values[n-1]};
        publish_keeps_registrations(log,id,base,values,(n-1) as nat);
        super::close_slots_after(prefix,record);
        super::capture::open_after(prefix,record);
    }
}

pub(super) proof fn publish_next(log:Seq<Entry>,id:usize,base:int,values:Seq<Value>,n:nat)
    ensures publish_values(log,id,base,values,n+1)==publish_values(log,id,base,values,n).push(Entry::Write {
        at:Address {table:id,key:Value::Int((base+n+1) as i64)},value:values[n as int],
    }),
{ reveal(publish_values); }

pub(super) proof fn publish_one(log:Seq<Entry>,id:usize,value:Value)
    ensures publish_values(log,id,0,seq![value],1)==log.push(Entry::Write {
        at:Address {table:id,key:Value::Int(1)},value,
    }),
{ reveal_with_fuel(publish_values,2); }

pub(super) proof fn publish_empty(log:Seq<Entry>,id:usize,base:int,values:Seq<Value>)
    ensures publish_values(log,id,base,values,0)==log,
{
}

proof fn stores_publish(log:Seq<Entry>,cells:Seq<Value>,a:int,base:int,n:nat,values:Seq<Value>)
    requires 0<=a<=a+n<cells.len(), cells[a] is Table, n<=values.len(),
        forall |i:int| 0<=i<n ==> #[trigger] cells[a+1+i]==values[i],
    ensures stores(log,cells,a,base,n)==publish_values(log,cells[a]->Table_0,base,values,n),
    decreases n,
{
    if n>0 {
        stores_publish(log,cells,a,base,(n-1) as nat,values);
        let i=n as int-1;
        assert(cells[a+1+i]==values[i]);
    }
}

pub(super) closed spec fn observed(log:Seq<Entry>,cells:Seq<Value>,a:int,base:int,n:nat,addr:Address) -> Value {
    match super::table_key(addr.key) {
        Some(Value::Int(k)) if addr.table==cells[a]->Table_0 && base<k<=base+n => cells[a+(k-base)],
        _ => raw(log,addr),
    }
}

// Every key in the interval gets the corresponding source value.
// All other keys, including every key in every other table, keep
// their previous value. A nil source deletes any old binding.
proof fn readback(log:Seq<Entry>,cells:Seq<Value>,a:int,base:int,n:nat,addr:Address)
    requires
        0 <= a <= a+n < cells.len(), cells[a] is Table,
        0 <= base <= u32::MAX, n <= 63,
    ensures raw(stores(log,cells,a,base,n),addr) == observed(log,cells,a,base,n,addr),
    decreases n,
{
    if n != 0 {
        let at = Address{table:cells[a]->Table_0,key:Value::Int((base+n) as i64)};
        let entry = Entry::Write {at,value:cells[a+n]};
        readback(log,cells,a,base,(n-1) as nat,addr);
        last_write(stores(log,cells,a,base,(n-1) as nat),entry,addr);
    }
}

fn bulk(log:&mut Vec<Entry>,cells:&Vec<Value>,a:usize,base:i64,n:usize)
    requires
        a+n < cells.len(), cells@[a as int] is Table,
        0 <= base <= u32::MAX, n <= 63, old(log).len()+n <= usize::MAX,
    ensures
        final(log)@ == stores(old(log)@,cells@,a as int,base as int,n as nat),
        forall |addr:Address| #[trigger] raw(final(log)@,addr)
            == observed(old(log)@,cells@,a as int,base as int,n as nat,addr),
{
    let Value::Table(id) = cells[a] else { return; };
    let mut i = 0;
    while i < n
        invariant
            i <= n <= 63, a+n < cells.len(), 0 <= base <= u32::MAX,
            cells@[a as int] == Value::Table(id),
            log@ == stores(old(log)@,cells@,a as int,base as int,i as nat),
        decreases n-i,
    {
        let at = Address{table:id,key:Value::Int(list_key(base,i))};
        log.push(Entry::Write {at,value:cells[a+1+i]});
        i += 1;
    }
    assert forall |addr:Address| #[trigger] raw(log@,addr)
        == observed(old(log)@,cells@,a as int,base as int,n as nat,addr) by {
        readback(old(log)@,cells@,a as int,base as int,n as nat,addr);
    }
}

pub(super) closed spec fn admitted(l:&Layout,cells:Seq<Value>,log:Seq<Entry>,id:usize,w:u32,hi:int) -> bool {
    let a = a_of(w);
    let n = count(w);
    &&& l.regs.len() <= cells.len()
    &&& 0 <= hi <= 4194303 && (w & (1u32 << 15) != 0) == (hi != 0)
    &&& if tag(w) == 19 {
        a < l.regs.len() && n <= 32 && fresh(l,cells,log,id)
    } else {
        tag(w) == 78 && 0 < n && a+n < l.regs.len() && cells[a] is Table
            && log.len()+n <= usize::MAX
    }
}

pub(super) closed spec fn effect(cells:Seq<Value>,log:Seq<Entry>,id:usize,w:u32,hi:int)
    -> (Seq<Value>,Seq<Entry>,usize)
{
    if tag(w) == 19 {
        (cells.update(a_of(w),Value::Table(id)),log,(id+1) as usize)
    } else {
        (cells,stores(log,cells,a_of(w),offset(w,hi),count(w) as nat),id)
    }
}

pub(super) proof fn admit_newtable(l:&Layout,cells:Seq<Value>,log:Seq<Entry>,id:usize,w:u32,hi:int)
    requires tag(w)==19, l.regs.len()<=cells.len(), 0<=hi<=4194303,
        (w & (1u32 << 15) != 0)==(hi!=0), count(w)<=32, a_of(w)<l.regs.len(), fresh(l,cells,log,id),
    ensures admitted(l,cells,log,id,w,hi), id<usize::MAX,
{
}

pub(super) proof fn newtable_empty(l:&Layout,cells:Seq<Value>,log:Seq<Entry>,id:usize,w:u32,hi:int,key:Value)
    requires admitted(l,cells,log,id,w,hi), tag(w)==19,
    ensures raw(log,Address{table:id,key})==Value::Nil,
        effect(cells,log,id,w,hi)==(cells.update(a_of(w),Value::Table(id)),log,(id+1) as usize),
{
    empty(log,id,key);
}

pub(super) proof fn setlist_readback(l:&Layout,cells:Seq<Value>,log:Seq<Entry>,id:usize,w:u32,hi:int,at:Address)
    requires admitted(l,cells,log,id,w,hi), tag(w)==78, 0<=offset(w,hi)<=u32::MAX,
    ensures effect(cells,log,id,w,hi).0==cells, effect(cells,log,id,w,hi).2==id,
        raw(effect(cells,log,id,w,hi).1,at)==observed(log,cells,a_of(w),offset(w,hi),count(w) as nat,at),
{
    assert(((w>>16u32)&63u32)<=63) by(bit_vector);
    readback(log,cells,a_of(w),offset(w,hi),count(w) as nat,at);
}

pub(super) proof fn admit_setlist(l:&Layout,cells:Seq<Value>,log:Seq<Entry>,id:usize,w:u32,hi:int)
    requires tag(w)==78, l.regs.len()<=cells.len(), 0<=hi<=4194303,
        (w & (1u32 << 15) != 0)==(hi!=0), count(w)>0,
        a_of(w)+count(w)<l.regs.len(), cells[a_of(w)] is Table, log.len()+count(w)<=usize::MAX,
    ensures admitted(l,cells,log,id,w,hi),
{
}

// Unlike readback, this also identifies the full append log. The
// expression trace threads that log into the next field evaluation.
pub(super) proof fn setlist_publish(l:&Layout,cells:Seq<Value>,log:Seq<Entry>,id:usize,w:u32,hi:int,values:Seq<Value>)
    requires admitted(l,cells,log,id,w,hi), tag(w)==78, values.len()==count(w),
        forall |i:int| 0<=i<values.len() ==> #[trigger] cells[a_of(w)+1+i]==values[i],
    ensures effect(cells,log,id,w,hi)==(cells,
        publish_values(log,cells[a_of(w)]->Table_0,offset(w,hi),values,values.len()),id),
{
    stores_publish(log,cells,a_of(w),offset(w,hi),values.len(),values);
}

pub(super) fn apply(l:&Layout,s:&mut State,w:u32,hi:usize)
    requires admitted(l,old(s).cells@,old(s).log@,old(s).next,w,hi as int),
    ensures
        final(s).cells.len() == old(s).cells.len(),
        (final(s).cells@,final(s).log@,final(s).next)
            == effect(old(s).cells@,old(s).log@,old(s).next,w,hi as int),
        tag(w) == 19 ==> (forall |key:Value|
            #[trigger] raw(final(s).log@,Address{table:old(s).next,key}) == Value::Nil),
{
    let ins = Instruction(w);
    let a = ins.a();
    if w & 127 == 19 {
        let id = s.next;
        s.next += 1;
        s.cells.set(a,Value::Table(id));
        assert forall |key:Value| #[trigger] raw(s.log@,Address{table:id,key}) == Value::Nil by {
            empty(s.log@,id,key);
        }
    } else {
        assert(((w >> 22) & 1023u32) <= 1023u32) by(bit_vector);
        assert(((w >> 16) & 63u32) <= 63u32) by(bit_vector);
        let base = ins.vc() as i64 + (hi as i64)*1024;
        bulk(&mut s.log,&s.cells,a,base,ins.vb());
    }
}
}
