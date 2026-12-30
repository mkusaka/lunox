//! GC edge admission and translation to the dense candidate bitmap.
//! The collector must supply valid arena indices and a representable size.
use vstd::prelude::*;

#[path = "fragments/gc_graph.rs"]
mod gc_graph;
mod guest_layout;
#[path = "fragments/host_budget.rs"]
mod host_budget;
use host_budget::{callback_starts,list_batches,list_sweeps,sweep_batches,sweep_pause};
use gc_graph::{Heap,enqueues,outgoing};

mod bitmap {
use super::*;
use std::collections::BTreeSet;
use vstd::laws_cmp::{obeys_cmp,obeys_cmp_concrete_eq};
use vstd::std_specs::btree::btree_set_inv;
verus! {
#[derive(Clone, Copy, Eq, PartialEq)]
pub(super) enum Object {
    Table(usize),
    Function(usize),
    Thread(usize),
}

pub(super) enum Target {
    Skip,
    Ready(Object),
    Wait(Object, Object),
}

    pub(super) fn endpoint_live(object: Option<Object>, marked: impl FnOnce(Object) -> bool) -> (out: bool)
        requires match object {
            Some(id) => marked.requires((id,)),
            None => true,
        },
        ensures match object {
            Some(id) => marked.ensures((id,),out),
            None => out,
        },
    {
        // START RUST
        match object {
            Some(id) => marked(id),
            None => true,
        }
        // END RUST
    }

// Weak values in a table reached before resurrection are tested against
// the first mark. All remaining object endpoints then use the final mark.
// A scalar endpoint is never removed by either lookup.
fn survives(key:Option<Object>, value:Option<Object>, table_first:bool, weak_values:bool,
            first_value:bool, later_key:bool, later_value:bool) -> (keep:bool)
    ensures keep == (
        (key.is_none() || later_key)
        && (value.is_none() || (later_value && (!(table_first && weak_values) || first_value)))
    ),
{
    if table_first && weak_values
        && !endpoint_live(value,|_id:Object| -> (yes:bool) ensures yes==first_value {first_value}) {
        return false;
    }
    endpoint_live(key,|_id:Object| -> (yes:bool) ensures yes==later_key {later_key})
        && endpoint_live(value,|_id:Object| -> (yes:bool) ensures yes==later_value {later_value})
}

fn resurrection(table:Object,side_data:Object) -> (kept:(bool,bool))
    ensures kept==(true,false),
{
    // A weak-key entry and a weak-value entry referencing the same
    // finalizable table. The second pass has marked its side data.
    (survives(Some(table),Some(side_data),true,false,false,true,true),
     survives(None,Some(table),true,true,false,true,true))
}

// A weak-key lookup is needed only for a present strong value. Relate
// the decision to the postcondition supplied by the marked-set lookup.
    pub(super) fn entry_edges(
        weak_keys: bool,
        weak_values: bool,
        key: Option<Object>,
        value: Option<Object>,
        marked: impl FnOnce(Object) -> bool,
    ) -> (out: (Option<Object>, Target))
        requires match key {
            Some(k) => !weak_keys || weak_values || value.is_none() || marked.requires((k,)),
            None => true,
        },
        ensures
            out.0 == if weak_keys {None} else {key},
            match out.1 {
                Target::Skip => value.is_none() || weak_values,
                Target::Ready(v) => value==Some(v) && !weak_values &&
                    match key { Some(k) => !weak_keys || marked.ensures((k,),true), None=>true },
                Target::Wait(k,v) => value==Some(v) && !weak_values &&
                    key==Some(k) && weak_keys && marked.ensures((k,),false),
            },
    {
        // START RUST
        let strong_key = if weak_keys { None } else { key };
        let target = match value {
            None => Target::Skip,
            Some(_) if weak_values => Target::Skip,
            Some(v) => match key {
                Some(k) if weak_keys && !marked(k) => Target::Wait(k, v),
                _ => Target::Ready(v),
            },
        };
        (strong_key, target)
        // END RUST
    }

pub(super) open spec fn decode(tables:usize, i:usize) -> Object {
    if i < tables { Object::Table(i) }
    else { Object::Function((i - tables) as usize) }
}

pub(super) open spec fn encode(tables:usize, obj:Object) -> Option<usize> {
    match obj {
        Object::Table(i) => Some(i),
        Object::Function(i) => Some((tables + i) as usize),
        Object::Thread(_) => None,
    }
}

spec fn valid(tables:usize, functions:usize, obj:Object) -> bool {
    match obj {
        Object::Table(i) => i < tables,
        Object::Function(i) => i < functions,
        Object::Thread(_) => true,
    }
}

    pub(super) fn slot(tables: usize, obj: Object) -> (result: Option<usize>)
        requires match obj {
            Object::Function(i) => tables + i <= usize::MAX,
            _ => true,
        },
        ensures result == encode(tables,obj),
    {
        // START RUST
        match obj {
            Object::Table(i) => Some(i),
            Object::Function(i) => Some(tables + i),
            Object::Thread(_) => None,
        }
        // END RUST
    }

    pub(super) fn object(tables: usize, slot: usize) -> (result: Object)
        ensures result == decode(tables,slot),
    {
        // START RUST
        if slot < tables {
            Object::Table(slot)
        } else {
            Object::Function(slot - tables)
        }
        // END RUST
    }

// Calling the executable kernels in each direction discharges the
// arithmetic precondition from the arena bounds, including empty ranges.
fn object_roundtrip(tables:usize, functions:usize, obj:Object) -> (out:Option<usize>)
    requires tables + functions <= usize::MAX, valid(tables,functions,obj),
    ensures out==encode(tables,obj),
        match out {
        Some(i) => i < tables + functions && decode(tables,i)==obj,
        None => obj is Thread,
    },
{
    let result = slot(tables,obj);
    if let Some(i) = result {
        let recovered = object(tables,i);
        assert(recovered==obj);
    }
    result
}

fn slot_roundtrip(tables:usize, functions:usize, i:usize) -> (out:Object)
    requires tables + functions <= usize::MAX, i < tables + functions,
    ensures out==decode(tables,i), valid(tables,functions,out), encode(tables,out)==Some(i),
            (out is Table) == (i < tables), (out is Function) == (i >= tables),
{
    let item = object(tables,i);
    let result = slot(tables,item);
    assert(result==Some(i));
    item
}

proof fn injective(tables:usize, functions:usize, x:Object, y:Object, i:usize)
    requires tables + functions <= usize::MAX,
             valid(tables,functions,x), valid(tables,functions,y),
             encode(tables,x)==Some(i), encode(tables,y)==Some(i),
    ensures x==y,
{}

pub(super) open spec fn appears(s:Seq<u8>, i:int, needle:u8) -> bool
    decreases s.len()-i,
{
    0 <= i < s.len() && s[i] != 0 && (s[i] == needle || appears(s,i+1,needle))
}

    pub(super) fn weak_mode(mode: &[u8]) -> (out: (bool, bool))
        ensures out == (appears(mode@,0,b'k'),appears(mode@,0,b'v')),
    {
        // START RUST
        let mut keys = false;
        let mut values = false;
        let mut i = 0usize;
        while i < mode.len() && mode[i] != 0
            invariant
                i <= mode.len(),
                (keys || appears(mode@,i as int,b'k')) == appears(mode@,0,b'k'),
                (values || appears(mode@,i as int,b'v')) == appears(mode@,0,b'v'),
            decreases mode.len()-i,
        {
            if mode[i] == b'k' {
                keys = true;
            }
            if mode[i] == b'v' {
                values = true;
            }
            i += 1;
        }
        (keys, values)
        // END RUST
    }

// Erase scalar payloads only. The checker compares the ordered variant
// names, retained object payloads and the production projection methods.
#[derive(Clone,Copy)]
enum Key {
    Bool,
    Int,
    Float,
    Bytes,
    Table(usize),
    Userdata(usize),
    Function(usize),
    Thread(usize),
    Native,
    UpvalueId,
}

spec fn key_object(x:Key) -> Option<Object> {
    match x {
        Key::Function(id) => Some(Object::Function(id)),
        Key::Thread(id) => Some(Object::Thread(id)),
        Key::Table(id) => Some(Object::Table(id)),
        Key::Userdata(id) => Some(Object::Table(id)),
        _ => None,
    }
}

#[derive(Clone,Copy)]
enum Value {
    Nil,
    Bool,
    Int,
    Float,
    Bytes,
    Table(usize),
    Userdata(usize),
    Function(usize),
    Thread(usize),
    Native,
    UpvalueId,
}

spec fn value_object(x:Value) -> Option<Object> {
    match x {
        Value::Function(id) => Some(Object::Function(id)),
        Value::Thread(id) => Some(Object::Thread(id)),
        Value::Table(id) => Some(Object::Table(id)),
        Value::Userdata(id) => Some(Object::Table(id)),
        _ => None,
    }
}

impl Object {
    fn from_key(key: &Key) -> (out:Option<Self>)
        ensures out == key_object(*key),
    {
        match key {
            Key::Table(id) | Key::Userdata(id) => Some(Self::Table(*id)),
            Key::Function(id) => Some(Self::Function(*id)),
            Key::Thread(id) => Some(Self::Thread(*id)),
            _ => None,
        }
    }

    fn from_value(value: &Value) -> (out:Option<Self>)
        ensures out == value_object(*value),
    {
        match value {
            Value::Table(id) | Value::Userdata(id) => Some(Self::Table(*id)),
            Value::Function(id) => Some(Self::Function(*id)),
            Value::Thread(id) => Some(Self::Thread(*id)),
            _ => None,
        }
    }
}

// Each entry carries the snapshot of its key's mark bit. The collector
// holds marks fixed while expanding an individual table. Track both
// output orders, including duplicates and repeated waits for a key.
type Entry = (Key,Value,bool);
type Edges = (Seq<Object>,Seq<(Object,Object)>);

spec fn expand(es:Seq<Entry>, wk:bool, wv:bool) -> Edges
    decreases es.len(),
{
    if es.len()==0 { (Seq::empty(),Seq::empty()) }
    else {
        let (ready,wait)=expand(es.drop_last(),wk,wv);
        let (k,v,marked)=es.last();
        let key=key_object(k);
        let value=value_object(v);
        let q=if key.is_some() && !wk { ready.push(key.unwrap()) } else { ready };
        if value.is_none() || wv { (q,wait) }
        else if wk && key.is_some() && !marked { (q,wait.push((key.unwrap(),value.unwrap()))) }
        else { (q.push(value.unwrap()),wait) }
    }
}

fn enumerate(mode:&[u8], es:&[Entry]) -> (out:(Vec<Object>,Vec<(Object,Object)>))
    ensures (out.0@,out.1@) == expand(es@,appears(mode@,0,b'k'),appears(mode@,0,b'v')),
{
    let (wk,wv)=weak_mode(mode);
    let mut ready=Vec::new();
    let mut wait=Vec::new();
    let mut i=0usize;
    while i<es.len()
        invariant
            i <= es.len(),
            (ready@,wait@) == expand(es@.take(i as int),wk,wv),
        decreases es.len()-i,
    {
        let (k,v,bit)=es[i];
        let key=Object::from_key(&k);
        let value=Object::from_value(&v);
        let ghost next=es@.take(i+1);
        assert(next.last() == es@[i as int]);
        assert(next.drop_last() =~= es@.take(i as int));
        let (strong,target)=entry_edges(wk,wv,key,value,
            |_id:Object| -> (yes:bool) ensures yes==bit { bit });
        if let Some(k)=strong { ready.push(k); }
        match target {
            Target::Skip => {}
            Target::Ready(v) => ready.push(v),
            Target::Wait(k,v) => wait.push((k,v)),
        }
        i+=1;
    }
    assert(es@.take(i as int) =~= es@);
    (ready,wait)
}

// Storage order is initialized array positions followed by sparse
// insertion order. Nil cells are holes in either representation.
// An array key is always an inline integer, so its mark bit is unused.
spec fn array_entries(a:Seq<Value>) -> Seq<Entry>
    decreases a.len(),
{
    if a.len()==0 { Seq::empty() }
    else {
        let prior=array_entries(a.drop_last());
        if a.last() is Nil { prior } else { prior.push((Key::Int,a.last(),false)) }
    }
}

spec fn live_entry(e:Entry) -> bool { !(e.1 is Nil) }

fn table_edges(mode:&[u8], a:&[Value], sparse:&[Entry], table:Object, ms:&[Object]) -> (out:(Vec<Object>,Vec<(Object,Object)>))
    requires a.len()+sparse.len() <= usize::MAX,
    ensures ({
        let stream=array_entries(a@)+sparse@.filter(|e:Entry| live_entry(e));
        let current=snapshot(stream,table,projection(mark_ids(ms@)));
        (out.0@,out.1@) == expand(current,appears(mode@,0,b'k'),appears(mode@,0,b'v'))
    }),
{
    let mut entries:Vec<Entry> = Vec::new();
    let mut i=0usize;
    while i<a.len()
        invariant
            i <= a.len(),
            entries@ == array_entries(a@.take(i as int)),
            entries.len() <= i,
        decreases a.len()-i,
    {
        let ghost next=a@.take(i+1);
        assert(next.last()==a@[i as int]);
        assert(next.drop_last() =~= a@.take(i as int));
        let value=a[i];
        if !matches!(value,Value::Nil) {
            entries.push((Key::Int,value,false));
        }
        i+=1;
    }
    assert(a@.take(i as int) =~= a@);
    let mut j=0usize;
    assert(sparse@.take(0) =~= Seq::<Entry>::empty());
    proof { reveal(Seq::filter); }
    while j<sparse.len()
        invariant
            j <= sparse.len(),
            a.len()+sparse.len() <= usize::MAX,
            entries.len() <= a.len()+j,
            entries@ == array_entries(a@)
                +sparse@.take(j as int).filter(|e:Entry| live_entry(e)),
        decreases sparse.len()-j,
    {
        let ghost next=sparse@.take(j+1);
        let ghost prior=sparse@.take(j as int).filter(|e:Entry| live_entry(e));
        assert(next.last()==sparse@[j as int]);
        assert(next.drop_last() =~= sparse@.take(j as int));
        let entry=sparse[j];
        proof { reveal(Seq::filter); }
        if !matches!(entry.1,Value::Nil) {
            assert((array_entries(a@)+prior).push(entry) =~= array_entries(a@)+prior.push(entry));
            entries.push(entry);
        }
        j+=1;
    }
    assert(sparse@.take(j as int) =~= sparse@);
    let current=refresh_row(entries.as_slice(),table,ms);
    enumerate(mode,current.as_slice())
}

// A compact identity range stores no entries. Appending any number of
// implicit integer pairs would produce exactly the same edge streams.
proof fn implicit_range(es:Seq<Entry>, n:nat, wk:bool, wv:bool)
    ensures expand(es+Seq::new(n,|_:int| (Key::Int,Value::Int,false)),wk,wv)
            == expand(es,wk,wv),
    decreases n,
{
    if n==0 {
        assert(es+Seq::new(n,|_:int| (Key::Int,Value::Int,false)) =~= es);
    } else {
        let last=es+Seq::new(n,|_:int| (Key::Int,Value::Int,false));
        assert(last.last()==(Key::Int,Value::Int,false));
        assert(last.drop_last() =~= es+Seq::new((n-1) as nat,|_:int| (Key::Int,Value::Int,false)));
        implicit_range(es,(n-1) as nat,wk,wv);
    }
}

// The worklist marks the table before reading its entries. Every
// snapshot bit used for an object key must include that mark.
spec fn accurate(es:Seq<Entry>, table:Object, marked:ISet<Object>) -> bool
    decreases es.len(),
{
    if es.len()==0 { true }
    else {
        let (k,_,bit)=es.last();
        accurate(es.drop_last(),table,marked)
            && match key_object(k) {
                None => true,
                Some(id) => bit == (id==table || marked.contains(id)),
            }
    }
}

// Membership of a table-key-value triple in the abstract ephemeron
// relation, independent of the current mark state.
spec fn ephemeron(es:Seq<Entry>, wk:bool, wv:bool, key:Object, value:Object) -> bool
    decreases es.len(),
{
    if es.len()==0 { false }
    else {
        let (k,v,_)=es.last();
        (wk && !wv && key_object(k)==Some(key) && value_object(v)==Some(value))
            || ephemeron(es.drop_last(),wk,wv,key,value)
    }
}

// Strong keys and non-weak values with an immediate or live key.
spec fn follows(es:Seq<Entry>, wk:bool, wv:bool, table:Object, marked:ISet<Object>, obj:Object) -> bool
    decreases es.len(),
{
    if es.len()==0 { false }
    else {
        let (k,v,_)=es.last();
        let live=match key_object(k) {
            None => true,
            Some(id) => !wk || id==table || marked.contains(id),
        };
        (!wk && key_object(k)==Some(obj))
            || (!wv && live && value_object(v)==Some(obj))
            || follows(es.drop_last(),wk,wv,table,marked,obj)
    }
}

proof fn pushed<T>(xs:Seq<T>,x:T,y:T)
    ensures xs.push(x).contains(y)==(xs.contains(y)||x==y),
{
    if xs.contains(y) {
        let i=choose |i:int| 0<=i<xs.len() && xs[i]==y;
        assert(xs.push(x)[i]==y);
    } else if x==y {
        assert(xs.push(x)[xs.len() as int]==y);
    } else if xs.push(x).contains(y) {
        let i=choose |i:int| 0<=i<xs.push(x).len() && xs.push(x)[i]==y;
        assert(i<xs.len());
        assert(xs[i]==y);
    }
}

proof fn edge_membership(es:Seq<Entry>, wk:bool, wv:bool, table:Object, marked:ISet<Object>,
                         key:Object, value:Object)
    requires accurate(es,table,marked),
    ensures
        expand(es,wk,wv).1.contains((key,value)) ==
            (ephemeron(es,wk,wv,key,value) && !marked.contains(key) && key!=table),
        expand(es,wk,wv).0.contains(value) == follows(es,wk,wv,table,marked,value),
    decreases es.len(),
{
    if es.len()!=0 {
        let prev=es.drop_last();
        edge_membership(prev,wk,wv,table,marked,key,value);
        let (ready,wait)=expand(prev,wk,wv);
        let (k,v,bit)=es.last();
        let left=key_object(k);
        let right=value_object(v);
        let q=if left.is_some() && !wk { ready.push(left.unwrap()) } else { ready };
        if left.is_some() && !wk {
            pushed(ready,left.unwrap(),value);
        }
        if right.is_some() && !wv {
            if wk && left.is_some() && !bit {
                pushed(wait,(left.unwrap(),right.unwrap()),(key,value));
            } else {
                pushed(q,right.unwrap(),value);
            }
        }
    }
}

// Assign disjoint integer identities to the three arenas. Expose the
// resulting list in the same Heap and enqueues predicate used by mark.rs.
spec fn label(obj:Object) -> int {
    match obj {
        Object::Table(i) => 3*i,
        Object::Function(i) => 3*i+1,
        Object::Thread(i) => 3*i+2,
    }
}

proof fn distinct_labels(x:Object,y:Object)
    ensures (label(x)==label(y)) == (x==y),
{
    match x {
        Object::Table(_) => {}
        Object::Function(_) => {}
        Object::Thread(_) => {}
    }
}

spec fn original(id:int) -> Object {
    choose |x:Object| label(x)==id
}

proof fn decode_identity(x:Object)
    ensures original(label(x)) == x,
{
    assert(exists |y:Object| label(y)==label(x));
    distinct_labels(original(label(x)),x);
}

spec fn encoded(pairs:Seq<(Object,Object)>) -> Seq<(int,int)>
    decreases pairs.len(),
{
    if pairs.len()==0 { Seq::empty() }
    else {
        let (k,v)=pairs.last();
        encoded(pairs.drop_last()).push((label(k),label(v)))
    }
}

proof fn pair_encoding(pairs:Seq<(Object,Object)>, k:int, v:int)
    ensures encoded(pairs).contains((k,v)) == (
        label(original(k))==k && label(original(v))==v
            && pairs.contains((original(k),original(v)))),
    decreases pairs.len(),
{
    if pairs.len()!=0 {
        let prior=pairs.drop_last();
        let (x,y)=pairs.last();
        pair_encoding(prior,k,v);
        assert(prior.push(pairs.last()) =~= pairs);
        pushed(prior,pairs.last(),(original(k),original(v)));
        pushed(encoded(prior),(label(x),label(y)),(k,v));
        decode_identity(x);
        decode_identity(y);
    }
}

spec fn projection(m:ISet<int>) -> ISet<Object> {
    ISet::new(|x:Object| m.contains(label(x)))
}

// Other heap rows, including all edges from unrelated tables, are free.
proof fn pending_projection(h:Heap, m:ISet<int>, table:Object, es:Seq<Entry>, wk:bool, wv:bool)
    requires
        accurate(es,table,projection(m)),
        forall |k:int,v:int| #[trigger] h.weak_keys.contains((label(table),k,v)) ==
            (label(original(k))==k && label(original(v))==v
                && ephemeron(es,wk,wv,original(k),original(v))),
    ensures enqueues(h,m,label(table),encoded(expand(es,wk,wv).1)),
{
    let list=encoded(expand(es,wk,wv).1);
    assert forall |k:int,v:int| #[trigger] list.contains((k,v)) ==
        (h.weak_keys.contains((label(table),k,v)) && !m.contains(k) && k!=label(table)) by {
        pair_encoding(expand(es,wk,wv).1,k,v);
        distinct_labels(original(k),table);
        edge_membership(es,wk,wv,table,projection(m),original(k),original(v));
    }
}

// Weak keys without a managed identity (e.g. strings) cannot delay a
// strong value. A table's metatable is a separate unconditional edge.
spec fn strong(es:Seq<Entry>, wk:bool, wv:bool, obj:Object) -> bool
    decreases es.len(),
{
    if es.len()==0 { false }
    else {
        let (k,v,_)=es.last();
        (!wk && key_object(k)==Some(obj))
            || (!wv && (!wk || key_object(k).is_none()) && value_object(v)==Some(obj))
            || strong(es.drop_last(),wk,wv,obj)
    }
}

spec fn activated(es:Seq<Entry>, wk:bool, wv:bool, table:Object, m:ISet<Object>, obj:Object) -> bool {
    exists |k:Object| #[trigger] ephemeron(es,wk,wv,k,obj) && (k==table || m.contains(k))
}

proof fn activation(es:Seq<Entry>, wk:bool, wv:bool, table:Object, m:ISet<Object>, obj:Object)
    ensures follows(es,wk,wv,table,m,obj) == (strong(es,wk,wv,obj) || activated(es,wk,wv,table,m,obj)),
    decreases es.len(),
{
    if es.len()!=0 {
        let rest=es.drop_last();
        let (key,v,_)=es.last();
        activation(rest,wk,wv,table,m,obj);
        if activated(es,wk,wv,table,m,obj) {
            assert(exists |k:Object| #[trigger] ephemeron(es,wk,wv,k,obj) && (k==table || m.contains(k)));
            let k=choose |k:Object| #[trigger] ephemeron(es,wk,wv,k,obj) && (k==table || m.contains(k));
            assert(ephemeron(es,wk,wv,k,obj));
            assert((k==table || m.contains(k)));
            if ephemeron(rest,wk,wv,k,obj) {
                assert(activated(rest,wk,wv,table,m,obj));
            }
        }
        if activated(rest,wk,wv,table,m,obj) {
            assert(exists |k:Object| #[trigger] ephemeron(rest,wk,wv,k,obj) && (k==table || m.contains(k)));
            let k=choose |k:Object| #[trigger] ephemeron(rest,wk,wv,k,obj) && (k==table || m.contains(k));
            assert(ephemeron(rest,wk,wv,k,obj));
            assert((k==table || m.contains(k)));
            assert(ephemeron(es,wk,wv,k,obj));
            assert(activated(es,wk,wv,table,m,obj));
        }
        if wk && !wv && value_object(v)==Some(obj) && key_object(key).is_some() {
            let k=key_object(key).unwrap();
            if k==table || m.contains(k) {
                assert(ephemeron(es,wk,wv,k,obj));
                assert(activated(es,wk,wv,table,m,obj));
            }
        }
    }
}

// Queue duplicates are immaterial to the mark set. The integer model's
// outgoing edges agree with membership of each concrete ready object,
// including an independently enqueued metatable.
proof fn ready_projection(h:Heap, m:ISet<int>, table:Object, mt:Option<Object>,
                          es:Seq<Entry>, wk:bool, wv:bool, obj:Object)
    requires
        accurate(es,table,projection(m)),
        h.edges.contains((label(table),label(obj))) ==
            (mt==Some(obj) || strong(es,wk,wv,obj)),
        forall |k:int| #[trigger] h.weak_keys.contains((label(table),k,label(obj))) ==
            (label(original(k))==k && ephemeron(es,wk,wv,original(k),obj)),
    ensures outgoing(h,m,label(table),label(obj)) ==
        (mt==Some(obj) || expand(es,wk,wv).0.contains(obj)),
{
    let u=label(table);
    let v=label(obj);
    edge_membership(es,wk,wv,table,projection(m),obj,obj);
    activation(es,wk,wv,table,projection(m),obj);
    if activated(es,wk,wv,table,projection(m),obj) {
        assert(exists |k:Object| #[trigger] ephemeron(es,wk,wv,k,obj) && (k==table || projection(m).contains(k)));
        let k=choose |k:Object| #[trigger] ephemeron(es,wk,wv,k,obj) && (k==table || projection(m).contains(k));
        assert(ephemeron(es,wk,wv,k,obj));
        assert((k==table || projection(m).contains(k)));
        decode_identity(k);
        assert(ephemeron(es,wk,wv,original(label(k)),obj));
        assert(h.weak_keys.contains((label(table),label(k),label(obj))));
        assert(label(k)==u || m.contains(label(k)));
        assert(m.insert(u).contains(label(k)));
        assert(outgoing(h,m,u,v));
    }
    if outgoing(h,m,u,v) && !h.edges.contains((u,v)) {
        assert(exists |k:int| #[trigger] h.weak_keys.contains((u,k,v)) && m.insert(u).contains(k));
        let k=choose |k:int| #[trigger] h.weak_keys.contains((u,k,v)) && m.insert(u).contains(k);
        assert(h.weak_keys.contains((u,k,v)));
        assert(m.insert(u).contains(k));
        assert(label(original(k))==k);
        assert(ephemeron(es,wk,wv,original(k),obj));
        distinct_labels(original(k),table);
        assert(original(k)==table || projection(m).contains(original(k)));
        assert(activated(es,wk,wv,table,projection(m),obj));
    }
}

// Materialize the current mark bit from an immutable row. Replaying
// a different marking order changes the stream but not the graph.
spec fn snapshot(row:Seq<Entry>,table:Object,m:ISet<Object>) -> Seq<Entry>
    decreases row.len(),
{
    if row.len()==0 { Seq::empty() }
    else {
        let (key,v,_)=row.last();
        let bit=match key_object(key) {
            None => true,
            Some(id) => id==table || m.contains(id),
        };
        snapshot(row.drop_last(),table,m).push((key,v,bit))
    }
}

proof fn freeze_row(row:Seq<Entry>,table:Object,m:ISet<Object>,wk:bool,wv:bool,k:Object,v:Object)
    ensures
        accurate(snapshot(row,table,m),table,m),
        strong(snapshot(row,table,m),wk,wv,v)==strong(row,wk,wv,v),
        ephemeron(snapshot(row,table,m),wk,wv,k,v)==ephemeron(row,wk,wv,k,v),
    decreases row.len(),
{
    if row.len()>0 {
        freeze_row(row.drop_last(),table,m,wk,wv,k,v);
        let es=snapshot(row,table,m);
        assert(es.drop_last() =~= snapshot(row.drop_last(),table,m));
    }
}

spec fn ids(mt:Option<Object>,xs:Seq<Object>) -> Seq<int>
    decreases xs.len(),
{
    if xs.len()==0 {
        match mt { None => Seq::empty(), Some(t) => seq![label(t)] }
    } else { ids(mt,xs.drop_last()).push(label(xs.last())) }
}

proof fn ids_member(mt:Option<Object>,xs:Seq<Object>,v:int)
    ensures ids(mt,xs).contains(v)==(label(original(v))==v &&
        (mt==Some(original(v)) || xs.contains(original(v)))),
    decreases xs.len(),
{
    if xs.len()==0 {
        if let Some(t)=mt {
            decode_identity(t);
            pushed(Seq::empty(),label(t),v);
        }
    } else {
        let ys=xs.drop_last();
        ids_member(mt,ys,v);
        decode_identity(xs.last());
        assert(ys.push(xs.last()) =~= xs);
        pushed(ys,xs.last(),original(v));
        pushed(ids(mt,ys),label(xs.last()),v);
    }
}

// A row is immutable during marking. A non-table object is represented
// by ordinary strong values with no weak mode or metatable.
type Row = (Object,Option<Object>,Seq<Entry>,bool,bool);

spec fn describes(h:Heap,u:int,r:Row) -> bool {
    let (table,mt,row,wk,wv)=r;
    &&& label(table)==u
    &&& forall |v:int| #[trigger] h.edges.contains((u,v)) ==
        (label(original(v))==v && (mt==Some(original(v)) || strong(row,wk,wv,original(v))))
    &&& forall |k:int,v:int| #[trigger] h.weak_keys.contains((u,k,v)) ==
        (label(original(k))==k && label(original(v))==v &&
            ephemeron(row,wk,wv,original(k),original(v)))
}

spec fn streams(r:Row,m:ISet<int>) -> (Seq<int>,Seq<(int,int)>) {
    let (table,mt,row,wk,wv)=r;
    let es=snapshot(row,table,projection(m));
    let (ready,wait)=expand(es,wk,wv);
    (ids(mt,ready),encoded(wait))
}

proof fn row_streams(h:Heap,u:int,r:Row,m:ISet<int>)
    requires describes(h,u,r),
    ensures
        enqueues(h,m,u,streams(r,m).1),
        forall |v:int| #[trigger] streams(r,m).0.contains(v)==outgoing(h,m,u,v),
{
    let (table,mt,row,wk,wv)=r;
    let es=snapshot(row,table,projection(m));
    freeze_row(row,table,projection(m),wk,wv,table,table);
    assert forall |k:int,v:int| #[trigger] h.weak_keys.contains((u,k,v)) ==
        (label(original(k))==k && label(original(v))==v &&
            ephemeron(es,wk,wv,original(k),original(v))) by {
        freeze_row(row,table,projection(m),wk,wv,original(k),original(v));
    }
    pending_projection(h,m,table,es,wk,wv);
    assert forall |v:int| #[trigger] streams(r,m).0.contains(v)==outgoing(h,m,u,v) by {
        ids_member(mt,expand(es,wk,wv).0,v);
        if label(original(v))==v {
            freeze_row(row,table,projection(m),wk,wv,table,original(v));
            ready_projection(h,m,table,mt,es,wk,wv,original(v));
        } else {
            assert forall |k:int| !h.weak_keys.contains((u,k,v)) by {}
        }
    }
}

proof fn enumeration(h:Heap,heap:ISet<int>,rows:spec_fn(int)->Row)
    requires forall |u:int| heap.contains(u) ==> describes(h,u,rows(u)),
    ensures gc_graph::precise(h,heap,|m:ISet<int>,u:int| streams(rows(u),m)),
{
    assert forall |m:ISet<int>,u:int| m.subset_of(heap) && heap.contains(u) && !m.contains(u)
        implies ({
            let (ready,list)=#[trigger] streams(rows(u),m);
            &&& enqueues(h,m,u,list)
            &&& forall |v:int| #[trigger] ready.contains(v)==outgoing(h,m,u,v)
        }) by {
        row_streams(h,u,rows(u),m);
    }
}

// A fixed slice models membership in the live set just before the
// current object was inserted. Snapshot recomputation ignores every
// mark bit carried by the input rows.
spec fn mark_ids(ms:Seq<Object>) -> ISet<int> {
    ISet::new(|id:int| label(original(id))==id && ms.contains(original(id)))
}

fn same(x:Object,y:Object) -> (yes:bool)
    ensures yes == (x==y),
{
    match (x,y) {
        (Object::Table(a),Object::Table(b)) => a==b,
        (Object::Function(a),Object::Function(b)) => a==b,
        (Object::Thread(a),Object::Thread(b)) => a==b,
        _ => false,
    }
}

fn marked_before(ms:&[Object],obj:Object) -> (found:bool)
    ensures found == projection(mark_ids(ms@)).contains(obj),
{
    proof { decode_identity(obj); }
    let mut i=ms.len();
    assert(ms@.take(i as int) =~= ms@);
    while i>0
        invariant
            i<=ms.len(),
            ms@.take(i as int).contains(obj) == ms@.contains(obj),
            projection(mark_ids(ms@)).contains(obj) == ms@.contains(obj),
        decreases i,
    {
        let ghost prior=ms@.take(i as int);
        i-=1;
        assert(ms@.take(i as int).push(ms@[i as int]) =~= prior);
        proof { pushed(ms@.take(i as int),ms@[i as int],obj); }
        if same(ms[i],obj) { return true; }
    }
    false
}

spec fn present(ms:Seq<Object>,endpoint:Option<Object>) -> bool {
    match endpoint { Some(o) => ms.contains(o), None => true }
}

fn lookup_endpoint(ms:&[Object],endpoint:Option<Object>) -> (found:bool)
    ensures found==present(ms@,endpoint),
{
    match endpoint {
        None => true,
        Some(o) => {
            proof { decode_identity(o); }
            marked_before(ms,o)
        }
    }
}

// A projected weak-table retain decision. A scalar endpoint does not
// depend on marks. A retained entry cannot refer to any identity that
// collect_and_allocate can choose, even through a weak key or value.
fn retain_endpoint(table:Object,key:Option<Object>,value:Option<Object>,weak_values:bool,
                   earlier:&[Object],later:&[Object],Ghost(h):Ghost<Heap>,
                   Ghost(fresh):Ghost<Object>) -> (keep:bool)
    requires
        forall |o:Object| #[trigger] later@.contains(o)==gc_graph::reachable(h).contains(label(o)),
        !gc_graph::reachable(h).contains(label(fresh)),
    ensures
        keep==(present(later@,key) && present(later@,value)
               && (!(earlier@.contains(table) && weak_values) || present(earlier@,value))),
        keep ==> key!=Some(fresh) && value!=Some(fresh),
{
    proof {
        decode_identity(table);
        assert(!later@.contains(fresh));
    }
    let first=marked_before(earlier,table);
    let old_value=lookup_endpoint(earlier,value);
    let new_key=lookup_endpoint(later,key);
    let new_value=lookup_endpoint(later,value);
    let keep=survives(key,value,first,weak_values,old_value,new_key,new_value);
    proof {
        if key==Some(fresh) { assert(!new_key); }
        if value==Some(fresh) { assert(!new_value); }
        if key==None::<Object> { assert(new_key); }
        if value==None::<Object> { assert(new_value && old_value); }
    }
    keep
}

spec fn weak_result(e:Entry,table:Object,weak_values:bool,early:Seq<Object>,late:Seq<Object>) -> Entry {
    let k=key_object(e.0);
    let v=value_object(e.1);
    if present(late,k) && present(late,v)
        && (!(early.contains(table) && weak_values) || present(early,v)) {
        e
    } else { (e.0,Value::Nil,e.2) }
}

spec fn no_alias(e:Entry,fresh:Object) -> bool {
    !live_entry(e) || (key_object(e.0)!=Some(fresh) && value_object(e.1)!=Some(fresh))
}

// Project both retain passes onto a physical row. A tombstone keeps
// its sparse key for next(), but is absent from the live edge stream.
fn weak_slot(e:Entry,table:Object,weak_values:bool,early:&[Object],late:&[Object],
             Ghost(h):Ghost<Heap>,Ghost(fresh):Ghost<Object>) -> (out:Entry)
    requires
        forall |o:Object| #[trigger] late@.contains(o)==gc_graph::reachable(h).contains(label(o)),
        !gc_graph::reachable(h).contains(label(fresh)),
    ensures
        out==weak_result(e,table,weak_values,early@,late@),
        out.0==e.0,out.2==e.2,no_alias(out,fresh),
        live_entry(out) ==> out==e,
{
    if let Value::Nil=e.1 { return e; }
    let key=Object::from_key(&e.0);
    let value=Object::from_value(&e.1);
    if retain_endpoint(table,key,value,weak_values,early,late,Ghost(h),Ghost(fresh)) {
        e
    } else {
        (e.0,Value::Nil,e.2)
    }
}

// The two snapshots are fixed throughout both passes. The dense part
// has scalar keys, followed by sparse slots including existing holes.
fn weak_rows(rows:&mut Vec<Entry>,table:Object,weak_values:bool,early:&[Object],late:&[Object],
             Ghost(h):Ghost<Heap>,Ghost(fresh):Ghost<Object>)
    requires
        forall |o:Object| #[trigger] late@.contains(o)==gc_graph::reachable(h).contains(label(o)),
        !gc_graph::reachable(h).contains(label(fresh)),
    ensures
        final(rows).len()==old(rows).len(),
        forall |j:int| 0<=j<final(rows).len() ==> ({
            let e=#[trigger] final(rows)@[j];
            &&& e==weak_result(old(rows)@[j],table,weak_values,early@,late@)
            &&& e.0==old(rows)@[j].0 && e.2==old(rows)@[j].2
            &&& no_alias(e,fresh)
            &&& (live_entry(e) ==> e==old(rows)@[j])
        }),
{
    let mut i=0usize;
    while i<rows.len()
        invariant
            i<=rows.len(),rows.len()==old(rows).len(),
            forall |o:Object| #[trigger] late@.contains(o)==gc_graph::reachable(h).contains(label(o)),
            !gc_graph::reachable(h).contains(label(fresh)),
            forall |j:int| i<=j<rows.len() ==> #[trigger] rows@[j]==old(rows)@[j],
            forall |j:int| 0<=j<i ==> ({
                let e=#[trigger] rows@[j];
                &&& e==weak_result(old(rows)@[j],table,weak_values,early@,late@)
                &&& e.0==old(rows)@[j].0 && e.2==old(rows)@[j].2
                &&& no_alias(e,fresh)
                &&& (live_entry(e) ==> e==old(rows)@[j])
            }),
        decreases rows.len()-i,
    {
        let old_entry=rows[i];
        assert(old_entry==old(rows)@[i as int]);
        let next=weak_slot(old_entry,table,weak_values,early,late,Ghost(h),Ghost(fresh));
        rows.set(i,next);
        i+=1;
    }
}

fn refresh_row(row:&[Entry],table:Object,ms:&[Object]) -> (out:Vec<Entry>)
    ensures out@ == snapshot(row@,table,projection(mark_ids(ms@))),
{
    let mut entries=Vec::new();
    let mut i=0usize;
    while i<row.len()
        invariant
            i<=row.len(),
            entries.len()==i,
            entries@ == snapshot(row@.take(i as int),table,projection(mark_ids(ms@))),
        decreases row.len()-i,
    {
        let (key,v,_)=row[i];
        let bit=match Object::from_key(&key) {
            None => true,
            Some(id) => same(id,table) || marked_before(ms,id),
        };
        let ghost next=row@.take(i+1);
        assert(next.last()==row@[i as int]);
        assert(next.drop_last() =~= row@.take(i as int));
        entries.push((key,v,bit));
        i+=1;
    }
    assert(row@.take(i as int) =~= row@);
    entries
}

spec fn storage_row(mode:Seq<u8>,a:Seq<Value>,sparse:Seq<Entry>,
                    table:Object,mt:Option<Object>) -> Row {
    (table,mt,array_entries(a)+sparse.filter(|e:Entry| live_entry(e)),
        appears(mode,0,b'k'),appears(mode,0,b'v'))
}

spec fn object_code() -> spec_fn(Object)->int {
    |o:Object| label(o)
}

spec fn ready_objects(mt:Option<Object>,xs:Seq<Object>) -> Seq<Object> {
    match mt { None => xs, Some(t) => seq![t]+xs }
}

proof fn ready_ids(mt:Option<Object>,xs:Seq<Object>)
    ensures gc_graph::ids(object_code(),ready_objects(mt,xs))==ids(mt,xs),
    decreases xs.len(),
{
    let objects=ready_objects(mt,xs);
    if xs.len()==0 {
        match mt {
            None => { assert(gc_graph::ids(object_code(),objects) =~= Seq::<int>::empty()); }
            Some(t) => { assert(gc_graph::ids(object_code(),objects) =~= seq![label(t)]); }
        }
    } else {
        let rest=xs.drop_last();
        let prior=ready_objects(mt,rest);
        ready_ids(mt,rest);
        assert(rest.push(xs.last()) =~= xs);
        match mt {
            None => {}
            Some(t) => { assert((seq![t]+rest).push(xs.last()) =~= seq![t]+xs); }
        }
        assert(objects==prior.push(xs.last()));
        assert(gc_graph::ids(object_code(),objects) =~=
            gc_graph::ids(object_code(),prior).push(label(xs.last())));
    }
}

proof fn deferred_ids(pairs:Seq<(Object,Object)>)
    ensures gc_graph::pair_ids(object_code(),pairs)==encoded(pairs),
    decreases pairs.len(),
{
    if pairs.len()>0 {
        deferred_ids(pairs.drop_last());
    }
}

// Both guarantees use the heap predicates consumed by the LIFO proof.
// The metatable is already enqueued separately in the collector.
fn scan_table(mode:&[u8],a:&[Value],sparse:&[Entry],table:Object,mt:Option<Object>,
              ms:&[Object],Ghost(h):Ghost<Heap>) -> (out:(Vec<Object>,Vec<(Object,Object)>))
    requires
        a.len()+sparse.len() <= usize::MAX,
        describes(h,label(table),storage_row(mode@,a@,sparse@,table,mt)),
    ensures
        gc_graph::scan(h,mark_ids(ms@),object_code(),table,ready_objects(mt,out.0@),out.1@),
        enqueues(h,mark_ids(ms@),label(table),encoded(out.1@)),
        forall |v:int| #[trigger] ids(mt,out.0@).contains(v)
            == outgoing(h,mark_ids(ms@),label(table),v),
{
    let out=table_edges(mode,a,sparse,table,ms);
    proof {
        let r=storage_row(mode@,a@,sparse@,table,mt);
        let m=mark_ids(ms@);
        assert((ids(mt,out.0@),encoded(out.1@)) == streams(r,m));
        row_streams(h,label(table),r,m);
        // Instantiate the row theorem on its projected stream before
        // rewriting membership onto the executable scan's returned vector.
        assert(ids(mt,out.0@)==streams(r,m).0);
        assert forall |v:int| #[trigger] ids(mt,out.0@).contains(v)
            == outgoing(h,m,label(table),v) by {
            assert(streams(r,m).0.contains(v)==outgoing(h,m,label(table),v));
        }
        ready_ids(mt,out.0@);
        deferred_ids(out.1@);
        let ready=ready_objects(mt,out.0@);
        assert forall |v:int| #[trigger] gc_graph::ids(object_code(),ready).contains(v)
            == outgoing(h,m,label(table),v) by {
            assert(ids(mt,out.0@).contains(v)==outgoing(h,m,label(table),v));
        }
        assert(gc_graph::scan(h,m,object_code(),table,ready,out.1@));
    }
    out
}

// Non-table objects have only unconditional strong edges. Keep scalar
// slots in the input to model projection through Object::from_value.
spec fn slot_objects(xs:Seq<Value>) -> Seq<Object>
    decreases xs.len(),
{
    if xs.len()==0 { Seq::empty() }
    else {
        let prior=slot_objects(xs.drop_last());
        match value_object(xs.last()) {
            None => prior,
            Some(o) => prior.push(o),
        }
    }
}

spec fn carries(xs:Seq<Value>,o:Object) -> bool
    decreases xs.len(),
{
    xs.len()>0 && (value_object(xs.last())==Some(o) || carries(xs.drop_last(),o))
}

proof fn slot_member(xs:Seq<Value>,o:Object)
    ensures slot_objects(xs).contains(o)==carries(xs,o),
    decreases xs.len(),
{
    if xs.len()>0 {
        slot_member(xs.drop_last(),o);
        if let Some(x)=value_object(xs.last()) {
            pushed(slot_objects(xs.drop_last()),x,o);
        }
    }
}

spec fn strong_row(h:Heap,obj:Object,slots:Seq<Value>) -> bool {
    &&& forall |k:int,v:int| #![trigger h.weak_keys.contains((label(obj),k,v))]
        !h.weak_keys.contains((label(obj),k,v))
    &&& forall |v:int| #[trigger] h.edges.contains((label(obj),v))==
        (label(original(v))==v && carries(slots,original(v)))
}

proof fn strong_scan(h:Heap,m:ISet<int>,obj:Object,slots:Seq<Value>)
    requires strong_row(h,obj,slots),
    ensures gc_graph::scan(h,m,object_code(),obj,slot_objects(slots),Seq::empty()),
{
    let ready=slot_objects(slots);
    let u=label(obj);
    ready_ids(None,ready);
    assert(enqueues(h,m,u,Seq::empty())) by {
        assert forall |k:int,v:int| !h.weak_keys.contains((u,k,v)) by {}
    }
    assert(gc_graph::pair_ids(object_code(),Seq::empty())==Seq::<(int,int)>::empty());
    assert forall |v:int| #[trigger] gc_graph::ids(object_code(),ready).contains(v)
        == outgoing(h,m,u,v) by {
        ids_member(None,ready,v);
        slot_member(slots,original(v));
        assert forall |k:int| !h.weak_keys.contains((u,k,v)) by {}
    }
}

fn append_slot(out:&mut Vec<Object>,slot:&Value,Ghost(before):Ghost<Seq<Value>>)
    requires old(out)@==slot_objects(before),
    ensures final(out)@==slot_objects(before.push(*slot)),
{
    assert(before.push(*slot).drop_last() =~= before);
    if let Some(obj)=Object::from_value(slot) {
        out.push(obj);
    }
}

fn append_slots(out:&mut Vec<Object>,slots:&[Value],Ghost(before):Ghost<Seq<Value>>)
    requires old(out)@==slot_objects(before),
    ensures final(out)@==slot_objects(before+slots@),
{
    let mut i=0usize;
    assert(before+slots@.take(0) =~= before);
    while i<slots.len()
        invariant i<=slots.len(), out@==slot_objects(before+slots@.take(i as int)),
        decreases slots.len()-i,
    {
        let ghost prior=before+slots@.take(i as int);
        assert(prior.push(slots@[i as int]) =~= before+slots@.take(i+1));
        append_slot(out,&slots[i],Ghost(prior));
        i+=1;
    }
    assert(slots@.take(i as int) =~= slots@);
}

spec fn wrapper_slot(wrapper:Option<usize>) -> Seq<Value> {
    match wrapper { None => Seq::empty(), Some(t) => seq![Value::Thread(t)] }
}

// Each of the state, debug, API-slot and host-prefix maps is filtered
// separately. No equality of their domains is assumed.
spec fn thread_filter<V>(map:Map<usize,V>,seen:Set<Object>) -> Map<usize,V> {
    map.restrict(map.dom().filter(|i:usize| seen.contains(Object::Thread(i))))
}

proof fn thread_entry<V>(map:Map<usize,V>,seen:Set<Object>,i:usize)
    ensures
        thread_filter(map,seen).contains_key(i)==(map.contains_key(i) && seen.contains(Object::Thread(i))),
        thread_filter(map,seen).contains_key(i) ==> thread_filter(map,seen)[i]==map[i],
{
    let kept=map.dom().filter(|k:usize| seen.contains(Object::Thread(k)));
    assert(kept.contains(i)==(map.contains_key(i) && seen.contains(Object::Thread(i))));
}

proof fn head_carries(xs:Seq<Value>,obj:Object)
    requires xs.len()>0,value_object(xs[0])==Some(obj),
    ensures carries(xs,obj),
    decreases xs.len(),
{
    if xs.len()==1 {
        assert(xs.last()==xs[0]);
    } else {
        assert(xs.drop_last()[0]==xs[0]);
        head_carries(xs.drop_last(),obj);
    }
}

// A reachable wrapper emits the thread first, so filtering cannot
// remove or change the wrapped thread's state or any of its side data.
proof fn wrapped_entry<V>(h:Heap,arena:ISet<int>,seen:Set<Object>,f:usize,i:usize,
                          callbacks:Seq<Value>,upvalues:Seq<Value>,locals:Seq<Value>,map:Map<usize,V>)
    requires
        gc_graph::completed(h,arena,object_code(),seen),
        seen.contains(Object::Function(f)),
        strong_row(h,Object::Function(f),wrapper_slot(Some(i))+callbacks+upvalues+locals),
    ensures
        seen.contains(Object::Thread(i)),
        thread_filter(map,seen).contains_key(i)==map.contains_key(i),
        map.contains_key(i) ==> thread_filter(map,seen)[i]==map[i],
{
    let slots=wrapper_slot(Some(i))+callbacks+upvalues+locals;
    let t=Object::Thread(i);
    let u=label(Object::Function(f));
    let v=label(t);
    assert(slots[0]==Value::Thread(i));
    head_carries(slots,t);
    decode_identity(t);
    assert(h.edges.contains((u,v)));
    assert(gc_graph::reachable(h).contains(u));
    if !gc_graph::reachable(h).contains(v) {
        gc_graph::separate(h,v);
        assert(false);
    }
    assert(seen.contains(t));
    thread_entry(map,seen,i);
}

// Unlike table and closure slots, thread IDs never come from a free
// list. Failure at MAX must not wrap around to the main thread.
fn thread_successor(counter:usize) -> (out:Option<usize>)
    ensures
        (out is None)==(counter==usize::MAX),
        match out { Some(id) => id==counter+1 && id>0, None => true },
{
    counter.checked_add(1)
}

proof fn fresh_thread<V>(map:Map<usize,V>,seen:Set<Object>,counter:usize,id:usize,state:V)
    requires
        forall |k:usize| #[trigger] map.contains_key(k) ==> k<=counter,
        id==counter+1,
    ensures
        !map.contains_key(id),!thread_filter(map,seen).contains_key(id),
        forall |k:usize| #[trigger] thread_filter(map,seen).insert(id,state).contains_key(k)
            ==> k<=id,
        forall |k:usize| #[trigger] thread_filter(map,seen).contains_key(k)
            ==> thread_filter(map,seen).insert(id,state)[k]==map[k],
{
    let kept=thread_filter(map,seen);
    thread_entry(map,seen,id);
    assert forall |k:usize| #[trigger] kept.insert(id,state).contains_key(k) implies k<=id by {
        if k!=id { thread_entry(map,seen,k); }
    }
    assert forall |k:usize| #[trigger] kept.contains_key(k) implies kept.insert(id,state)[k]==map[k] by {
        thread_entry(map,seen,k);
        assert(k!=id);
    }
}

fn scan_function(id:usize,wrapper:Option<usize>,callbacks:&[Value],upvalues:&[Value],locals:&[Value],
                 Ghost(h):Ghost<Heap>,Ghost(m):Ghost<ISet<int>>) -> (out:Vec<Object>)
    requires strong_row(h,Object::Function(id),wrapper_slot(wrapper)+callbacks@+upvalues@+locals@),
    ensures
        out@==slot_objects(wrapper_slot(wrapper)+callbacks@+upvalues@+locals@),
        gc_graph::scan(h,m,object_code(),Object::Function(id),out@,Seq::empty()),
{
    let mut out=Vec::new();
    if let Some(t)=wrapper {
        let thread=Value::Thread(t);
        append_slot(&mut out,&thread,Ghost(Seq::empty()));
    }
    let ghost first=wrapper_slot(wrapper);
    assert(out@==slot_objects(first));
    append_slots(&mut out,callbacks,Ghost(first));
    append_slots(&mut out,upvalues,Ghost(first+callbacks@));
    append_slots(&mut out,locals,Ghost(first+callbacks@+upvalues@));
    proof { strong_scan(h,m,Object::Function(id),first+callbacks@+upvalues@+locals@); }
    out
}

#[derive(Clone,Copy)]
enum ThreadState { Inactive, New(Value), Failed(Value), Suspended }

// Slices are snapshots of the borrowed slots in runtime order. A Lua
// RETURN keeps only an arity while closing, so the registers suffice.
enum ActivationView<'a> {
    Lua(Option<usize>, &'a [Value], &'a [Value], &'a [Value], &'a [Value]),
    Api(&'a [Value], &'a [Value], &'a [Value], &'a [Value]),
    Closing(Value),
    Protected(Option<Value>),
    Pairs,
    Forward,
}

spec fn owner_slot(id:Option<usize>) -> Seq<Value> {
    match id { None => Seq::empty(), Some(i) => seq![Value::Function(i)] }
}

spec fn activation_values(frame:&ActivationView) -> Seq<Value> {
    match frame {
        ActivationView::Lua(owner,regs,up,varargs,closers) =>
            owner_slot(*owner)+regs@+(if owner.is_some() { Seq::empty() } else { up@ })
                +varargs@+closers@,
        ActivationView::Api(values,up,returning,close) => values@+up@+returning@+close@,
        ActivationView::Closing(v) => seq![*v],
        ActivationView::Protected(Some(v)) => seq![*v],
        _ => Seq::empty(),
    }
}

spec fn stack_values(frames:Seq<ActivationView>) -> Seq<Value>
    decreases frames.len(),
{
    if frames.len()==0 { Seq::empty() }
    else { stack_values(frames.drop_last())+activation_values(&frames.last()) }
}

// Append a single group of copied slots. Expose one exact sequence
// equality per group so later groups need no reasoning about Clone.
fn append_frame_group(out:&mut Vec<Value>,group:&[Value])
    ensures final(out)@==old(out)@+group@,
{
    let ghost before=out@;
    let mut i=0usize;
    assert(before+group@.take(0) =~= before);
    while i<group.len()
        invariant i<=group.len(),out@==before+group@.take(i as int),
        decreases group.len()-i,
    {
        assert(out@.push(group@[i as int]) =~= before+group@.take(i+1));
        out.push(group[i]);
        i+=1;
    }
    assert(group@.take(i as int) =~= group@);
}

fn trace_frame(out:&mut Vec<Value>,frame:&ActivationView)
    ensures final(out)@==old(out)@+activation_values(frame),
{
    let ghost before=out@;
    match frame {
        ActivationView::Lua(owner,regs,up,varargs,closers) => {
            if let Some(i)=owner { out.push(Value::Function(*i)); }
            let ghost head=owner_slot(*owner);
            assert(out@ =~= before+head);
            append_frame_group(out,*regs);
            if owner.is_none() { append_frame_group(out,*up); }
            let ghost direct=if owner.is_some() { Seq::empty() } else { up@ };
            assert(out@ =~= before+head+regs@+direct);
            append_frame_group(out,*varargs);
            append_frame_group(out,*closers);
            proof {
                vstd::seq_lib::lemma_concat_associative(before,head,regs@);
                vstd::seq_lib::lemma_concat_associative(before,head+regs@,direct);
                vstd::seq_lib::lemma_concat_associative(before,head+regs@+direct,varargs@);
                vstd::seq_lib::lemma_concat_associative(before,head+regs@+direct+varargs@,closers@);
            }
        }
        ActivationView::Api(values,up,returning,close) => {
            append_frame_group(out,*values);
            append_frame_group(out,*up);
            append_frame_group(out,*returning);
            append_frame_group(out,*close);
            proof {
                vstd::seq_lib::lemma_concat_associative(before,values@,up@);
                vstd::seq_lib::lemma_concat_associative(before,values@+up@,returning@);
                vstd::seq_lib::lemma_concat_associative(before,values@+up@+returning@,close@);
            }
        }
        ActivationView::Closing(v) => out.push(*v),
        ActivationView::Protected(Some(v)) => out.push(*v),
        _ => {}
    }
    assert(out@ =~= before+activation_values(frame));
}

fn trace_stack(frames:&[ActivationView]) -> (out:Vec<Value>)
    ensures out@==stack_values(frames@),
{
    let mut out=Vec::new();
    let mut i=0usize;
    while i<frames.len()
        invariant i<=frames.len(), out@==stack_values(frames@.take(i as int)),
        decreases frames.len()-i,
    {
        assert(frames@.take(i+1).drop_last() =~= frames@.take(i as int));
        assert(frames@.take(i+1).last()==frames@[i as int]);
        trace_frame(&mut out,&frames[i]);
        i+=1;
    }
    assert(frames@.take(i as int) =~= frames@);
    out
}

spec fn thread_slots(prefix:Seq<Value>,state:ThreadState,activations:Seq<Value>) -> Seq<Value> {
    match state {
        ThreadState::Inactive => prefix,
        ThreadState::New(f) => prefix.push(f),
        ThreadState::Failed(error) => prefix.push(error)+activations,
        ThreadState::Suspended => prefix+activations,
    }
}

// Without c-host, failed is None. The snapshot otherwise carries the
// failed function identities followed by deferred API continuations.
spec fn callback_slots(id:usize,failed:Option<usize>,calls:Seq<Value>,closers:Seq<ActivationView>) -> Seq<Value> {
    if failed==Some(id) { calls+stack_values(closers) } else { Seq::empty() }
}

// Find the specific activation even when a scalar prefix produces no
// object IDs, multiple activations carry equal values, or a callback has
// pushed new frames above its caller.
proof fn saved_position(frames:Seq<ActivationView>,i:int,v:Value)
    requires
        0<=i<frames.len(),
        activation_values(&frames[i])==seq![v],
    ensures ({
        let at=stack_values(frames.take(i)).len() as int;
        &&& at<stack_values(frames).len()
        &&& stack_values(frames)[at]==v
    }),
    decreases frames.len(),
{
    let rest=frames.drop_last();
    if i==frames.len()-1 {
        assert(frames.take(i) =~= rest);
        assert(frames.last()==frames[i]);
    } else {
        assert(rest[i]==frames[i]);
        assert(rest.take(i) =~= frames.take(i));
        saved_position(rest,i,v);
    }
}

proof fn position_carries(xs:Seq<Value>,at:int,obj:Object)
    requires 0<=at<xs.len(),value_object(xs[at])==Some(obj),
    ensures carries(xs,obj),
    decreases xs.len(),
{
    if at==xs.len()-1 {
        assert(xs.last()==xs[at]);
    } else {
        assert(xs.drop_last()[at]==xs[at]);
        position_carries(xs.drop_last(),at,obj);
    }
}

// __close can drop its error argument, leaving the saved activation as
// the only edge. The handler is retained by its own protected marker.
proof fn saved_activation(h:Heap,arena:ISet<int>,seen:Set<Object>,thread:usize,
                          prefix:Seq<Value>,frames:Seq<ActivationView>,state:ThreadState,
                          i:int,v:Value,obj:Object)
    requires
        gc_graph::completed(h,arena,object_code(),seen),
        seen.contains(Object::Thread(thread)),
        (state is Suspended) || (state is Failed),
        strong_row(h,Object::Thread(thread),thread_slots(prefix,state,stack_values(frames))),
        0<=i<frames.len(),
        frames[i]==ActivationView::Closing(v) || frames[i]==ActivationView::Protected(Some(v)),
        value_object(v)==Some(obj),
    ensures
        seen.contains(obj),
        slot_objects(thread_slots(prefix,state,stack_values(frames))).contains(obj),
{
    let slots=thread_slots(prefix,state,stack_values(frames));
    saved_position(frames,i,v);
    let at=stack_values(frames.take(i)).len() as int;
    let offset=if state is Failed {prefix.len() as int+1} else {prefix.len() as int};
    assert(slots[offset+at]==v);
    position_carries(slots,offset+at,obj);
    slot_member(slots,obj);
    decode_identity(obj);
    let source=label(Object::Thread(thread));
    let target=label(obj);
    assert(h.edges.contains((source,target)));
    assert(gc_graph::reachable(h).contains(source));
    if !gc_graph::reachable(h).contains(target) {
        gc_graph::separate(h,target);
        assert(false);
    }
}

// Both the running stack and a parked thread retain the hook handoff,
// all staged source operands and the previously abandoned function and
// fixed slots if edited. Only protected native calls add their bindings.
struct DebugCells {
    original:Vec<Value>,
    bindings:Vec<Value>,
    protected:bool,
}

struct DebugRows {
    functions:Vec<Value>,
    frames:Vec<DebugCells>,
    hook:Option<Value>,
    operands:Vec<(usize,Value)>,
}

spec fn operand_prefix(base:Seq<Value>,rows:Seq<(usize,Value)>,depth:Option<usize>,n:int)
    -> Seq<Value>
    decreases n
{
    if n<=0 {base} else {
        let prior=operand_prefix(base,rows,depth,n-1);
        if depth.is_none() || depth==Some(rows[n-1].0) {prior.push(rows[n-1].1)}
        else {prior}
    }
}

fn read_operands(out:&mut Vec<Value>,rows:&[(usize,Value)],depth:Option<usize>)
    ensures final(out)@==operand_prefix(old(out)@,rows@,depth,rows.len() as int),
{
    let ghost base=out@;
    let mut i=0usize;
    while i<rows.len()
        invariant i<=rows.len(),out@==operand_prefix(base,rows@,depth,i as int),
        decreases rows.len()-i
    {
        let (owner,value)=rows[i];
        if depth.is_none() || depth==Some(owner) {out.push(value);}
        assert(out@==operand_prefix(base,rows@,depth,i+1));
        i+=1;
    }
}

spec fn debug_groups(base:Seq<Value>,frames:Seq<DebugCells>,n:int) -> Seq<Value>
    decreases n
{
    if n<=0 {base} else {
        let before=debug_groups(base,frames,n-1)+frames[n-1].original@;
        if frames[n-1].protected { before+frames[n-1].bindings@ } else {before}
    }
}

spec fn debug_values(d:&DebugRows,active:bool) -> Seq<Value> {
    let first=if active {d.functions@} else {Seq::empty()};
    let hook=if let Some(v)=d.hook {first.push(v)} else {first};
    let base=operand_prefix(hook,d.operands@,None,d.operands.len() as int);
    let count=if d.frames.len()<d.functions.len() {d.frames.len()} else {d.functions.len()};
    let all=debug_groups(base,d.frames@,count as int);
    if active {all} else {all+d.functions@}
}

fn read_debug(d:&DebugRows,active:bool) -> (out:Vec<Value>)
    ensures out@==debug_values(d,active),
{
    let mut out=Vec::new();
    if active {
        append_frame_group(&mut out,d.functions.as_slice());
        assert(Seq::<Value>::empty()+d.functions@ =~= d.functions@);
    }
    if let Some(value)=d.hook {out.push(value);}
    read_operands(&mut out,d.operands.as_slice(),None);
    let ghost base=out@;
    let count=d.frames.len().min(d.functions.len());
    let mut i=0usize;
    while i<count
        invariant
            i<=count<=d.frames.len(),
            out@==debug_groups(base,d.frames@,i as int),
        decreases count-i
    {
        let frame=&d.frames[i];
        append_frame_group(&mut out,frame.original.as_slice());
        if frame.protected {append_frame_group(&mut out,frame.bindings.as_slice());}
        assert(out@==debug_groups(base,d.frames@,i+1));
        i+=1;
    }
    if !active {append_frame_group(&mut out,d.functions.as_slice());}
    out
}

// The failed-thread error precedes that stream. New threads visit only
// the entry function after their peer, callback, test and debug slots.
fn scan_thread(id:usize,peer:&[Value],test:&[Value],bindings:&[Value],debug:&DebugRows,
               failed:Option<usize>,calls:&[Value],closers:&[ActivationView],
               state:ThreadState,frames:&[ActivationView],Ghost(h):Ghost<Heap>,
               Ghost(m):Ghost<ISet<int>>) -> (out:Vec<Object>)
    requires strong_row(h,Object::Thread(id),
        thread_slots(peer@+callback_slots(id,failed,calls@,closers@)+test@+bindings@+debug_values(debug,false),state,stack_values(frames@))),
    ensures
        out@==slot_objects(thread_slots(peer@+callback_slots(id,failed,calls@,closers@)+test@+bindings@+debug_values(debug,false),state,stack_values(frames@))),
        gc_graph::scan(h,m,object_code(),Object::Thread(id),out@,Seq::empty()),
{
    let mut out=Vec::new();
    let activations=trace_stack(frames);
    append_slots(&mut out,peer,Ghost(Seq::empty()));
    assert(Seq::<Value>::empty()+peer@ =~= peer@);
    if let Some(owner)=failed {
        if owner==id {
            append_slots(&mut out,calls,Ghost(peer@));
            let pending=trace_stack(closers);
            append_slots(&mut out,pending.as_slice(),Ghost(peer@+calls@));
            proof { vstd::seq_lib::lemma_concat_associative(peer@,calls@,pending@); }
        }
    }
    assert(peer@+Seq::<Value>::empty() =~= peer@);
    append_slots(&mut out,test,Ghost(peer@+callback_slots(id,failed,calls@,closers@)));
    append_slots(&mut out,bindings,Ghost(peer@+callback_slots(id,failed,calls@,closers@)+test@));
    let pending_debug=read_debug(debug,false);
    append_slots(&mut out,pending_debug.as_slice(),Ghost(peer@+callback_slots(id,failed,calls@,closers@)+test@+bindings@));
    let ghost prefix=peer@+callback_slots(id,failed,calls@,closers@)+test@+bindings@+debug_values(debug,false);
    match state {
        ThreadState::Inactive => {}
        ThreadState::New(f) => append_slot(&mut out,&f,Ghost(prefix)),
        ThreadState::Failed(error) => {
            append_slot(&mut out,&error,Ghost(prefix));
            append_slots(&mut out,activations.as_slice(),Ghost(prefix.push(error)));
        }
        ThreadState::Suspended => append_slots(&mut out,activations.as_slice(),Ghost(prefix)),
    }
    proof { strong_scan(h,m,Object::Thread(id),thread_slots(prefix,state,stack_values(frames@))); }
    out
}

// Readers::roots flattens these fields in order. Multiple fields can
// name the same table, and gaps must not truncate the root stream.
#[derive(Clone,Copy)]
struct ReaderRoots {
    file_metatable:Option<usize>,
    stdin_id:Option<usize>,
    stderr_id:Option<usize>,
    input:Option<usize>,
    output:Option<usize>,
}

spec fn reader_contains(r:ReaderRoots,i:usize) -> bool {
    r.file_metatable==Some(i) || r.stdin_id==Some(i) || r.stderr_id==Some(i)
        || r.input==Some(i) || r.output==Some(i)
}

spec fn add_reader(before:Seq<Object>,id:Option<usize>) -> Seq<Object> {
    match id { Some(i) => before.push(Object::Table(i)), None => before }
}

spec fn reader_prefix(before:Seq<Object>,r:ReaderRoots) -> Seq<Object> {
    let head=add_reader(add_reader(before,r.file_metatable),r.stdin_id);
    add_reader(add_reader(add_reader(head,r.stderr_id),r.input),r.output)
}

fn put_reader(out:&mut Vec<Object>,id:Option<usize>)
    ensures final(out)@==add_reader(old(out)@,id),
{
    if let Some(i)=id { out.push(Object::Table(i)); }
}

fn put_readers(out:&mut Vec<Object>,r:ReaderRoots)
    ensures final(out)@==reader_prefix(old(out)@,r),
{
    put_reader(out,r.file_metatable);
    put_reader(out,r.stdin_id);
    put_reader(out,r.stderr_id);
    put_reader(out,r.input);
    put_reader(out,r.output);
}

proof fn reader_member(before:Seq<Object>,id:Option<usize>,i:usize)
    ensures add_reader(before,id).contains(Object::Table(i))
        == (before.contains(Object::Table(i)) || id==Some(i)),
{
    if let Some(k)=id { pushed(before,Object::Table(k),Object::Table(i)); }
}

proof fn reader_members(before:Seq<Object>,r:ReaderRoots,i:usize)
    ensures reader_prefix(before,r).contains(Object::Table(i))
        == (before.contains(Object::Table(i)) || reader_contains(r,i)),
{
    reader_member(before,r.file_metatable,i);
    let metatable=add_reader(before,r.file_metatable);
    reader_member(metatable,r.stdin_id,i);
    let stdin=add_reader(metatable,r.stdin_id);
    reader_member(stdin,r.stderr_id,i);
    let stderr=add_reader(stdin,r.stderr_id);
    reader_member(stderr,r.input,i);
    reader_member(add_reader(stderr,r.input),r.output,i);
}

// Inputs are snapshots in the collector's iteration order. Extras are
// flattened in their outer and inner order. Only present primitive
// metatables occur in the primitive slice.
struct RootSnapshot<'a> {
    exported:&'a [Object],
    explicit:&'a [Object],
    extras:&'a [Value],
    slots:&'a [Value],
    error:Option<Value>,
    debug:&'a DebugRows,
    primitive:&'a [usize],
    stdout:usize,
    readers:ReaderRoots,
    registry:usize,
    modules:&'a [usize],
    deferred:&'a [usize],
    old:&'a [Object],
    full:bool,
    generational:bool,
    major:bool,
}

spec fn table_objects(xs:Seq<usize>) -> Seq<Object> {
    Seq::new(xs.len(),|i:int| Object::Table(xs[i]))
}

spec fn error_objects(error:Option<Value>) -> Seq<Object> {
    if let Some(e)=error {
        if let Some(obj)=value_object(e) { seq![obj] } else { Seq::empty() }
    } else { Seq::empty() }
}

spec fn before_readers(r:&RootSnapshot) -> Seq<Object> {
    let active=r.exported@+r.explicit@+slot_objects(r.extras@)+slot_objects(r.slots@)
        +error_objects(r.error)+slot_objects(debug_values(r.debug,true));
    let globals=active.push(Object::Table(0))+table_objects(r.primitive@);
    globals.push(Object::Thread(0)).push(Object::Table(r.stdout))
}

spec fn root_objects(r:&RootSnapshot) -> Seq<Object> {
    let fixed=reader_prefix(before_readers(r),r.readers);
    let all=fixed.push(Object::Table(r.registry))+table_objects(r.modules@)
        +table_objects(r.deferred@);
    if !r.full && r.generational && !r.major { all+r.old@ } else { all }
}

fn put_objects(out:&mut Vec<Object>,xs:&[Object])
    ensures final(out)@==old(out)@+xs@,
{
    let ghost before=out@;
    let mut i=0usize;
    assert(before+xs@.take(0) =~= before);
    while i<xs.len()
        invariant i<=xs.len(), out@==before+xs@.take(i as int),
        decreases xs.len()-i,
    {
        assert(out@.push(xs@[i as int]) =~= before+xs@.take(i+1));
        out.push(xs[i]);
        i+=1;
    }
    assert(xs@.take(i as int) =~= xs@);
}

fn put_tables(out:&mut Vec<Object>,xs:&[usize])
    ensures final(out)@==old(out)@+table_objects(xs@),
{
    let ghost before=out@;
    let ghost tables=table_objects(xs@);
    let mut i=0usize;
    assert(before+tables.take(0) =~= before);
    while i<xs.len()
        invariant i<=xs.len(), tables==table_objects(xs@), out@==before+tables.take(i as int),
        decreases xs.len()-i,
    {
        assert(tables[i as int]==Object::Table(xs@[i as int]));
        assert(out@.push(tables[i as int]) =~= before+tables.take(i+1));
        out.push(Object::Table(xs[i]));
        i+=1;
    }
    assert(tables.take(i as int) =~= tables);
}

fn put_values(out:&mut Vec<Object>,xs:&[Value])
    ensures final(out)@==old(out)@+slot_objects(xs@),
{
    let mut objects=Vec::new();
    append_slots(&mut objects,xs,Ghost(Seq::empty()));
    assert(Seq::<Value>::empty()+xs@ =~= xs@);
    out.append(&mut objects);
}

fn put_error(out:&mut Vec<Object>,error:Option<Value>)
    ensures final(out)@==old(out)@+error_objects(error),
{
    let ghost before=out@;
    if let Some(e)=error {
        if let Some(obj)=Object::from_value(&e) {
            out.push(obj);
        }
    }
    assert(out@ =~= before+error_objects(error));
}

proof fn reader_root(r:&RootSnapshot,i:usize)
    requires reader_contains(r.readers,i),
    ensures mark_ids(root_objects(r)).contains(label(Object::Table(i))),
{
    let table=Object::Table(i);
    let fixed=reader_prefix(before_readers(r),r.readers);
    reader_members(before_readers(r),r.readers,i);
    assert(fixed.contains(table));
    let j=choose |j:int| 0<=j<fixed.len() && fixed[j]==table;
    assert(fixed.push(Object::Table(r.registry))[j]==table);
    let all=fixed.push(Object::Table(r.registry))+table_objects(r.modules@)
        +table_objects(r.deferred@);
    assert(all[j]==table);
    assert(root_objects(r)[j]==table);
    assert(root_objects(r).contains(table));
    decode_identity(table);
}

// Every depth participates in the GC trace. The depth filter is only
// used by the temporary-slot view of one suspended expression.
proof fn operand_position(base:Seq<Value>,rows:Seq<(usize,Value)>,n:int,i:int)
    requires 0<=n<=rows.len(),
    ensures
        operand_prefix(base,rows,None,n).len()==base.len()+n,
        0<=i<n ==> operand_prefix(base,rows,None,n)[base.len()+i]==rows[i].1,
    decreases n,
{
    if n>0 {
        operand_position(base,rows,n-1,i);
        let prior=operand_prefix(base,rows,None,n-1);
        assert(operand_prefix(base,rows,None,n)==prior.push(rows[n-1].1));
        if 0<=i<n-1 {
            assert(prior[base.len()+i]==rows[i].1);
        }
    }
}

proof fn group_prefix(base:Seq<Value>,frames:Seq<DebugCells>,start:int,n:int,i:int)
    requires 0<=start<=n<=frames.len(),0<=i<debug_groups(base,frames,start).len(),
    ensures i<debug_groups(base,frames,n).len(),
        debug_groups(base,frames,n)[i]==debug_groups(base,frames,start)[i],
    decreases n,
{
    if start<n {
        group_prefix(base,frames,start,n-1,i);
        let prior=debug_groups(base,frames,n-1);
        let before=prior+frames[n-1].original@;
        assert(before[i]==prior[i]);
        if frames[n-1].protected {
            assert((before+frames[n-1].bindings@)[i]==before[i]);
        }
    }
}

// None selects a staged operand. Some(f) selects an original slot or a
// protected binding in the zipped frame and function stream.
spec fn debug_entry(d:&DebugRows,f:Option<int>,binding:bool,i:int,v:Value) -> bool {
    match f {
        None => 0<=i<d.operands.len() && d.operands@[i].1==v,
        Some(j) => {
            let row=d.frames@[j];
            let slots=if binding {row.bindings@} else {row.original@};
            0<=j<d.frames.len() && j<d.functions.len() && (!binding || row.protected)
                && 0<=i<slots.len() && slots[i]==v
        }
    }
}

proof fn debug_member(d:&DebugRows,active:bool,f:Option<int>,binding:bool,i:int,v:Value)
    requires debug_entry(d,f,binding,i,v),
    ensures debug_values(d,active).contains(v),
{
    let first=if active {d.functions@} else {Seq::empty()};
    let hook=if let Some(x)=d.hook {first.push(x)} else {first};
    let base=operand_prefix(hook,d.operands@,None,d.operands.len() as int);
    let n=if d.frames.len()<d.functions.len() {d.frames.len()} else {d.functions.len()};
    let all=debug_groups(base,d.frames@,n as int);
    if let Some(j)=f {
        let row=d.frames@[j];
        let prior=debug_groups(base,d.frames@,j);
        let before=prior+row.original@;
        let pos=if binding {before.len()+i} else {prior.len()+i};
        if binding {
            assert((before+row.bindings@)[pos]==v);
        } else {
            assert(before[pos]==v);
        }
        assert(debug_groups(base,d.frames@,j+1)[pos]==v);
        group_prefix(base,d.frames@,j+1,n as int,pos);
        assert(all[pos]==v);
        assert(debug_values(d,active)[pos]==v);
    } else {
        operand_position(hook,d.operands@,d.operands.len() as int,i);
        let pos=hook.len()+i;
        assert(base[pos]==v);
        assert(debug_groups(base,d.frames@,0)==base);
        group_prefix(base,d.frames@,0,n as int,pos);
        assert(all[pos]==v);
        assert(debug_values(d,active)[pos]==v);
    }
}

proof fn active_debug_live(h:Heap,arena:ISet<int>,seen:Set<Object>,r:&RootSnapshot,
                           f:Option<int>,binding:bool,i:int,v:Value,obj:Object)
    requires
        gc_graph::completed(h,arena,object_code(),seen),
        h.roots==mark_ids(root_objects(r)),
        debug_entry(r.debug,f,binding,i,v),value_object(v)==Some(obj),
    ensures seen.contains(obj),
{
    debug_member(r.debug,true,f,binding,i,v);
    let values=debug_values(r.debug,true);
    let k=choose |k:int| 0<=k<values.len() && values[k]==v;
    position_carries(values,k,obj);
    slot_member(values,obj);
    let slots=slot_objects(values);
    let j=choose |j:int| 0<=j<slots.len() && slots[j]==obj;
    let prior=r.exported@+r.explicit@+slot_objects(r.extras@)+slot_objects(r.slots@)
        +error_objects(r.error);
    let pos=prior.len()+j;
    assert((prior+slots)[pos]==obj);
    assert(before_readers(r)[pos]==obj);
    let fixed=reader_prefix(before_readers(r),r.readers);
    assert(fixed[pos]==obj);
    assert(root_objects(r)[pos]==obj);
    assert(root_objects(r).contains(obj));
    decode_identity(obj);
    assert(h.roots.contains(label(obj)));
    assert(gc_graph::reachable(h).contains(label(obj)));
    assert(seen.contains(obj));
}

proof fn parked_debug_live(h:Heap,arena:ISet<int>,seen:Set<Object>,thread:usize,
                           prefix:Seq<Value>,d:&DebugRows,state:ThreadState,stack:Seq<Value>,
                           f:Option<int>,binding:bool,i:int,v:Value,obj:Object)
    requires
        gc_graph::completed(h,arena,object_code(),seen),
        seen.contains(Object::Thread(thread)),
        strong_row(h,Object::Thread(thread),thread_slots(prefix+debug_values(d,false),state,stack)),
        debug_entry(d,f,binding,i,v),value_object(v)==Some(obj),
    ensures seen.contains(obj),
{
    debug_member(d,false,f,binding,i,v);
    let values=debug_values(d,false);
    let k=choose |k:int| 0<=k<values.len() && values[k]==v;
    let slots=thread_slots(prefix+values,state,stack);
    let pos=prefix.len()+k;
    assert((prefix+values)[pos]==v);
    assert(slots[pos]==v);
    position_carries(slots,pos,obj);
    decode_identity(obj);
    let source=label(Object::Thread(thread));
    let target=label(obj);
    assert(h.edges.contains((source,target)));
    assert(gc_graph::reachable(h).contains(source));
    if !gc_graph::reachable(h).contains(target) {
        gc_graph::separate(h,target);
        assert(false);
    }
}

// A direct root can be dropped without retaining an old self-cycle.
// A strong predecessor other than the removed node, or an independently
// enabled ephemeron, would invalidate the exclusion premise.
spec fn no_external_edge(h:Heap,v:int) -> bool {
    let live=gc_graph::reachable(h);
    &&& forall|u:int| #[trigger] h.edges.contains((u,v)) ==> u==v || !live.contains(u)
    &&& forall|u:int,k:int| #[trigger] h.weak_keys.contains((u,k,v))
        ==> u==v || k==v || !live.contains(u) || !live.contains(k)
}

proof fn exclude_unrooted(h:Heap,v:int)
    requires gc_graph::least(h,gc_graph::reachable(h)),
        !h.roots.contains(v),no_external_edge(h,v),
    ensures !gc_graph::reachable(h).contains(v),
{
    let live=gc_graph::reachable(h);
    let rest=ISet::new(|u:int| live.contains(u) && u!=v);
    assert(h.roots.subset_of(rest));
    assert forall |x:int| gc_graph::round(h,rest).contains(x) implies rest.contains(x) by {
        if !rest.contains(x) {
            if exists|u:int| h.edges.contains((u,x)) && rest.contains(u) {
                let u=choose|u:int| h.edges.contains((u,x)) && rest.contains(u);
                assert(x!=v);
                assert(exists|p:int| h.edges.contains((p,x)) && live.contains(p));
            } else {
                let (u,k)=choose|u:int,k:int| h.weak_keys.contains((u,k,x))
                    && rest.contains(u) && rest.contains(k);
                assert(x!=v);
                assert(exists|p:int,j:int| h.weak_keys.contains((p,j,x))
                    && live.contains(p) && live.contains(j));
            }
            assert(gc_graph::round(h,live).contains(x));
            assert(live.contains(x));
        }
    }
    assert(gc_graph::round(h,rest) =~= rest);
    assert(live.subset_of(rest));
}

// The staged rows have no depth filter when marking. Exclude the old
// identity by induction over the concrete prefix, not just its last slot.
proof fn absent_staged(rows:Seq<(usize,Value)>,n:int,prior:Object)
    requires 0<=n<=rows.len(),
        forall|j:int| 0<=j<n ==> value_object((#[trigger] rows[j]).1)!=Some(prior),
    ensures !carries(operand_prefix(Seq::empty(),rows,None,n),prior),
    decreases n,
{
    let values=operand_prefix(Seq::empty(),rows,None,n);
    if n>0 {
        absent_staged(rows,n-1,prior);
        let earlier=operand_prefix(Seq::empty(),rows,None,n-1);
        assert(values==earlier.push(rows[n-1].1));
        assert(values.last()==rows[n-1].1);
        assert(values.drop_last() =~= earlier);
    } else {
        assert(values.len()==0);
    }
}

// 'others' contains every seed outside the staged row. In particular
// this theorem cannot discard an ordinary alias or a minor-pass seed.
proof fn replaced_operand(h:Heap,arena:ISet<int>,seen:Set<Object>,r:&RootSnapshot,
                          others:Seq<Object>,initial:Seq<(usize,Value)>,i:int,
                          edit:Value,prior:Object,current:Object)
    requires
        gc_graph::completed(h,arena,object_code(),seen),
        h.roots==mark_ids(root_objects(r)),
        h.roots==mark_ids(others+slot_objects(operand_prefix(Seq::empty(),r.debug.operands@,
            None,r.debug.operands.len() as int))),
        0<=i<initial.len(),value_object(initial[i].1)==Some(prior),
        r.debug.operands@==initial.update(i,(initial[i].0,edit)),
        value_object(edit)==Some(current),prior!=current,
        !others.contains(prior),no_external_edge(h,label(prior)),
        forall|j:int| 0<=j<initial.len() && j!=i
            ==> value_object((#[trigger] initial[j]).1)!=Some(prior),
    ensures seen.contains(current),!seen.contains(prior),
{
    let rows=r.debug.operands@;
    assert(rows[i].1==edit);
    active_debug_live(h,arena,seen,r,None,false,i,edit,current);
    assert forall|j:int| 0<=j<rows.len() implies value_object((#[trigger] rows[j]).1)!=Some(prior) by {
        if j!=i {assert(rows[j]==initial[j]);}
    }
    let values=operand_prefix(Seq::empty(),rows,None,rows.len() as int);
    absent_staged(rows,rows.len() as int,prior);
    slot_member(values,prior);
    let slots=slot_objects(values);
    if (others+slots).contains(prior) {
        let j=choose|j:int| 0<=j<(others+slots).len() && (others+slots)[j]==prior;
        if j<others.len() {
            assert(others[j]==prior);
            assert(others.contains(prior));
        } else {
            assert(slots[j-others.len()]==prior);
            assert(slots.contains(prior));
        }
    }
    decode_identity(prior);
    assert(!h.roots.contains(label(prior)));
    exclude_unrooted(h,label(prior));
    assert(!seen.contains(prior));
}

// A native wrapper captures its thread in the first callback cell. A
// write during the call redirects future entries, while resume_target
// keeps the originally selected thread in the explicit root list.
proof fn host_wrapper_redirect<V>(
    h:Heap, arena:ISet<int>, seen:Set<Object>, r:&RootSnapshot, f:usize,
    active:usize, next:usize, cells:Map<usize,Value>, cell:usize, map:Map<usize,V>)
    requires
        gc_graph::completed(h,arena,object_code(),seen),
        seen.contains(Object::Function(f)),
        h.roots==mark_ids(root_objects(r)),
        r.explicit@.contains(Object::Thread(active)),
        cells.contains_key(cell), cells[cell]==Value::Thread(active),
        strong_row(h,Object::Function(f),wrapper_slot(None)
            +seq![cells.insert(cell,Value::Thread(next))[cell]]),
    ensures
        seen.contains(Object::Thread(active)),
        seen.contains(Object::Thread(next)),
        map.contains_key(active) ==> thread_filter(map,seen).contains_key(active)
            && thread_filter(map,seen)[active]==map[active],
        map.contains_key(next) ==> thread_filter(map,seen).contains_key(next)
            && thread_filter(map,seen)[next]==map[next],
        forall|other:usize| other!=cell && cells.contains_key(other) ==>
            #[trigger] cells.insert(cell,Value::Thread(next))[other]==cells[other],
{
    let entry=Object::Thread(active);
    let current=cells.insert(cell,Value::Thread(next));
    assert(wrapper_slot(None)+seq![current[cell]] =~=
           wrapper_slot(Some(next))+Seq::empty()+Seq::empty()+Seq::empty());
    wrapped_entry(h,arena,seen,f,next,Seq::empty(),Seq::empty(),Seq::empty(),map);

    let i=choose |i:int| 0<=i<r.explicit.len() && r.explicit@[i]==entry;
    let j=r.exported.len()+i;
    assert((r.exported@+r.explicit@)[j]==entry);
    assert(before_readers(r)[j]==entry);
    let fixed=reader_prefix(before_readers(r),r.readers);
    assert(fixed[j]==entry);
    assert(root_objects(r)[j]==entry);
    assert(root_objects(r).contains(entry));
    decode_identity(entry);
    assert(h.roots.contains(label(entry)));
    assert(gc_graph::reachable(h).contains(label(entry)));
    assert(seen.contains(entry));
    thread_entry(map,seen,active);
}

proof fn deferred_root(r:&RootSnapshot,i:usize)
    requires r.deferred@.contains(i),
    ensures mark_ids(root_objects(r)).contains(label(Object::Table(i))),
{
    let table=Object::Table(i);
    let fixed=reader_prefix(before_readers(r),r.readers);
    let base=fixed.push(Object::Table(r.registry))+table_objects(r.modules@);
    let all=base+table_objects(r.deferred@);
    let j=choose |j:int| 0<=j<r.deferred.len() && r.deferred@[j]==i;
    assert(table_objects(r.deferred@)[j]==table);
    assert(all[base.len()+j]==table);
    assert(root_objects(r)[base.len()+j]==table);
    assert(root_objects(r).contains(table));
    decode_identity(table);
}

fn seed_stack(r:&RootSnapshot,Ghost(h):Ghost<Heap>) -> (out:Vec<Object>)
    requires h.roots==mark_ids(root_objects(r)),
    ensures out@==root_objects(r),gc_graph::seeded(h,object_code(),out@),
        forall |i:usize| #[trigger] reader_contains(r.readers,i)
            ==> h.roots.contains(label(Object::Table(i))),
        forall |i:usize| #[trigger] r.deferred@.contains(i)
            ==> h.roots.contains(label(Object::Table(i))),
{
    let mut out=Vec::new();
    put_objects(&mut out,r.exported);
    assert(Seq::<Object>::empty()+r.exported@ =~= r.exported@);
    put_objects(&mut out,r.explicit);
    put_values(&mut out,r.extras);
    put_values(&mut out,r.slots);
    put_error(&mut out,r.error);
    let active_debug=read_debug(r.debug,true);
    put_values(&mut out,active_debug.as_slice());
    out.push(Object::Table(0));
    put_tables(&mut out,r.primitive);
    out.push(Object::Thread(0));
    out.push(Object::Table(r.stdout));
    put_readers(&mut out,r.readers);
    out.push(Object::Table(r.registry));
    put_tables(&mut out,r.modules);
    put_tables(&mut out,r.deferred);
    if !r.full && r.generational && !r.major {
        put_objects(&mut out,r.old);
    }
    assert(out@==root_objects(r));
    proof {
        assert forall |i:usize| #[trigger] reader_contains(r.readers,i)
            implies h.roots.contains(label(Object::Table(i))) by { reader_root(r,i); }
        assert forall |i:usize| #[trigger] r.deferred@.contains(i)
            implies h.roots.contains(label(Object::Table(i))) by { deferred_root(r,i); }
        ready_ids(None,out@);
        assert forall |x:int| #[trigger] gc_graph::ids(object_code(),out@).contains(x)
            == h.roots.contains(x) by {
            ids_member(None,out@,x);
        }
    }
    out
}

// Both sweep paths enumerate the same complement. The excluded slice
// contains every previously free table/function and all marked objects.
// Repetition and order are irrelevant. Threads never have arena slots.
spec fn in_range(t:usize,f:usize,xs:Seq<Object>) -> bool {
    forall |i:int| 0<=i<xs.len() ==> valid(t,f,#[trigger] xs[i])
}

proof fn slot_inverse(t:usize,f:usize,j:usize)
    requires t+f<=usize::MAX, j<t+f,
    ensures valid(t,f,decode(t,j)), encode(t,decode(t,j))==Some(j),
{}

fn all_candidates(n:usize) -> (out:Vec<bool>)
    ensures out.len()==n, forall |j:int| 0<=j<n ==> #[trigger] out@[j],
{
    let mut bits=Vec::new();
    while bits.len()<n
        invariant
            bits.len()<=n,
            forall |j:int| 0<=j<bits.len() ==> #[trigger] bits@[j],
        decreases n-bits.len(),
    {
        bits.push(true);
    }
    bits
}

fn candidate_bits(t:usize,f:usize,excluded:&[Object]) -> (bits:Vec<bool>)
    requires t+f<=usize::MAX, in_range(t,f,excluded@),
    ensures
        bits.len()==t+f,
        forall |j:int| 0<=j<t+f ==> #[trigger] bits@[j]==!excluded@.contains(decode(t,j as usize)),
{
    let mut bits=all_candidates(t+f);
    let mut i=0usize;
    while i<excluded.len()
        invariant
            t+f<=usize::MAX, in_range(t,f,excluded@), i<=excluded.len(), bits.len()==t+f,
            forall |j:int| 0<=j<t+f ==> #[trigger] bits@[j]
                == !excluded@.take(i as int).contains(decode(t,j as usize)),
        decreases excluded.len()-i,
    {
        let ghost prior=bits@;
        let ghost before=excluded@.take(i as int);
        let obj=excluded[i];
        let location=object_roundtrip(t,f,obj);
        if let Some(j)=location { bits.set(j,false); }
        assert(before.push(obj) =~= excluded@.take(i+1));
        assert forall |j:int| 0<=j<t+f implies #[trigger] bits@[j]
            == !excluded@.take(i+1).contains(decode(t,j as usize)) by {
            let item=decode(t,j as usize);
            slot_inverse(t,f,j as usize);
            pushed(before,obj,item);
            assert(prior[j]==!before.contains(item));
            if item==obj { assert(location==Some(j as usize)); }
            else if let Some(index)=location { assert(index!=j); }
        }
        i+=1;
    }
    assert(excluded@.take(i as int) =~= excluded@);
    bits
}

spec fn victims(t:usize,excluded:Seq<Object>,n:nat) -> Seq<Object>
    decreases n,
{
    if n==0 { Seq::empty() }
    else {
        let prior=victims(t,excluded,(n-1) as nat);
        let obj=decode(t,(n-1) as usize);
        if excluded.contains(obj) { prior } else { prior.push(obj) }
    }
}

proof fn victims_member(t:usize,f:usize,excluded:Seq<Object>,n:nat,obj:Object)
    requires t+f<=usize::MAX, n<=t+f, valid(t,f,obj),
    ensures victims(t,excluded,n).contains(obj)==(!excluded.contains(obj)
        && match encode(t,obj) { Some(j) => j<n, None => false }),
    decreases n,
{
    if n>0 {
        let j=(n-1) as usize;
        let item=decode(t,j);
        let prior=victims(t,excluded,(n-1) as nat);
        victims_member(t,f,excluded,(n-1) as nat,obj);
        slot_inverse(t,f,j);
        if encode(t,obj)==Some(j) { injective(t,f,item,obj,j); }
        pushed(prior,item,obj);
    }
}

proof fn fresh_push<T>(xs:Seq<T>,x:T)
    requires xs.no_duplicates(), !xs.contains(x),
    ensures xs.push(x).no_duplicates(),
{
    let ys=xs.push(x);
    assert forall |i:int,j:int| 0<=i<ys.len() && 0<=j<ys.len() && i!=j
        implies ys[i]!=ys[j] by {
        if i==xs.len() { assert(xs[j]!=x); }
        else if j==xs.len() { assert(xs[i]!=x); }
        else { assert(xs[i]!=xs[j]); }
    }
}

proof fn victims_unique(t:usize,f:usize,excluded:Seq<Object>,n:nat)
    requires t+f<=usize::MAX, n<=t+f,
    ensures victims(t,excluded,n).no_duplicates(),
    decreases n,
{
    if n>0 {
        let j=(n-1) as usize;
        let item=decode(t,j);
        let prior=victims(t,excluded,(n-1) as nat);
        victims_unique(t,f,excluded,(n-1) as nat);
        if !excluded.contains(item) {
            slot_inverse(t,f,j);
            victims_member(t,f,excluded,(n-1) as nat,item);
            fresh_push(prior,item);
        }
    }
}

fn sweep_work(t:usize,f:usize,excluded:&[Object],dense:bool) -> (out:Vec<Object>)
    requires t+f<=usize::MAX, in_range(t,f,excluded@),
    ensures
        out@==victims(t,excluded@,(t+f) as nat),
        in_range(t,f,out@),
        out@.no_duplicates(),
        forall |o:Object| valid(t,f,o) ==> #[trigger] out@.contains(o)
            == (!(o is Thread) && !excluded@.contains(o)),
{
    let bits=if dense { candidate_bits(t,f,excluded) } else { Vec::new() };
    let mut out=Vec::new();
    let mut i=0usize;
    while i<t+f
        invariant
            t+f<=usize::MAX, i<=t+f, out@==victims(t,excluded@,i as nat),
            in_range(t,f,out@),
            dense ==> bits.len()==t+f,
            dense ==> (forall |j:int| 0<=j<t+f ==> #[trigger] bits@[j]
                == !excluded@.contains(decode(t,j as usize))),
        decreases t+f-i,
    {
        let obj=slot_roundtrip(t,f,i);
        let dead=if dense { bits[i] } else { !marked_before(excluded,obj) };
        proof { decode_identity(obj); }
        assert(dead==!excluded@.contains(obj));
        if dead {
            let ghost previous=out@;
            out.push(obj);
            assert forall |j:int| 0<=j<out.len() implies valid(t,f,#[trigger] out@[j]) by {
                if j<previous.len() { assert(valid(t,f,previous[j])); }
            }
        }
        assert(out@==victims(t,excluded@,(i+1) as nat));
        i+=1;
    }
    proof {
        victims_unique(t,f,excluded@,i as nat);
        assert forall |o:Object| valid(t,f,o) implies #[trigger] out@.contains(o)
            == (!(o is Thread) && !excluded@.contains(o)) by {
            victims_member(t,f,excluded@,i as nat,o);
            match o {
                Object::Table(_) => {}
                Object::Function(_) => {}
                Object::Thread(_) => {}
            }
        }
    }
    out
}

// Keep arena tags distinct even when a table and a function share the
// same integer slot. No uniqueness assumption on the free slices is needed.
spec fn listed(xs:Seq<usize>,functions:bool,obj:Object) -> bool {
    match obj {
        Object::Table(id) => !functions && xs.contains(id),
        Object::Function(id) => functions && xs.contains(id),
        Object::Thread(_) => false,
    }
}

fn free_objects(t:usize,f:usize,xs:&[usize],functions:bool) -> (out:Vec<Object>)
    requires forall |i:int| 0<=i<xs.len() ==> #[trigger] xs@[i] < (if functions { f } else { t }),
    ensures
        in_range(t,f,out@),
        forall |o:Object| #[trigger] out@.contains(o)==listed(xs@,functions,o),
{
    let mut out=Vec::new();
    let mut i=0usize;
    while i<xs.len()
        invariant
            i<=xs.len(),in_range(t,f,out@),
            forall |j:int| 0<=j<xs.len() ==> #[trigger] xs@[j] < (if functions { f } else { t }),
            forall |o:Object| #[trigger] out@.contains(o)==listed(xs@.take(i as int),functions,o),
        decreases xs.len()-i,
    {
        let ghost prior=out@;
        let ghost prefix=xs@.take(i as int);
        let id=xs[i];
        let obj=if functions { Object::Function(id) } else { Object::Table(id) };
        assert(valid(t,f,obj));
        out.push(obj);
        assert forall |j:int| 0<=j<out.len() implies valid(t,f,#[trigger] out@[j]) by {
            if j<prior.len() { assert(valid(t,f,prior[j])); }
        }
        assert(prefix.push(id) =~= xs@.take(i+1));
        assert forall |o:Object| #[trigger] out@.contains(o)==listed(xs@.take(i+1),functions,o) by {
            pushed(prior,obj,o);
            assert(prior.contains(o)==listed(prefix,functions,o));
            match o {
                Object::Table(index) => pushed(prefix,id,index),
                Object::Function(index) => pushed(prefix,id,index),
                Object::Thread(_) => {}
            }
        }
        i+=1;
    }
    assert(xs@.take(i as int) =~= xs@);
    out
}

proof fn union_exclusions(t:usize,f:usize,a:Seq<Object>,b:Seq<Object>)
    requires in_range(t,f,a),in_range(t,f,b),
    ensures ({
        let joined=a+b;
        &&& in_range(t,f,joined)
        &&& forall |o:Object| #[trigger] joined.contains(o)==(a.contains(o)||b.contains(o))
    }),
{
    let joined=a+b;
    assert forall |i:int| 0<=i<joined.len() implies valid(t,f,#[trigger] joined[i]) by {
        if i<a.len() { assert(valid(t,f,a[i])); }
        else { assert(valid(t,f,b[i-a.len()])); }
    }
    assert forall |o:Object| #[trigger] joined.contains(o)==(a.contains(o)||b.contains(o)) by {
        if (a+b).contains(o) {
            let i=choose |i:int| 0<=i<(a+b).len() && (a+b)[i]==o;
            if i<a.len() { assert(a[i]==o); }
            else { assert(b[i-a.len()]==o); }
        }
        if a.contains(o) {
            let i=choose |i:int| 0<=i<a.len() && a[i]==o;
            assert((a+b)[i]==o);
        }
        if b.contains(o) {
            let i=choose |i:int| 0<=i<b.len() && b[i]==o;
            assert((a+b)[a.len()+i]==o);
        }
    }
}

// The mark iterator is represented by its snapshot. This is the only
// hypothesis relating the iterator to the marked set, and imposes no order.
fn sweep_from_mark(t:usize,f:usize,tables:&[usize],functions:&[usize],marks:&[Object],
                   Ghost(seen):Ghost<Set<Object>>,Ghost(live):Ghost<ISet<int>>)
                   -> (out:Vec<Object>)
    requires
        t+f<=usize::MAX, tables.len()+functions.len()<=usize::MAX,
        forall |i:int| 0<=i<tables.len() ==> #[trigger] tables@[i]<t,
        forall |i:int| 0<=i<functions.len() ==> #[trigger] functions@[i]<f,
        in_range(t,f,marks@),
        forall |o:Object| #[trigger] marks@.contains(o)==seen.contains(o),
        gc_graph::marked_exact(object_code(),seen,live),
    ensures
        work_partition(t,f,live,out@,tables@,functions@),
        forall |sizes:Seq<usize>| sizes.len()==t ==> #[trigger] sweep_cost(out@,sizes)
            <= arena_cost(sizes,(t+f) as nat),
        out@.no_duplicates(),
        forall |o:Object| valid(t,f,o) ==> #[trigger] out@.contains(o)==(
            !(o is Thread) && !listed(tables@,false,o) && !listed(functions@,true,o)
            && !live.contains(label(o))),
{
    let dense=tables.len()+functions.len()>512;
    let mut excluded=free_objects(t,f,tables,false);
    let mut other=free_objects(t,f,functions,true);
    let ghost a=excluded@;
    let ghost b=other@;
    proof {
        union_exclusions(t,f,a,b);
        union_exclusions(t,f,a+b,marks@);
    }
    excluded.append(&mut other);
    put_objects(&mut excluded,marks);
    let out=sweep_work(t,f,excluded.as_slice(),dense);
    assert forall |sizes:Seq<usize>| sizes.len()==t implies #[trigger] sweep_cost(out@,sizes)
        <= arena_cost(sizes,(t+f) as nat) by {
        candidate_cost(t,excluded@,sizes,(t+f) as nat);
    }
    assert forall |o:Object| valid(t,f,o) implies #[trigger] out@.contains(o)==(
        !(o is Thread) && !listed(tables@,false,o) && !listed(functions@,true,o)
        && !live.contains(label(o))) by {
        assert((a+b).contains(o)==(a.contains(o)||b.contains(o)));
        assert(excluded@.contains(o)==((a+b).contains(o)||marks@.contains(o)));
        assert(seen.contains(o)==live.contains(label(o)));
    }
    out
}

// Project scheduler indices to the exact stack consumed by atomic_pass.
spec fn table_constructor() -> spec_fn(usize)->Object {
    |id:usize| Object::Table(id)
}

fn finalizer_stack(ids:&[usize]) -> (out:Vec<Object>)
    ensures out@==gc_graph::tables(table_constructor(),ids@),
{
    let mut out=Vec::new();
    put_tables(&mut out,ids);
    assert(Seq::<Object>::empty()+table_objects(ids@) =~= table_objects(ids@));
    assert(table_objects(ids@) =~= gc_graph::tables(table_constructor(),ids@));
    out
}

// The worklist partitions the unmarked arena identities not already
// on the free lists. Metadata cleanup is separate from this transfer.
spec fn work_partition(t:usize,f:usize,live:ISet<int>,work:Seq<Object>,
                       tables:Seq<usize>,functions:Seq<usize>) -> bool {
    &&& in_range(t,f,work)
    &&& work.no_duplicates()
    &&& forall |o:Object| valid(t,f,o) ==> #[trigger] work.contains(o)==(
        !(o is Thread) && !listed(tables,false,o) && !listed(functions,true,o)
        && !live.contains(label(o)))
}

spec fn free_ok(limit:usize,functions:bool,live:ISet<int>,xs:Seq<usize>) -> bool {
    &&& xs.no_duplicates()
    &&& forall |i:int| 0<=i<xs.len() ==> ({
        let id=#[trigger] xs[i];
        let obj=if functions { Object::Function(id) } else { Object::Table(id) };
        id<limit && !live.contains(label(obj))
    })
}

proof fn free_push(limit:usize,functions:bool,live:ISet<int>,xs:Seq<usize>,id:usize)
    requires
        free_ok(limit,functions,live,xs), id<limit, !xs.contains(id),
        !live.contains(label(if functions { Object::Function(id) } else { Object::Table(id) })),
    ensures free_ok(limit,functions,live,xs.push(id)),
{
    fresh_push(xs,id);
    let next=xs.push(id);
    assert forall |i:int| 0<=i<next.len() implies ({
        let k=#[trigger] next[i];
        let obj=if functions { Object::Function(k) } else { Object::Table(k) };
        k<limit && !live.contains(label(obj))
    }) by {
        if i<xs.len() { assert(next[i]==xs[i]); }
        else { assert(next[i]==id); }
    }
}

spec fn release(xs:Seq<usize>,functions:bool,obj:Object) -> Seq<usize> {
    match obj {
        Object::Table(id) => if functions { xs } else { xs.push(id) },
        Object::Function(id) => if functions { xs.push(id) } else { xs },
        Object::Thread(_) => xs,
    }
}

proof fn release_step(t:usize,f:usize,live:ISet<int>,work:Seq<Object>,
                      a:Seq<usize>,b:Seq<usize>)
    requires
        work.len()>0, work_partition(t,f,live,work,a,b),
        free_ok(t,false,live,a),free_ok(f,true,live,b),
    ensures ({
        let obj=work.last();
        let next_a=release(a,false,obj);
        let next_b=release(b,true,obj);
        &&& valid(t,f,obj) && !(obj is Thread) && !live.contains(label(obj))
        &&& !listed(a,false,obj) && !listed(b,true,obj)
        &&& !work.drop_last().contains(obj)
        &&& free_ok(t,false,live,next_a) && free_ok(f,true,live,next_b)
        &&& work_partition(t,f,live,work.drop_last(),next_a,next_b)
    }),
{
    let obj=work.last();
    let rest=work.drop_last();
    let next_a=release(a,false,obj);
    let next_b=release(b,true,obj);
    assert(valid(t,f,work[work.len()-1]));
    assert(work.contains(obj)) by { assert(work[work.len()-1]==obj); }
    assert(rest.push(obj) =~= work);
    assert(!rest.contains(obj)) by {
        if rest.contains(obj) {
            let i=choose |i:int| 0<=i<rest.len() && rest[i]==obj;
            assert(work[i]==work[work.len()-1]);
            assert(i!=work.len()-1);
        }
    }
    assert(in_range(t,f,rest)) by {
        assert forall |i:int| 0<=i<rest.len() implies valid(t,f,#[trigger] rest[i]) by {
            assert(valid(t,f,work[i]));
        }
    }
    assert(rest.no_duplicates()) by {
        assert forall |i:int,j:int| 0<=i<rest.len() && 0<=j<rest.len() && i!=j
            implies rest[i]!=rest[j] by { assert(work[i]!=work[j]); }
    }
    match obj {
        Object::Table(id) => { free_push(t,false,live,a,id); }
        Object::Function(id) => { free_push(f,true,live,b,id); }
        Object::Thread(_) => { assert(false); }
    }
    assert forall |o:Object| valid(t,f,o) implies #[trigger] rest.contains(o)==(
        !(o is Thread) && !listed(next_a,false,o) && !listed(next_b,true,o)
        && !live.contains(label(o))) by {
        pushed(rest,obj,o);
        assert(work.contains(o)==(!(o is Thread) && !listed(a,false,o)
            && !listed(b,true,o) && !live.contains(label(o))));
        match (obj,o) {
            (Object::Table(i),Object::Table(j)) => pushed(a,i,j),
            (Object::Function(i),Object::Function(j)) => pushed(b,i,j),
            _ => {}
        }
    }
}

// Mathematical costs avoid overflow even when the table surcharge
// alone is usize::MAX. The runtime debits one unit before that charge.
spec fn sweep_cost(work:Seq<Object>,sizes:Seq<usize>) -> int
    decreases work.len(),
{
    if work.len()==0 { 0 }
    else {
        let surcharge=match work.last() {
            Object::Table(id) => if id<sizes.len() { sizes[id as int] as int } else { 0int },
            _ => 0int,
        };
        sweep_cost(work.drop_last(),sizes)+1+surcharge
    }
}

// Replacing a released table by an empty table must not change the
// frozen length snapshot used to debit the rest of this slice.
proof fn clear_off_stack(work:Seq<Object>,sizes:Seq<usize>,id:usize)
    requires id<sizes.len(), !work.contains(Object::Table(id)),
    ensures sweep_cost(work,sizes.update(id as int,0))==sweep_cost(work,sizes),
    decreases work.len(),
{
    if work.len()>0 {
        let rest=work.drop_last();
        assert(rest.push(work.last()) =~= work);
        let removed=Object::Table(id);
        assert(!rest.contains(removed)) by {
            if rest.contains(removed) {
                let i=choose |i:int| 0<=i<rest.len() && rest[i]==removed;
                assert(work[i]==removed);
                assert(work.contains(removed));
            }
        }
        assert(work.contains(work.last())) by { assert(work[work.len()-1]==work.last()); }
        clear_off_stack(rest,sizes,id);
        match work.last() {
            Object::Table(k) => {
                assert(k!=id);
                if k<sizes.len() {
                    assert(sizes.update(id as int,0)[k as int]==sizes[k as int]);
                }
            }
            _ => {}
        }
    }
}

spec fn sweep_cut(start:Seq<Object>,rest:Seq<Object>,sizes:Seq<usize>,
                  budget:usize,left:usize) -> bool {
    let spent=sweep_cost(start,sizes)-sweep_cost(rest,sizes);
    &&& rest.len()<=start.len()
    &&& rest==start.take(rest.len() as int)
    &&& 0<=spent
    &&& left==(if spent<budget { budget-spent } else { 0int })
    // The prefix just before the final pop still had positive credit.
    &&& rest.len()<start.len() ==> sweep_cost(start,sizes)
        -sweep_cost(start.take(rest.len() as int+1),sizes)<budget
}

proof fn sweep_debit(start:Seq<Object>,before:Seq<Object>,sizes:Seq<usize>,
                     budget:usize,credit:usize,left:usize)
    requires
        sweep_cut(start,before,sizes,budget,credit), credit>0, before.len()>0,
        match before.last() {
            Object::Table(id) => id<sizes.len() && left==(
                if credit-1<sizes[id as int] { 0int } else { credit-1-sizes[id as int] }),
            _ => left==credit-1,
        },
    ensures sweep_cut(start,before.drop_last(),sizes,budget,left),
{
    let after=before.drop_last();
    assert(after =~= start.take(after.len() as int));
    assert(start.take(after.len() as int+1)==before);
    assert(sweep_cost(start,sizes)-sweep_cost(before,sizes)==budget-credit);
    match before.last() {
        Object::Table(_) => {}
        Object::Function(_) => {}
        Object::Thread(_) => {}
    }
}

proof fn cost_lower_bound(work:Seq<Object>,sizes:Seq<usize>)
    ensures sweep_cost(work,sizes)>=work.len(),
    decreases work.len(),
{
    if work.len()>0 {
        cost_lower_bound(work.drop_last(),sizes);
        match work.last() {
            Object::Table(_) => {}
            Object::Function(_) => {}
            Object::Thread(_) => {}
        }
    }
}

proof fn sufficient_budget(start:Seq<Object>,rest:Seq<Object>,sizes:Seq<usize>,
                           budget:usize,left:usize)
    requires
        sweep_cut(start,rest,sizes,budget,left), left==0 || rest.len()==0,
        sweep_cost(start,sizes)<=budget,
    ensures rest.len()==0, left==budget-sweep_cost(start,sizes),
{
    cost_lower_bound(rest,sizes);
    assert(rest.len()==0);
    assert(sweep_cost(rest,sizes)==0);
}

spec fn reclaimed(t:usize,f:usize,live:ISet<int>,a:Seq<usize>,b:Seq<usize>) -> bool {
    forall |o:Object| #![trigger live.contains(label(o))] valid(t,f,o) && !(o is Thread) ==>
        (!live.contains(label(o)) == (listed(a,false,o) || listed(b,true,o)))
}

proof fn listed_not_live(limit:usize,functions:bool,live:ISet<int>,xs:Seq<usize>,id:usize)
    requires free_ok(limit,functions,live,xs),xs.contains(id),
    ensures !live.contains(label(arena_id(functions,id))),
{
    let i=choose |i:int| 0<=i<xs.len() && xs[i]==id;
    assert(!live.contains(label(arena_id(functions,xs[i]))));
}

proof fn empty_work(t:usize,f:usize,live:ISet<int>,work:Seq<Object>,a:Seq<usize>,b:Seq<usize>)
    requires work.len()==0,work_partition(t,f,live,work,a,b),
        free_ok(t,false,live,a),free_ok(f,true,live,b),
    ensures reclaimed(t,f,live,a,b),
{
    assert forall |o:Object| #![trigger live.contains(label(o))] valid(t,f,o) && !(o is Thread) implies
        (!live.contains(label(o)) == (listed(a,false,o) || listed(b,true,o))) by {
        assert(!work.contains(o));
        assert(work.contains(o)==(!(o is Thread) && !listed(a,false,o) && !listed(b,true,o)
            && !live.contains(label(o))));
        match o {
            Object::Table(id) => { if a.contains(id) { listed_not_live(t,false,live,a,id); } }
            Object::Function(id) => { if b.contains(id) { listed_not_live(f,true,live,b,id); } }
            Object::Thread(_) => {}
        }
    }
}

fn sweep_slice(work:&mut Vec<Object>,tables:&mut Vec<usize>,functions:&mut Vec<usize>,
               sizes:&[usize],f:usize,budget:usize,Ghost(live):Ghost<ISet<int>>) -> (left:usize)
    requires
        work_partition(sizes.len(),f,live,old(work)@,old(tables)@,old(functions)@),
        free_ok(sizes.len(),false,live,old(tables)@),free_ok(f,true,live,old(functions)@),
    ensures
        work_partition(sizes.len(),f,live,final(work)@,final(tables)@,final(functions)@),
        free_ok(sizes.len(),false,live,final(tables)@),free_ok(f,true,live,final(functions)@),
        final(work).len()+final(tables).len()+final(functions).len()
            ==old(work).len()+old(tables).len()+old(functions).len(),
        sweep_cut(old(work)@,final(work)@,sizes@,budget,left),
        left==0 || final(work).len()==0,
        sweep_cost(old(work)@,sizes@)<=budget ==> (
            final(work).len()==0 && left==budget-sweep_cost(old(work)@,sizes@)),
        final(work).len()==0 ==> reclaimed(sizes.len(),f,live,final(tables)@,final(functions)@),
        budget>0 && old(work).len()>0 ==> final(work).len()<old(work).len(),
{
    let mut remaining=budget;
    let ghost total=work@.len()+tables@.len()+functions@.len();
    let ghost start=work@;
    let ghost initial=start.len();
    assert(start.take(initial as int) =~= start);
    while remaining!=0 && work.len()>0
        invariant
            work_partition(sizes.len(),f,live,work@,tables@,functions@),
            free_ok(sizes.len(),false,live,tables@),free_ok(f,true,live,functions@),
            work@.len()+tables@.len()+functions@.len()==total,
            work@.len()<=initial, work@.len()==initial ==> remaining==budget,
            sweep_cut(start,work@,sizes@,budget,remaining),
        decreases work.len(),
    {
        let ghost before=work@;
        let ghost credit=remaining;
        proof { release_step(sizes.len(),f,live,work@,tables@,functions@); }
        let obj=work.pop().unwrap();
        remaining-=1;
        match obj {
            Object::Table(id) => {
                remaining=remaining.saturating_sub(sizes[id]);
                tables.push(id);
            }
            Object::Function(id) => { functions.push(id); }
            Object::Thread(_) => {}
        }
        proof { sweep_debit(start,before,sizes@,budget,credit,remaining); }
    }
    proof {
        if sweep_cost(start,sizes@)<=budget {
            sufficient_budget(start,work@,sizes@,budget,remaining);
        }
        if work.len()==0 {
            empty_work(sizes.len(),f,live,work@,tables@,functions@);
        }
    }
    remaining
}

// The two arenas have the same identity policy. Their payload writes
// differ, but each successful allocation takes the newest free slot or
// appends precisely one slot if no identity is reusable.
spec fn arena_id(functions:bool,id:usize) -> Object {
    if functions { Object::Function(id) } else { Object::Table(id) }
}

spec fn pick(limit:usize,prior:Seq<usize>,id:usize,next:usize,rest:Seq<usize>) -> bool {
    if prior.len()==0 {
        id==limit && next==limit+1 && rest==prior
    } else {
        id==prior.last() && next==limit && rest==prior.drop_last()
    }
}

fn allocate_id(limit:usize,free:&mut Vec<usize>) -> (out:(usize,usize))
    requires old(free).len()>0 || limit<usize::MAX,
    ensures pick(limit,old(free)@,out.0,out.1,final(free)@),
{
    if let Some(id)=free.pop() {
        return (id,limit);
    }
    (limit,limit+1)
}

proof fn picked_fresh(limit:usize,prior:Seq<usize>,functions:bool,live:ISet<int>,
                      id:usize,next:usize,rest:Seq<usize>)
    requires
        free_ok(limit,functions,live,prior),
        pick(limit,prior,id,next,rest),
        prior.len()==0 ==> !live.contains(label(arena_id(functions,limit))),
    ensures
        id<next, limit<=next, !live.contains(label(arena_id(functions,id))),
        prior.len()>0 ==> prior.contains(id),
        !rest.contains(id),
        free_ok(next,functions,live,rest),
        forall |j:usize| #[trigger] rest.contains(j)==(prior.contains(j) && j!=id),
{
    if prior.len()>0 {
        assert(prior[prior.len()-1]==id);
        assert(rest.push(id) =~= prior);
        assert(!rest.contains(id)) by {
            if rest.contains(id) {
                let i=choose |i:int| 0<=i<rest.len() && rest[i]==id;
                assert(i!=prior.len()-1);
                assert(prior[i]==prior[prior.len()-1]);
            }
        }
        assert(rest.no_duplicates()) by {
            assert forall |i:int,j:int| 0<=i<rest.len() && 0<=j<rest.len() && i!=j
                implies rest[i]!=rest[j] by { assert(prior[i]!=prior[j]); }
        }
        assert forall |i:int| 0<=i<rest.len() implies ({
            let k=#[trigger] rest[i];
            k<next && !live.contains(label(arena_id(functions,k)))
        }) by {
            assert(prior[i]==rest[i]);
        }
        assert forall |j:usize| #[trigger] rest.contains(j)==(prior.contains(j) && j!=id)
            by { pushed(rest,id,j); }
    }
}

proof fn reserve_identity(limit:usize,xs:Seq<usize>,functions:bool,live:ISet<int>,obj:Object)
    requires free_ok(limit,functions,live,xs), !listed(xs,functions,obj),
    ensures free_ok(limit,functions,live.insert(label(obj)),xs),
{
    assert forall |i:int| 0<=i<xs.len() implies ({
        let id=#[trigger] xs[i];
        let o=arena_id(functions,id);
        id<limit && !live.insert(label(obj)).contains(label(o))
    }) by {
        let o=arena_id(functions,xs[i]);
        assert(xs.contains(xs[i]));
        assert(listed(xs,functions,o));
        distinct_labels(o,obj);
    }
}

proof fn reuse_during_sweep(t:usize,f:usize,a:Seq<usize>,b:Seq<usize>,work:Seq<Object>,
                            live:ISet<int>,functions:bool,id:usize,next:usize,rest:Seq<usize>)
    requires
        work_partition(t,f,live,work,a,b),
        free_ok(t,false,live,a),free_ok(f,true,live,b),
        pick(if functions { f } else { t },if functions { b } else { a },id,next,rest),
        functions && b.len()==0 ==> !live.contains(label(Object::Function(f))),
        !functions && a.len()==0 ==> !live.contains(label(Object::Table(t))),
    ensures ({
        let obj=arena_id(functions,id);
        let protected=live.insert(label(obj));
        let nt=if functions { t } else { next };
        let nf=if functions { next } else { f };
        let na=if functions { a } else { rest };
        let nb=if functions { rest } else { b };
        &&& t<=nt && f<=nf
        &&& valid(nt,nf,obj) && !live.contains(label(obj)) && !work.contains(obj)
        &&& !listed(na,false,obj) && !listed(nb,true,obj)
        &&& free_ok(nt,false,protected,na) && free_ok(nf,true,protected,nb)
        &&& work_partition(nt,nf,protected,work,na,nb)
    }),
{
    let obj=arena_id(functions,id);
    let protected=live.insert(label(obj));
    let nt=if functions { t } else { next };
    let nf=if functions { next } else { f };
    let na=if functions { a } else { rest };
    let nb=if functions { rest } else { b };
    if functions { picked_fresh(f,b,true,live,id,next,rest); }
    else { picked_fresh(t,a,false,live,id,next,rest); }
    if work.contains(obj) {
        let i=choose |i:int| 0<=i<work.len() && work[i]==obj;
        assert(valid(t,f,work[i]));
        if functions { assert(b.contains(id)); }
        else { assert(a.contains(id)); }
        assert(false);
    }
    reserve_identity(nt,na,false,live,obj);
    reserve_identity(nf,nb,true,live,obj);
    assert forall |i:int| 0<=i<work.len() implies valid(nt,nf,#[trigger] work[i]) by {
        assert(valid(t,f,work[i]));
        match work[i] {
            Object::Table(_) => {}
            Object::Function(_) => {}
            Object::Thread(_) => {}
        }
    }
    assert forall |o:Object| valid(nt,nf,o) implies #[trigger] work.contains(o)==(
        !(o is Thread) && !listed(na,false,o) && !listed(nb,true,o)
        && !protected.contains(label(o))) by {
        if o!=obj {
            distinct_labels(o,obj);
            match o {
                Object::Table(k) => { if !functions { assert(rest.contains(k)==(a.contains(k)&&k!=id)); } }
                Object::Function(k) => { if functions { assert(rest.contains(k)==(b.contains(k)&&k!=id)); } }
                Object::Thread(_) => {}
            }
            assert(valid(t,f,o));
        }
    }
}

// The finite mark proof gives a live subset of the closed arena. An
// in-range snapshot of that arena rules out live identities beyond either
// high-water mark, including the next index used by a growing allocation.
spec fn arena_bound(t:usize,f:usize,live:ISet<int>) -> bool {
    forall |o:Object| #[trigger] live.contains(label(o)) ==> valid(t,f,o)
}

proof fn bounded_marks(t:usize,f:usize,arena:Seq<Object>,live:ISet<int>,seen:Set<Object>,
                       marks:Seq<Object>)
    requires
        in_range(t,f,arena), live.subset_of(mark_ids(arena)),
        gc_graph::marked_exact(object_code(),seen,live),
        forall |o:Object| #[trigger] marks.contains(o)==seen.contains(o),
    ensures arena_bound(t,f,live), in_range(t,f,marks),
{
    assert forall |o:Object| #[trigger] live.contains(label(o)) implies valid(t,f,o) by {
        decode_identity(o);
        assert(mark_ids(arena).contains(label(o)));
        assert(arena.contains(o));
        let i=choose |i:int| 0<=i<arena.len() && arena[i]==o;
        assert(valid(t,f,arena[i]));
    }
    assert forall |i:int| 0<=i<marks.len() implies valid(t,f,#[trigger] marks[i]) by {
        assert(marks.contains(marks[i]));
        assert(seen.contains(marks[i]));
        assert(live.contains(label(marks[i])));
    }
}

proof fn preserve_bound(t:usize,f:usize,nt:usize,nf:usize,live:ISet<int>,obj:Object)
    requires arena_bound(t,f,live), t<=nt, f<=nf, valid(nt,nf,obj),
    ensures arena_bound(nt,nf,live.insert(label(obj))),
{
    let next=live.insert(label(obj));
    assert forall |o:Object| #[trigger] next.contains(label(o)) implies valid(nt,nf,o) by {
        distinct_labels(o,obj);
        if o!=obj {
            assert(live.contains(label(o)));
            assert(valid(t,f,o));
            match o {
                Object::Table(_) => {}
                Object::Function(_) => {}
                Object::Thread(_) => {}
            }
        }
    }
}

// The postconditions supply the same invariants for the next allocation
// or sweep slice. The pending sequence is shared, never rewritten.
fn allocate_between_slices(
    t:usize,f:usize,tables:&mut Vec<usize>,functions:&mut Vec<usize>,function:bool,
    Ghost(live):Ghost<ISet<int>>,Ghost(work):Ghost<Seq<Object>>,
) -> (out:(Object,usize,usize))
    requires
        arena_bound(t,f,live),
        work_partition(t,f,live,work,old(tables)@,old(functions)@),
        free_ok(t,false,live,old(tables)@),free_ok(f,true,live,old(functions)@),
        function ==> old(functions).len()>0 || f<usize::MAX,
        !function ==> old(tables).len()>0 || t<usize::MAX,
    ensures ({
        let (obj,nt,nf)=out;
        let next=live.insert(label(obj));
        &&& (obj is Function)==function && !(obj is Thread)
        &&& (match obj {
            Object::Table(id) => nf==f && final(functions)@==old(functions)@
                && pick(t,old(tables)@,id,nt,final(tables)@),
            Object::Function(id) => nt==t && final(tables)@==old(tables)@
                && pick(f,old(functions)@,id,nf,final(functions)@),
            Object::Thread(_) => false,
        })
        &&& t<=nt && f<=nf && valid(nt,nf,obj)
        &&& !live.contains(label(obj)) && !work.contains(obj)
        &&& arena_bound(nt,nf,next)
        &&& free_ok(nt,false,next,final(tables)@)
        &&& free_ok(nf,true,next,final(functions)@)
        &&& work_partition(nt,nf,next,work,final(tables)@,final(functions)@)
    }),
{
    let ghost a=tables@;
    let ghost b=functions@;
    if function {
        let (id,next)=allocate_id(f,functions);
        let obj=Object::Function(id);
        proof {
            assert(!live.contains(label(Object::Function(f))));
            reuse_during_sweep(t,f,a,b,work,live,true,id,next,functions@);
            assert(f<=next);
            preserve_bound(t,f,t,next,live,obj);
        }
        (obj,t,next)
    } else {
        let (id,next)=allocate_id(t,tables);
        let obj=Object::Table(id);
        proof {
            assert(!live.contains(label(Object::Table(t))));
            reuse_during_sweep(t,f,a,b,work,live,false,id,next,tables@);
            assert(t<=next);
            preserve_bound(t,f,next,f,live,obj);
        }
        (obj,next,f)
    }
}

// An initial free list disjoint from the arena remains disjoint from
// any reachable subset, even if unreachable objects await sweeping.
proof fn narrow_free(limit:usize,functions:bool,xs:Seq<usize>,heap:ISet<int>,live:ISet<int>)
    requires free_ok(limit,functions,heap,xs), live.subset_of(heap),
    ensures free_ok(limit,functions,live,xs),
{
    assert forall |i:int| 0<=i<xs.len() implies ({
        let k=#[trigger] xs[i];
        k<limit && !live.contains(label(arena_id(functions,k)))
    }) by {
        let obj=arena_id(functions,xs[i]);
        assert(!heap.contains(label(obj)));
    }
}

// Charge every arena slot, including all table lengths. This upper
// bound uses only the snapshot, independently of the chosen exclusions.
spec fn arena_cost(sizes:Seq<usize>,n:nat) -> int
    decreases n,
{
    if n==0 { 0 }
    else {
        arena_cost(sizes,(n-1) as nat)+1
            + if n<=sizes.len() { sizes[n-1] as int } else { 0int }
    }
}

proof fn candidate_cost(t:usize,excluded:Seq<Object>,sizes:Seq<usize>,n:nat)
    requires sizes.len()==t, n<=usize::MAX,
    ensures sweep_cost(victims(t,excluded,n),sizes)<=arena_cost(sizes,n),
    decreases n,
{
    if n>0 {
        let j=(n-1) as nat;
        candidate_cost(t,excluded,sizes,j);
        let item=decode(t,j as usize);
        let prior=victims(t,excluded,j);
        let current=victims(t,excluded,n);
        if !excluded.contains(item) {
            assert(current==prior.push(item));
            assert(current.drop_last() =~= prior);
            assert(current.last()==item);
            if n<=sizes.len() {
                assert(item==Object::Table(j as usize));
                assert(sweep_cost(current,sizes)==sweep_cost(prior,sizes)+1+sizes[n-1]);
            } else {
                assert(item is Function);
                assert(sweep_cost(current,sizes)==sweep_cost(prior,sizes)+1);
            }
        }
    }
}

fn sweep_after_drain(
    sizes:&[usize],f:usize,marks:&[Object],tables:&mut Vec<usize>,functions:&mut Vec<usize>,
    budget:usize,Ghost(arena):Ghost<Seq<Object>>,Ghost(seen):Ghost<Set<Object>>,
    Ghost(live):Ghost<ISet<int>>,
) -> (out:(Vec<Object>,usize))
    requires
        sizes.len()+f<=usize::MAX, old(tables).len()+old(functions).len()<=usize::MAX,
        in_range(sizes.len(),f,arena), live.subset_of(mark_ids(arena)),
        gc_graph::marked_exact(object_code(),seen,live),
        forall |o:Object| #[trigger] marks@.contains(o)==seen.contains(o),
        free_ok(sizes.len(),false,mark_ids(arena),old(tables)@),
        free_ok(f,true,mark_ids(arena),old(functions)@),
    ensures
        arena_bound(sizes.len(),f,live),
        work_partition(sizes.len(),f,live,out.0@,final(tables)@,final(functions)@),
        free_ok(sizes.len(),false,live,final(tables)@),
        free_ok(f,true,live,final(functions)@),
        out.1==0 || out.0.len()==0,
        arena_cost(sizes@,(sizes.len()+f) as nat)<=budget ==> out.0.len()==0,
        out.0.len()==0 ==> reclaimed(sizes.len(),f,live,final(tables)@,final(functions)@),
{
    let t=sizes.len();
    proof {
        bounded_marks(t,f,arena,live,seen,marks@);
        narrow_free(t,false,tables@,mark_ids(arena),live);
        narrow_free(f,true,functions@,mark_ids(arena),live);
        assert forall |i:int| 0<=i<tables.len() implies #[trigger] tables@[i]<t by {}
        assert forall |i:int| 0<=i<functions.len() implies #[trigger] functions@[i]<f by {}
    }
    let mut work=sweep_from_mark(t,f,tables.as_slice(),functions.as_slice(),marks,
                                 Ghost(seen),Ghost(live));
    assert(sweep_cost(work@,sizes@)<=arena_cost(sizes@,(t+f) as nat));
    let left=sweep_slice(&mut work,tables,functions,sizes,f,budget,Ghost(live));
    (work,left)
}

    fn traversal_charge(array: usize, nodes: usize) -> (out: usize)
        requires array<=usize::MAX/32, nodes<=usize::MAX/64,
        ensures
            out==1+array+if nodes==0 {2int} else {2*nodes},
            out>=3,
    {
        // START RUST
        1 + array + 2 * nodes.max(1)
        // END RUST
    }

    fn start_host_cycle(incremental: bool, credit: bool, sweeping: bool, planned: bool) -> (out: bool)
        ensures out==(incremental && !credit && !sweeping && !planned),
    {
        // START RUST
        incremental && !credit && !sweeping && !planned
        // END RUST
    }

    // A C API request reaches both sites. A Lua library call reaches
    // only the second. A prepared plan contains the unit restart cost.
    fn step_entry(incremental:bool,credit:bool,sweeping:bool,planned:bool,api:bool)
        -> (out:(bool,bool))
        ensures
            !(out.0 && out.1),
            (out.0 || out.1)==(incremental && !credit && !sweeping && !planned),
            out.0 ==> api,
            out.1 ==> !api,
            incremental && !credit && !sweeping ==> planned || out.0 || out.1,
    {
        let first=api && start_host_cycle(incremental,credit,sweeping,planned);
        let second=start_host_cycle(incremental,credit,sweeping,planned || first);
        (first,second)
    }

    // A cost can exceed the remaining budget. Use mathematical sums
    // here so the specification does not overflow even for a full slice.
    spec fn work_sum(costs: Seq<usize>, start: int, end: int) -> int
        decreases end-start,
    {
        if end<=start { 0 }
        else { work_sum(costs,start,end-1) + costs[end-1] }
    }

    fn advance_work(costs: &[usize], mut cursor: usize, mut budget: usize) -> (out: (usize, usize))
        ensures
            cursor <= out.0,
            out.0 == cursor || out.0 <= costs.len(),
            out.0 > cursor <==> cursor < costs.len() && budget != 0,
            out.0 < costs.len() ==> out.1 == 0,
            out.1 <= budget,
            ({
                let spent = work_sum(costs@,cursor as int,out.0 as int);
                out.1 == if spent >= budget { 0int } else { budget-spent }
            }),
            forall |i:int| cursor <= i < out.0 ==>
                #[trigger] work_sum(costs@,cursor as int,i) < budget,
    {
        let ghost start = cursor;
        let ghost initial = budget;
        // START RUST
        while cursor < costs.len() && budget != 0
            invariant
                start <= cursor,
                cursor == start || cursor <= costs.len(),
                budget <= initial,
                cursor == start ==> budget == initial,
                cursor > start ==> initial > 0 && start < costs.len(),
                ({
                    let spent = work_sum(costs@,start as int,cursor as int);
                    budget == if spent >= initial { 0int } else { initial-spent }
                }),
                forall |i:int| start <= i < cursor ==>
                    #[trigger] work_sum(costs@,start as int,i) < initial,
            decreases costs.len()-cursor,
        {
            assert(work_sum(costs@,start as int,cursor+1)
                == work_sum(costs@,start as int,cursor as int) + costs@[cursor as int]);
            budget = budget.saturating_sub(costs[cursor]);
            cursor += 1;
        }
        (cursor, budget)
        // END RUST
    }

    // Between atomic marking and sweep explicit requests consume a
    // byte credit. Nonpositive requests force progress, including
    // size_t inputs that become negative in the signed Lua counter.
    fn step_credit(remaining: u64, charged: u64, size: i64) -> (left: u64)
        ensures
            left <= remaining,
            left == 0 <==> size <= 0 || remaining <= charged + size,
            left > 0 ==> left + charged + size == remaining,
    {
        // START RUST
        if size <= 0 {
            return 0;
        }
        let credit = remaining.saturating_sub(charged);
        credit.saturating_sub(size as u64)
        // END RUST
    }

    fn step_split(remaining: u64, charged: u64, x: i64, y: i64)
        requires x > 0, y > 0, x + y <= i64::MAX,
    {
        let first = step_credit(remaining, charged, x);
        if first > 0 {
            let next = step_credit(first, 0, y);
            let combined = step_credit(remaining, charged, x + y);
            assert(next == combined);
        }
    }

    // Only a positive balance after *all* sweep batches can start a
    // callback. The last started callback is indivisible, even if its
    // cost exceeds that balance. Exact exhaustion cannot signal pause.
    fn sweep_and_invoke(quota:usize,remaining:usize,pending:usize,ready:bool)
        -> (out:(usize,usize,bool,usize))
        requires quota>0,
        ensures
            out.0<=remaining,out.1<=pending,quota<=out.3<quota+20,
            remaining>0 ==> out.0<remaining,
            ready && remaining==0 && pending>0 ==> out.1<pending,
            ready ==> out.2==(quota>remaining*20+pending*10),
            !ready ==> out.1==pending && out.2==(quota>remaining*20),
            out.2 ==> out.0==0 && (!ready || out.1==0),
            out.1<pending ==> out.0==0 && remaining*20+(pending-out.1-1)*10<quota,
            ready && out.1>0 ==> quota<=remaining*20+(pending-out.1)*10,
            !out.2 ==> out.0<remaining || out.1<pending,
    {
        let (next,available,budget)=sweep_batches(quota,remaining);
        if available==0 {return (next,pending,false,budget);}
        let starts=(available-1)/10+1;
        assert((starts-1)*10<available<=starts*10);
        let count=callback_starts(available,pending);
        assert(count==if starts<pending {starts} else {pending});
        // A refused suffix is put back unmodified. No callback ran,
        // so the available balance can transition straight to pause.
        let charged=if ready {count} else {0usize};
        let pause=sweep_pause(available,charged);
        assert(pause==(available>charged*10));
        assert(ready ==> pause==(available>pending*10));
        (next,pending-charged,pause,budget)
    }

    // A host sweep pops whole objects. Field counts do not contribute
    // to this budget. Ordinary guest-only marking retains sweep_slice.
    fn release_objects(work:&mut Vec<Object>,tables:&mut Vec<usize>,functions:&mut Vec<usize>,
                       t:usize,f:usize,budget:usize,Ghost(live):Ghost<ISet<int>>)
        requires
            work_partition(t,f,live,old(work)@,old(tables)@,old(functions)@),
            free_ok(t,false,live,old(tables)@),free_ok(f,true,live,old(functions)@),
        ensures
            work_partition(t,f,live,final(work)@,final(tables)@,final(functions)@),
            free_ok(t,false,live,final(tables)@),free_ok(f,true,live,final(functions)@),
            final(work).len()==if budget>=old(work).len() {0int} else {old(work).len()-budget},
            final(work)@==old(work)@.take(final(work).len() as int),
            final(work).len()==0 ==> reclaimed(t,f,live,final(tables)@,final(functions)@),
    {
        let ghost start=work@;
        let mut remaining=budget;
        assert(start.take(start.len() as int) =~= start);
        while remaining!=0 && work.len()>0
            invariant
                work_partition(t,f,live,work@,tables@,functions@),
                free_ok(t,false,live,tables@),free_ok(f,true,live,functions@),
                work.len()+budget==start.len()+remaining,
                work@==start.take(work.len() as int),remaining<=budget,
            decreases remaining
        {
            let ghost before=work@;
            proof {release_step(t,f,live,before,tables@,functions@);}
            let obj=work.pop().unwrap();
            remaining-=1;
            match obj {
                Object::Table(id)=>tables.push(id),
                Object::Function(id)=>functions.push(id),
                Object::Thread(_)=>{},
            }
            assert(work@ =~= start.take(work.len() as int));
        }
        proof {
            if work.len()==0 {empty_work(t,f,live,work@,tables@,functions@);}
        }
    }

    // These scans project ordered-set membership to equality on table
    // IDs. Functions with the same numeric index must never match.
    fn dead_table(work:&[Object],id:usize) -> (found:bool)
        ensures found==work@.contains(Object::Table(id)),
    {
        let mut i=0usize;
        while i<work.len()
            invariant
                i<=work.len(),
                forall |j:int| 0<=j<i ==> #[trigger] work@[j]!=Object::Table(id),
            decreases work.len()-i
        {
            if let Object::Table(k)=work[i] {
                if k==id {
                    assert(work@[i as int]==Object::Table(id));
                    return true;
                }
            }
            i+=1;
        }
        false
    }

    spec fn dead_suffix(work:Seq<Object>,recent:Seq<usize>,cut:usize) -> bool {
        &&& cut<=recent.len()
        &&& (cut==0 || !work.contains(Object::Table(recent[cut-1])))
        &&& forall |j:int| cut<=j<recent.len() ==>
            work.contains(Object::Table(#[trigger] recent[j]))
    }

    fn recent_cut(work:&[Object],recent:&[usize]) -> (cut:usize)
        ensures dead_suffix(work@,recent@,cut),
    {
        let mut n=recent.len();
        while n>0
            invariant n<=recent.len(),
                forall |j:int| n<=j<recent.len() ==>
                    work@.contains(Object::Table(#[trigger] recent@[j])),
            decreases n
        {
            if !dead_table(work,recent[n-1]) {return n;}
            n-=1;
        }
        n
    }

    // Reservation and budget checks precede alloc(). On success the
    // reused or newly appended table cannot still be in pending work.
    fn allocate_recent(t:usize,f:usize,tables:&mut Vec<usize>,functions:&mut Vec<usize>,
                       recent:&mut Vec<usize>,accepted:bool,host:bool,
                       Ghost(live):Ghost<ISet<int>>,Ghost(work):Ghost<Seq<Object>>)
        -> (out:Option<(usize,usize)>)
        requires
            arena_bound(t,f,live),
            work_partition(t,f,live,work,old(tables)@,old(functions)@),
            free_ok(t,false,live,old(tables)@),free_ok(f,true,live,old(functions)@),
            accepted ==> old(tables).len()>0 || t<usize::MAX,
            accepted && host ==> old(recent).len()<usize::MAX,
        ensures
            out.is_some()==accepted,final(functions)@==old(functions)@,
            !accepted ==> final(tables)@==old(tables)@ && final(recent)@==old(recent)@,
            out.is_some() ==> ({
                let (id,nt)=out.unwrap();
                let obj=Object::Table(id);
                let next=live.insert(label(obj));
                &&& pick(t,old(tables)@,id,nt,final(tables)@)
                &&& t<=nt && id<nt && !work.contains(obj)
                &&& arena_bound(nt,f,next)
                &&& free_ok(nt,false,next,final(tables)@)
                &&& free_ok(f,true,next,final(functions)@)
                &&& work_partition(nt,f,next,work,final(tables)@,final(functions)@)
                &&& final(recent)@==if host {old(recent)@.push(id)} else {old(recent)@}
                &&& (host ==> dead_suffix(work,final(recent)@,final(recent).len()))
            }),
    {
        if !accepted {return None;}
        let (obj,nt,_nf)=allocate_between_slices(t,f,tables,functions,false,Ghost(live),Ghost(work));
        let Object::Table(id)=obj else {return None;};
        if host {
            recent.push(id);
            assert(recent@[recent.len()-1]==id);
            assert(dead_suffix(work,recent@,recent.len()));
        }
        Some((id,nt))
    }

    spec fn selected(ids:Seq<usize>,o:Object) -> bool {
        match o {Object::Table(id)=>ids.contains(id),_=>false}
    }

    fn in_suffix(ids:&[usize],obj:Object) -> (found:bool)
        ensures found==selected(ids@,obj),
    {
        let Object::Table(id)=obj else {return false;};
        let mut i=0usize;
        while i<ids.len()
            invariant
                obj==Object::Table(id),
                i<=ids.len(),forall |j:int| 0<=j<i ==> #[trigger] ids@[j]!=id,
            decreases ids.len()-i
        {
            if ids[i]==id {
                assert(ids@[i as int]==id);
                assert(ids@.contains(id));
                return true;
            }
            i+=1;
        }
        false
    }

    spec fn select_work(work:Seq<Object>,ids:Seq<usize>,take:bool,n:int) -> Seq<Object>
        decreases n
    {
        if n<=0 {Seq::empty()} else {
            let prior=select_work(work,ids,take,n-1);
            if selected(ids,work[n-1])==take {prior.push(work[n-1])} else {prior}
        }
    }

    proof fn select_exact(work:Seq<Object>,ids:Seq<usize>,take:bool,n:int)
        requires 0<=n<=work.len(),work.no_duplicates(),
        ensures
            select_work(work,ids,take,n).no_duplicates(),
            forall |o:Object| #[trigger] select_work(work,ids,take,n).contains(o)==
                (work.take(n).contains(o) && selected(ids,o)==take),
        decreases n
    {
        if n==0 {
            assert(work.take(0) =~= Seq::<Object>::empty());
        } else {
            select_exact(work,ids,take,n-1);
            let prior=select_work(work,ids,take,n-1);
            let prefix=work.take(n-1);
            let obj=work[n-1];
            assert(prefix.push(obj) =~= work.take(n));
            if prefix.contains(obj) {
                let i=choose |i:int| 0<=i<prefix.len() && prefix[i]==obj;
                assert(work[i]==work[n-1]);
                assert(false);
            }
            assert(!prior.contains(obj));
            fresh_push(prior,obj);
            assert forall |o:Object| #[trigger] select_work(work,ids,take,n).contains(o)==
                (work.take(n).contains(o) && selected(ids,o)==take) by {
                pushed(prefix,obj,o);
                pushed(prior,obj,o);
                assert(prior.contains(o)==(prefix.contains(o) && selected(ids,o)==take));
            }
        }
    }

    fn select_ids(work:&[Object],ids:&[usize],take:bool) -> (out:Vec<Object>)
        requires work@.no_duplicates(),
        ensures
            out@==select_work(work@,ids@,take,work.len() as int),out@.no_duplicates(),
            forall |o:Object| #[trigger] out@.contains(o)==
                (work@.contains(o) && selected(ids@,o)==take),
    {
        let mut out=Vec::new();
        let mut i=0usize;
        while i<work.len()
            invariant i<=work.len(),out@==select_work(work@,ids@,take,i as int),
            decreases work.len()-i
        {
            let item=work[i];
            if in_suffix(ids,item)==take {out.push(item);}
            assert(out@==select_work(work@,ids@,take,i+1));
            i+=1;
        }
        proof {
            select_exact(work@,ids@,take,i as int);
            assert(work@.take(i as int) =~= work@);
        }
        out
    }

    // The proof deliberately permits any duplicate-free enumeration
    // of the moved set. Its order can affect free-list order but not
    // membership or the remaining quota.
    proof fn reassemble(t:usize,f:usize,live:ISet<int>,work:Seq<Object>,
                        tables:Seq<usize>,functions:Seq<usize>,
                        ids:Seq<usize>,kept:Seq<Object>,moved:Seq<Object>)
        requires
            work_partition(t,f,live,work,tables,functions),
            kept.no_duplicates(),moved.no_duplicates(),
            forall |o:Object| #[trigger] kept.contains(o)==
                (work.contains(o) && !selected(ids,o)),
            forall |o:Object| #[trigger] moved.contains(o)==
                (work.contains(o) && selected(ids,o)),
        ensures work_partition(t,f,live,kept+moved,tables,functions),
    {
        let both=kept+moved;
        assert forall |o:Object| #[trigger] both.contains(o)==work.contains(o) by {
            if both.contains(o) {
                let i=choose |i:int| 0<=i<both.len() && both[i]==o;
                if i<kept.len() {
                    assert(kept[i]==o);assert(kept.contains(o));
                } else {
                    assert(moved[i-kept.len()]==o);assert(moved.contains(o));
                }
            } else if work.contains(o) {
                if selected(ids,o) {
                    assert(moved.contains(o));
                    let i=choose |i:int| 0<=i<moved.len() && moved[i]==o;
                    assert(both[kept.len()+i]==o);
                } else {
                    assert(kept.contains(o));
                    let i=choose |i:int| 0<=i<kept.len() && kept[i]==o;
                    assert(both[i]==o);
                }
            }
        }
        assert forall |i:int| 0<=i<both.len() implies valid(t,f,#[trigger] both[i]) by {
            let o=both[i];
            assert(both.contains(o));
            assert(work.contains(o));
            let j=choose |j:int| 0<=j<work.len() && work[j]==o;
            assert(valid(t,f,work[j]));
        }
        assert forall |i:int,j:int| 0<=i<both.len() && 0<=j<both.len() && i!=j
            implies both[i]!=both[j] by {
            if i<kept.len() && j<kept.len() {
                assert(kept[i]!=kept[j]);
            } else if i>=kept.len() && j>=kept.len() {
                assert(moved[i-kept.len()]!=moved[j-kept.len()]);
            } else {
                let a=if i<kept.len() {i} else {j};
                let b=if i<kept.len() {j} else {i};
                assert(kept[a]==both[a]);
                assert(moved[b-kept.len()]==both[b]);
                assert(kept.contains(both[a]));
                assert(moved.contains(both[b]));
                assert(!selected(ids,both[a]) && selected(ids,both[b]));
            }
        }
        assert forall |o:Object| valid(t,f,o) implies #[trigger] both.contains(o)==(
            !(o is Thread) && !listed(tables,false,o) && !listed(functions,true,o)
            && !live.contains(label(o))) by {
            assert(both.contains(o)==work.contains(o));
        }
    }

    fn sweep_recent(work:&mut Vec<Object>,tables:&mut Vec<usize>,functions:&mut Vec<usize>,
                    t:usize,f:usize,mut recent:Vec<usize>,Ghost(live):Ghost<ISet<int>>)
        -> (cut:usize)
        requires
            work_partition(t,f,live,old(work)@,old(tables)@,old(functions)@),
            free_ok(t,false,live,old(tables)@),free_ok(f,true,live,old(functions)@),
        ensures
            work_partition(t,f,live,final(work)@,final(tables)@,final(functions)@),
            free_ok(t,false,live,final(tables)@),free_ok(f,true,live,final(functions)@),
            dead_suffix(old(work)@,recent@,cut),
            final(work)@==select_work(old(work)@,recent@.skip(cut as int),false,old(work).len() as int),
            forall |o:Object| #[trigger] final(work)@.contains(o)==
                (old(work)@.contains(o) && !selected(recent@.skip(cut as int),o)),
    {
        let ghost prior=recent@;
        let cut=recent_cut(work.as_slice(),recent.as_slice());
        let ids=recent.split_off(cut);
        assert(ids@ =~= prior.skip(cut as int));
        let mut kept=select_ids(work.as_slice(),ids.as_slice(),false);
        let mut moved=select_ids(work.as_slice(),ids.as_slice(),true);
        proof {reassemble(t,f,live,work@,tables@,functions@,ids@,kept@,moved@);}
        let ghost rest=kept@;
        let n=moved.len();
        kept.append(&mut moved);
        assert(kept@.take(rest.len() as int) =~= rest);
        *work=kept;
        release_objects(work,tables,functions,t,f,n,Ghost(live));
        assert(work@==rest);
        cut
    }

    // Repeated explicit host calls after the atomic phase. Only the
    // initial call has outstanding debt. No new guest allocation or
    // parameter change occurs between these requests.
    fn host_to_pause(
        work:&mut Vec<Object>,tables:&mut Vec<usize>,functions:&mut Vec<usize>,
        sizes:&[usize],f:usize,stepsize:usize,stepmul:usize,request:i64,
        initial_credit:u64,initial_debt:u64,initial_batches:usize,callbacks:usize,ready:bool,Ghost(live):Ghost<ISet<int>>,
    )
        requires
            (stepsize/8)*stepmul>=100,
            work_partition(sizes.len(),f,live,old(work)@,old(tables)@,old(functions)@),
            free_ok(sizes.len(),false,live,old(tables)@),
            free_ok(f,true,live,old(functions)@),
        ensures
            final(work).len()==0,
            reclaimed(sizes.len(),f,live,final(tables)@,final(functions)@),
            free_ok(sizes.len(),false,live,final(tables)@),
            free_ok(f,true,live,final(functions)@),
    {
        let scaled=(stepsize/8).saturating_mul(stepmul);
        assert(scaled>=100);
        let quota=scaled/100;
        let mut credit=initial_credit;
        let mut debt=initial_debt;
        let mut remaining=initial_batches;
        let mut pending=callbacks;
        loop
            invariant
                quota>0,
                work_partition(sizes.len(),f,live,work@,tables@,functions@),
                free_ok(sizes.len(),false,live,tables@),
                free_ok(f,true,live,functions@),
            decreases work.len(),remaining,pending,credit,
        {
            let left=step_credit(credit,debt,request);
            debt=0;
            if left>0 {
                assert(left<credit);
                credit=left;
            } else {
                let ghost count=work@.len();
                let ghost previous=remaining;
                let ghost prior_pending=pending;
                let (next,later,at_pause,budget)=sweep_and_invoke(quota,remaining,pending,ready);
                remaining=next;
                pending=later;
                release_objects(work,tables,functions,sizes.len(),f,budget,Ghost(live));
                if at_pause && work.len()==0 { return; }
                assert(work.len()<count || (work.len()==count &&
                    (remaining<previous || (remaining==previous && pending<prior_pending))));
                credit=stepsize as u64;
            }
        }
    }

    // Every discovered table is either waiting for its first pop
    // or permanently paid.
    spec fn host_frontier(seen:Set<usize>, waiting:Seq<usize>, paid:Seq<usize>) -> bool {
        &&& seen.len()==waiting.len()+paid.len()
        &&& waiting.no_duplicates()
        &&& paid.no_duplicates()
        &&& forall |id:usize| #[trigger] seen.contains(id) ==
            (waiting.contains(id) || paid.contains(id))
        &&& forall |id:usize| #[trigger] waiting.contains(id) ==> !paid.contains(id)
    }

    // The registry occupies the bottom of the initial gray stack.
    fn host_seed(registry:usize) -> (out:(BTreeSet<usize>,Vec<usize>))
        requires obeys_cmp::<usize>(), obeys_cmp_concrete_eq::<usize>(),
        ensures
            btree_set_inv(&out.0),
            out.0@==Set::<usize>::empty().insert(registry),
            out.1@==seq![registry],
            host_frontier(out.0@,out.1@,Seq::empty()),
    {
        let mut seen=BTreeSet::new();
        seen.insert(registry);
        let waiting=vec![registry];
        proof {
            broadcast use vstd::set::group_set_lemmas;
            let empty=Set::<usize>::empty();
            assert(seen@==empty.insert(registry));
            assert(seen@.len()==1);
            assert(waiting@.no_duplicates());
            assert forall |id:usize| #[trigger] seen@.contains(id)==waiting@.contains(id) by {
                pushed(Seq::<usize>::empty(),registry,id);
            }
        }
        (seen,waiting)
    }

    fn host_discover(seen:&mut BTreeSet<usize>,waiting:&mut Vec<usize>,next:usize,
                     Ghost(paid):Ghost<Seq<usize>>)
        requires
            obeys_cmp::<usize>(),obeys_cmp_concrete_eq::<usize>(),
            btree_set_inv(old(seen)),old(waiting).len()<usize::MAX,
            host_frontier(old(seen)@,old(waiting)@,paid),
        ensures
            btree_set_inv(final(seen)),
            host_frontier(final(seen)@,final(waiting)@,paid),
            final(seen)@==old(seen)@.insert(next),
            final(waiting)@==if old(seen)@.contains(next) {old(waiting)@}
                else {old(waiting)@.push(next)},
    {
        let ghost prior=seen@;
        let ghost stack=waiting@;
        if seen.insert(next) {
            waiting.push(next);
            proof {
                broadcast use vstd::set::group_set_lemmas;
                assert(!prior.contains(next));
                assert(seen@.len()==prior.len()+1);
                fresh_push(stack,next);
                assert forall |id:usize| #[trigger] seen@.contains(id) ==
                    (waiting@.contains(id) || paid.contains(id)) by {
                    pushed(stack,next,id);
                    assert(prior.contains(id)==(stack.contains(id)||paid.contains(id)));
                }
                assert forall |id:usize| #[trigger] waiting@.contains(id)
                    implies !paid.contains(id) by {
                    pushed(stack,next,id);
                }
            }
        } else {
            assert(prior.contains(next));
            assert(seen@ =~= prior);
        }
    }

    fn host_pop(waiting:&mut Vec<usize>,Ghost(seen):Ghost<Set<usize>>,
                Ghost(paid):Ghost<Seq<usize>>) -> (id:usize)
        requires
            host_frontier(seen,old(waiting)@,paid), old(waiting).len()>0,
        ensures
            id==old(waiting)@.last(), final(waiting)@==old(waiting)@.drop_last(),
            !paid.contains(id),
            host_frontier(seen,final(waiting)@,paid.push(id)),
    {
        let ghost stack=waiting@;
        let id=waiting.pop().unwrap();
        proof {
            let rest=waiting@;
            assert(rest.push(id) =~= stack);
            pushed(rest,id,id);
            assert(!paid.contains(id));
            fresh_push(paid,id);
            assert(!rest.contains(id)) by {
                if rest.contains(id) {
                    let i=choose |i:int| 0<=i<rest.len() && rest[i]==id;
                    assert(stack[i]==stack[stack.len()-1]);
                    assert(i!=stack.len()-1);
                }
            }
            assert(rest.no_duplicates()) by {
                assert forall |i:int,j:int| 0<=i<rest.len() && 0<=j<rest.len() && i!=j
                    implies rest[i]!=rest[j] by { assert(stack[i]!=stack[j]); }
            }
            assert forall |v:usize| #[trigger] seen.contains(v) ==
                (rest.contains(v) || paid.push(id).contains(v)) by {
                pushed(rest,id,v);
                pushed(paid,id,v);
                assert(seen.contains(v)==(stack.contains(v)||paid.contains(v)));
            }
            assert forall |v:usize| #[trigger] rest.contains(v)
                implies !paid.push(id).contains(v) by {
                pushed(rest,id,v);
                pushed(paid,id,v);
                assert(stack.contains(v));
            }
        }
        id
    }

    type PlanStack=(Set<usize>,Seq<usize>);

    spec fn offer_step(state:PlanStack, item:Option<usize>) -> PlanStack {
        match item {
            Some(id) => (state.0.insert(id),
                if state.0.contains(id) {state.1} else {state.1.push(id)}),
            None => state,
        }
    }

    fn host_offer(seen:&mut BTreeSet<usize>,waiting:&mut Vec<usize>,item:Option<usize>,
                  Ghost(paid):Ghost<Seq<usize>>)
        requires
            obeys_cmp::<usize>(),obeys_cmp_concrete_eq::<usize>(),
            btree_set_inv(old(seen)),old(waiting).len()<usize::MAX,
            host_frontier(old(seen)@,old(waiting)@,paid),
        ensures
            btree_set_inv(final(seen)),
            host_frontier(final(seen)@,final(waiting)@,paid),
            final(waiting).len()<=old(waiting).len()+1,
            (final(seen)@,final(waiting)@)==offer_step((old(seen)@,old(waiting)@),item),
    {
        if let Some(id)=item {
            host_discover(seen,waiting,id,Ghost(paid));
        }
    }

    // HostCycle keeps the charge and child list in an Option until
    // first discovery. The waiting token denotes that complete payload.
    fn offer_prototype(seen:&mut BTreeSet<usize>,waiting:&mut Vec<usize>,id:usize,
                       gray:&mut Option<(usize,Vec<usize>)>,Ghost(paid):Ghost<Seq<usize>>)
        -> (row:Option<(usize,Vec<usize>)>)
        requires
            obeys_cmp::<usize>(),obeys_cmp_concrete_eq::<usize>(),
            btree_set_inv(old(seen)),old(waiting).len()<usize::MAX,
            host_frontier(old(seen)@,old(waiting)@,paid),
            old(gray).is_none()==old(seen)@.contains(id),
        ensures
            btree_set_inv(final(seen)),final(gray).is_none(),final(seen)@.contains(id),
            row==*old(gray),row.is_some()==!old(seen)@.contains(id),
            final(waiting)@==if row.is_some() {old(waiting)@.push(id)} else {old(waiting)@},
            host_frontier(final(seen)@,final(waiting)@,paid),
            (final(seen)@,final(waiting)@)==offer_step((old(seen)@,old(waiting)@),Some(id)),
    {
        let ghost prior=seen@;
        let row=gray.take();
        if row.is_some() {
            host_discover(seen,waiting,id,Ghost(paid));
        } else {
            assert(prior.insert(id) =~= prior);
        }
        row
    }

    // The projected primitive array stores light userdata at index
    // six. Visit it immediately after nil and Boolean metatables.
    spec fn primitive_order() -> Seq<usize> {
        seq![0usize,1usize,6usize,2usize,3usize,4usize,5usize]
    }

    spec fn seed_prefix(registry:usize,slots:Seq<Option<usize>>,n:int) -> PlanStack
        decreases n
    {
        if n<=0 {
            (Set::<usize>::empty().insert(registry),seq![registry])
        } else {
            let tag=primitive_order()[n-1];
            offer_step(seed_prefix(registry,slots,n-1),slots[tag as int])
        }
    }

    fn seed_primitives(registry:usize,slots:&[Option<usize>])
        -> (out:(BTreeSet<usize>,Vec<usize>))
        requires slots.len()==7,obeys_cmp::<usize>(),obeys_cmp_concrete_eq::<usize>(),
        ensures
            btree_set_inv(&out.0),host_frontier(out.0@,out.1@,Seq::empty()),
            (out.0@,out.1@)==seed_prefix(registry,slots@,7),
            1<=out.1.len()<=8,out.1@[0]==registry,
    {
        let (mut seen,mut waiting)=host_seed(registry);
        let order=[0usize,1,6,2,3,4,5];
        assert(order@ =~= primitive_order());
        let mut i=0usize;
        while i<order.len()
            invariant
                slots.len()==7,order@==primitive_order(),order.len()==7,
                i<=7,1<=waiting.len()<=i+1,waiting@[0]==registry,
                obeys_cmp::<usize>(),obeys_cmp_concrete_eq::<usize>(),
                btree_set_inv(&seen),host_frontier(seen@,waiting@,Seq::empty()),
                (seen@,waiting@)==seed_prefix(registry,slots@,i as int),
            decreases order.len()-i
        {
            let tag=order[i];
            assert(tag<7);
            host_offer(&mut seen,&mut waiting,slots[tag],Ghost(Seq::empty()));
            assert((seen@,waiting@)==seed_prefix(registry,slots@,i+1));
            i+=1;
        }
        (seen,waiting)
    }

    // A slotless userdata joins the paid history immediately. Its
    // metatable still follows ordinary discovery and can be pending.
    fn settle_userdata(seen:&mut BTreeSet<usize>,waiting:&mut Vec<usize>,
                       id:usize,mt:Option<usize>,Ghost(paid):Ghost<Seq<usize>>) -> (fresh:bool)
        requires
            obeys_cmp::<usize>(),obeys_cmp_concrete_eq::<usize>(),
            btree_set_inv(old(seen)),old(waiting).len()<usize::MAX,
            host_frontier(old(seen)@,old(waiting)@,paid),
        ensures
            btree_set_inv(final(seen)),
            fresh==!old(seen)@.contains(id),
            host_frontier(final(seen)@,final(waiting)@,if fresh {paid.push(id)} else {paid}),
            !fresh ==> final(seen)@==old(seen)@ && final(waiting)@==old(waiting)@,
            fresh ==> (final(seen)@,final(waiting)@)==
                offer_step((old(seen)@.insert(id),old(waiting)@),mt),
            fresh ==> !final(waiting)@.contains(id),
    {
        let ghost prior=seen@;
        if !seen.insert(id) {
            assert(prior.contains(id));
            assert(seen@ =~= prior);
            return false;
        }
        proof {
            broadcast use vstd::set::group_set_lemmas;
            assert(!prior.contains(id));
            assert(seen@.len()==prior.len()+1);
            fresh_push(paid,id);
            assert forall |v:usize| #[trigger] seen@.contains(v) ==
                (waiting@.contains(v) || paid.push(id).contains(v)) by {
                pushed(paid,id,v);
                assert(prior.contains(v)==(waiting@.contains(v)||paid.contains(v)));
            }
            assert forall |v:usize| #[trigger] waiting@.contains(v)
                implies !paid.push(id).contains(v) by {
                pushed(paid,id,v);
                assert(v!=id);
            }
            assert(host_frontier(seen@,waiting@,paid.push(id)));
        }
        host_offer(seen,waiting,mt,Ghost(paid.push(id)));
        proof { pushed(paid,id,id); }
        assert(!waiting@.contains(id));
        true
    }

    // Forget slotless IDs when predicting the gray stack. Already-paid
    // userdata must not offer a newly attached metatable on a later hit.
    spec fn queued_view(state:PlanStack,zero:Set<usize>) -> PlanStack {
        (state.0.difference(zero),state.1)
    }

    proof fn projected_offer(state:PlanStack,zero:Set<usize>,item:Option<usize>)
        requires item.is_some() ==> !zero.contains(item.unwrap()),
        ensures queued_view(offer_step(state,item),zero)==
            offer_step(queued_view(state,zero),item),
    {
        if let Some(id)=item {
            assert(state.0.insert(id).difference(zero) =~= state.0.difference(zero).insert(id));
            assert(state.0.difference(zero).contains(id)==state.0.contains(id));
        }
    }

    fn projected_userdata(seen:&mut BTreeSet<usize>,waiting:&mut Vec<usize>,
                          id:usize,mt:Option<usize>,Ghost(paid):Ghost<Seq<usize>>,
                          Ghost(zero):Ghost<Set<usize>>) -> (edge:Option<usize>)
        requires
            obeys_cmp::<usize>(),obeys_cmp_concrete_eq::<usize>(),
            btree_set_inv(old(seen)),old(waiting).len()<usize::MAX,
            host_frontier(old(seen)@,old(waiting)@,paid),
            zero.contains(id),mt.is_some() ==> !zero.contains(mt.unwrap()),
        ensures
            edge==if old(seen)@.contains(id) {None} else {mt},
            queued_view((final(seen)@,final(waiting)@),zero)==
                offer_step(queued_view((old(seen)@,old(waiting)@),zero),edge),
            btree_set_inv(final(seen)),
            host_frontier(final(seen)@,final(waiting)@,
                if old(seen)@.contains(id) {paid} else {paid.push(id)}),
    {
        let ghost prior=seen@;
        let ghost stack=waiting@;
        if settle_userdata(seen,waiting,id,mt,Ghost(paid)) {
            proof {
                assert(prior.insert(id).difference(zero) =~= prior.difference(zero));
                projected_offer((prior.insert(id),stack),zero,mt);
            }
            mt
        } else {
            None
        }
    }

    // None represents a failed try_borrow, distinct from Some(Value::Nil).
    // A lazy register prefix wins over materialized bindings.
    struct HostLocals {
        hidden:Option<(usize,Vec<Value>)>,
        original:Vec<Value>,
        operands:Vec<Value>,
        registers:Option<(Vec<Option<Value>>,usize)>,
        bindings:Vec<Option<Value>>,
    }

    spec fn readable(base:Seq<Value>,slots:Seq<Option<Value>>,n:int) -> Seq<Value>
        decreases n
    {
        if n<=0 {base} else {
            let before=readable(base,slots,n-1);
            match slots[n-1] {Some(v)=>before.push(v),None=>before}
        }
    }

    spec fn host_local_values(base:Seq<Value>,frame:HostLocals) -> Seq<Value> {
        match frame.registers {
            Some((regs,limit))=>readable(base,regs@,if limit<regs.len() {limit as int} else {regs.len() as int}),
            None=>readable(base,frame.bindings@,frame.bindings.len() as int),
        }
    }

    fn read_frame_slots(out:&mut Vec<Value>,frame:&HostLocals)
        ensures final(out)@==host_local_values(old(out)@,*frame),
    {
        let ghost base=out@;
        let (slots,n)=match &frame.registers {
            Some((regs,limit))=>(regs.as_slice(),(*limit).min(regs.len())),
            None=>(frame.bindings.as_slice(),frame.bindings.len()),
        };
        assert(n<=slots.len());
        assert(host_local_values(base,*frame)==readable(base,slots@,n as int));
        let mut i=0usize;
        while i<n
            invariant i<=n<=slots.len(),out@==readable(base,slots@,i as int),
            decreases n-i
        {
            if let Some(value)=slots[i] {out.push(value);}
            assert(out@==readable(base,slots@,i+1));
            i+=1;
        }
    }

    // Missing original cells are the old function and cleared parameters.
    spec fn original_slot(slots:Seq<Value>,i:int,default_value:Value) -> Value {
        if 0<=i<slots.len() {slots[i]} else {default_value}
    }

    spec fn original_row(base:Seq<Value>,slots:Seq<Value>,n:int) -> Seq<Value>
        decreases n
    {
        if n<=0 {base} else {
            original_row(base,slots,n-1).push(original_slot(slots,n,Value::Nil))
        }
    }

    spec fn hidden_row(base:Seq<Value>,function:Value,frame:HostLocals) -> Seq<Value> {
        let first=base.push(original_slot(frame.original@,0,function));
        match frame.hidden {
            Some((fixed,extra))=>(original_row(first,frame.original@,fixed as int)+extra@).push(function),
            None=>first,
        }
    }

    fn read_hidden(out:&mut Vec<Value>,function:Value,frame:&HostLocals)
        ensures final(out)@==hidden_row(old(out)@,function,*frame),
    {
        let slots=&frame.original;
        out.push(if slots.len()==0 {function} else {slots[0]});
        let ghost base=out@;
        if let Some((fixed,extra))=&frame.hidden {
            let mut i=0usize;
            while i<*fixed
                invariant i<=*fixed,out@==original_row(base,slots@,i as int),
                decreases *fixed-i
            {
                i+=1;
                out.push(if i<slots.len() {slots[i]} else {Value::Nil});
                assert(out@==original_row(base,slots@,i as int));
            }
            append_frame_group(out,extra.as_slice());
            out.push(function);
        }
    }

    spec fn parked_data(stack:Seq<Value>,n:int) -> Seq<Value>
        decreases n
    {
        if n<=0 { Seq::empty() } else {
            let before=parked_data(stack,n-1);
            let v=stack[n-1];
            if value_object(v).is_some() || v==Value::Bytes {before.push(v)} else {before}
        }
    }

    // The wire ends in function, actual arguments and handler.
    fn direct_roots(stack:&[Value],prefix:usize,base:usize,nargs:usize) -> (out:Vec<Value>)
        requires base>prefix, base+nargs+1==prefix+stack.len(),
        ensures
            out@==parked_data(stack@,stack.len()-nargs-2),
            out.len()<=stack.len()-nargs-2,
    {
        let keep=base.saturating_sub(prefix).saturating_sub(1);
        assert(keep+nargs+2==stack.len());
        let mut out=Vec::new();
        let mut i=0usize;
        while i<keep
            invariant i<=keep<=stack.len(),out.len()<=i,out@==parked_data(stack@,i as int),
            decreases keep-i
        {
            let v=stack[i];
            if matches!(v,Value::Table(_)|Value::Userdata(_)|Value::Function(_)|Value::Thread(_)|Value::Bytes) {
                out.push(v);
            }
            assert(out@==parked_data(stack@,i+1));
            i+=1;
        }
        out
    }

    spec fn active_stack(functions:Seq<Value>,frames:Seq<HostLocals>,groups:Seq<Vec<Value>>,n:int)
        -> Seq<Value>
        decreases n
    {
        if n<=0 {Seq::empty()} else {
            let base=active_stack(functions,frames,groups,n-1)+groups[n-1]@;
            if n<=frames.len() {
                host_local_values(hidden_row(base,functions[n-1],frames[n-1]),frames[n-1])+frames[n-1].operands@
            } else {base.push(functions[n-1])}
        }
    }

    spec fn parked_count(groups:Seq<Vec<Value>>,n:int) -> int
        decreases n
    {
        if n<=0 {0} else {parked_count(groups,n-1)+groups[n-1].len()}
    }

    // Group the same-thread caller roots by their insertion boundary,
    // including the trailing group for calls beyond all active frames.
    // Every projected caller value already contributes to caller_slots.
    fn main_snapshot(functions:&[Value],frames:&[HostLocals],stack:&[Value],prefix:usize,
                     groups:&[Vec<Value>]) -> (out:(Vec<Value>,usize))
        requires groups.len()==functions.len()+1,
        ensures ({
            let n=functions.len() as int;
            let active=active_stack(functions@,frames@,groups@,n)+groups@[n]@;
            let parked=parked_count(groups@,groups.len() as int);
            &&& out.0@==active+stack@
            &&& out.1==if prefix>=parked {prefix-parked} else {0}
            &&& parked<=prefix ==> out.1+out.0.len()+2==prefix+active.len()-parked+stack.len()+2
        }),
    {
        let mut roots=Vec::new();
        let mut left=prefix;
        let mut i=0usize;
        while i<functions.len()
            invariant
                groups.len()==functions.len()+1,
                i<=functions.len(),roots@==active_stack(functions@,frames@,groups@,i as int),
                left==if prefix>=parked_count(groups@,i as int) {
                    prefix-parked_count(groups@,i as int)
                } else {0},
            decreases functions.len()-i
        {
            append_frame_group(&mut roots,groups[i].as_slice());
            left=left.saturating_sub(groups[i].len());
            assert(parked_count(groups@,i+1)==parked_count(groups@,i as int)+groups@[i as int].len());
            if i<frames.len() {
                read_hidden(&mut roots,functions[i],&frames[i]);
                read_frame_slots(&mut roots,&frames[i]);
                append_frame_group(&mut roots,frames[i].operands.as_slice());
            } else {roots.push(functions[i]);}
            assert(roots@==active_stack(functions@,frames@,groups@,i+1));
            i+=1;
        }
        append_frame_group(&mut roots,groups[i].as_slice());
        left=left.saturating_sub(groups[i].len());
        assert(parked_count(groups@,i+1)==parked_count(groups@,i as int)+groups@[i as int].len());
        append_frame_group(&mut roots,stack);
        (roots,left)
    }

    type CallerRoot = (usize,usize,Value);
    type AtDepth = (usize,Value);

    // Every first entry for a deeper caller advances the insertion
    // boundary. An entry for another thread cannot move that boundary.
    spec fn stop_level(items:Seq<CallerRoot>,id:usize,frames:usize,n:int) -> usize
        decreases n
    {
        if n<=0 {0usize} else {
            let before=stop_level(items,id,frames,n-1);
            let (thread,at,_)=items[n-1];
            let level=if at<frames {at} else {frames};
            if thread==id && before<level {level} else {before}
        }
    }

    spec fn placements(items:Seq<CallerRoot>,id:usize,frames:usize,n:int) -> Seq<AtDepth>
        decreases n
    {
        if n<=0 {Seq::empty()} else {
            let before=placements(items,id,frames,n-1);
            let (thread,_,v)=items[n-1];
            if thread==id {before.push((stop_level(items,id,frames,n),v))} else {before}
        }
    }

    spec fn stamp(row:Seq<Value>,level:usize) -> Seq<AtDepth> {
        Seq::new(row.len(),|i:int| (level,row[i]))
    }

    spec fn row_order(groups:Seq<Vec<Value>>,n:int) -> Seq<AtDepth>
        decreases n
    {
        if n<=0 {Seq::empty()} else {
            row_order(groups,n-1)+stamp(groups[n-1]@,(n-1) as usize)
        }
    }

    spec fn with_open_row(groups:Seq<Vec<Value>>,row:Seq<Value>) -> Seq<AtDepth> {
        row_order(groups,groups.len() as int)+stamp(row,groups.len() as usize)
    }

    proof fn old_groups(before:Seq<Vec<Value>>,next:Vec<Value>,n:int)
        requires 0<=n<=before.len(),
        ensures
            row_order(before.push(next),n)==row_order(before,n),
            parked_count(before.push(next),n)==parked_count(before,n),
        decreases n
    {
        if n>0 {
            old_groups(before,next,n-1);
            assert(before.push(next)[n-1]==before[n-1]);
        }
    }

    // Finish the open row and any skipped levels without changing
    // the recorded positions, order or number of retained values.
    fn fill_groups(groups:&mut Vec<Vec<Value>>,mut row:Vec<Value>,end:usize)
        -> (tail:Vec<Value>)
        requires old(groups).len()<=end,
        ensures
            final(groups).len()==end,
            with_open_row(final(groups)@,tail@)==with_open_row(old(groups)@,row@),
            parked_count(final(groups)@,end as int)+tail.len()==
                parked_count(old(groups)@,old(groups).len() as int)+row.len(),
            old(groups).len()<end ==> tail.len()==0,
    {
        let ghost order=with_open_row(groups@,row@);
        let ghost count=parked_count(groups@,groups.len() as int)+row.len();
        while groups.len()<end
            invariant
                old(groups).len()<=groups.len()<=end,
                with_open_row(groups@,row@)==order,
                parked_count(groups@,groups.len() as int)+row.len()==count,
                old(groups).len()<groups.len() ==> row.len()==0,
            decreases end-groups.len()
        {
            let ghost prior=groups@;
            let ghost n=groups.len() as int;
            let ghost added=row@;
            proof { old_groups(groups@,row,n); }
            groups.push(row);
            row=Vec::new();
            assert(row_order(groups@,n)==row_order(prior,n));
            assert(parked_count(groups@,n)==parked_count(prior,n));
            assert(row_order(groups@,n+1)==row_order(prior,n)+stamp(added,n as usize));
            assert(parked_count(groups@,n+1)==parked_count(prior,n)+added.len());
            assert(with_open_row(groups@,row@) =~= row_order(groups@,n+1));
        }
        row
    }

    fn caller_groups(items:&[CallerRoot],id:usize,frames:usize) -> (out:Vec<Vec<Value>>)
        requires frames<usize::MAX,
        ensures
            out.len()==frames+1,
            row_order(out@,out.len() as int)==placements(items@,id,frames,items.len() as int),
            parked_count(out@,out.len() as int)==placements(items@,id,frames,items.len() as int).len(),
    {
        let mut groups:Vec<Vec<Value>>=Vec::new();
        let mut row=Vec::new();
        let mut i=0usize;
        assert(with_open_row(groups@,row@) =~= Seq::empty());
        while i<items.len()
            invariant
                i<=items.len(),frames<usize::MAX,
                groups.len()<=frames,
                groups.len()==stop_level(items@,id,frames,i as int),
                with_open_row(groups@,row@)==placements(items@,id,frames,i as int),
                parked_count(groups@,groups.len() as int)+row.len()==
                    placements(items@,id,frames,i as int).len(),
            decreases items.len()-i
        {
            let (thread,depth,value)=items[i];
            if thread==id {
                let level=groups.len().max(depth.min(frames));
                assert(level==stop_level(items@,id,frames,i+1));
                row=fill_groups(&mut groups,row,level);
                let ghost before=row@;
                row.push(value);
                assert(stamp(row@,level) =~= stamp(before,level).push((level,value)));
                assert(with_open_row(groups@,row@) =~=
                    placements(items@,id,frames,i as int).push((level,value)));
            }
            assert(groups.len()==stop_level(items@,id,frames,i+1));
            assert(with_open_row(groups@,row@)==placements(items@,id,frames,i+1));
            i+=1;
        }
        let tail=fill_groups(&mut groups,row,frames+1);
        assert(tail.len()==0);
        assert(with_open_row(groups@,tail@) =~= row_order(groups@,groups.len() as int));
        groups
    }


    fn grouped_snapshot(functions:&[Value],frames:&[HostLocals],stack:&[Value],
                        prefix:usize,items:&[CallerRoot],id:usize)
        -> (out:(Vec<Value>,usize,Vec<Vec<Value>>))
        requires functions.len()<usize::MAX,
        ensures ({
            let n=functions.len();
            let placed=placements(items@,id,functions.len(),items.len() as int);
            let groups=out.2@;
            let active=active_stack(functions@,frames@,groups,n as int)+groups[n as int]@;
            &&& groups.len()==n+1
            &&& row_order(groups,groups.len() as int)==placed
            &&& parked_count(groups,groups.len() as int)==placed.len()
            &&& out.0@==active+stack@
            &&& out.1==if prefix>=placed.len() {prefix-placed.len()} else {0}
        }),
    {
        let groups=caller_groups(items,id,functions.len());
        let (roots,left)=main_snapshot(functions,frames,stack,prefix,groups.as_slice());
        (roots,left,groups)
    }

    spec fn root_table(value:Value) -> Option<usize> {
        match value { Value::Table(id)|Value::Userdata(id)=>Some(id), _=>None }
    }

    spec fn stack_plan(initial:Set<usize>,stack:Seq<Value>,n:int) -> PlanStack
        decreases n
    {
        if n<=0 { (initial,Seq::empty()) }
        else { offer_step(stack_plan(initial,stack,n-1),root_table(stack[n-1])) }
    }

    fn host_stack_plan(seen:&mut BTreeSet<usize>,waiting:&mut Vec<usize>,
                       stack:&[Value],Ghost(paid):Ghost<Seq<usize>>)
        requires
            obeys_cmp::<usize>(),obeys_cmp_concrete_eq::<usize>(),
            btree_set_inv(old(seen)),old(waiting).len()==0,
            host_frontier(old(seen)@,old(waiting)@,paid),
        ensures
            btree_set_inv(final(seen)),
            host_frontier(final(seen)@,final(waiting)@,paid),
            (final(seen)@,final(waiting)@)==stack_plan(old(seen)@,stack@,stack.len() as int),
    {
        let ghost initial=seen@;
        assert(waiting@ =~= Seq::<usize>::empty());
        let mut i=0usize;
        while i<stack.len()
            invariant
                obeys_cmp::<usize>(),obeys_cmp_concrete_eq::<usize>(),
                waiting.len()<=i<=stack.len(),btree_set_inv(seen),
                host_frontier(seen@,waiting@,paid),
                (seen@,waiting@)==stack_plan(initial,stack@,i as int),
            decreases stack.len()-i
        {
            let item=match stack[i] { Value::Table(id)|Value::Userdata(id)=>Some(id), _=>None };
            host_offer(seen,waiting,item,Ghost(paid));
            assert((seen@,waiting@)==stack_plan(initial,stack@,i+1));
            i+=1;
        }
    }

    // Table keys precede table values. A collectable key on a weak-key
    // table blocks the value even when it is not itself a table.
    spec fn host_pair_step(before:PlanStack,wk:bool,wv:bool,k:Key,v:Value) -> PlanStack {
        let key=match k { Key::Table(id)|Key::Userdata(id)=>Some(id), _=>None };
        let first=offer_step(before,if wk {None} else {key});
        if wv || (wk && key_object(k).is_some()) { first }
        else { offer_step(first,root_table(v)) }
    }

    fn host_pair(seen:&mut BTreeSet<usize>,waiting:&mut Vec<usize>,
                 wk:bool,wv:bool,key:Key,value:Value,Ghost(paid):Ghost<Seq<usize>>)
        requires
            obeys_cmp::<usize>(),obeys_cmp_concrete_eq::<usize>(),
            btree_set_inv(old(seen)),old(waiting).len()+2<=usize::MAX,
            host_frontier(old(seen)@,old(waiting)@,paid),
        ensures
            btree_set_inv(final(seen)),
            host_frontier(final(seen)@,final(waiting)@,paid),
            final(waiting).len()<=old(waiting).len()+2,
            (final(seen)@,final(waiting)@)==
                host_pair_step((old(seen)@,old(waiting)@),wk,wv,key,value),
    {
        let weak_key=wk && Object::from_key(&key).is_some();
        let k=if !wk { match key { Key::Table(id)|Key::Userdata(id)=>Some(id), _=>None } } else { None };
        host_offer(seen,waiting,k,Ghost(paid));
        if !wv && !weak_key {
            let v=match value { Value::Table(id)|Value::Userdata(id)=>Some(id), _=>None };
            host_offer(seen,waiting,v,Ghost(paid));
        }
    }

    spec fn host_row_plan(start:PlanStack,mt:Option<usize>,wk:bool,wv:bool,
                          entries:Seq<(Key,Value)>,n:int) -> PlanStack
        decreases n
    {
        if n<=0 { offer_step(start,mt) }
        else {
            let (key,value)=entries[n-1];
            let before=host_row_plan(start,mt,wk,wv,entries,n-1);
            host_pair_step(before,wk,wv,key,value)
        }
    }

    // The estimate counts byte slots, including aliases, before weak
    // edge filtering. A string contributes no gray work item.
    spec fn byte_slot(v:Value) -> int {
        if v is Bytes { 1 } else { 0 }
    }

    spec fn stack_bytes(stack:Seq<Value>,n:int) -> int
        decreases n
    {
        if n<=0 { 0 } else { stack_bytes(stack,n-1)+byte_slot(stack[n-1]) }
    }

    fn stack_strings(stack:&[Value]) -> (out:usize)
        ensures out<=stack.len(),out==stack_bytes(stack@,stack.len() as int),
    {
        let mut count=0usize;
        let mut i=0usize;
        while i<stack.len()
            invariant
                count<=i<=stack.len(),
                count==stack_bytes(stack@,i as int),
            decreases stack.len()-i
        {
            if matches!(stack[i],Value::Bytes) { count+=1; }
            assert(count==stack_bytes(stack@,i+1));
            i+=1;
        }
        count
    }

    spec fn counted_bytes(initial:usize,entries:Seq<(Key,Value)>,n:int) -> int
        decreases n
    {
        if n<=0 { initial as int }
        else {
            let (k,v)=entries[n-1];
            let previous=counted_bytes(initial,entries,n-1);
            let added=previous+byte_slot(v)+if k is Bytes {1int} else {0int};
            if added>usize::MAX { usize::MAX as int } else { added }
        }
    }

    spec fn visit_cost(array:usize,nodes:usize,units:Option<usize>) -> int {
        match units {
            Some(n)=>1+n,
            None=>1+array+if nodes==0 {2int} else {2*nodes},
        }
    }

    // Take the supplied row snapshot at the actual pop, before any
    // later requests can mutate the table or change its metatable.
    fn host_visit(seen:&mut BTreeSet<usize>,waiting:&mut Vec<usize>,left:usize,
                  array:usize,nodes:usize,units:Option<usize>,mt:Option<usize>,mode:&[u8],range:bool,
                  entries:&[(Key,Value)],strings:usize,Ghost(paid):Ghost<Seq<usize>>)
        -> (out:(usize,usize,usize))
        requires
            obeys_cmp::<usize>(),obeys_cmp_concrete_eq::<usize>(),
            btree_set_inv(old(seen)),old(waiting).len()>0,left>0,
            old(waiting).len()+2*entries.len()<=usize::MAX,
            array<=usize::MAX/32,nodes<=usize::MAX/64,
            units!=Some(usize::MAX),
            host_frontier(old(seen)@,old(waiting)@,paid),
        ensures
            btree_set_inv(final(seen)),
            out.0==old(waiting)@.last(), !paid.contains(out.0),
            host_frontier(final(seen)@,final(waiting)@,paid.push(out.0)),
            out.1<left,
            out.2==counted_bytes(strings,entries@,if range {0int} else {entries.len() as int}),
            ({
                let charge=visit_cost(array,nodes,units);
                out.1==if charge>=left {0int} else {left-charge}
            }),
            ({
                let start=(old(seen)@,old(waiting)@.drop_last());
                let n=if range {0int} else {entries.len() as int};
                (final(seen)@,final(waiting)@)==host_row_plan(start,mt,
                    units.is_none() && mt.is_some() && appears(mode@,0,b'k'),
                    units.is_none() && mt.is_some() && appears(mode@,0,b'v'),
                    entries@,n)
            }),
    {
        let ghost initial=waiting.len();
        let id=host_pop(waiting,Ghost(seen@),Ghost(paid));
        let cost=match units {
            Some(n)=>1+n,
            None=>traversal_charge(array,nodes),
        };
        assert(cost==visit_cost(array,nodes,units));
        let remaining=left.saturating_sub(cost);
        let ghost start=(seen@,waiting@);
        let ghost done=paid.push(id);
        host_offer(seen,waiting,mt,Ghost(done));
        let (wk,wv)=if units.is_none() && mt.is_some() { weak_mode(mode) } else { (false,false) };
        if range { return (id,remaining,strings); }
        let mut slots=strings;
        let mut i=0usize;
        while i<entries.len()
            invariant
                i<=entries.len(),initial+2*entries.len()<=usize::MAX,
                waiting.len()<=initial+2*i,
                slots==counted_bytes(strings,entries@,i as int),
                obeys_cmp::<usize>(),obeys_cmp_concrete_eq::<usize>(),
                btree_set_inv(seen),host_frontier(seen@,waiting@,done),
                (seen@,waiting@)==host_row_plan(start,mt,wk,wv,entries@,i as int),
            decreases entries.len()-i
        {
            let (k,v)=entries[i];
            let keys=if matches!(k,Key::Bytes) {1usize} else {0usize};
            let values=if matches!(v,Value::Bytes) {1usize} else {0usize};
            slots=slots.saturating_add(keys+values);
            assert(slots==counted_bytes(strings,entries@,i+1));
            host_pair(seen,waiting,wk,wv,k,v,Ghost(done));
            assert((seen@,waiting@)==host_row_plan(start,mt,wk,wv,entries@,i+1));
            i+=1;
        }
        (id,remaining,slots)
    }

    struct HostRow {
        id:usize,
        array:usize,
        nodes:usize,
        units:Option<usize>,
        mt:Option<usize>,
        mode:Vec<u8>,
        range:bool,
        entries:Vec<(Key,Value)>,
    }

    spec fn paid_ids(rows:Seq<HostRow>,n:int) -> Seq<usize>
        decreases n
    {
        if n<=0 { Seq::empty() }
        else { paid_ids(rows,n-1).push(rows[n-1].id) }
    }

    spec fn row_cost(row:HostRow) -> int {
        visit_cost(row.array,row.nodes,row.units)
    }

    spec fn trace_slots(rows:Seq<HostRow>,n:int,initial:usize) -> int
        decreases n
    {
        if n<=0 { initial as int }
        else {
            let row=rows[n-1];
            let before=trace_slots(rows,n-1,initial);
            counted_bytes(before as usize,row.entries@,if row.range {0int} else {row.entries.len() as int})
        }
    }

    spec fn trace_costs(rows:Seq<HostRow>,n:int,cut:usize,thread:usize,drained:bool)
        -> Seq<usize>
        decreases n,if drained {1int} else {0int},
    {
        if n==cut && drained {
            trace_costs(rows,n,cut,thread,false).push(thread)
        } else if n<=0 {
            Seq::empty()
        } else {
            trace_costs(rows,n-1,cut,thread,drained).push(row_cost(rows[n-1]) as usize)
        }
    }

    // The three identity spaces may have equal raw indices. Number
    // non-main threads from the first token after both arena ranges.
    spec fn gray_decode(t:usize,f:usize,token:usize) -> Object {
        if token<t+f { decode(t,token) }
        else { Object::Thread((token-t-f+1) as usize) }
    }

    spec fn gray_id(t:usize,f:usize,obj:Option<Object>,captures:usize) -> Option<usize> {
        match obj {
            Some(Object::Table(id))=>Some(id),
            Some(Object::Function(id)) if captures>0=>Some((t+id) as usize),
            Some(Object::Thread(id)) if id>0=>Some((t+f+id-1) as usize),
            _=>None,
        }
    }

    spec fn endpoint_ok(t:usize,f:usize,obj:Option<Object>) -> bool {
        match obj {
            Some(Object::Thread(id))=>t+f+id<=usize::MAX,
            Some(id)=>valid(t,f,id),
            None=>true,
        }
    }

    fn gray_token(t:usize,f:usize,obj:Option<Object>,captures:usize) -> (out:Option<usize>)
        requires t+f<=usize::MAX,endpoint_ok(t,f,obj),
        ensures
            out==gray_id(t,f,obj,captures),
            out.is_some() ==> out.unwrap()<usize::MAX && obj==Some(gray_decode(t,f,out.unwrap())),
            out.is_some() ==> (out.unwrap()<t <==> obj.unwrap() is Table),
            out.is_some() ==> (out.unwrap()>=t+f <==> obj.unwrap() is Thread),
    {
        let Some(item)=obj else {return None;};
        match item {
            Object::Function(_) if captures==0 => None,
            Object::Thread(id) => if id==0 {None} else {Some(t+f+(id-1))},
            _ => object_roundtrip(t,f,item),
        }
    }

    // Reuse the table-token branch of the work estimator. Preserving
    // nonqueued keys matters for the weak-key test on their values.
    fn gray_key(t:usize,f:usize,key:Key,captures:usize) -> (out:Key)
        requires t+f<=usize::MAX,endpoint_ok(t,f,key_object(key)),
        ensures
            (match out {Key::Table(id)|Key::Userdata(id)=>Some(id),_=>None})==
                gray_id(t,f,key_object(key),captures),
            key_object(out).is_some()==key_object(key).is_some(),
            (out is Bytes)==(key is Bytes),
    {
        match gray_token(t,f,Object::from_key(&key),captures) {
            Some(id)=>Key::Table(id),
            None=>key,
        }
    }

    spec fn projected_root(t:usize,f:usize,v:Value,width:usize) -> Value {
        match gray_id(t,f,value_object(v),width) {
            Some(id)=>Value::Table(id),
            None=>v,
        }
    }

    spec fn projected_stack(t:usize,f:usize,raw:Seq<Value>,widths:Seq<usize>) -> Seq<Value> {
        Seq::new(raw.len(), |i:int| projected_root(t,f,raw[i],widths[i]))
    }

    fn gray_stack(t:usize,f:usize,raw:&[Value],widths:&[usize]) -> (out:Vec<Value>)
        requires
            t+f<=usize::MAX,raw.len()==widths.len(),
            forall |i:int| 0<=i<raw.len() ==> endpoint_ok(t,f,value_object(#[trigger] raw@[i])),
        ensures
            out@==projected_stack(t,f,raw@,widths@),out.len()==raw.len(),
            forall |i:int| 0<=i<raw.len() ==> ({
                &&& root_table(#[trigger] out@[i])==gray_id(t,f,value_object(raw@[i]),widths@[i])
                &&& byte_slot(out@[i])==byte_slot(raw@[i])
            }),
    {
        let mut out=Vec::new();
        let mut i=0usize;
        while i<raw.len()
            invariant
                t+f<=usize::MAX,out.len()==i<=raw.len(),raw.len()==widths.len(),
                forall |j:int| 0<=j<raw.len() ==> endpoint_ok(t,f,value_object(#[trigger] raw@[j])),
                forall |j:int| 0<=j<i ==> ({
                    &&& (#[trigger] out@[j])==projected_root(t,f,raw@[j],widths@[j])
                    &&& root_table(out@[j])==gray_id(t,f,value_object(raw@[j]),widths@[j])
                    &&& byte_slot(out@[j])==byte_slot(raw@[j])
                }),
            decreases raw.len()-i
        {
            let value=gray_value(t,f,raw[i],widths[i]);
            out.push(value);
            assert(out@[i as int]==projected_root(t,f,raw@[i as int],widths@[i as int]));
            i+=1;
        }
        assert(out@ =~= projected_stack(t,f,raw@,widths@));
        out
    }


    fn gray_value(t:usize,f:usize,value:Value,captures:usize) -> (out:Value)
        requires t+f<=usize::MAX,endpoint_ok(t,f,value_object(value)),
        ensures
            out==projected_root(t,f,value,captures),
            root_table(out)==gray_id(t,f,value_object(value),captures),
            byte_slot(out)==byte_slot(value),
    {
        match gray_token(t,f,Object::from_value(&value),captures) {
            Some(id)=>Value::Table(id),
            None=>value,
        }
    }

    // Each (value, count) is the capture cell read at propagation and
    // the callback width of that value if it is itself a function.
    spec fn capture_ok(t:usize,f:usize,cells:Seq<(Value,usize)>) -> bool {
        forall |i:int| 0<=i<cells.len() ==>
            endpoint_ok(t,f,value_object((#[trigger] cells[i]).0))
    }

    spec fn capture_entry(t:usize,f:usize,cell:(Value,usize),entry:(Key,Value)) -> bool {
        &&& entry.0 is Int
        &&& root_table(entry.1)==gray_id(t,f,value_object(cell.0),cell.1)
        &&& byte_slot(entry.1)==byte_slot(cell.0)
    }

    fn strong_entries(t:usize,f:usize,cells:&[(Value,usize)]) -> (out:Vec<(Key,Value)>)
        requires t+f<=usize::MAX,capture_ok(t,f,cells@),
        ensures
            out.len()==cells.len(),
            forall |i:int| 0<=i<cells.len() ==>
                capture_entry(t,f,cells@[i],#[trigger] out@[i]),
    {
        let mut entries=Vec::new();
        let mut i=0usize;
        while i<cells.len()
            invariant
                t+f<=usize::MAX,capture_ok(t,f,cells@),
                entries.len()==i<=cells.len(),
                forall |j:int| 0<=j<i ==>
                    capture_entry(t,f,cells@[j],#[trigger] entries@[j]),
            decreases cells.len()-i
        {
            let (value,width)=cells[i];
            let projected=gray_value(t,f,value,width);
            entries.push((Key::Int,projected));
            assert(capture_entry(t,f,cells@[i as int],entries@[i as int]));
            i+=1;
        }
        entries
    }

    fn capture_snapshot(t:usize,f:usize,id:usize,cells:&[(Value,usize)]) -> (row:HostRow)
        requires
            t+f<=usize::MAX,id<f,0<cells.len()<usize::MAX,
            capture_ok(t,f,cells@),
        ensures
            row.id==t+id,gray_decode(t,f,row.id)==Object::Function(id),
            t<=row.id<t+f,row.mt.is_none(),!row.range,
            row.array==0,row.nodes==0,row.units==Some(cells.len()),
            row_cost(row)==1+cells.len(),row.entries.len()==cells.len(),
            forall |i:int| 0<=i<cells.len() ==>
                capture_entry(t,f,cells@[i],#[trigger] row.entries@[i]),
    {
        let token=gray_token(t,f,Some(Object::Function(id)),cells.len()).unwrap();
        let entries=strong_entries(t,f,cells);
        HostRow{id:token,array:0,nodes:0,units:Some(cells.len()),
                mt:None,mode:Vec::new(),range:false,entries}
    }

    // Use the first edge slot for the prototype, below all subsequently
    // offered captures. Unlike a light C callback, a Lua closure with no
    // upvalues is itself collectable. Its gray eligibility marker is one.
    fn lua_snapshot(t:usize,f:usize,id:usize,proto:usize,cells:&[(Value,usize)])
        -> (row:HostRow)
        requires
            t+f<=proto,id<f,cells.len()<usize::MAX,
            capture_ok(t,f,cells@),
        ensures
            row.id==t+id,gray_decode(t,f,row.id)==Object::Function(id),
            row.id<proto,row.mt==Some(proto),!row.range,
            row.array==0,row.nodes==0,row.units==Some(cells.len()),
            row_cost(row)==1+cells.len(),row.entries.len()==cells.len(),
            forall |i:int| 0<=i<cells.len() ==>
                capture_entry(t,f,cells@[i],#[trigger] row.entries@[i]),
    {
        let token=gray_token(t,f,Some(Object::Function(id)),1).unwrap();
        let entries=strong_entries(t,f,cells);
        HostRow{id:token,array:0,nodes:0,units:Some(cells.len()),
                mt:Some(proto),mode:Vec::new(),range:false,entries}
    }

    fn prototype_charge(constants: usize, upvalues: usize, children: usize, locals: usize) -> (out: usize)
        requires 1+constants+upvalues+children+locals<=usize::MAX,
        ensures out==1+constants+upvalues+children+locals, out>0,
    {
        // START RUST
        1 + constants + upvalues + children + locals
        // END RUST
    }

    // One token represents each shared lexical or decoded prototype.
    // Name and constant bytes are sweep occurrences, never extra gray edges.
    fn prototype_snapshot(id:usize,constants:usize,upvalues:usize,children:&[usize],
                          locals:usize,strings:usize) -> (row:HostRow)
        requires
            1+constants+upvalues+children.len()+locals<=usize::MAX,
            strings+children.len()<=usize::MAX,
        ensures
            row.id==id,row.mt.is_none(),row.units.is_some(),!row.range,
            row.array==0,row.nodes==0,row.units!=Some(usize::MAX),
            row_cost(row)==1+constants+upvalues+children.len()+locals,
            row.entries.len()==strings+children.len(),
            forall |j:int| 0<=j<row.entries.len() ==>
                #[trigger] row.entries@[j]==(Key::Int,if j<strings {Value::Bytes}
                    else {Value::Table(children@[j-strings])}),
    {
        let cost=prototype_charge(constants,upvalues,children.len(),locals);
        let n=strings+children.len();
        let mut entries=Vec::new();
        let mut i=0usize;
        while i<n
            invariant
                n==strings+children.len(),entries.len()==i<=n,
                forall |j:int| 0<=j<i ==>
                    #[trigger] entries@[j]==(Key::Int,if j<strings {Value::Bytes}
                        else {Value::Table(children@[j-strings])}),
            decreases n-i
        {
            let item=if i<strings {Value::Bytes} else {Value::Table(children[i-strings])};
            entries.push((Key::Int,item));
            i+=1;
        }
        HostRow{id,array:0,nodes:0,units:Some(cost-1),
                mt:None,mode:Vec::new(),range:false,entries}
    }

    // Presence of the resume prefix is separate from its length. Yield
    // denotes the native coroutine.yield frame, with no captured cells.
    #[derive(Clone,Copy)]
    enum SavedThread {
        New((Value,usize)),
        Suspended(bool,bool,Option<(Value,usize)>),
        Yield(bool),
        Other,
    }

    spec fn thread_prefix(state:SavedThread) -> Seq<(Value,usize)> {
        match state {
            SavedThread::New(cell) if !(cell.0 is Nil)=>seq![cell],
            SavedThread::Suspended(true,true,Some(cell))=>seq![cell],
            SavedThread::Yield(true)=>seq![(Value::Native,0usize)],
            _=>Seq::empty(),
        }
    }

    fn saved_body(state:SavedThread) -> (out:Option<(Value,usize)>)
        ensures match out {
            Some(cell)=>thread_prefix(state)==seq![cell],
            None=>thread_prefix(state)==Seq::<(Value,usize)>::empty(),
        },
    {
        match state {
            SavedThread::New(cell) if !matches!(cell.0,Value::Nil)=>Some(cell),
            SavedThread::Suspended(present,direct,body) if present && direct=>body,
            SavedThread::Yield(true)=>Some((Value::Native,0usize)),
            _=>None,
        }
    }

    fn host_thread_charge(prefix: usize, resume: usize, active: usize, args: usize) -> (out: usize)
        ensures ({
            let parked=if prefix>=resume {prefix as int} else {resume as int};
            let total=parked+active+args+2;
            &&& out>=2
            &&& out==if total<=usize::MAX {total} else {usize::MAX as int}
        }),
    {
        // START RUST
        prefix
            .max(resume)
            .saturating_add(active)
            .saturating_add(args)
            .saturating_add(2)
        // END RUST
    }

    spec fn has_suspended_parent(state:SavedThread) -> bool {
        match state {
            SavedThread::Suspended(true,true,Some(_))=>true,
            SavedThread::Yield(true)=>true,
            _=>false,
        }
    }

    // functions excludes the exposed callback. For every caller,
    // append its function before any hidden and visible local slots.
    spec fn suspended_slots(functions:Seq<Value>,frames:Seq<HostLocals>,
                            parents:Seq<(usize,Vec<Value>)>,n:int) -> (int,Seq<Value>)
        decreases n
    {
        if n<=0 {(0int,Seq::empty())} else {
            let prior=suspended_slots(functions,frames,parents,n-1);
            let base=prior.1.push(functions[n-1]);
            if 0<=prior.0<parents.len() && parents[prior.0].0==n {
                (prior.0+1,base+parents[prior.0].1@)
            } else if n<=frames.len() {
                (prior.0,host_local_values(hidden_row(prior.1,functions[n-1],frames[n-1]),frames[n-1]))
            } else {(prior.0,base)}
        }
    }

    // C protection depths count functions from one. In a well-formed
    // snapshot the cursor partitions the saved rows at every depth.
    spec fn ordered_parents(parents:Seq<(usize,Vec<Value>)>,limit:int) -> bool {
        &&& forall |i:int| 0<=i<parents.len() ==> 1<=(#[trigger] parents[i]).0<=limit
        &&& forall |i:int,j:int| #![trigger parents[i],parents[j]]
            0<=i<j<parents.len() ==> parents[i].0 < parents[j].0
    }

    proof fn parent_cursor(functions:Seq<Value>,frames:Seq<HostLocals>,
                           parents:Seq<(usize,Vec<Value>)>,n:int)
        requires 0<=n<=functions.len(),ordered_parents(parents,functions.len() as int),
        ensures ({
            let cursor=suspended_slots(functions,frames,parents,n).0;
            &&& 0<=cursor<=parents.len()
            &&& forall |i:int| 0<=i<parents.len() ==>
                ((i<cursor) == ((#[trigger] parents[i]).0<=n))
            &&& n==functions.len() ==> cursor==parents.len()
        }),
        decreases n
    {
        let cursor=suspended_slots(functions,frames,parents,n).0;
        if n==0 {
            assert(cursor==0);
        } else {
            parent_cursor(functions,frames,parents,n-1);
            let prior=suspended_slots(functions,frames,parents,n-1).0;
            if prior<parents.len() && parents[prior].0==n {
                assert(cursor==prior+1);
            } else {
                assert(cursor==prior);
            }
            assert forall |i:int| 0<=i<parents.len() implies
                ((i<cursor) == ((#[trigger] parents[i]).0<=n)) by {
                assert((i<prior)==(parents[i].0<=n-1));
                if prior<i {
                    assert(parents[prior].0>=n);
                    assert(parents[i].0>parents[prior].0);
                }
            }
        }
        if cursor<parents.len() {
            assert(parents[cursor].0>n);
            assert(parents[cursor].0<=functions.len());
        }
    }

    // Recover the complete output slice for a specified protected frame.
    // In particular, an empty saved row still shadows lexical bindings.
    proof fn saved_parent_row(f:Seq<Value>,frames:Seq<HostLocals>,
                              p:Seq<(usize,Vec<Value>)>,i:int)
        requires
            ordered_parents(p,f.len() as int),
            0<=i<p.len(),
        ensures ({
            let d=p[i].0 as int;
            let prior=suspended_slots(f,frames,p,d-1);
            let out=suspended_slots(f,frames,p,d);
            &&& prior.0==i && out.0==i+1
            &&& out.1==prior.1.push(f[d-1])+p[i].1@
        }),
    {
        let d=p[i].0 as int;
        assert(1<=d<=f.len());
        parent_cursor(f,frames,p,d-1);
        let prior=suspended_slots(f,frames,p,d-1);
        let k=prior.0;
        assert(k<=i);
        if k<i {
            assert(p[k].0<p[i].0);
            assert(p[k].0>d-1);
            assert(false);
        }
        assert(k==i);
    }

    // Appending the interrupted callee preserves the cursor precondition.
    // The caller is at depth d; older boundaries are strictly shallower.
    proof fn park_nested(outer:Seq<(usize,Vec<Value>)>,d:usize,row:Vec<Value>,
                         inner:Seq<(usize,Vec<Value>)>,end:int)
        requires
            1<=d<=end,
            ordered_parents(outer,d-1),
            ordered_parents(inner,end),
            forall |i:int| 0<=i<inner.len() ==> d<(#[trigger] inner[i]).0,
        ensures ordered_parents(outer.push((d,row))+inner,end),
    {
        let all=outer.push((d,row))+inner;
        let k=outer.len() as int;
        assert forall |i:int| 0<=i<all.len() implies
            1<=(#[trigger] all[i]).0<=end by {
            if i<k {
                assert(all[i]==outer[i]);
            } else if i==k {
                assert(all[i]==(d,row));
            } else {
                assert(all[i]==inner[i-k-1]);
            }
        }
        assert forall |i:int,j:int| 0<=i<j<all.len() implies
            (#[trigger] all[i]).0<(#[trigger] all[j]).0 by {
            if i<k {
                assert(all[i]==outer[i]);
                assert(all[i].0<d);
            } else if i==k {
                assert(all[i]==(d,row));
            } else {
                assert(all[i]==inner[i-k-1]);
            }
            if j<k {
                assert(all[j]==outer[j]);
                assert(outer[i].0<outer[j].0);
            } else if j==k {
                assert(all[j]==(d,row));
            } else {
                assert(all[j]==inner[j-k-1]);
                assert(d<all[j].0);
                if k<i {
                    assert(inner[i-k-1].0<inner[j-k-1].0);
                }
            }
        }
    }

    spec fn caller_cells(functions:Seq<Value>,frames:Seq<HostLocals>,
                         parents:Seq<(usize,Vec<Value>)>,widths:Seq<usize>)
        -> Seq<(Value,usize)>
    {
        let raw=suspended_slots(functions,frames,parents,functions.len() as int).1;
        Seq::new(raw.len(),|i:int| (raw[i],widths[i]))
    }

    fn suspended_callers(functions:&[Value],frames:&[HostLocals],
                       parents:&[(usize,Vec<Value>)],widths:&[usize])
        -> (cells:Vec<(Value,usize)>)
        requires widths.len()==suspended_slots(functions@,frames@,parents@,functions.len() as int).1.len(),
        ensures cells.len()==widths.len(),cells@==caller_cells(functions@,frames@,parents@,widths@),
    {
        let mut raw=Vec::new();
        let mut i=0usize;
        let mut used=0usize;
        while i<functions.len()
            invariant
                i<=functions.len(),used<=parents.len(),
                (used as int,raw@)==suspended_slots(functions@,frames@,parents@,i as int),
            decreases functions.len()-i
        {
            if used<parents.len() && parents[used].0==i+1 {
                raw.push(functions[i]);
                append_frame_group(&mut raw,parents[used].1.as_slice());
                used+=1;
            } else if i<frames.len() {
                read_hidden(&mut raw,functions[i],&frames[i]);
                read_frame_slots(&mut raw,&frames[i]);
            } else {raw.push(functions[i]);}
            assert((used as int,raw@)==suspended_slots(functions@,frames@,parents@,i+1));
            i+=1;
        }
        let mut out=Vec::new();
        let mut j=0usize;
        while j<raw.len()
            invariant
                out.len()==j<=raw.len(),raw.len()==widths.len(),
                raw@==suspended_slots(functions@,frames@,parents@,functions.len() as int).1,
                forall |k:int| 0<=k<j ==> #[trigger] out@[k]==(raw@[k],widths@[k]),
            decreases raw.len()-j
        {
            out.push((raw[j],widths[j]));
            j+=1;
        }
        assert(out@ =~= caller_cells(functions@,frames@,parents@,widths@));
        out
    }

    fn thread_snapshot(t:usize,f:usize,id:usize,base:Vec<(Value,usize)>,
                       state:SavedThread,functions:&[Value],frames:&[HostLocals],
                       parents:&[(usize,Vec<Value>)],widths:&[usize],
                       mut api:Vec<(Value,usize)>) -> (row:HostRow)
        requires
            id>0,t+f+id<=usize::MAX,
            base.len()+api.len()+widths.len()+thread_prefix(state).len()+2<=usize::MAX,
            functions.len()==0 || has_suspended_parent(state),
            widths.len()==suspended_slots(functions@,frames@,parents@,functions.len() as int).1.len(),
            capture_ok(t,f,base@+caller_cells(functions@,frames@,parents@,widths@)+thread_prefix(state)+api@),
        ensures ({
            let cells=base@+caller_cells(functions@,frames@,parents@,widths@)+thread_prefix(state)+api@;
            &&& row.id==t+f+id-1
            &&& gray_decode(t,f,row.id)==Object::Thread(id)
            &&& row.array==0 && row.nodes==0 && row.mt.is_none() && !row.range
            &&& row.units==Some((cells.len()+1) as usize)
            &&& row_cost(row)==2+cells.len()
            &&& row.entries.len()==cells.len()
            &&& forall |i:int| 0<=i<cells.len() ==>
                capture_entry(t,f,cells[i],#[trigger] row.entries@[i])
        }),
    {
        let token=gray_token(t,f,Some(Object::Thread(id)),0).unwrap();
        let mut callers=suspended_callers(functions,frames,parents,widths);
        let ghost before=base@+callers@;
        let body=saved_body(state);
        let width=if body.is_some() {1usize} else {0usize};
        assert(width==thread_prefix(state).len());
        let charge=host_thread_charge(0,base.len(),callers.len()+width,api.len());
        let mut cells=base;
        cells.append(&mut callers);
        assert(cells@==before);
        if let Some(cell)=body { cells.push(cell); }
        assert(cells@ =~= before+thread_prefix(state));
        let ghost expected=before+thread_prefix(state)+api@;
        cells.append(&mut api);
        assert(cells@==expected);
        let entries=strong_entries(t,f,cells.as_slice());
        assert(charge==cells.len()+2);
        HostRow{id:token,array:0,nodes:0,units:Some(charge-1),
                mt:None,mode:Vec::new(),range:false,entries}
    }

    struct RunningThread {
        id:usize,
        charge:usize,
        cells:Vec<(Value,usize)>,
    }

    // Pre-resume values can already be represented in a direct API
    // base. Include them once in the width and first in discovery order.
    fn thread_rows(current:usize,prefix:usize,mut base:Vec<(Value,usize)>,
                   active:&[(Value,usize)],main:Vec<(Value,usize)>)
        -> (out:(usize,Vec<(Value,usize)>,Option<RunningThread>))
        requires
            prefix+active.len()+2<=usize::MAX,
            base.len()+active.len()+2<=usize::MAX,
            main.len()+2<=usize::MAX,
        ensures ({
            let charge=(if prefix>base.len() {prefix as int} else {base.len() as int})
                +active.len()+2;
            let cells=base@+active@;
            &&& cells.len()+2<=charge
            &&& out.2.is_some()==(current!=0)
            &&& current==0 ==> out.0==charge && out.1@==cells
            &&& current!=0 ==> out.0==main.len()+2 && out.1@==main@
                && out.2.unwrap().id==current && out.2.unwrap().charge==charge
                && out.2.unwrap().cells@==cells
        }),
    {
        let charge=host_thread_charge(prefix,base.len(),active.len(),0);
        let ghost before=base@;
        let mut i=0usize;
        assert(before+active@.take(0) =~= before);
        while i<active.len()
            invariant i<=active.len(),base@==before+active@.take(i as int),
            decreases active.len()-i
        {
            assert(base@.push(active@[i as int]) =~= before+active@.take(i+1));
            base.push(active[i]);
            i+=1;
        }
        assert(active@.take(i as int) =~= active@);
        if current==0 {(charge,base,None)}
        else {(host_thread_charge(0,0,0,main.len()),main,Some(RunningThread{id:current,charge,cells:base}))}
    }

    // Project take_if to a guarded take. Popping a different thread
    // preserves the entire saved row, and a match consumes it once.
    fn take_running(saved:&mut Option<RunningThread>,id:usize) -> (out:Option<RunningThread>)
        ensures
            out.is_some()==(old(saved).is_some() && old(saved).unwrap().id==id),
            out.is_some() ==> out==*old(saved) && final(saved).is_none(),
            out.is_none() ==> *final(saved)==*old(saved),
    {
        if let Some(row)=saved.as_ref() {
            if row.id==id {return saved.take();}
        }
        None
    }

    fn running_snapshot(t:usize,f:usize,active:&RunningThread) -> (row:HostRow)
        requires
            active.id>0,t+f+active.id<=usize::MAX,
            active.cells.len()+2<=active.charge,
            capture_ok(t,f,active.cells@),
        ensures
            row.id==t+f+active.id-1,
            gray_decode(t,f,row.id)==Object::Thread(active.id),
            row.array==0 && row.nodes==0 && row.mt.is_none() && !row.range,
            row.units==Some((active.charge-1) as usize),
            row_cost(row)==active.charge,
            row.entries.len()==active.cells.len(),
            forall |i:int| 0<=i<active.cells.len() ==>
                capture_entry(t,f,active.cells@[i],#[trigger] row.entries@[i]),
    {
        let token=gray_token(t,f,Some(Object::Thread(active.id)),0).unwrap();
        let entries=strong_entries(t,f,active.cells.as_slice());
        HostRow{id:token,array:0,nodes:0,units:Some(active.charge-1),
                mt:None,mode:Vec::new(),range:false,entries}
    }

    // An independent witness for a valid replay consists only of the
    // visited sets and pending stacks before and after each expansion.
    spec fn planned_row(prior:PlanStack,row:HostRow,next:PlanStack) -> bool {
        let before=(prior.0,prior.1.drop_last());
        let wk=row.units.is_none() && row.mt.is_some() && appears(row.mode@,0,b'k');
        let wv=row.units.is_none() && row.mt.is_some() && appears(row.mode@,0,b'v');
        let count=if row.range {0int} else {row.entries.len() as int};
        &&& prior.1.len()>0
        &&& prior.1.last()==row.id
        &&& row.units!=Some(usize::MAX)
        &&& row.array<=usize::MAX/32 && row.nodes<=usize::MAX/64
        &&& prior.1.len()+2*row.entries.len()<=usize::MAX
        &&& next==host_row_plan(before,row.mt,wk,wv,row.entries@,count)
    }

    spec fn plan_history(registry:usize,primitive:Seq<Option<usize>>,stack:Seq<Value>,
                         rows:Seq<HostRow>,cut:usize,states:Seq<PlanStack>) -> bool {
        &&& 0<cut<=rows.len()
        &&& states.len()==rows.len()+2
        &&& states[0]==seed_prefix(registry,primitive,7)
        &&& states[cut as int].1.len()==0
        &&& states[cut+1]==stack_plan(states[cut as int].0,stack,stack.len() as int)
        &&& states[rows.len() as int+1].1.len()==0
        &&& forall |i:int| 0<=i<rows.len() ==> ({
            let j=if i<cut {i} else {i+1};
            planned_row(states[j],#[trigger] rows[i],states[j+1])
        })
    }

    // Each row is a snapshot taken at the corresponding pop. Validate
    // the pop ID, both empty-stack boundaries and the thread location
    // before reporting the stream of indivisible charges.
    fn host_transcript(registry:usize,primitive:&[Option<usize>],stack:&[Value],
                       prefix:usize,rows:&[HostRow],cut:usize,
                       Ghost(states):Ghost<Seq<PlanStack>>)
        -> (out:Option<(Vec<usize>,usize,BTreeSet<usize>)>)
        requires
            obeys_cmp::<usize>(),obeys_cmp_concrete_eq::<usize>(),
            primitive.len()==7,prefix+stack.len()+2<=usize::MAX,rows.len()<usize::MAX,
            0<cut<=rows.len(),
        ensures
            plan_history(registry,primitive@,stack@,rows@,cut,states) ==> out.is_some(),
            out.is_some() ==> ({
            let (visits,slots,seen)=out.unwrap();
            let paid=paid_ids(rows@,rows.len() as int);
            let thread=(prefix+stack.len()+2) as usize;
            &&& btree_set_inv(&seen)
            &&& host_frontier(seen@,Seq::empty(),paid)
            &&& paid.no_duplicates()
            &&& seen@.len()==rows.len()
            &&& visits.len()==rows.len()+1
            &&& visits@==trace_costs(rows@,rows.len() as int,cut,thread,true)
            &&& slots==trace_slots(rows@,rows.len() as int,stack_bytes(stack@,stack.len() as int) as usize)
        }),
    {
        let ghost certified=plan_history(registry,primitive@,stack@,rows@,cut,states);
        let (mut seen,mut waiting)=seed_primitives(registry,primitive);
        let initial=stack_strings(stack);
        let mut strings=initial;
        let thread=host_thread_charge(prefix,0,0,stack.len());
        let mut visits=Vec::new();
        let mut i=0usize;
        let mut drained=false;
        while i<rows.len() || !drained
            invariant
                0<cut<=rows.len()<usize::MAX,
                i<=rows.len(),
                drained ==> cut<=i,
                !drained ==> i<=cut,
                visits.len()==i+if drained {1int} else {0int},
                certified==plan_history(registry,primitive@,stack@,rows@,cut,states),
                certified ==> states[visits.len() as int]==(seen@,waiting@),
                visits@==trace_costs(rows@,i as int,cut,thread,drained),
                strings==trace_slots(rows@,i as int,initial),
                obeys_cmp::<usize>(),obeys_cmp_concrete_eq::<usize>(),
                btree_set_inv(&seen),
                paid_ids(rows@,i as int).len()==i,
                host_frontier(seen@,waiting@,paid_ids(rows@,i as int)),
            decreases rows.len()-i,if drained {0int} else {1int},
        {
            let ghost paid=paid_ids(rows@,i as int);
            if !drained && i==cut {
                assert(certified ==> waiting.len()==0);
                if !waiting.is_empty() { return None; }
                host_stack_plan(&mut seen,&mut waiting,stack,Ghost(paid));
                assert(certified ==> states[cut+1]==(seen@,waiting@));
                visits.push(thread);
                drained=true;
                assert(visits@==trace_costs(rows@,i as int,cut,thread,true));
            } else {
                assert(i<rows.len());
                let row=&rows[i];
                let ghost j=visits.len() as int;
                assert(j==if i<cut {i as int} else {i+1});
                assert(certified ==> planned_row((seen@,waiting@),*row,states[j+1]));
                assert(certified ==> waiting.len()>0 && waiting@[waiting.len()-1]==row.id);
                assert(certified ==> row.entries.len()<=(usize::MAX-waiting.len())/2);
                if waiting.len()==0 || row.id!=waiting[waiting.len()-1]
                    || row.units==Some(usize::MAX)
                    || row.array>usize::MAX/32 || row.nodes>usize::MAX/64
                    || row.entries.len()>(usize::MAX-waiting.len())/2 {
                    return None;
                }
                assert(waiting@.last()==row.id);
                assert(waiting.len()+2*row.entries.len()<=usize::MAX);
                let (id,remaining,slots)=host_visit(&mut seen,&mut waiting,usize::MAX,
                    row.array,row.nodes,row.units,row.mt,row.mode.as_slice(),row.range,
                    row.entries.as_slice(),strings,Ghost(paid));
                assert(id==row.id);
                assert(certified ==> states[j+1]==(seen@,waiting@));
                assert(paid_ids(rows@,i+1)==paid.push(id));
                assert(row_cost(*row)<=usize::MAX);
                assert(usize::MAX-remaining==row_cost(*row));
                visits.push(usize::MAX-remaining);
                assert(visits@==trace_costs(rows@,i+1,cut,thread,drained));
                strings=slots;
                assert(strings==trace_slots(rows@,i+1,initial));
                i+=1;
            }
        }
        assert(certified ==> waiting.len()==0);
        if !waiting.is_empty() { return None; }
        assert(waiting@ =~= Seq::<usize>::empty());
        Some((visits,strings,seen))
    }

    // Project a cycle to actual table pops and the thread charge in DFS
    // order. Entering atomic consumes one more unit once, even on an
    // empty stack. If that spent the last unit, resume after the charge.
    fn propagate_charges(visits:&[usize], index:usize, entered:bool, left:usize)
        -> (out:(usize,bool,bool))
        requires index<=visits.len(), entered ==> index==visits.len(),
        ensures
            index<=out.0<=visits.len(),
            out.1 ==> out.0==visits.len(),
            entered ==> out.1 && (out.2==(left!=0)),
            out.2 ==> out.1 && left!=0,
            left==0 ==> out==(index,entered,false),
            left>0 && index<visits.len() ==> out.0>index,
            left>0 && index==visits.len() ==> out.1 && (out.2==(entered || left>1)),
            ({
                let spent=work_sum(visits@,index as int,out.0 as int);
                &&& (!entered ==> out.1==(left>spent))
                &&& (!entered ==> out.2==(left>spent+1))
            }),
    {
        if entered {
            assert(work_sum(visits@,index as int,index as int)==0);
            return (index,true,left!=0);
        }
        let (next,balance)=advance_work(visits,index,left);
        if index==visits.len() || left==0 {
            assert(next==index);
            assert(work_sum(visits@,index as int,next as int)==0);
            assert(balance==left);
        }
        (next,balance!=0,balance>1)
    }

    // The single restart charge precedes registry propagation. The
    // visit stream contains one thread charge among the table costs.
    spec fn separate_count(visited:Set<usize>,ids:Seq<usize>,n:int) -> int
        decreases n
    {
        if n<=0 {0} else {
            separate_count(visited,ids,n-1)+if visited.contains(ids[n-1]) {1int} else {0int}
        }
    }

    // ids is the concatenation of registered and deferred objects just
    // before atomic. The two sweep-list sizes below are taken afterwards.
    fn count_separate(visited:&BTreeSet<usize>,ids:&[usize]) -> (count:usize)
        requires
            obeys_cmp::<usize>(),obeys_cmp_concrete_eq::<usize>(),btree_set_inv(visited),
            vstd::std_specs::btree::borrowed_key_ordering_matches::<usize,usize>(),
        ensures count==separate_count(visited@,ids@,ids.len() as int),count<=ids.len(),
    {
        let mut count=0usize;
        let mut i=0usize;
        while i<ids.len()
            invariant
                obeys_cmp::<usize>(),obeys_cmp_concrete_eq::<usize>(),btree_set_inv(visited),
                vstd::std_specs::btree::borrowed_key_ordering_matches::<usize,usize>(),
                count<=i<=ids.len(),count==separate_count(visited@,ids@,i as int),
            decreases ids.len()-i
        {
            if visited.contains(&ids[i]) {count+=1;}
            assert(count==separate_count(visited@,ids@,i+1));
            i+=1;
        }
        count
    }

    spec fn ordinary_items(objects:int,separate:usize,candidates:usize) -> int {
        let count=if objects>usize::MAX {usize::MAX as int} else {objects};
        let rest=if separate>=count {0int} else {count-separate};
        if rest+candidates>usize::MAX {usize::MAX as int} else {rest+candidates}
    }

    fn all_sweeps(
        objects: usize,
        separate: usize,
        candidates: usize,
        registered: usize,
        pending: usize,
    ) -> (batches: usize)
        ensures
            batches==list_batches(ordinary_items(objects as int,separate,candidates))
                +list_batches(registered as int)+list_batches(pending as int)+4,
            batches>=7,
    {
        // START RUST
        let ordinary = objects.saturating_sub(separate).saturating_add(candidates);
        assert(ordinary==ordinary_items(objects as int,separate,candidates));
        let a = list_sweeps(ordinary);
        let b = list_sweeps(registered);
        let c = list_sweeps(pending);
        assert(a+b+c+4<=usize::MAX);
        a + b + c + 4
        // END RUST
    }

    fn host_plan(costs:&[usize], visits:&[usize], quota:usize, refill:u64, request:i64,
                 candidates:usize, strings:usize, immediate:usize,
                 separate:usize,registered:usize,pending:usize) -> (out:(usize,usize))
        requires
            quota>0, costs@==seq![1usize], visits.len()>=2,
        ensures
            out.0==visits.len(),out.1>=7,
            out.1==list_batches(ordinary_items(visits.len()-1+immediate+strings,separate,candidates))
                +list_batches(registered as int)+list_batches(pending as int)+4,
    {
        let mut cursor=0usize;
        let mut index=0usize;
        let mut entered=false;
        let mut credit=0u64;
        loop
            invariant
                quota>0,
                cursor<=costs.len(),
                index<=visits.len(),
                entered ==> index==visits.len(),
                visits.len()>=2,
            decreases costs.len()-cursor,visits.len()-index,if entered {0int} else {1int},credit,
        {
            let left=step_credit(credit,0,request);
            if left>0 {
                assert(left<credit);
                credit=left;
            } else {
                let (next,balance)=advance_work(costs,cursor,quota);
                if cursor==costs.len() {
                    assert(next==cursor);
                    assert(work_sum(costs@,cursor as int,next as int)==0);
                    assert(balance==quota);
                }
                let (visited,charged,done)=propagate_charges(visits,index,entered,balance);
                if done {
                    assert(next==costs.len());
                    assert(visited==visits.len());
                    let tables=(visited-1).saturating_add(immediate);
                    let count=tables.saturating_add(strings);
                    let ghost total=visits.len()-1+immediate+strings;
                    assert(count==if total>usize::MAX {usize::MAX as int} else {total});
                    assert(ordinary_items(count as int,separate,candidates)==
                        ordinary_items(total,separate,candidates));
                    let batches=all_sweeps(count,separate,candidates,registered,pending);
                    return (visited,batches);
                }
                assert(next>cursor || visited>index || (!entered && charged));
                cursor=next;
                index=visited;
                entered=charged;
                credit=refill;
            }
        }
    }

    // The vectors supplied here are the output of mark_live at the
    // atomic boundary, never a stale snapshot from plan construction.
    fn planned_host_to_pause(
        visits:&[usize],strings:usize,immediate:usize,separate:usize,registered:usize,
        pending:usize,ready:bool,work:&mut Vec<Object>,
        tables:&mut Vec<usize>,functions:&mut Vec<usize>,
        sizes:&[usize],f:usize,stepsize:usize,stepmul:usize,request:i64,
        Ghost(live):Ghost<ISet<int>>,
    )
        requires
            (stepsize/8)*stepmul>=100,
            visits.len()>=2,
            work_partition(sizes.len(),f,live,old(work)@,old(tables)@,old(functions)@),
            free_ok(sizes.len(),false,live,old(tables)@),
            free_ok(f,true,live,old(functions)@),
        ensures
            final(work).len()==0,
            reclaimed(sizes.len(),f,live,final(tables)@,final(functions)@),
            free_ok(sizes.len(),false,live,final(tables)@),
            free_ok(f,true,live,final(functions)@),
    {
        let scaled=(stepsize/8).saturating_mul(stepmul);
        assert(scaled>=100);
        let quota=scaled/100;
        let refill=stepsize as u64;
        let mut costs=Vec::new();
        costs.push(1usize);
        assert(costs@ =~= seq![1usize]);
        let (visited,batches)=host_plan(costs.as_slice(),visits,quota,refill,request,work.len(),
            strings,immediate,separate,registered,pending);
        assert(visited==visits.len());
        host_to_pause(work,tables,functions,sizes,f,stepsize,stepmul,request,
                      refill,0,batches,pending,ready,Ghost(live));
    }

    spec fn with_immediate(seen:Set<usize>,ids:Seq<usize>,n:int) -> Set<usize>
        decreases n
    {
        if n<=0 {seen} else {with_immediate(seen,ids,n-1).insert(ids[n-1])}
    }

    // The transcript supplies every slotless discovery, including
    // aliases. Only the first insertion contributes to sweep work.
    fn count_immediate(seen:&mut BTreeSet<usize>,ids:&[usize]) -> (fresh:usize)
        requires
            obeys_cmp::<usize>(),obeys_cmp_concrete_eq::<usize>(),btree_set_inv(old(seen)),
        ensures
            btree_set_inv(final(seen)),fresh<=ids.len(),
            final(seen)@==with_immediate(old(seen)@,ids@,ids.len() as int),
            final(seen)@.len()==old(seen)@.len()+fresh,
    {
        let ghost prior=seen@;
        let mut i=0usize;
        let mut total=0usize;
        while i<ids.len()
            invariant
                obeys_cmp::<usize>(),obeys_cmp_concrete_eq::<usize>(),btree_set_inv(seen),
                total<=i<=ids.len(),
                seen@==with_immediate(prior,ids@,i as int),
                seen@.len()==prior.len()+total,
            decreases ids.len()-i
        {
            let ghost before=seen@;
            let id=ids[i];
            let first=seen.insert(id);
            proof {
                broadcast use vstd::set::group_set_lemmas;
                assert(first==!before.contains(id));
                assert(seen@==before.insert(id));
                assert(seen@.len()==before.len()+if first {1int} else {0int});
                assert(seen@==with_immediate(prior,ids@,i+1));
            }
            if first {total+=1;}
            i+=1;
        }
        total
    }

    // Cell owner addresses occupy a separate domain from arena indices.
    // Weak handles in HostCycle reserve each owner until the cycle ends.
    fn count_closed_cells(ids:&[usize]) -> (n:usize)
        requires obeys_cmp::<usize>(),obeys_cmp_concrete_eq::<usize>(),
        ensures n==with_immediate(Set::<usize>::empty(),ids@,ids.len() as int).len(),
                n<=ids.len(),
    {
        let mut seen=BTreeSet::new();
        assert(seen@==Set::<usize>::empty());
        proof { broadcast use vstd::set::group_set_lemmas; assert(seen@.len()==0); }
        count_immediate(&mut seen,ids)
    }

    // Each successful text parse contributes a root plus all its
    // lexical function entries. The count is bounded by source tokens.
    fn parser_functions(nested:usize) -> (count:usize)
        requires nested<usize::MAX,
        ensures count==1+nested,
    {
        let mut count=1usize;
        let mut i=0usize;
        while i<nested
            invariant i<=nested<usize::MAX,count==1+i,
            decreases nested-i
        {
            count+=1;
            i+=1;
        }
        count
    }

    // Some(1) also represents a contiguous guest scanner anchor.
    // None discards all prior estimates after a complete sweep.
    spec fn cache_total(events:Seq<Option<usize>>,n:int) -> int
        decreases n
    {
        if n<=0 {0} else {
            match events[n-1] {
                None=>0,
                Some(count)=>cache_total(events,n-1)+count,
            }
        }
    }

    fn cache_sweep(events:&[Option<usize>]) -> (total:usize)
        ensures ({
            let sum=cache_total(events@,events.len() as int);
            &&& sum>=0
            &&& total==if sum>usize::MAX {usize::MAX as int} else {sum}
        }),
    {
        let mut total=0usize;
        let mut i=0usize;
        while i<events.len()
            invariant
                i<=events.len(),
                cache_total(events@,i as int)>=0,
                total==if cache_total(events@,i as int)>usize::MAX {usize::MAX as int}
                    else {cache_total(events@,i as int)},
            decreases events.len()-i
        {
            match events[i] {
                None=>total=0,
                Some(count)=>total=total.saturating_add(count),
            }
            let ghost sum=cache_total(events@,i+1);
            assert(sum>=0);
            assert(total==if sum>usize::MAX {usize::MAX as int} else {sum});
            i+=1;
        }
        total
    }

    // Certification rejects an inconsistent history before touching
    // the supplied mark partition. A successful replay provides all
    // charges and the distinct string count to the pause proof.
    fn checked_host_cycle(
        registry:usize,primitive:&[Option<usize>],stack:&[Value],prefix:usize,rows:&[HostRow],cut:usize,
        occurrences:&[crate::guest_layout::SweepString],slotless:&[usize],cells:&[usize],
        parser_events:&[Option<usize>],fixed:&BTreeSet<u64>,
        before:&[usize],registered:usize,pending:usize,ready:bool,recent:Vec<usize>,
        work:&mut Vec<Object>,tables:&mut Vec<usize>,functions:&mut Vec<usize>,
        sizes:&[usize],f:usize,stepsize:usize,stepmul:usize,request:i64,
        Ghost(live):Ghost<ISet<int>>,Ghost(states):Ghost<Seq<PlanStack>>,
    ) -> (accepted:bool)
        requires
            obeys_cmp::<usize>(),obeys_cmp_concrete_eq::<usize>(),
            obeys_cmp::<u64>(),obeys_cmp_concrete_eq::<u64>(),btree_set_inv(fixed),
            vstd::std_specs::btree::borrowed_key_ordering_matches::<u64,u64>(),
            vstd::std_specs::btree::borrowed_key_ordering_matches::<usize,usize>(),
            primitive.len()==7,prefix+stack.len()+2<=usize::MAX,rows.len()<usize::MAX,
            0<cut<=rows.len(),(stepsize/8)*stepmul>=100,
            work_partition(sizes.len(),f,live,old(work)@,old(tables)@,old(functions)@),
            free_ok(sizes.len(),false,live,old(tables)@),
            free_ok(f,true,live,old(functions)@),
        ensures
            plan_history(registry,primitive@,stack@,rows@,cut,states) &&
                occurrences.len()==trace_slots(rows@,rows.len() as int,
                    stack_bytes(stack@,stack.len() as int) as usize) ==> accepted,
            accepted ==> final(work).len()==0 &&
                reclaimed(sizes.len(),f,live,final(tables)@,final(functions)@),
            !accepted ==> final(work)@==old(work)@ && final(tables)@==old(tables)@
                && final(functions)@==old(functions)@,
            free_ok(sizes.len(),false,live,final(tables)@),
            free_ok(f,true,live,final(functions)@),
    {
        let Some((visits,slots,mut seen))=host_transcript(registry,primitive,stack,prefix,rows,cut,Ghost(states))
            else { return false; };
        if slots!=occurrences.len() { return false; }
        let strings=crate::guest_layout::sweep_identities(occurrences,fixed);
        assert(strings<=slots);
        assert(visits.len()==seen@.len()+1);
        let immediate=count_immediate(&mut seen,slotless);
        assert(seen@.len()==visits.len()-1+immediate);
        let closed=count_closed_cells(cells);
        let parser_tables=cache_sweep(parser_events);
        let extra=immediate.saturating_add(closed).saturating_add(parser_tables);
        let ghost count=immediate+closed+parser_tables;
        assert(extra==if count>usize::MAX {usize::MAX as int} else {count});
        let separate=count_separate(&seen,before);
        let _cut=sweep_recent(work,tables,functions,sizes.len(),f,recent,Ghost(live));
        planned_host_to_pause(visits.as_slice(),strings,extra,separate,registered,pending,ready,
                              work,tables,functions,sizes,f,stepsize,stepmul,request,Ghost(live));
        true
    }

    spec fn combined_roots(calls:Seq<Value>,frames:Seq<HostLocals>,groups:Seq<Vec<Value>>,
                           args:Seq<Value>) -> Seq<Value> {
        let n=calls.len() as int;
        active_stack(calls,frames,groups,n)+groups[n]@+args
    }

    // Feed the snapshot directly into the certified propagation/sweep
    // path. The witness is expressed on the declarative root image.
    fn checked_frame_cycle(
        registry:usize,primitive:&[Option<usize>],calls:&[Value],frames:&[HostLocals],
        args:&[Value],prefix:usize,groups:&[Vec<Value>],widths:&[usize],rows:&[HostRow],cut:usize,
        occurrences:&[crate::guest_layout::SweepString],slotless:&[usize],cells:&[usize],
        parser_events:&[Option<usize>],fixed:&BTreeSet<u64>,
        before:&[usize],registered:usize,pending:usize,ready:bool,recent:Vec<usize>,
        work:&mut Vec<Object>,tables:&mut Vec<usize>,functions:&mut Vec<usize>,
        sizes:&[usize],f:usize,stepsize:usize,stepmul:usize,request:i64,
        Ghost(live):Ghost<ISet<int>>,Ghost(states):Ghost<Seq<PlanStack>>,
    ) -> (accepted:bool)
        requires
            obeys_cmp::<usize>(),obeys_cmp_concrete_eq::<usize>(),
            obeys_cmp::<u64>(),obeys_cmp_concrete_eq::<u64>(),btree_set_inv(fixed),
            vstd::std_specs::btree::borrowed_key_ordering_matches::<u64,u64>(),
            vstd::std_specs::btree::borrowed_key_ordering_matches::<usize,usize>(),
            primitive.len()==7,groups.len()==calls.len()+1,rows.len()<usize::MAX,
            sizes.len()+f<=usize::MAX,
            ({
                let raw=combined_roots(calls@,frames@,groups@,args@);
                let parked=parked_count(groups@,groups.len() as int);
                &&& parked<=prefix
                &&& raw.len()==widths.len()
                &&& prefix-parked+raw.len()+2<=usize::MAX
                &&& forall |j:int| 0<=j<raw.len() ==>
                    endpoint_ok(sizes.len(),f,value_object(#[trigger] raw[j]))
            }),
            0<cut<=rows.len(),(stepsize/8)*stepmul>=100,
            work_partition(sizes.len(),f,live,old(work)@,old(tables)@,old(functions)@),
            free_ok(sizes.len(),false,live,old(tables)@),
            free_ok(f,true,live,old(functions)@),
        ensures
            ({
                let raw=combined_roots(calls@,frames@,groups@,args@);
                let image=projected_stack(sizes.len(),f,raw,widths@);
                plan_history(registry,primitive@,image,rows@,cut,states) &&
                    occurrences.len()==trace_slots(rows@,rows.len() as int,
                        stack_bytes(image,image.len() as int) as usize) ==> accepted
            }),
            accepted ==> final(work).len()==0 &&
                reclaimed(sizes.len(),f,live,final(tables)@,final(functions)@),
            !accepted ==> final(work)@==old(work)@ && final(tables)@==old(tables)@
                && final(functions)@==old(functions)@,
            free_ok(sizes.len(),false,live,final(tables)@),
            free_ok(f,true,live,final(functions)@),
    {
        let (raw,left)=main_snapshot(calls,frames,args,prefix,groups);
        assert(raw@==combined_roots(calls@,frames@,groups@,args@));
        let stack=gray_stack(sizes.len(),f,raw.as_slice(),widths);
        assert(left+stack.len()+2<=usize::MAX);
        checked_host_cycle(registry,primitive,stack.as_slice(),left,rows,cut,
                           occurrences,slotless,cells,parser_events,fixed,
                           before,registered,pending,ready,recent,
                           work,tables,functions,sizes,f,stepsize,stepmul,request,
                           Ghost(live),Ghost(states))
    }
}

// The two identity spaces share numeric indices. A release removes
// membership only from maps keyed by that kind of object.
mod cleanup {
use crate::guest_layout::{GuestLayout,seed_ready,seed_projection,seed_strings,function_cost,function_census};
use crate::guest_layout::{StringCensus,StringRef,Occurrence,charge_strings,tracks,census,visited};
use vstd::laws_cmp::{obeys_cmp,obeys_cmp_concrete_eq};
use vstd::std_specs::btree::borrowed_key_ordering_matches;
use super::{Object,work_partition,free_ok,release,label,sweep_cut,sweep_cost,pick,
            mark_ids,object_code,in_range,arena_cost,bounded_marks,narrow_free,sweep_from_mark,
            cost_lower_bound,empty_work,reclaimed,gc_graph,arena_id,
            release_step,clear_off_stack,sweep_debit,allocate_between_slices,arena_bound,picked_fresh};
use std::collections::HashMap;
use vstd::prelude::*;
use vstd::std_specs::hash::{group_hash_axioms,hash_map_inv};

verus! {
    pub(super) struct Threads {
        pub(super) wrappers:HashMap<usize,usize>,
    }

impl Threads {
    pub(super) fn forget_wrapper(&mut self, id: usize) -> (out: ())
        requires hash_map_inv(&old(self).wrappers),
        ensures hash_map_inv(&final(self).wrappers),
            final(self).wrappers@==old(self).wrappers@.remove(id),
    {
        broadcast use {group_hash_axioms,vstd::laws_eq::group_laws_eq};
        // START RUST
        self.wrappers.remove(&id);
        // END RUST
    }
}

    // Reader handles are projected to stable identity tokens. Flushes
    // can mutate the cursor behind a token but do not edit these maps.
    struct ReaderBindings {
        host_streams:HashMap<usize,usize>,
        c_files:HashMap<usize,i64>,
        handles:HashMap<usize,usize>,
        stdin_id:Option<usize>,
    }

    spec fn valid_readers(r:&ReaderBindings) -> bool {
        &&& hash_map_inv(&r.host_streams)
        &&& hash_map_inv(&r.c_files)
        &&& hash_map_inv(&r.handles)
    }

    spec fn reader_change(before:&ReaderBindings,after:&ReaderBindings,obj:Object) -> bool {
        match obj {
            Object::Table(id) => {
                &&& after.host_streams@==before.host_streams@.remove(id)
                &&& after.c_files@==before.c_files@.remove(id)
                &&& after.handles@==before.handles@.remove(id)
                &&& after.stdin_id==(if before.stdin_id==Some(id) { None } else { before.stdin_id })
            }
            _ => {
                &&& after.host_streams@==before.host_streams@
                &&& after.c_files@==before.c_files@
                &&& after.handles@==before.handles@
                &&& after.stdin_id==before.stdin_id
            }
        }
    }

impl ReaderBindings {
    fn remove(&mut self,id:usize)
        requires valid_readers(old(self)),
        ensures valid_readers(final(self)),reader_change(old(self),final(self),Object::Table(id)),
    {
        broadcast use {group_hash_axioms,vstd::laws_eq::group_laws_eq};
        self.host_streams.remove(&id);
        self.c_files.remove(&id);
        self.handles.remove(&id);
        if self.stdin_id == Some(id) {
            self.stdin_id = None;
        }
    }
}

    // A peer starts with a fixed-size visibility bitmap. IDs allocated
    // past that prefix have no entry and are always guest-visible.
    spec fn hidden(flags:Seq<bool>,id:usize) -> bool {
        id<flags.len() && flags[id as int]
    }

    spec fn cleared(flags:Seq<bool>,next:Seq<bool>,obj:Object) -> bool {
        &&& flags.len()==next.len()
        &&& forall |i:usize| #[trigger] hidden(next,i)==(hidden(flags,i) && obj!=Object::Table(i))
    }

    fn forget_template(flags:&mut Vec<bool>,id:usize)
        ensures cleared(old(flags)@,final(flags)@,Object::Table(id)),
    {
        if id<flags.len() { flags.set(id,false); }
        assert forall |i:usize| #[trigger] hidden(flags@,i)
            ==(hidden(old(flags)@,i) && i!=id) by {
            if i<flags.len() && i!=id { assert(flags@[i as int]==old(flags)@[i as int]); }
        }
    }

    spec fn kept_templates(flags:Seq<bool>,live:ISet<int>) -> ISet<usize> {
        ISet::new(|i:usize| hidden(flags,i) && live.contains(label(Object::Table(i))))
    }

    proof fn preserve_templates(before:Seq<bool>,after:Seq<bool>,obj:Object,live:ISet<int>)
        requires cleared(before,after,obj),!live.contains(label(obj)),
        ensures kept_templates(after,live)==kept_templates(before,live),
    {
        let a=kept_templates(after,live);
        let b=kept_templates(before,live);
        assert forall |i:usize| #[trigger] a.contains(i)==b.contains(i) by {
            assert(hidden(after,i)==(hidden(before,i) && obj!=Object::Table(i)));
        }
        assert(a =~= b);
    }

    // Peer Handle tokens are represented by their userdata wire IDs.
    // Disabled host/test configurations contribute empty maps.
    struct UserBindings {
        objects:HashMap<usize,(i64,usize,usize)>,
        userdata:HashMap<usize,(Vec<u8>,usize)>,
        disposed:Vec<i64>,
    }

    spec fn valid_users(u:&UserBindings) -> bool {
        hash_map_inv(&u.objects) && hash_map_inv(&u.userdata)
    }

    spec fn user_ids(u:&UserBindings) -> ISet<usize> {
        ISet::new(|i:usize| u.objects@.contains_key(i) || u.userdata@.contains_key(i))
    }

    spec fn user_change(before:&UserBindings,after:&UserBindings,obj:Object) -> bool {
        match obj {
            Object::Table(id) => {
                &&& after.objects@==before.objects@.remove(id)
                &&& after.userdata@==before.userdata@.remove(id)
                &&& after.disposed@==(if before.objects@.contains_key(id) {
                    before.disposed@.push(before.objects@[id].0)
                } else { before.disposed@ })
            }
            _ => {
                &&& after.objects@==before.objects@
                &&& after.userdata@==before.userdata@
                &&& after.disposed@==before.disposed@
            }
        }
    }

    spec fn user_info(u:&UserBindings,id:usize) -> Option<(usize,usize)> {
        if u.objects@.contains_key(id) {
            Some((u.objects@[id].1,u.objects@[id].2))
        } else if u.userdata@.contains_key(id) {
            Some((u.userdata@[id].0.len(),u.userdata@[id].1))
        } else { None }
    }

impl UserBindings {
    fn forget(&mut self,id:usize)
        requires valid_users(old(self)),
        ensures valid_users(final(self)),user_change(old(self),final(self),Object::Table(id)),
    {
        broadcast use {group_hash_axioms,vstd::laws_eq::group_laws_eq};
        self.userdata.remove(&id);
        if let Some((handle,_,_))=self.objects.remove(&id) {
            self.disposed.push(handle);
        }
    }

    // test_userdata_len and test_user_slots have the same priority.
    fn layout(&self,id:usize) -> (result:Option<(usize,usize)>)
        requires valid_users(self),
        ensures
            result.is_some()==user_ids(self).contains(id),
            result==user_info(self,id),
    {
        broadcast use {group_hash_axioms,vstd::laws_eq::group_laws_eq};
        if let Some(obj)=self.objects.get(&id) {
            return Some((obj.1,obj.2));
        }
        match self.userdata.get(&id) {
            Some(test) => Some((test.0.len(),test.1)),
            None => None,
        }
    }
}

    struct Metadata<C,S,F> {
        templates:Vec<bool>,
        users:UserBindings,
        readers:ReaderBindings,
        metatables:HashMap<usize,usize>,
        callbacks:HashMap<usize,C>,
        callback_slots:HashMap<usize,Vec<S>>,
        api_closures:HashMap<usize,bool>,
        threads:Threads,
        byte_functions:HashMap<usize,F>,
        joined:HashMap<usize,Vec<S>>,
    }

    spec fn valid_maps<C,S,F>(m:&Metadata<C,S,F>) -> bool {
        &&& valid_users(&m.users)
        &&& valid_readers(&m.readers)
        &&& hash_map_inv(&m.metatables)
        &&& hash_map_inv(&m.callbacks)
        &&& hash_map_inv(&m.callback_slots)
        &&& hash_map_inv(&m.api_closures)
        &&& hash_map_inv(&m.threads.wrappers)
        &&& hash_map_inv(&m.byte_functions)
        &&& hash_map_inv(&m.joined)
    }

    spec fn without<V>(m:Map<usize,V>,obj:Object) -> Map<usize,V> {
        match obj {
            Object::Function(id) => m.remove(id),
            _ => m,
        }
    }

    spec fn detached<C,S,F>(before:&Metadata<C,S,F>,after:&Metadata<C,S,F>,obj:Object) -> bool {
        &&& cleared(before.templates@,after.templates@,obj)
        &&& user_change(&before.users,&after.users,obj)
        &&& reader_change(&before.readers,&after.readers,obj)
        &&& after.metatables@==(match obj {
            Object::Table(id) => before.metatables@.remove(id),
            _ => before.metatables@,
        })
        &&& after.callbacks@==without(before.callbacks@,obj)
        &&& after.callback_slots@==without(before.callback_slots@,obj)
        &&& after.api_closures@==without(before.api_closures@,obj)
        &&& after.threads.wrappers@==without(before.threads.wrappers@,obj)
        &&& after.byte_functions@==without(before.byte_functions@,obj)
        &&& after.joined@==without(before.joined@,obj)
    }

    // The complete binding, including its value, must survive if its
    // owning identity is live. The kind disambiguates overlapping indices.
    spec fn retained<V>(m:Map<usize,V>,live:ISet<int>,functions:bool) -> ISet<(usize,V)> {
        ISet::new(|pair:(usize,V)| m.contains_key(pair.0) && m[pair.0]==pair.1
            && live.contains(label(arena_id(functions,pair.0))))
    }

    spec fn live_stdin(id:Option<usize>,live:ISet<int>) -> Option<usize> {
        match id {
            Some(i) => if live.contains(label(Object::Table(i))) { Some(i) } else { None },
            None => None,
        }
    }

    spec fn reader_records(r:&ReaderBindings,live:ISet<int>) ->
        (ISet<(usize,usize)>,ISet<(usize,i64)>,ISet<(usize,usize)>,Option<usize>)
    {
        (retained(r.host_streams@,live,false),retained(r.c_files@,live,false),
         retained(r.handles@,live,false),live_stdin(r.stdin_id,live))
    }

    spec fn records<C,S,F>(m:&Metadata<C,S,F>,live:ISet<int>) ->
        (ISet<(usize,usize)>,ISet<(usize,C)>,ISet<(usize,Vec<S>)>,
         ISet<(usize,bool)>,ISet<(usize,usize)>,ISet<(usize,F)>,ISet<(usize,Vec<S>)>,
         (ISet<(usize,usize)>,ISet<(usize,i64)>,ISet<(usize,usize)>,Option<usize>),ISet<usize>,
         ISet<(usize,(i64,usize,usize))>,ISet<(usize,(Vec<u8>,usize))>)
    {
        (retained(m.metatables@,live,false),
         retained(m.callbacks@,live,true),
         retained(m.callback_slots@,live,true),
         retained(m.api_closures@,live,true),
         retained(m.threads.wrappers@,live,true),
         retained(m.byte_functions@,live,true),retained(m.joined@,live,true),
         reader_records(&m.readers,live),
         kept_templates(m.templates@,live),
         retained(m.users.objects@,live,false),retained(m.users.userdata@,live,false))
    }

    proof fn erase_dead<V>(m:Map<usize,V>,live:ISet<int>,functions:bool,id:usize)
        requires !live.contains(label(arena_id(functions,id))),
        ensures retained(m.remove(id),live,functions)==retained(m,live,functions),
    {
        let before=retained(m,live,functions);
        let after=retained(m.remove(id),live,functions);
        assert forall |p:(usize,V)| #[trigger] after.contains(p)==before.contains(p) by {
            if p.0==id {
                assert(!live.contains(label(arena_id(functions,p.0))));
            } else {
                assert(m.remove(id).contains_key(p.0)==m.contains_key(p.0));
                if m.contains_key(p.0) { assert(m.remove(id)[p.0]==m[p.0]); }
            }
        }
        assert(after =~= before);
    }

    proof fn preserve_records<C,S,F>(before:&Metadata<C,S,F>,after:&Metadata<C,S,F>,
                                      live:ISet<int>,obj:Object)
        requires detached(before,after,obj),!live.contains(label(obj)),
        ensures records(after,live)==records(before,live),
    {
        preserve_templates(before.templates@,after.templates@,obj,live);
        match obj {
            Object::Table(id) => {
                erase_dead(before.metatables@,live,false,id);
                erase_dead(before.users.objects@,live,false,id);
                erase_dead(before.users.userdata@,live,false,id);
                erase_dead(before.readers.host_streams@,live,false,id);
                erase_dead(before.readers.c_files@,live,false,id);
                erase_dead(before.readers.handles@,live,false,id);
                if before.readers.stdin_id==Some(id) {
                    assert(live_stdin(before.readers.stdin_id,live)==None::<usize>);
                }
            }
            Object::Function(id) => {
                erase_dead(before.callbacks@,live,true,id);
                erase_dead(before.callback_slots@,live,true,id);
                erase_dead(before.api_closures@,live,true,id);
                erase_dead(before.threads.wrappers@,live,true,id);
                erase_dead(before.byte_functions@,live,true,id);
                erase_dead(before.joined@,live,true,id);
            }
            Object::Thread(_) => {}
        }
    }

    spec fn vacant<C,S,F>(m:&Metadata<C,S,F>,functions:bool,id:usize) -> bool {
        if functions {
            &&& !m.callbacks@.contains_key(id)
            &&& !m.callback_slots@.contains_key(id)
            &&& !m.api_closures@.contains_key(id)
            &&& !m.threads.wrappers@.contains_key(id)
            &&& !m.byte_functions@.contains_key(id)
            &&& !m.joined@.contains_key(id)
        } else {
            &&& !hidden(m.templates@,id)
            &&& !user_ids(&m.users).contains(id)
            &&& !m.metatables@.contains_key(id)
            &&& !m.readers.host_streams@.contains_key(id)
            &&& !m.readers.c_files@.contains_key(id)
            &&& !m.readers.handles@.contains_key(id)
            &&& m.readers.stdin_id!=Some(id)
        }
    }

    spec fn clean<C,S,F>(m:&Metadata<C,S,F>,functions:bool,xs:Seq<usize>) -> bool {
        forall |id:usize| #[trigger] xs.contains(id) ==> vacant(m,functions,id)
    }

// Only the guest table-header component of collectgarbage("count").
// A userdata placeholder and a private template are both excluded, but
// the template branch wins when both classifications apply.
spec fn replaced(flags:Seq<bool>,userdata:ISet<usize>,id:usize) -> bool {
    hidden(flags,id) || userdata.contains(id)
}

spec fn replacements(flags:Seq<bool>,userdata:ISet<usize>,n:nat) -> int
    decreases n,
{
    if n==0 { 0 } else {
        replacements(flags,userdata,(n-1) as nat)
            + if replaced(flags,userdata,(n-1) as usize) { 1int } else { 0int }
    }
}

proof fn header_capacity(flags:Seq<bool>,userdata:ISet<usize>,n:nat,free:Set<usize>)
    requires
        n<=usize::MAX,
        forall |id:usize| #[trigger] free.contains(id) ==> id<n && !replaced(flags,userdata,id),
    ensures 0<=replacements(flags,userdata,n)<=n-free.len(),
    decreases n,
{
    if n==0 {
        assert(free =~= Set::<usize>::empty());
    } else {
        let end=(n-1) as usize;
        let rest=free.remove(end);
        assert forall |id:usize| #[trigger] rest.contains(id) implies
            id<n-1 && !replaced(flags,userdata,id) by { assert(free.contains(id)); }
        header_capacity(flags,userdata,(n-1) as nat,rest);
        vstd::set::lemma_set_remove_len(free,end);
        if free.contains(end) { assert(!replaced(flags,userdata,end)); }
    }
}

proof fn header_prefix(flags:Seq<bool>,userdata:ISet<usize>,k:nat,n:nat)
    requires k<=n<=usize::MAX,
    ensures 0<=replacements(flags,userdata,k)<=replacements(flags,userdata,n),
    decreases n,
{
    if n>0 {
        if k==n {
            header_prefix(flags,userdata,(k-1) as nat,(n-1) as nat);
        } else {
            header_prefix(flags,userdata,k,(n-1) as nat);
        }
    }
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

// Each row supplies its observed dense/hash capacities and the
// nonnegative additional string charge from its stored entries.
type Usage = (usize,usize,u128);

spec fn row_charge(flags:Seq<bool>,users:&UserBindings,id:usize,row:Usage) -> int {
    if hidden(flags,id) { 0 } else {
        let (array,nodes,strings)=row;
        let payload=match user_info(users,id) {
            Some((bytes,slots)) => bytes+16*(if slots==0 {2int} else {slots+3}),
            None => 9*array+(if array>0 {4int} else {0int})
                +24*nodes+(if nodes>=8 {8int} else {0int}),
        };
        payload+strings
    }
}

spec fn charges(flags:Seq<bool>,users:&UserBindings,rows:Seq<Usage>,n:nat) -> int
    decreases n,
{
    if n==0 { 0 } else {
        charges(flags,users,rows,(n-1) as nat)
            +row_charge(flags,users,(n-1) as usize,rows[n-1])
    }
}

proof fn charge_prefix(flags:Seq<bool>,users:&UserBindings,rows:Seq<Usage>,k:nat,n:nat)
    requires k<=n<=rows.len(),n<=usize::MAX,
    ensures 0<=charges(flags,users,rows,k)<=charges(flags,users,rows,n),
    decreases n,
{
    if n>0 {
        let id=(n-1) as usize;
        assert(row_charge(flags,users,id,rows[n-1])>=0) by {
            match user_info(users,id) { Some(_) => {}, None => {} }
        }
        if k==n {
            charge_prefix(flags,users,rows,(k-1) as nat,(n-1) as nat);
        } else {
            charge_prefix(flags,users,rows,k,(n-1) as nat);
        }
    }
}

// The initial non-table charges and the per-row string deltas are
// supplied by the surrounding census. A conservative bound allows
// every positive charge before taking any header deduction.
fn table_bytes<C,S,F>(m:&Metadata<C,S,F>,free:&[usize],rows:&[Usage],prior:u128,
                      Ghost(live):Ghost<ISet<int>>) -> (out:u128)
    requires
        usize::MAX<=u64::MAX,valid_maps(m),
        free_ok(rows.len(),false,live,free@),clean(m,false,free@),
        prior+48*(rows.len()-free.len())+charges(m.templates@,&m.users,rows@,rows@.len())<=u128::MAX,
    ensures
        out==prior+48*(rows.len()-free.len()
            -replacements(m.templates@,user_ids(&m.users),rows@.len()))
            +charges(m.templates@,&m.users,rows@,rows@.len()),
{
    let n=rows.len();
    let ghost userdata=user_ids(&m.users);
    let ghost flags=m.templates@;
    proof {
        free@.unique_seq_to_set();
        let ids=free@.to_set();
        assert forall |id:usize| #[trigger] ids.contains(id) implies
            id<n && !replaced(flags,userdata,id) by {
            assert(free@.contains(id));
            let j=choose |j:int| 0<=j<free.len() && free@[j]==id;
            assert(free@[j]<n);
            assert(vacant(m,false,id));
        }
        header_capacity(flags,userdata,n as nat,ids);
        charge_prefix(flags,&m.users,rows@,0,n as nat);
    }
    let mut bytes=(n-free.len()) as u128*48;
    bytes+=prior;
    let mut i=0usize;
    while i<n
        invariant
            valid_maps(m),n==rows.len(),i<=n,flags==m.templates@,userdata==user_ids(&m.users),
            usize::MAX<=u64::MAX,
            replacements(flags,userdata,n as nat)<=n-free.len(),
            prior+48*(n-free.len())+charges(flags,&m.users,rows@,n as nat)<=u128::MAX,
            bytes==prior+48*(n-free.len()-replacements(flags,userdata,i as nat))
                +charges(flags,&m.users,rows@,i as nat),
        decreases n-i,
    {
        let (array,nodes,strings)=rows[i];
        proof {
            header_prefix(flags,userdata,i as nat,n as nat);
            header_prefix(flags,userdata,(i+1) as nat,n as nat);
            charge_prefix(flags,&m.users,rows@,i as nat,n as nat);
            charge_prefix(flags,&m.users,rows@,(i+1) as nat,n as nat);
            assert(charges(flags,&m.users,rows@,(i+1) as nat)==charges(flags,&m.users,rows@,i as nat)
                +row_charge(flags,&m.users,i,rows@[i as int]));
            assert(replacements(flags,userdata,(i+1) as nat)==replacements(flags,userdata,i as nat)
                +if replaced(flags,userdata,i) {1int} else {0int});
        }
        if i<m.templates.len() && m.templates[i] {
            assert(hidden(flags,i));
            bytes-=48;
        } else {
            assert(!hidden(flags,i));
            if let Some((payload,slots))=m.users.layout(i) {
                assert(replaced(flags,userdata,i));
                bytes=bytes-48+userdata_bytes(payload,slots);
            } else {
                assert(!replaced(flags,userdata,i));
                bytes+=guest_storage(array,nodes);
            }
            bytes+=strings;
        }
        i+=1;
    }
    bytes
}

// A table contributes all string keys and values in storage order,
// unless it is a private template. Userdata still contributes its strings.
type RawUsage = (usize,usize,Vec<Occurrence>);

spec fn measured(flags:Seq<bool>,rows:Seq<RawUsage>,h:Seq<StringRef>,ext:Set<u64>,n:nat)
    -> (Seq<Usage>,Seq<StringRef>)
    decreases n,
{
    if n==0 { (Seq::empty(),h) } else {
        let (prior,history)=measured(flags,rows,h,ext,(n-1) as nat);
        let row=rows[n-1];
        let next=if hidden(flags,(n-1) as usize) {history}
            else {visited(history,row.2@,ext)};
        (prior.push((row.0,row.1,(census(next)-census(history)) as u128)),next)
    }
}

fn measured_tables<C,S,F>(m:&Metadata<C,S,F>,free:&[usize],rows:&[RawUsage],prior:u128,
                          c:&mut StringCensus,Ghost(h):Ghost<Seq<StringRef>>,
                          Ghost(live):Ghost<ISet<int>>) -> (out:u128)
    requires
        usize::MAX<=u64::MAX,valid_maps(m),
        free_ok(rows.len(),false,live,free@),clean(m,false,free@),
        obeys_cmp::<u64>(),obeys_cmp_concrete_eq::<u64>(),
        borrowed_key_ordering_matches::<u64,u64>(),tracks(old(c),h),
        forall |i:int| 0<=i<rows.len() ==> (#[trigger] rows@[i]).2.len()<=9223372036854775807int,
        ({
            let usage=measured(m.templates@,rows@,h,old(c).external@,rows@.len()).0;
            prior+48*(rows.len()-free.len())+charges(m.templates@,&m.users,usage,rows@.len())<=u128::MAX
        }),
    ensures ({
        let (usage,history)=measured(m.templates@,rows@,h,old(c).external@,rows@.len());
        &&& tracks(final(c),history)
        &&& final(c).external@==old(c).external@
        &&& usage.len()==rows.len()
        &&& out==prior+48*(rows.len()-free.len()
            -replacements(m.templates@,user_ids(&m.users),rows@.len()))
            +charges(m.templates@,&m.users,usage,rows@.len())
    }),
{
    let ghost flags=m.templates@;
    let ghost ext=c.external@;
    let mut usage=Vec::new();
    let mut i=0usize;
    while i<rows.len()
        invariant
            i<=rows.len(),flags==m.templates@,usize::MAX<=u64::MAX,
            obeys_cmp::<u64>(),obeys_cmp_concrete_eq::<u64>(),
            borrowed_key_ordering_matches::<u64,u64>(),
            forall |k:int| 0<=k<rows.len() ==> (#[trigger] rows@[k]).2.len()<=9223372036854775807int,
            c.external@==ext,ext==old(c).external@,
            usage.len()==i,usage@==measured(flags,rows@,h,ext,i as nat).0,
            tracks(c,measured(flags,rows@,h,ext,i as nat).1),
        decreases rows.len()-i,
    {
        let row=&rows[i];
        let ghost history=measured(flags,rows@,h,ext,i as nat).1;
        let delta=if i<m.templates.len() && m.templates[i] {
            assert(hidden(flags,i));
            0u128
        } else {
            assert(!hidden(flags,i));
            assert(row.2.len()<=9223372036854775807int);
            assert forall |j:int| 0<=j<row.2.len() implies
                (#[trigger] row.2@[j]).0.0<=u64::MAX by {}
            charge_strings(c,&row.2,Ghost(history))
        };
        usage.push((row.0,row.1,delta));
        proof {
            let next=measured(flags,rows@,h,ext,(i+1) as nat);
            assert(tracks(c,next.1));
            assert(delta==census(next.1)-census(history));
            assert(usage@==next.0);
        }
        i+=1;
    }
    table_bytes(m,free,&usage,prior,Ghost(live))
}

// Integer numerator of collectgarbage("count"). The guest census may
// reorder independent additions because the bound allows every positive
// charge before any template or userdata deduction.
fn guest_bytes<C,S,F>(m:&Metadata<C,S,F>,free:&[usize],rows:&[RawUsage],
                      root:Option<u64>,locals:&[Vec<u64>],upvalues:&[Vec<u64>],slots:&[usize],
                      layout:&GuestLayout,Ghost(live):Ghost<ISet<int>>) -> (out:u128)
    requires
        usize::MAX<=u64::MAX,valid_maps(m),
        free_ok(rows.len(),false,live,free@),clean(m,false,free@),
        obeys_cmp::<u64>(),obeys_cmp_concrete_eq::<u64>(),
        borrowed_key_ordering_matches::<u64,u64>(),
        forall |i:int| 0<=i<rows.len() ==> (#[trigger] rows@[i]).2.len()<=9223372036854775807int,
        locals.len()<=288230376151711744int,upvalues.len()<=288230376151711744int,
        slots.len()<=288230376151711744int,seed_ready(layout),
        function_cost(root,locals@,upvalues@,slots@)<=u128::MAX,
        ({
            let (history,ids,seed)=seed_projection(layout);
            let prior=function_cost(root,locals@,upvalues@,slots@)+seed;
            let usage=measured(m.templates@,rows@,history,ids,rows@.len()).0;
            &&& prior<=u128::MAX
            &&& prior+48*(rows.len()-free.len())+charges(m.templates@,&m.users,usage,rows@.len())<=u128::MAX
        }),
    ensures ({
        let (history,ids,seed)=seed_projection(layout);
        let usage=measured(m.templates@,rows@,history,ids,rows@.len()).0;
        out==function_cost(root,locals@,upvalues@,slots@)+seed
            +48*(rows.len()-free.len()-replacements(m.templates@,user_ids(&m.users),rows@.len()))
            +charges(m.templates@,&m.users,usage,rows@.len())
    }),
{
    let functions=function_census(root,locals,upvalues,slots);
    let (mut strings,seed)=seed_strings(layout);
    let ghost history=seed_projection(layout).0;
    measured_tables(m,free,rows,functions+seed,&mut strings,Ghost(history),Ghost(live))
}

    spec fn confined<C,S,F>(m:&Metadata<C,S,F>,functions:bool,limit:usize) -> bool {
        forall |id:usize| id>=limit ==> #[trigger] vacant(m,functions,id)
    }

    proof fn detached_domain<C,S,F>(before:&Metadata<C,S,F>,after:&Metadata<C,S,F>,
                                    obj:Object,functions:bool,limit:usize)
        requires detached(before,after,obj),confined(before,functions,limit),
        ensures confined(after,functions,limit),
    {
        assert forall |id:usize| id>=limit implies #[trigger] vacant(after,functions,id) by {
            assert(vacant(before,functions,id));
            match obj {
                Object::Table(_) => {}
                Object::Function(_) => {}
                Object::Thread(_) => {}
            }
        }
    }

    // The same index can refer to both a table and a function. Track
    // each free list separately through releases of either kind.
    proof fn clean_release<C,S,F>(before:&Metadata<C,S,F>,after:&Metadata<C,S,F>,
                                  obj:Object,functions:bool,xs:Seq<usize>)
        requires detached(before,after,obj),clean(before,functions,xs),
        ensures clean(after,functions,release(xs,functions,obj)),
    {
        let next=release(xs,functions,obj);
        assert forall |id:usize| #[trigger] next.contains(id) implies vacant(after,functions,id) by {
            if xs.contains(id) {
                assert(vacant(before,functions,id));
            } else {
                let i=choose |i:int| 0<=i<next.len() && next[i]==id;
                if i<xs.len() {
                    assert(xs[i]==id);
                    assert(xs.contains(id));
                }
                assert(i==xs.len());
                match obj {
                    Object::Table(k) => { assert(!functions && k==id); }
                    Object::Function(k) => { assert(functions && k==id); }
                    Object::Thread(_) => { assert(false); }
                }
            }
            match obj {
                Object::Table(_) => {}
                Object::Function(_) => {}
                Object::Thread(_) => {}
            }
        }
    }

    proof fn clean_pick<C,S,F>(m:&Metadata<C,S,F>,functions:bool,limit:usize,
                               xs:Seq<usize>,id:usize,next:usize,rest:Seq<usize>)
        requires clean(m,functions,xs),pick(limit,xs,id,next,rest),
        ensures
            clean(m,functions,rest), xs.len()>0 ==> vacant(m,functions,id),
            confined(m,functions,limit) ==> vacant(m,functions,id) && confined(m,functions,next),
    {
        if confined(m,functions,limit) {
            assert(limit<=next);
            assert forall |k:usize| k>=next implies #[trigger] vacant(m,functions,k) by {
                assert(k>=limit);
            }
            if xs.len()==0 {
                assert(id==limit);
                assert(vacant(m,functions,id));
            }
        }
        if xs.len()>0 {
            assert(xs[xs.len()-1]==id);
            assert(xs.contains(id));
            assert forall |k:usize| #[trigger] rest.contains(k) implies vacant(m,functions,k) by {
                let i=choose |i:int| 0<=i<rest.len() && rest[i]==k;
                assert(xs[i]==k);
                assert(xs.contains(k));
            }
        }
    }

    // Run the allocator against the same survivor partition and map
    // invariants returned by release_payload. The metadata itself is
    // not mutated until the caller installs the new object's bindings.
    fn allocate_clean<C,S,F>(
        m:&Metadata<C,S,F>, t:usize, f:usize, tables:&mut Vec<usize>,
        functions:&mut Vec<usize>, function:bool,
        Ghost(live):Ghost<ISet<int>>, Ghost(work):Ghost<Seq<Object>>,
    ) -> (out:(Object,usize,usize))
        requires
            arena_bound(t,f,live),
            work_partition(t,f,live,work,old(tables)@,old(functions)@),
            free_ok(t,false,live,old(tables)@),free_ok(f,true,live,old(functions)@),
            function ==> old(functions).len()>0 || f<usize::MAX,
            !function ==> old(tables).len()>0 || t<usize::MAX,
            clean(m,false,old(tables)@),clean(m,true,old(functions)@),
            confined(m,false,t),confined(m,true,f),
        ensures ({
            let (obj,nt,nf)=out;
            let next=live.insert(label(obj));
            &&& (obj is Function)==function
            &&& !work.contains(obj) && !live.contains(label(obj))
            &&& arena_bound(nt,nf,next)
            &&& work_partition(nt,nf,next,work,final(tables)@,final(functions)@)
            &&& free_ok(nt,false,next,final(tables)@)
            &&& free_ok(nf,true,next,final(functions)@)
            &&& clean(m,false,final(tables)@) && clean(m,true,final(functions)@)
            &&& confined(m,false,nt) && confined(m,true,nf)
            &&& (match obj {
                Object::Table(id) => id<nt && vacant(m,false,id)
                    && nf==f && final(functions)@==old(functions)@
                    && pick(t,old(tables)@,id,nt,final(tables)@)
                    && !final(tables)@.contains(id),
                Object::Function(id) => id<nf && vacant(m,true,id)
                    && nt==t && final(tables)@==old(tables)@
                    && pick(f,old(functions)@,id,nf,final(functions)@)
                    && !final(functions)@.contains(id),
                Object::Thread(_) => false,
            })
        }),
    {
        let ghost a=tables@;
        let ghost b=functions@;
        let result=allocate_between_slices(t,f,tables,functions,function,Ghost(live),Ghost(work));
        proof {
            match result.0 {
                Object::Table(id) => {
                    picked_fresh(t,a,false,live,id,result.1,tables@);
                    clean_pick(m,false,t,a,id,result.1,tables@);
                }
                Object::Function(id) => {
                    picked_fresh(f,b,true,live,id,result.2,functions@);
                    clean_pick(m,true,f,b,id,result.2,functions@);
                }
                Object::Thread(_) => { assert(false); }
            }
        }
        result
    }

impl<C,S,F> Metadata<C,S,F> {
    fn detach(&mut self,obj:Object)
        requires valid_maps(old(self)),
        ensures
            valid_maps(final(self)),
            detached(old(self),final(self),obj),
    {
        broadcast use {group_hash_axioms,vstd::laws_eq::group_laws_eq};
        match obj {
            Object::Table(id) => {
                forget_template(&mut self.templates,id);
                self.metatables.remove(&id);
                self.users.forget(id);
                self.readers.remove(id);
            }
            Object::Function(id) => {
                self.callbacks.remove(&id);
                self.callback_slots.remove(&id);
                self.api_closures.remove(&id);
                self.threads.forget_wrapper(id);
                self.byte_functions.remove(&id);
                self.joined.remove(&id);
            }
            Object::Thread(_) => {}
        }
    }
}

// Free table slots project to length zero and free closures to None.
// A live table can also be empty, so the converse is not assumed.
spec fn reset_rows<V>(rows:Seq<V>,free:Seq<usize>,reset:V) -> bool {
    forall |i:int| 0<=i<free.len() ==> ({
        let id=#[trigger] free[i];
        id<rows.len() && rows[id as int]==reset
    })
}

proof fn reset_push<V>(rows:Seq<V>,free:Seq<usize>,reset:V,id:usize)
    requires reset_rows(rows,free,reset),id<rows.len(),
    ensures reset_rows(rows.update(id as int,reset),free.push(id),reset),
{
    let next=free.push(id);
    let after=rows.update(id as int,reset);
    assert forall |i:int| 0<=i<next.len() implies ({
        let k=#[trigger] next[i];
        k<after.len() && after[k as int]==reset
    }) by {
        if i<free.len() {
            assert(next[i]==free[i]);
            assert(rows[free[i] as int]==reset);
        } else {
            assert(next[i]==id);
        }
    }
}

spec fn other_rows<V>(before:Seq<V>,after:Seq<V>,id:usize) -> bool {
    forall |i:int| 0<=i<before.len() && i!=id ==> #[trigger] after[i]==before[i]
}

proof fn reset_after_pick<V>(limit:usize,prior:Seq<usize>,id:usize,next:usize,rest:Seq<usize>,
                              before:Seq<V>,after:Seq<V>,reset:V)
    requires
        pick(limit,prior,id,next,rest),!rest.contains(id),
        limit==before.len(),next==after.len(),
        reset_rows(before,prior,reset),other_rows(before,after,id),
    ensures reset_rows(after,rest,reset),
{
    assert forall |i:int| 0<=i<rest.len() implies ({
        let k=#[trigger] rest[i];
        k<after.len() && after[k as int]==reset
    }) by {
        assert(prior.len()>0);
        assert(rest[i]==prior[i]);
        assert(rest.contains(rest[i]));
        assert(rest[i]!=id);
        assert(before[prior[i] as int]==reset);
        assert(after[rest[i] as int]==before[rest[i] as int]);
    }
}

// The VM reuses an already empty table without writing it. A function
// overwrites the selected option even when the incoming closure is None.
fn allocate_payload<K,C,S,F>(m:&Metadata<C,S,F>,sizes:&mut Vec<usize>,
    closures:&mut Vec<Option<K>>,tables:&mut Vec<usize>,functions:&mut Vec<usize>,
    function:bool,closure:Option<K>,Ghost(live):Ghost<ISet<int>>,Ghost(work):Ghost<Seq<Object>>,
) -> (obj:Object)
    requires
        arena_bound(old(sizes).len(),old(closures).len(),live),
        work_partition(old(sizes).len(),old(closures).len(),live,work,
                       old(tables)@,old(functions)@),
        free_ok(old(sizes).len(),false,live,old(tables)@),
        free_ok(old(closures).len(),true,live,old(functions)@),
        function ==> old(functions).len()>0 || old(closures).len()<usize::MAX,
        !function ==> old(tables).len()>0 || old(sizes).len()<usize::MAX,
        clean(m,false,old(tables)@),clean(m,true,old(functions)@),
        confined(m,false,old(sizes).len()),confined(m,true,old(closures).len()),
        reset_rows(old(sizes)@,old(tables)@,0usize),
        reset_rows(old(closures)@,old(functions)@,None::<K>),
    ensures ({
        let next=live.insert(label(obj));
        let nt=final(sizes).len();
        let nf=final(closures).len();
        &&& (obj is Function)==function && !live.contains(label(obj)) && !work.contains(obj)
        &&& arena_bound(nt,nf,next)
        &&& work_partition(nt,nf,next,work,final(tables)@,final(functions)@)
        &&& free_ok(nt,false,next,final(tables)@) && free_ok(nf,true,next,final(functions)@)
        &&& clean(m,false,final(tables)@) && clean(m,true,final(functions)@)
        &&& confined(m,false,nt) && confined(m,true,nf)
        &&& reset_rows(final(sizes)@,final(tables)@,0usize)
        &&& reset_rows(final(closures)@,final(functions)@,None::<K>)
        &&& (match obj {
            Object::Table(id) => {
                &&& vacant(m,false,id) && id<nt && final(sizes)@[id as int]==0
                &&& final(closures)@==old(closures)@
                &&& other_rows(old(sizes)@,final(sizes)@,id)
                &&& pick(old(sizes).len(),old(tables)@,id,nt,final(tables)@)
            }
            Object::Function(id) => {
                &&& vacant(m,true,id) && id<nf && final(closures)@[id as int]==closure
                &&& final(sizes)@==old(sizes)@
                &&& other_rows(old(closures)@,final(closures)@,id)
                &&& pick(old(closures).len(),old(functions)@,id,nf,final(functions)@)
            }
            Object::Thread(_) => false,
        })
    }),
{
    let t=sizes.len();
    let f=closures.len();
    let (obj,nt,nf)=allocate_clean(m,t,f,tables,functions,function,Ghost(live),Ghost(work));
    match obj {
        Object::Table(id) => {
            if id==t {
                sizes.push(0);
            } else {
                assert(old(tables).len()>0);
                assert(old(tables)@[old(tables).len()-1]==id);
                assert(sizes@[id as int]==0);
            }
            proof {
                assert(sizes.len()==nt);
                assert(other_rows(old(sizes)@,sizes@,id));
                reset_after_pick(t,old(tables)@,id,nt,tables@,old(sizes)@,sizes@,0usize);
            }
        }
        Object::Function(id) => {
            if id==f {
                closures.push(closure);
            } else {
                assert(id<f);
                closures.set(id,closure);
            }
            proof {
                assert(closures.len()==nf);
                assert(other_rows(old(closures)@,closures@,id));
                reset_after_pick(f,old(functions)@,id,nf,functions@,
                                 old(closures)@,closures@,None::<K>);
            }
        }
        Object::Thread(_) => { assert(false); }
    }
    obj
}

// Mutable projection of the same release. Table payloads are represented
// by their live count. A closure is present or absent in its arena slot.
fn release_payload<K,C,S,F>(metadata:&mut Metadata<C,S,F>,
                      work:&mut Vec<Object>,tables:&mut Vec<usize>,functions:&mut Vec<usize>,
                      sizes:&mut Vec<usize>,closures:&mut Vec<Option<K>>,
                      credit:usize,Ghost(live):Ghost<ISet<int>>) -> (left:usize)
    requires
        credit>0, old(work).len()>0, valid_maps(old(metadata)),
        work_partition(old(sizes).len(),old(closures).len(),live,
                       old(work)@,old(tables)@,old(functions)@),
        free_ok(old(sizes).len(),false,live,old(tables)@),
        free_ok(old(closures).len(),true,live,old(functions)@),
    ensures
        valid_maps(final(metadata)),
        reset_rows(old(sizes)@,old(tables)@,0usize) ==>
            reset_rows(final(sizes)@,final(tables)@,0usize),
        reset_rows(old(closures)@,old(functions)@,None::<K>) ==>
            reset_rows(final(closures)@,final(functions)@,None::<K>),
        detached(old(metadata),final(metadata),old(work)@.last()),
        records(final(metadata),live)==records(old(metadata),live),
        final(sizes).len()==old(sizes).len(), final(closures).len()==old(closures).len(),
        confined(old(metadata),false,old(sizes).len()) ==>
            confined(final(metadata),false,final(sizes).len()),
        confined(old(metadata),true,old(closures).len()) ==>
            confined(final(metadata),true,final(closures).len()),
        clean(old(metadata),false,old(tables)@) ==> clean(final(metadata),false,final(tables)@),
        clean(old(metadata),true,old(functions)@) ==> clean(final(metadata),true,final(functions)@),
        final(work)@==old(work)@.drop_last(),
        final(tables)@==release(old(tables)@,false,old(work)@.last()),
        final(functions)@==release(old(functions)@,true,old(work)@.last()),
        work_partition(final(sizes).len(),final(closures).len(),live,
                       final(work)@,final(tables)@,final(functions)@),
        free_ok(final(sizes).len(),false,live,final(tables)@),
        free_ok(final(closures).len(),true,live,final(functions)@),
        !live.contains(label(old(work)@.last())),
        super::valid(old(sizes).len(),old(closures).len(),old(work)@.last()),
        match old(work)@.last() {
            Object::Table(id) => final(sizes)@==old(sizes)@.update(id as int,0)
                && final(closures)@==old(closures)@,
            Object::Function(id) => final(closures)@==old(closures)@.update(id as int,None)
                && final(sizes)@==old(sizes)@,
            Object::Thread(_) => false,
        },
        sweep_cut(old(work)@,final(work)@,old(sizes)@,credit,left),
        sweep_cost(final(work)@,final(sizes)@)==sweep_cost(final(work)@,old(sizes)@),
{
    let ghost before=work@;
    let ghost original=sizes@;
    proof {
        release_step(sizes.len(),closures.len(),live,before,tables@,functions@);
        assert(before.take(before.len() as int) =~= before);
        assert(sweep_cut(before,before,original,credit,credit));
    }
    let obj=work.pop().unwrap();
    let mut remaining=credit-1;
    match obj {
        Object::Table(id) => {
            remaining=remaining.saturating_sub(sizes[id]);
            sizes.set(id,0);
            metadata.detach(obj);
            tables.push(id);
            proof {
                clear_off_stack(work@,original,id);
                if reset_rows(original,old(tables)@,0usize) {
                    reset_push(original,old(tables)@,0usize,id);
                }
            }
        }
        Object::Function(id) => {
            proof {
                if reset_rows(closures@,functions@,None::<K>) {
                    reset_push(closures@,functions@,None::<K>,id);
                }
            }
            closures.set(id,None);
            metadata.detach(obj);
            functions.push(id);
        }
        Object::Thread(_) => {}
    }
    proof {
        sweep_debit(before,before,original,credit,credit,remaining);
        preserve_records(old(metadata),metadata,live,obj);
        if confined(old(metadata),false,old(sizes).len()) {
            detached_domain(old(metadata),metadata,obj,false,old(sizes).len());
        }
        if confined(old(metadata),true,old(closures).len()) {
            detached_domain(old(metadata),metadata,obj,true,old(closures).len());
        }
        if clean(old(metadata),false,old(tables)@) {
            clean_release(old(metadata),metadata,obj,false,old(tables)@);
        }
        if clean(old(metadata),true,old(functions)@) {
            clean_release(old(metadata),metadata,obj,true,old(functions)@);
        }
    }
    remaining
}


// A row is the live-count projection of one table or the complete
// option-valued payload of one closure. A step may affect only a dead row.
spec fn keeps<V>(before:Seq<V>,after:Seq<V>,live:ISet<int>,functions:bool) -> bool {
    &&& after.len()==before.len()
    &&& forall |i:int| 0<=i<after.len() && live.contains(label(
        if functions {Object::Function(i as usize)} else {Object::Table(i as usize)}))
        ==> #[trigger] after[i]==before[i]
}

proof fn keeps_update<V>(initial:Seq<V>,before:Seq<V>,live:ISet<int>,functions:bool,
                         id:usize,value:V)
    requires keeps(initial,before,live,functions), id<before.len(),
        !live.contains(label(if functions {Object::Function(id)} else {Object::Table(id)})),
    ensures keeps(initial,before.update(id as int,value),live,functions),
{
    let after=before.update(id as int,value);
    assert forall |i:int| 0<=i<after.len() && live.contains(label(
        if functions {Object::Function(i as usize)} else {Object::Table(i as usize)}))
        implies #[trigger] after[i]==initial[i] by {
        assert(i!=id);
        assert(before[i]==initial[i]);
    }
}

// The initial cost is frozen before any table is cleared. The current
// cost uses the updated rows, so a reset cannot refund charged work.
spec fn accounted(total:int,current:int,budget:usize,left:usize) -> bool {
    let spent=total-current;
    &&& spent>=0
    &&& left==(if spent<budget { budget-spent } else { 0int })
}

proof fn debit_chain(total:int,before:Seq<Object>,sizes:Seq<usize>,after:Seq<Object>,
                     now:Seq<usize>,budget:usize,credit:usize,left:usize)
    requires
        credit>0,accounted(total,sweep_cost(before,sizes),budget,credit),
        sweep_cut(before,after,sizes,credit,left),
        sweep_cost(after,now)==sweep_cost(after,sizes),
    ensures accounted(total,sweep_cost(after,now),budget,left),
{}

// Also handles the outstanding sweep at collect_live entry. This loop
// can stop at zero credit, without requiring an aggregate size bound.
fn payload_slice<K,C,S,F>(
    m:&mut Metadata<C,S,F>,sizes:&mut Vec<usize>,closures:&mut Vec<Option<K>>,
    tables:&mut Vec<usize>,functions:&mut Vec<usize>,work:&mut Vec<Object>,
    budget:usize,Ghost(live):Ghost<ISet<int>>,
) -> (left:usize)
    requires
        valid_maps(old(m)),
        clean(old(m),false,old(tables)@),clean(old(m),true,old(functions)@),
        confined(old(m),false,old(sizes).len()),confined(old(m),true,old(closures).len()),
        arena_bound(old(sizes).len(),old(closures).len(),live),
        free_ok(old(sizes).len(),false,live,old(tables)@),
        free_ok(old(closures).len(),true,live,old(functions)@),
        work_partition(old(sizes).len(),old(closures).len(),live,
                       old(work)@,old(tables)@,old(functions)@),
    ensures
        valid_maps(final(m)),records(final(m),live)==records(old(m),live),
        reset_rows(old(sizes)@,old(tables)@,0usize) ==>
            reset_rows(final(sizes)@,final(tables)@,0usize),
        reset_rows(old(closures)@,old(functions)@,None::<K>) ==>
            reset_rows(final(closures)@,final(functions)@,None::<K>),
        clean(final(m),false,final(tables)@),clean(final(m),true,final(functions)@),
        confined(final(m),false,final(sizes).len()),confined(final(m),true,final(closures).len()),
        keeps(old(sizes)@,final(sizes)@,live,false),
        keeps(old(closures)@,final(closures)@,live,true),
        arena_bound(final(sizes).len(),final(closures).len(),live),
        free_ok(final(sizes).len(),false,live,final(tables)@),
        free_ok(final(closures).len(),true,live,final(functions)@),
        work_partition(final(sizes).len(),final(closures).len(),live,
                       final(work)@,final(tables)@,final(functions)@),
        final(work).len()<=old(work).len(),
        final(work)@==old(work)@.take(final(work).len() as int),
        accounted(sweep_cost(old(work)@,old(sizes)@),sweep_cost(final(work)@,final(sizes)@),budget,left),
        left==0 || final(work).len()==0,
        budget>0 && old(work).len()>0 ==> final(work).len()<old(work).len(),
        sweep_cost(old(work)@,old(sizes)@)<=budget ==> final(work).len()==0,
        final(work).len()==0 ==> reclaimed(final(sizes).len(),final(closures).len(),live,
                                          final(tables)@,final(functions)@),
{
    let t=sizes.len();
    let f=closures.len();
    let ghost total=sweep_cost(work@,sizes@);
    let mut remaining=budget;
    assert(work@.take(work.len() as int) =~= work@);
    while remaining!=0 && work.len()>0
        invariant
            t==sizes.len(),f==closures.len(),valid_maps(m),
            records(m,live)==records(old(m),live),
            reset_rows(old(sizes)@,old(tables)@,0usize) ==> reset_rows(sizes@,tables@,0usize),
            reset_rows(old(closures)@,old(functions)@,None::<K>) ==>
                reset_rows(closures@,functions@,None::<K>),
            keeps(old(sizes)@,sizes@,live,false),keeps(old(closures)@,closures@,live,true),
            clean(m,false,tables@),clean(m,true,functions@),
            confined(m,false,t),confined(m,true,f),
            arena_bound(t,f,live),
            free_ok(t,false,live,tables@),free_ok(f,true,live,functions@),
            work_partition(t,f,live,work@,tables@,functions@),
            work.len()<=old(work).len(),
            work.len()==old(work).len() ==> remaining==budget,
            work@==old(work)@.take(work.len() as int),
            accounted(total,sweep_cost(work@,sizes@),budget,remaining),
        decreases work.len(),
    {
        let ghost pending=work@;
        let ghost lengths=sizes@;
        let ghost slots=closures@;
        let ghost credit=remaining;
        remaining=release_payload(m,work,tables,functions,sizes,closures,remaining,Ghost(live));
        proof {
            debit_chain(total,pending,lengths,work@,sizes@,budget,credit,remaining);
            assert(work@ =~= old(work)@.take(work.len() as int));
            match pending.last() {
                Object::Table(id) => {
                    keeps_update(old(sizes)@,lengths,live,false,id,0usize);
                }
                Object::Function(id) => {
                    keeps_update(old(closures)@,slots,live,true,id,None::<K>);
                }
                Object::Thread(_) => { assert(false); }
            }
        }
    }
    proof {
        cost_lower_bound(work@,sizes@);
        if work.len()==0 {
            empty_work(t,f,live,work@,tables@,functions@);
        }
    }
    remaining
}

// The concluding collect_live sweep. Inputs are the post-mark snapshots
// with no intervening finalizer edits. The aggregate bound is sufficient
// even if every slot is a victim.
fn full_after_drain<K,C,S,F>(
    m:&mut Metadata<C,S,F>,sizes:&mut Vec<usize>,closures:&mut Vec<Option<K>>,
    tables:&mut Vec<usize>,functions:&mut Vec<usize>,marks:&[Object],
    Ghost(arena):Ghost<Seq<Object>>,Ghost(seen):Ghost<Set<Object>>,Ghost(live):Ghost<ISet<int>>,
)
    requires
        valid_maps(old(m)),
        clean(old(m),false,old(tables)@),clean(old(m),true,old(functions)@),
        confined(old(m),false,old(sizes).len()),confined(old(m),true,old(closures).len()),
        old(sizes).len()+old(closures).len()<=usize::MAX,
        old(tables).len()+old(functions).len()<=usize::MAX,
        arena_cost(old(sizes)@,(old(sizes).len()+old(closures).len()) as nat)<=usize::MAX,
        in_range(old(sizes).len(),old(closures).len(),arena),live.subset_of(mark_ids(arena)),
        gc_graph::marked_exact(object_code(),seen,live),
        forall |o:Object| #[trigger] marks@.contains(o)==seen.contains(o),
        free_ok(old(sizes).len(),false,mark_ids(arena),old(tables)@),
        free_ok(old(closures).len(),true,mark_ids(arena),old(functions)@),
    ensures
        valid_maps(final(m)),records(final(m),live)==records(old(m),live),
        reset_rows(old(sizes)@,old(tables)@,0usize) ==>
            reset_rows(final(sizes)@,final(tables)@,0usize),
        reset_rows(old(closures)@,old(functions)@,None::<K>) ==>
            reset_rows(final(closures)@,final(functions)@,None::<K>),
        clean(final(m),false,final(tables)@),clean(final(m),true,final(functions)@),
        confined(final(m),false,final(sizes).len()),confined(final(m),true,final(closures).len()),
        keeps(old(sizes)@,final(sizes)@,live,false),
        keeps(old(closures)@,final(closures)@,live,true),
        arena_bound(final(sizes).len(),final(closures).len(),live),
        free_ok(final(sizes).len(),false,live,final(tables)@),
        free_ok(final(closures).len(),true,live,final(functions)@),
        reclaimed(final(sizes).len(),final(closures).len(),live,final(tables)@,final(functions)@),
        work_partition(final(sizes).len(),final(closures).len(),live,
                       Seq::<Object>::empty(),final(tables)@,final(functions)@),
{
    let t=sizes.len();
    let f=closures.len();
    proof {
        bounded_marks(t,f,arena,live,seen,marks@);
        narrow_free(t,false,tables@,mark_ids(arena),live);
        narrow_free(f,true,functions@,mark_ids(arena),live);
        assert forall |i:int| 0<=i<tables.len() implies #[trigger] tables@[i]<t by {}
        assert forall |i:int| 0<=i<functions.len() implies #[trigger] functions@[i]<f by {}
    }
    let mut work=sweep_from_mark(t,f,tables.as_slice(),functions.as_slice(),marks,
                                 Ghost(seen),Ghost(live));
    assert(sweep_cost(work@,sizes@)<=arena_cost(sizes@,(t+f) as nat));
    let _=payload_slice(m,sizes,closures,tables,functions,&mut work,usize::MAX,Ghost(live));
    assert(work@ =~= Seq::<Object>::empty());
}

// Growth may increase one arena length. The survivor guarantee still
// covers every row that was live in the original mark snapshot.
spec fn frame_rows<V>(before:Seq<V>,after:Seq<V>,live:ISet<int>,functions:bool) -> bool {
    &&& before.len()<=after.len()
    &&& forall |i:int| 0<=i<before.len() && live.contains(label(arena_id(functions,i as usize)))
        ==> #[trigger] after[i]==before[i]
}

proof fn compose_rows<V>(before:Seq<V>,cleared:Seq<V>,after:Seq<V>,
                         live:ISet<int>,functions:bool,id:usize)
    requires
        keeps(before,cleared,live,functions),cleared.len()<=after.len(),
        after==cleared || (other_rows(cleared,after,id)
            && !live.contains(label(arena_id(functions,id)))),
    ensures frame_rows(before,after,live,functions),
{
    assert forall |i:int| 0<=i<before.len() && live.contains(label(arena_id(functions,i as usize)))
        implies #[trigger] after[i]==before[i] by {
        assert(cleared[i]==before[i]);
        if after!=cleared { assert(i!=id); }
        assert(after[i]==cleared[i]);
    }
}

// No mutation between completing the sweep and the next allocation.
// The returned identity is new relative to the old live set, even if
// its underlying index was just reclaimed by this very sweep.
fn collect_and_allocate<K,C,S,F>(
    m:&mut Metadata<C,S,F>,sizes:&mut Vec<usize>,closures:&mut Vec<Option<K>>,
    tables:&mut Vec<usize>,functions:&mut Vec<usize>,marks:&[Object],
    function:bool,closure:Option<K>,
    Ghost(arena):Ghost<Seq<Object>>,Ghost(seen):Ghost<Set<Object>>,Ghost(graph):Ghost<gc_graph::Heap>,
) -> (obj:Object)
    requires
        valid_maps(old(m)),
        clean(old(m),false,old(tables)@),clean(old(m),true,old(functions)@),
        confined(old(m),false,old(sizes).len()),confined(old(m),true,old(closures).len()),
        old(sizes).len()+old(closures).len()<=usize::MAX,
        old(tables).len()+old(functions).len()<=usize::MAX,
        arena_cost(old(sizes)@,(old(sizes).len()+old(closures).len()) as nat)<=usize::MAX,
        in_range(old(sizes).len(),old(closures).len(),arena),
        gc_graph::completed(graph,mark_ids(arena),object_code(),seen),
        forall |o:Object| #[trigger] marks@.contains(o)==seen.contains(o),
        free_ok(old(sizes).len(),false,mark_ids(arena),old(tables)@),
        free_ok(old(closures).len(),true,mark_ids(arena),old(functions)@),
        reset_rows(old(sizes)@,old(tables)@,0usize),
        reset_rows(old(closures)@,old(functions)@,None::<K>),
        function ==> old(closures).len()<usize::MAX,
        !function ==> old(sizes).len()<usize::MAX,
    ensures
        valid_maps(final(m)),records(final(m),gc_graph::reachable(graph))==records(old(m),gc_graph::reachable(graph)),
        frame_rows(old(sizes)@,final(sizes)@,gc_graph::reachable(graph),false),
        frame_rows(old(closures)@,final(closures)@,gc_graph::reachable(graph),true),
        clean(final(m),false,final(tables)@),clean(final(m),true,final(functions)@),
        confined(final(m),false,final(sizes).len()),confined(final(m),true,final(closures).len()),
        reset_rows(final(sizes)@,final(tables)@,0usize),
        reset_rows(final(closures)@,final(functions)@,None::<K>),
        (obj is Function)==function,!gc_graph::reachable(graph).contains(label(obj)),
        gc_graph::isolated(graph,label(obj)),
        ({
            let next=gc_graph::reachable(graph).insert(label(obj));
            let nt=final(sizes).len();
            let nf=final(closures).len();
            &&& arena_bound(nt,nf,next)
            &&& reclaimed(nt,nf,next,final(tables)@,final(functions)@)
            &&& free_ok(nt,false,next,final(tables)@)
            &&& free_ok(nf,true,next,final(functions)@)
            &&& (match obj {
                Object::Table(id) => vacant(final(m),false,id) && id<nt && final(sizes)@[id as int]==0,
                Object::Function(id) => vacant(final(m),true,id) && id<nf && final(closures)@[id as int]==closure,
                Object::Thread(_) => false,
            })
        }),
{
    let ghost live=gc_graph::reachable(graph);
    full_after_drain(m,sizes,closures,tables,functions,marks,Ghost(arena),Ghost(seen),Ghost(live));
    let ghost cleared=sizes@;
    let ghost slots=closures@;
    let obj=allocate_payload(m,sizes,closures,tables,functions,function,closure,
                             Ghost(live),Ghost(Seq::<Object>::empty()));
    proof {
        gc_graph::separate(graph,label(obj));
        empty_work(sizes.len(),closures.len(),live.insert(label(obj)),Seq::<Object>::empty(),
                   tables@,functions@);
        let id=match obj {
            Object::Table(k) => k,
            Object::Function(k) => k,
            Object::Thread(_) => { assert(false); 0usize }
        };
        compose_rows(old(sizes)@,cleared,sizes@,live,false,id);
        compose_rows(old(closures)@,slots,closures@,live,true,id);
    }
    obj
}
}
}
}
