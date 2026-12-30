//! GC edge admission and translation to the dense candidate bitmap.
//! The collector must supply valid arena indices and a representable size.
use vstd::prelude::*;

mod bitmap {
use super::*;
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
    ensures match out {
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
    ensures valid(tables,functions,out), encode(tables,out)==Some(i),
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

spec fn appears(s:Seq<u8>, i:int, needle:u8) -> bool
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
}
}
