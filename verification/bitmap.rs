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
}
}
