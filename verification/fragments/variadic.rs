//! Fixed-result operations over the positional or packed argument store.
//! A token names the single-byte "n" key for either representation.
use crate::{Value,Instruction,tag,a_of,b_of,c_of};
use super::{Address, Entry, Layout, lookup, raw};
use vstd::prelude::*;

verus! {
pub(super) open spec fn supported(w:u32) -> bool {
    tag(w) == 80 || tag(w) == 81 || tag(w) == 83
}

pub(super) closed spec fn packed(l:&Layout, log:Seq<Entry>, table:Value) -> Option<Seq<Value>> {
    if let Value::Table(id) = table {
        match raw(log, Address { table:id, key:Value::Text(l.n_token,1) }) {
            Value::Int(n) if 0 <= n <= 1073741823 =>
                Some(Seq::new(n as nat, |i:int| raw(log, Address { table:id, key:Value::Int((i+1) as i64) }))),
            _ => None,
        }
    } else { None }
}

pub(super) proof fn packed_receiver(l:&Layout,log:Seq<Entry>,value:Value)
    requires packed(l,log,value).is_some(),
    ensures value is Table,
{ reveal(packed); }

pub(super) proof fn packed_count(l:&Layout,log:Seq<Entry>,id:usize)
    ensures match raw(log,Address {table:id,key:Value::Text(l.n_token,1)}) {
        Value::Int(n) if 0<=n<=1073741823 => packed(l,log,Value::Table(id)).is_some()
            && packed(l,log,Value::Table(id)).unwrap().len()==n,
        _ => packed(l,log,Value::Table(id)).is_none(),
    },
{ reveal(packed); }

pub(super) proof fn packed_sequence(l:&Layout,log:Seq<Entry>,id:usize,values:Seq<Value>)
    requires values.len()<=1073741823,
        raw(log,Address {table:id,key:Value::Text(l.n_token,1)})==Value::Int(values.len() as i64),
        forall |i:int| 0<=i<values.len() ==>
            #[trigger] raw(log,Address {table:id,key:Value::Int((i+1) as i64)})==values[i],
    ensures packed(l,log,Value::Table(id))==Some(values),
{
    reveal(packed);
    let seq_values=Seq::new(values.len(),|i:int| raw(log,Address {table:id,key:Value::Int((i+1) as i64)}));
    assert(seq_values =~= values);
}

pub(super) open spec fn bulk(l:&Layout, cells:Seq<Value>, log:Seq<Entry>, w:u32) -> Option<Seq<Value>> {
    if w & 32768u32 == 0 {
        if l.hidden && l.args.len() <= i64::MAX { Some(l.args@) } else { None }
    } else if !l.hidden && b_of(w) == l.fixed { packed(l,log,cells[b_of(w)]) }
    else { None }
}

pub(super) open spec fn valid(l:&Layout, cells:Seq<Value>, log:Seq<Entry>, w:u32, pc:int, code:Seq<u32>) -> bool {
    let n = l.regs.len();
    let a = a_of(w);
    let c = c_of(w);
    &&& l.fixed < n <= cells.len()
    &&& code.len() > 0 && tag(code[0]) == 83
    &&& match tag(w) {
        80 => pc > 0 && 0 < c && a+c-1 <= n && bulk(l,cells,log,w).is_some(),
        81 => l.hidden && l.args.len() <= i64::MAX && pc > 0 && a < n && b_of(w) == l.fixed && c < n,
        83 => l.hidden && l.args.len() <= i64::MAX && pc == 0,
        _ => false,
    }
}

pub(super) closed spec fn indexed(l:&Layout,key:Value) -> Value {
    match super::table_key(key) {
        Some(Value::Int(k)) => if 1 <= k <= l.args.len() { l.args@[k-1] } else { Value::Nil },
        Some(Value::Text(id,1)) if id == l.n_token => Value::Int(l.args.len() as i64),
        _ => Value::Nil,
    }
}

pub(super) proof fn indexed_value_meaning(l:&Layout,key:Value)
    ensures indexed(l,key)==match super::table_key(key) {
        Some(Value::Int(k)) => if 1<=k<=l.args.len() { l.args@[k-1] } else { Value::Nil },
        Some(Value::Text(id,1)) if id==l.n_token => Value::Int(l.args.len() as i64),
        _ => Value::Nil,
    },
{ reveal(indexed); }

pub(super) proof fn normalized_numeric_index(l:&Layout,key:Value,k:i64)
    requires super::table_key(key)==Some(Value::Int(k)), 1<=k<=l.args.len(),
    ensures indexed(l,key)==l.args@[k-1],
{}

pub(super) open spec fn padded(args:Seq<Value>,i:int) -> Value {
    if 0 <= i < args.len() { args[i] } else { Value::Nil }
}

pub(super) closed spec fn writes(l:&Layout, cells:Seq<Value>, log:Seq<Entry>, w:u32) -> Seq<Value> {
    let a = a_of(w);
    let c = c_of(w);
    match tag(w) {
        80 => Seq::new(cells.len(), |i:int| if a <= i < a+c-1 {
            padded(bulk(l,cells,log,w).unwrap(),i-a)
        } else { cells[i] }),
        81 => cells.update(a,indexed(l,cells[c])),
        _ => cells,
    }
}

pub(super) proof fn one_value(l:&Layout, cells:Seq<Value>, log:Seq<Entry>, w:u32, args:Seq<Value>)
    requires tag(w) == 80, c_of(w) == 2, a_of(w) < cells.len(), bulk(l,cells,log,w) == Some(args),
    ensures writes(l,cells,log,w) == cells.update(a_of(w),padded(args,0)),
{
    assert(writes(l,cells,log,w) =~= cells.update(a_of(w),padded(args,0)));
}

pub(super) proof fn fixed_window(l:&Layout, cells:Seq<Value>, log:Seq<Entry>, w:u32, args:Seq<Value>)
    requires tag(w) == 80, 0 < c_of(w), bulk(l,cells,log,w) == Some(args),
    ensures writes(l,cells,log,w).len() == cells.len(),
        forall |i:int| 0 <= i < cells.len() ==> #[trigger] writes(l,cells,log,w)[i]
            == if a_of(w) <= i < a_of(w)+c_of(w)-1 { padded(args,i-a_of(w)) } else { cells[i] },
{
}

pub(super) proof fn indexed_value(l:&Layout, cells:Seq<Value>, log:Seq<Entry>, w:u32)
    requires tag(w) == 81,
    ensures writes(l,cells,log,w) == cells.update(a_of(w),indexed(l,cells[c_of(w)])),
{
}

pub(super) proof fn retargets_index(l:&Layout,cells:Seq<Value>,log:Seq<Entry>,w:u32,v:u32)
    requires tag(w)==81, tag(v)==81, c_of(v)==c_of(w), a_of(w)<cells.len(),
    ensures writes(l,cells,log,v)==cells.update(a_of(v),writes(l,cells,log,w)[a_of(w)]),
{
}

pub(super) proof fn prep_keeps_cells(l:&Layout,cells:Seq<Value>,log:Seq<Entry>,w:u32)
    requires tag(w)==83,
    ensures writes(l,cells,log,w)==cells,
{
}

fn read(l:&Layout,key:Value) -> (out:Value)
    requires l.args.len() <= i64::MAX,
    ensures out == indexed(l,key),
{
    match super::normalize_key(key) {
        Some(Value::Int(k)) => {
            if k < 1 { return Value::Nil; }
            if let Ok(i) = usize::try_from(k-1) {
                if i < l.args.len() { return l.args[i]; }
            }
            Value::Nil
        }
        Some(Value::Text(id,1)) if id == l.n_token => Value::Int(l.args.len() as i64),
        _ => Value::Nil,
    }
}

pub(super) fn step(l:&Layout, cells:&mut Vec<Value>, log:&Vec<Entry>, w:u32, pc:usize, code:&Vec<u32>)
    requires valid(l,old(cells)@,log@,w,pc as int,code@),
    ensures
        final(cells).len() == old(cells).len(),
        final(cells)@ == writes(l,old(cells)@,log@,w),
{
    let ins = Instruction(w);
    let a = ins.a();
    let c = ins.c();
    match w & 127 {
        80 => {
            let ghost args = bulk(l,cells@,log@,w).unwrap();
            let packed = w & 32768u32 != 0;
            let (id, n) = if packed {
                let Value::Table(id) = cells[ins.b()] else { proof { assert(false); } return; };
                let Value::Int(n) = lookup(log, Address { table:id, key:Value::Text(l.n_token,1) }) else {
                    proof { assert(false); } return;
                };
                assert(0 <= n <= 1073741823 && args.len() == n);
                assert forall |j:int| 0 <= j < n implies #[trigger] args[j] == raw(log@,
                    Address { table:id, key:Value::Int((j+1) as i64) }) by {};
                (id, n as usize)
            } else { (0, l.args.len()) };
            let mut i = 0;
            while i < c-1
                invariant
                    0 < c, i <= c-1, a+c-1 <= cells.len(), cells.len() == old(cells).len(),
                    n == args.len(), !packed ==> args == l.args@,
                    packed ==> (forall |j:int| 0 <= j < n ==> #[trigger] args[j]
                        == raw(log@,Address { table:id, key:Value::Int((j+1) as i64) })),
                    forall |j:int| 0 <= j < cells.len() ==> #[trigger] cells@[j]
                        == if a <= j < a+i { padded(args,j-a) } else { old(cells)@[j] },
                decreases c-1-i,
            {
                let v = if i >= n { Value::Nil }
                    else if packed { lookup(log, Address { table:id, key:Value::Int((i+1) as i64) }) }
                    else { l.args[i] };
                assert(v == padded(args, i as int));
                cells.set(a+i,v);
                i += 1;
            }
            assert(cells@ =~= writes(l,old(cells)@,log@,w));
        }
        81 => {
            let v = read(l,cells[c]);
            cells.set(a,v);
        }
        _ => {}
    }
}
}
