//! Fixed-result operations over the hidden argument vector. A token
//! identifies the single-byte "n" key used to query the argument count.
use crate::{Value,Instruction,tag,a_of,b_of,c_of};
use super::Layout;
use vstd::prelude::*;

verus! {
pub(super) open spec fn supported(w:u32) -> bool {
    tag(w) == 80 || tag(w) == 81 || tag(w) == 83
}

pub(super) open spec fn valid(l:&Layout, cells:Seq<Value>, w:u32, pc:int, code:Seq<u32>) -> bool {
    let n = l.regs.len();
    let a = a_of(w);
    let c = c_of(w);
    &&& l.hidden && l.fixed < n <= cells.len()
    &&& l.args.len() <= i64::MAX
    &&& code.len() > 0 && tag(code[0]) == 83
    &&& match tag(w) {
        80 => pc > 0 && w & (1u32 << 15) == 0 && 0 < c && a+c-1 <= n,
        81 => pc > 0 && a < n && b_of(w) == l.fixed && c < n
            && (cells[c] is Int || cells[c] is Text),
        83 => pc == 0,
        _ => false,
    }
}

pub(super) closed spec fn indexed(l:&Layout,key:Value) -> Value {
    match key {
        Value::Int(k) if 1 <= k <= l.args.len() => l.args@[k-1],
        Value::Text(id,1) if id == l.n_token => Value::Int(l.args.len() as i64),
        _ => Value::Nil,
    }
}

pub(super) open spec fn padded(args:Seq<Value>,i:int) -> Value {
    if 0 <= i < args.len() { args[i] } else { Value::Nil }
}

pub(super) closed spec fn writes(l:&Layout, cells:Seq<Value>, w:u32) -> Seq<Value> {
    let a = a_of(w);
    let c = c_of(w);
    match tag(w) {
        80 => Seq::new(cells.len(), |i:int| if a <= i < a+c-1 {
            padded(l.args@,i-a)
        } else { cells[i] }),
        81 => cells.update(a,indexed(l,cells[c])),
        _ => cells,
    }
}

pub(super) proof fn one_value(l:&Layout, cells:Seq<Value>, w:u32)
    requires tag(w) == 80, c_of(w) == 2, a_of(w) < cells.len(),
    ensures writes(l,cells,w) == cells.update(a_of(w),padded(l.args@,0)),
{
    assert(writes(l,cells,w) =~= cells.update(a_of(w),padded(l.args@,0)));
}

pub(super) proof fn indexed_value(l:&Layout, cells:Seq<Value>, w:u32)
    requires tag(w) == 81,
    ensures writes(l,cells,w) == cells.update(a_of(w),indexed(l,cells[c_of(w)])),
{
}

fn read(l:&Layout,key:Value) -> (out:Value)
    requires l.args.len() <= i64::MAX, key is Int || key is Text,
    ensures out == indexed(l,key),
{
    match key {
        Value::Int(k) if k >= 1 => {
            if let Ok(i) = usize::try_from(k-1) {
                if i < l.args.len() { return l.args[i]; }
            }
            Value::Nil
        }
        Value::Text(id,1) if id == l.n_token => Value::Int(l.args.len() as i64),
        _ => Value::Nil,
    }
}

pub(super) fn step(l:&Layout, cells:&mut Vec<Value>, w:u32, pc:usize, code:&Vec<u32>)
    requires valid(l,old(cells)@,w,pc as int,code@),
    ensures
        final(cells).len() == old(cells).len(),
        final(cells)@ == writes(l,old(cells)@,w),
{
    let ins = Instruction(w);
    let a = ins.a();
    let c = ins.c();
    match w & 127 {
        80 => {
            let mut i = 0;
            while i < c-1
                invariant
                    0 < c, i <= c-1, a+c-1 <= cells.len(),
                    cells.len() == old(cells).len(),
                    forall |j:int| 0 <= j < cells.len() ==> #[trigger] cells@[j]
                        == if a <= j < a+i { padded(l.args@,j-a) } else { old(cells)@[j] },
                decreases c-1-i,
            {
                let v = if i < l.args.len() { l.args[i] } else { Value::Nil };
                cells.set(a+i,v);
                i += 1;
            }
            assert(cells@ =~= writes(l,old(cells)@,w));
        }
        81 => {
            let v = read(l,cells[c]);
            cells.set(a,v);
        }
        _ => {}
    }
}
}
