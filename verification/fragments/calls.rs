//! Fixed activations over pure scalar callee bodies. Opaque tokens index
//! resolved nonvariadic functions. A budget witnesses a finite path to a
//! return instruction and does not stand in for the results of the path.
use vstd::prelude::*;
use crate::{Frame, Instruction, Value, a_of, b_of, c_of, tag, fixed_return};
use super::Layout;

verus! {
spec fn returned(regs:Seq<Value>, ret:u32) -> Seq<Value> {
    let n = match tag(ret) {
        70 => b_of(ret)-1,
        72 => 1int,
        _ => 0int,
    };
    regs.subrange(a_of(ret),a_of(ret)+n)
}

// RETURN0 does not read A, even when A is outside the register file.
spec fn values(regs:Seq<Value>, ret:u32) -> Seq<Value> {
    if tag(ret)==71 { Seq::empty() } else { returned(regs,ret) }
}

fn collect(regs:&Vec<Value>, word:u32) -> (v:Vec<Value>)
    requires fixed_return(word,regs.len() as int),
    ensures v@ == values(regs@,word),
{
    let mut results = Vec::new();
    if word & 127 == 71 { return results; }
    let a = Instruction(word).a();
    let n = if word & 127 == 72 { 1usize } else { Instruction(word).b()-1 };
    let mut i = 0usize;
    while i < n
        invariant
            a+n <= regs.len(), i <= n, results.len()==i,
            forall |j:int| 0<=j<i ==> #[trigger] results@[j]==regs@[a+j],
        decreases n-i,
    {
        results.push(regs[a+i]);
        i += 1;
    }
    assert(results@ =~= values(regs@,word));
    results
}

spec fn param(cells:Seq<Value>, w:u32, arity:int, i:int) -> Value {
    let a=a_of(w);
    if i >= arity { Value::Nil }
    else if tag(w)==76 {
        if i==0 { cells[a+1] } else if i==1 { cells[a+3] } else { Value::Nil }
    } else if i+1 < b_of(w) { cells[a+1+i] }
    else { Value::Nil }
}

spec fn params(cells:Seq<Value>, w:u32, arity:int, size:nat) -> Seq<Value> {
    Seq::new(size, |i:int| param(cells,w,arity,i))
}

spec fn valid_args(cells:Seq<Value>, w:u32, n:int) -> bool {
    &&& n<=cells.len()
    &&& a_of(w)<n
    &&& if tag(w)==76 { a_of(w)+3<n }
        else { (tag(w)==68 || tag(w)==69) && b_of(w)>0 && a_of(w)+b_of(w)<=n }
}

fn prepare(cells:&Vec<Value>, w:u32, arity:usize, size:usize) -> (out:Vec<Value>)
    requires valid_args(cells@,w,cells.len() as int),
    ensures out@ == params(cells@,w,arity as int,size as nat),
{
    let ins = Instruction(w);
    let a=ins.a();
    let b=ins.b();
    let mut out=Vec::new();
    let mut i=0usize;
    while i<size
        invariant
            i<=size, out.len()==i,
            a==a_of(w), b==b_of(w),
            valid_args(cells@,w,cells.len() as int),
            forall |j:int| 0<=j<i ==> #[trigger] out@[j]==param(cells@,w,arity as int,j),
        decreases size-i,
    {
        let v=if i>=arity { Value::Nil }
            else if w & 127 == 76 {
                if i==0 { cells[a+1] } else if i==1 { cells[a+3] } else { Value::Nil }
            } else if i+1<b { cells[a+1+i] }
            else { Value::Nil };
        out.push(v);
        i+=1;
    }
    assert(out@ =~= params(cells@,w,arity as int,size as nat));
    out
}

fn copy<T:Copy>(input:&Vec<T>) -> (out:Vec<T>)
    ensures out@ == input@,
{
    let mut out=Vec::new();
    let mut i=0usize;
    while i<input.len()
        invariant
            i<=input.len(), out.len()==i,
            forall |j:int| 0<=j<i ==> #[trigger] out@[j]==input@[j],
        decreases input.len()-i,
    {
        out.push(input[i]);
        i+=1;
    }
    assert(out@ =~= input@);
    out
}

spec fn token(cells:Seq<Value>, w:u32) -> int {
    match cells[a_of(w)] {
        Value::Closure(_,p) => p as int,
        Value::Opaque(t) => t as int,
        _ => -1,
    }
}

spec fn run(l:&Layout, cells:Seq<Value>, w:u32) -> Option<(Seq<Value>,int)> {
    let id=token(cells,w);
    let body=l.bodies@[id];
    crate::trace(body.code@,body.constants@,
        params(cells,w,l.arity@[id] as int,body.regs@.len()),0,l.budget@[id] as nat)
}

spec fn resolved(l:&Layout, cells:Seq<Value>, w:u32) -> bool {
    let id=token(cells,w);
    let path=run(l,cells,w);
    &&& valid_args(cells,w,l.regs.len() as int)
    &&& (cells[a_of(w)] is Opaque || cells[a_of(w)] is Closure)
    &&& 0<=id<l.bodies.len() && id<l.arity.len() && id<l.budget.len()
    &&& l.arity@[id]<=l.bodies@[id].regs.len()
    &&& path.is_some()
    &&& 0<=path.unwrap().1<l.bodies@[id].code.len()
    &&& fixed_return(l.bodies@[id].code@[path.unwrap().1],path.unwrap().0.len() as int)
}

spec fn result(l:&Layout, cells:Seq<Value>, w:u32) -> Seq<Value> {
    let path=run(l,cells,w).unwrap();
    values(path.0,l.bodies@[token(cells,w)].code@[path.1])
}

fn invoke(l:&Layout, cells:&Vec<Value>, w:u32) -> (out:crate::Result<Vec<Value>>)
    requires resolved(l,cells@,w),
    ensures out.is_ok(), out.unwrap()@ == result(l,cells@,w),
{
    let a=Instruction(w).a();
    let id=match cells[a] {
        Value::Closure(_,p) => p,
        Value::Opaque(t) => t as usize,
        _ => return Err(()),
    };
    assert(id==token(cells@,w));
    let template=&l.bodies[id];
    assert(valid_args(cells@,w,cells.len() as int));
    let regs=prepare(cells,w,l.arity[id],template.regs.len());
    let mut callee=Frame{
        code:copy(&template.code), constants:copy(&template.constants), regs, pc:0,
    };
    assert(crate::trace(callee.code@,callee.constants@,callee.regs@,0,l.budget@[id as int] as nat)
        == run(l,cells@,w));
    crate::execute(&mut callee,l.budget[id])?;
    let ret=callee.fetch()?;
    Ok(collect(&callee.regs,ret.0))
}

pub(super) open spec fn continuing(w:u32) -> bool { tag(w)==68 || tag(w)==76 }

pub(super) closed spec fn valid(l:&Layout, cells:Seq<Value>, w:u32) -> bool {
    &&& continuing(w) && resolved(l,cells,w) && c_of(w)>0
    &&& if tag(w)==76 { a_of(w)+3+c_of(w)<=l.regs.len() }
        else { a_of(w)+c_of(w)-1<=l.regs.len() }
}

spec fn cell(cells:Seq<Value>, n:int, w:u32, reply:Seq<Value>, i:int) -> Value {
    let first=if tag(w)==76 { a_of(w)+3 } else { a_of(w) };
    let count=if tag(w)==76 { c_of(w) } else { c_of(w)-1 };
    if first<=i<first+count {
        if i-first<reply.len() { reply[i-first] } else { Value::Nil }
    } else if tag(w)!=76 && a_of(w)+b_of(w)<=i<n { Value::Nil }
    else { cells[i] }
}

pub(super) proof fn fixed_count(l:&Layout,cells:Seq<Value>,w:u32)
    ensures valid(l,cells,w) ==> c_of(w)>0,
{}

// A callee that is none of the bodies of the fixed-call model.
pub(super) open spec fn external(l:&Layout, f:Value) -> bool {
    match f {
        Value::Closure(_,p) => l.bodies.len() <= p,
        Value::Opaque(t) => l.bodies.len() <= t,
        _ => true,
    }
}

pub(super) proof fn unmodelled(l:&Layout, cells:Seq<Value>, w:u32)
    requires external(l,cells[a_of(w)]),
    ensures !valid(l,cells,w),
{
}

pub(super) closed spec fn writes(l:&Layout, cells:Seq<Value>, w:u32) -> Seq<Value> {
    Seq::new(cells.len(), |i:int| cell(cells,l.regs.len() as int,w,result(l,cells,w),i))
}

fn place(cells:&mut Vec<Value>, n:usize, w:u32, reply:&Vec<Value>)
    requires
        continuing(w), valid_args(old(cells)@,w,n as int), c_of(w)>0,
        if tag(w)==76 { a_of(w)+3+c_of(w)<=n } else { a_of(w)+c_of(w)-1<=n },
    ensures
        final(cells).len()==old(cells).len(),
        forall |i:int| 0<=i<old(cells).len() ==> #[trigger] final(cells)@[i]
            == cell(old(cells)@,n as int,w,reply@,i),
{
    let ins=Instruction(w);
    let a=ins.a();
    let iter=w & 127==76;
    let first=if iter { a+3 } else { a };
    let count=if iter { ins.c() } else { ins.c()-1 };
    let live=if iter { n } else { a+ins.b() };
    let mut i=0usize;
    while i<cells.len()
        invariant
            i<=cells.len(), cells.len()==old(cells).len(),
            first==if tag(w)==76 { a_of(w)+3 } else { a_of(w) },
            count==if tag(w)==76 { c_of(w) } else { c_of(w)-1 },
            first+count<=n,
            live==if tag(w)==76 { n as int } else { a_of(w)+b_of(w) },
            forall |j:int| 0<=j<i ==> #[trigger] cells@[j]==cell(old(cells)@,n as int,w,reply@,j),
            forall |j:int| i<=j<cells.len() ==> #[trigger] cells@[j]==old(cells)@[j],
        decreases cells.len()-i,
    {
        if first<=i && i<first+count {
            let j=i-first;
            let value=if j<reply.len() { reply[j] } else { Value::Nil };
            cells.set(i,value);
        } else if live<=i && i<n {
            cells.set(i,Value::Nil);
        }
        i+=1;
    }
}

pub(super) fn apply(l:&Layout, cells:&mut Vec<Value>, w:u32) -> (out:crate::Result<()>)
    requires valid(l,old(cells)@,w),
    ensures
        out.is_ok(), final(cells).len()==old(cells).len(),
        final(cells)@ == writes(l,old(cells)@,w),
{
    let reply=invoke(l,cells,w)?;
    place(cells,l.regs.len(),w,&reply);
    assert(cells@ =~= writes(l,old(cells)@,w));
    Ok(())
}

pub(super) closed spec fn terminal(l:&Layout, cells:Seq<Value>, w:u32) -> bool {
    &&& l.regs.len()<=cells.len()
    &&& if tag(w)==69 { c_of(w)==0 && resolved(l,cells,w) }
        else { fixed_return(w,l.regs.len() as int) }
}

pub(super) closed spec fn exit_values(l:&Layout, cells:Seq<Value>, w:u32) -> Seq<Value> {
    if tag(w)==69 { result(l,cells,w) } else { values(cells,w) }
}

// For a tail call the current window is discarded. No pending close,
// captured slots, hooks or native continuation may observe its removal.
pub(super) fn finish(l:&Layout, cells:&Vec<Value>, w:u32) -> (out:crate::Result<Vec<Value>>)
    requires terminal(l,cells@,w),
    ensures out.is_ok(), out.unwrap()@ == exit_values(l,cells@,w),
{
    if w & 127==69 { invoke(l,cells,w) }
    else { Ok(collect(cells,w)) }
}
}
