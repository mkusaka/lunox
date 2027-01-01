//! Exact, integral binary64 subdomain of POW and DIV. The model keeps
//! float results tagged, including values that fit in an integer. This
//! proves the mathematical operation and routing, not libm rounding.
use super::Layout;
use crate::{Value,Instruction,a_of,b_of,c_of,tag};
use vstd::prelude::*;

verus! {
pub(super) open spec fn supported(w:u32) -> bool {
    tag(w)==26 || tag(w)==27 || tag(w)==38 || tag(w)==39
}

spec fn exact(n:int) -> bool { -9007199254740992 <= n <= 9007199254740992 }

spec fn power(x:int,n:nat) -> int
    decreases n,
{
    if n==0 { 1 } else { power(x,(n-1) as nat)*x }
}

spec fn bounded(x:i64,y:i64) -> bool {
    &&& y>=0
    &&& forall |j:nat| j<=y ==> exact(#[trigger] power(x as int,j))
}

// Every intermediate product fits exactly in the consecutive-integer
// range of binary64. No claim is made for overflowing powers.
fn raise(x:i64,y:i64) -> (z:i64)
    requires bounded(x,y),
    ensures z==power(x as int,y as nat), exact(z as int),
{
    let mut n=0i64;
    let mut product=1i64;
    while n<y
        invariant
            bounded(x,y), 0<=n<=y,
            product==power(x as int,n as nat),
        decreases y-n,
    {
        proof {
            assert(exact(power(x as int,(n+1) as nat)));
            assert(power(x as int,(n+1) as nat)==power(x as int,n as nat)*x);
            assert(exact(product*x));
        }
        product=product*x;
        n+=1;
    }
    assert(exact(power(x as int,n as nat)));
    product
}

spec fn allowed(x:i64,y:i64,pow:bool) -> bool {
    &&& exact(x as int) && exact(y as int)
    &&& if pow { bounded(x,y) } else {
        y!=0 && !(x==0 && y<0) && crate::floor::result(x,y).1==0
            && exact(crate::floor::result(x,y).0 as int)
    }
}

spec fn answer(x:i64,y:i64,pow:bool) -> i64 {
    if pow { power(x as int,y as nat) as i64 } else { crate::floor::result(x,y).0 }
}

fn calculate(x:i64,y:i64,pow:bool) -> (z:i64)
    requires allowed(x,y,pow),
    ensures
        z==answer(x,y,pow), exact(z as int),
        pow ==> z==power(x as int,y as nat),
        !pow ==> y!=0 && z*y==x,
{
    if pow { raise(x,y) }
    else { crate::floor::nonzero_pair(x,y).0 }
}

spec fn numeric(v:Value) -> bool { v is Int || v is FloatImmediate }

spec fn number(v:Value) -> i64 {
    if v is Int { v->Int_0 } else { v->FloatImmediate_0 }
}

fn get(v:Value) -> (n:i64)
    requires numeric(v),
    ensures n==number(v),
{
    match v {
        Value::Int(n) => n,
        Value::FloatImmediate(n) => n,
        _ => 0,
    }
}

spec fn rhs(l:&Layout,cells:Seq<Value>,w:u32) -> Value {
    if tag(w)==26 || tag(w)==27 { l.constants@[c_of(w)] }
    else { cells[c_of(w)] }
}

pub(super) closed spec fn admitted(l:&Layout,cells:Seq<Value>,w:u32) -> bool {
    let x=cells[b_of(w)];
    let y=rhs(l,cells,w);
    &&& supported(w)
    &&& a_of(w)<l.regs.len()<=cells.len() && b_of(w)<l.regs.len()
    &&& if tag(w)==26 || tag(w)==27 { c_of(w)<l.constants.len() } else { c_of(w)<l.regs.len() }
    &&& numeric(x) && numeric(y)
    &&& allowed(number(x),number(y),tag(w)==26 || tag(w)==38)
}

pub(super) proof fn rejects_nonnumber(l:&Layout,cells:Seq<Value>,w:u32)
    requires ({ let x=cells[b_of(w)]; let y=if tag(w)==26 || tag(w)==27 {
            l.constants@[c_of(w)]
        } else { cells[c_of(w)] };
        !(x is Int || x is FloatImmediate) || !(y is Int || y is FloatImmediate) }),
    ensures !admitted(l,cells,w),
{
}

pub(super) closed spec fn writes(l:&Layout,cells:Seq<Value>,w:u32) -> Seq<Value> {
    let z=answer(number(cells[b_of(w)]),number(rhs(l,cells,w)),tag(w)==26 || tag(w)==38);
    cells.update(a_of(w),Value::FloatImmediate(z))
}

pub(super) proof fn retargets(l:&Layout,cells:Seq<Value>,w:u32,v:u32)
    requires admitted(l,cells,w), tag(v)==tag(w), b_of(v)==b_of(w), c_of(v)==c_of(w), a_of(v)<l.regs.len(),
    ensures admitted(l,cells,v), writes(l,cells,v)==cells.update(a_of(v),writes(l,cells,w)[a_of(w)]),
{
}

pub(super) fn apply(l:&Layout,cells:&mut Vec<Value>,w:u32)
    requires admitted(l,old(cells)@,w),
    ensures final(cells)@==writes(l,old(cells)@,w),final(cells).len()==old(cells).len(),
{
    let ins=Instruction(w);
    let op=w & 127;
    let x=get(cells[ins.b()]);
    let y=if op==26 || op==27 { get(l.constants[ins.c()]) } else { get(cells[ins.c()]) };
    let z=calculate(x,y,op==26 || op==38);
    cells.set(ins.a(),Value::FloatImmediate(z));
}
}
