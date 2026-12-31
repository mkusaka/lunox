//! The mixed register store at a named metamethod call boundary.
use super::super::{fallback, interleave, Layout, State};
use crate::{Frame, Value, tag, a_of, b_of, delta, live, truth};
use crate::metamethod_site::{concat_pair, metamethod_site};
use vstd::prelude::*;

verus! {
#[derive(Clone, Copy)]
enum Destination { Register(usize), Test(bool), Discard }
type Window = Option<(usize,usize)>;

// The VM has already consumed the initiating word(s). A concat window
// is work for the current instruction, not another instruction to fetch.
struct Pending {
    dest:Destination,
    pc:usize,
    limit:usize,
    concat:Window,
}

spec fn paired(r:&Frame, pc:int) -> bool {
    &&& 0 <= pc && pc+1 < r.code.len()
    &&& tag(r.code@[pc]) == 56
    &&& 0 <= pc+1+delta(r.code@[pc]) < r.code.len()
}

spec fn accepts(p:&Pending, r:&Frame) -> bool {
    &&& p.pc+1 == r.pc
    &&& match p.dest {
        Destination::Register(i) => i < r.regs.len(),
        Destination::Test(_) => paired(r,r.pc as int),
        Destination::Discard => true,
    }
}

fn park(r:&Frame, dest:Destination, pair:Option<usize>, concat:Window) -> (p:Pending)
    requires 0 < r.pc,
    ensures p.dest==dest, p.pc+1==r.pc, p.concat==concat,
        p.limit==match pair { None=>r.regs.len() as int, Some(i)=>if i+2<=r.regs.len() {i+2} else {r.regs.len() as int} },
{
    let (pc,limit)=metamethod_site(r.pc,r.regs.len(),pair);
    Pending { dest, pc, limit, concat }
}

// The call is selected against the live store, not the operands before
// a helper hook. NoMethod is a pre-call failure, not a callee return.
enum Arithmetic { Call(Pending,Value,fallback::Plan), Rejected(Value,usize), NoMethod, Malformed }

fn arithmetic(l:&Layout, r:&mut Frame, s:&State, m:&fallback::Metatables,
              admission:core::result::Result<(),Value>) -> (out:Arithmetic)
    requires
        interleave::coherent(l,old(r),s), old(r).pc+1 < old(r).code.len(),
        21 <= tag(old(r).code@[old(r).pc as int]) <= 45,
        46 <= tag(old(r).code@[old(r).pc+1]) <= 48,
        a_of(old(r).code@[old(r).pc as int]) < old(r).regs.len(),
    ensures
        interleave::coherent(l,final(r),s),
        final(r).code@ == old(r).code@, final(r).pc==old(r).pc+2,
        match fallback::selected_at(m,s.log@,old(r).code@[old(r).pc+1],old(r).regs@,old(r).constants@) {
            Err(_) => out is Malformed,
            Ok(None) => out is NoMethod,
            Ok(Some((f,args))) => match admission {
                Err(e) => out==Arithmetic::Rejected(e,(old(r).pc+1) as usize),
                Ok(()) => out is Call && ({
                    let (p,method,plan)=(out->Call_0,out->Call_1,out->Call_2);
                    &&& accepts(&p,final(r)) && p.pc==old(r).pc+1
                    &&& p.dest==Destination::Register(a_of(old(r).code@[old(r).pc as int]) as usize)
                    &&& p.limit==old(r).regs.len() && p.concat.is_none()
                    &&& method==f && plan==args
                }),
            },
        },
{
    let primary=r.fetch().unwrap();
    let helper=r.fetch().unwrap();
    match fallback::select_method(r,helper,m,&s.log) {
        Ok(Some((f,args))) => match admission {
            Ok(()) => Arithmetic::Call(park(r,Destination::Register(primary.a()),None,None),f,args),
            Err(e) => Arithmetic::Rejected(e,r.pc-1),
        },
        Ok(None) => Arithmetic::NoMethod,
        Err(_) => Arithmetic::Malformed,
    }
}

// At these entries the engine has selected a named call. Its target and
// arguments can depend on metatable chains outside this routing lemma.
fn comparison(l:&Layout, r:&mut Frame, s:&State) -> (p:Pending)
    requires
        interleave::coherent(l,old(r),s), old(r).pc < old(r).code.len(),
        57 <= tag(old(r).code@[old(r).pc as int]) <= 65,
        paired(old(r),old(r).pc+1),
    ensures
        interleave::coherent(l,final(r),s), final(r).code@==old(r).code@,
        final(r).pc==old(r).pc+1, p.pc==old(r).pc, accepts(&p,final(r)),
        p.dest==Destination::Test((old(r).code@[old(r).pc as int] & (1u32 << 15)) != 0),
        p.limit==old(r).regs.len(), p.concat.is_none(),
{
    let ins=r.fetch().unwrap();
    park(r,Destination::Test(ins.k()),None,None)
}

spec fn index_tag(t:u32) -> bool { 11 <= t <= 18 || t == 20 }

fn index(l:&Layout, r:&mut Frame, s:&mut State) -> (p:Pending)
    requires
        interleave::coherent(l,old(r),old(s)), old(r).pc < old(r).code.len(),
        index_tag(tag(old(r).code@[old(r).pc as int])),
        a_of(old(r).code@[old(r).pc as int]) < old(r).regs.len(),
        tag(old(r).code@[old(r).pc as int]) == 20 ==> (
            a_of(old(r).code@[old(r).pc as int])+1 < old(r).regs.len()
            && b_of(old(r).code@[old(r).pc as int]) < old(r).regs.len()),
    ensures
        interleave::coherent(l,final(r),final(s)), final(r).code@==old(r).code@,
        final(r).pc==old(r).pc+1, p.pc==old(r).pc, accepts(&p,final(r)),
        p.limit==old(r).regs.len(), p.concat.is_none(),
        final(s).log@==old(s).log@, final(s).next==old(s).next,
        ({
            let w=old(r).code@[old(r).pc as int];
            &&& p.dest==if 15<=tag(w)<=18 {Destination::Discard} else {Destination::Register(a_of(w) as usize)}
            &&& final(s).cells@==if tag(w)==20 {
                old(s).cells@.update(a_of(w)+1,old(s).cells@[b_of(w)])
            } else {old(s).cells@}
        }),
{
    let ins=r.fetch().unwrap();
    let t=ins.0 & 127;
    let a=ins.a();
    if t==20 {
        let b=ins.b();
        let base=r.read(b).unwrap();
        r.write(a+1,base).unwrap();
        s.cells.set(a+1,base);
        assert(r.regs@ =~= s.cells@.take(l.regs.len() as int));
    }
    let dest=if 15<=t && t<=18 {Destination::Discard} else {Destination::Register(a)};
    park(r,dest,None,None)
}

// Works both at the initial pair and after any shrinking primitive run
// or a previous handler. The original CONCAT stays the error site.
fn concat(l:&Layout, r:&Frame, s:&State, start:usize, end:usize) -> (p:Pending)
    requires
        interleave::coherent(l,r,s), 0 < r.pc <= r.code.len(),
        tag(r.code@[r.pc-1])==53, start==a_of(r.code@[r.pc-1]),
        start+2 <= end <= start+b_of(r.code@[r.pc-1]), end <= r.regs.len(),
    ensures
        accepts(&p,r), p.pc==r.pc-1, p.limit==end,
        p.dest==Destination::Register((end-2) as usize),
        p.concat==if start+2<end {Some((start,(end-1) as usize))} else {None},
{
    let (left,right,more)=concat_pair(start,end);
    park(r,Destination::Register(left),Some(left),if more {Some((start,right))} else {None})
}

fn start_concat(l:&Layout, r:&mut Frame, s:&State) -> (p:Pending)
    requires
        interleave::coherent(l,old(r),s), old(r).pc < old(r).code.len(),
        tag(old(r).code@[old(r).pc as int])==53,
        b_of(old(r).code@[old(r).pc as int])>=2,
        a_of(old(r).code@[old(r).pc as int])+b_of(old(r).code@[old(r).pc as int])<=old(r).regs.len(),
    ensures
        interleave::coherent(l,final(r),s), final(r).code@==old(r).code@,
        final(r).pc==old(r).pc+1, accepts(&p,final(r)),
        ({
            let w=old(r).code@[old(r).pc as int];
            let end=a_of(w)+b_of(w);
            &&& p.pc==old(r).pc && p.limit==end
            &&& p.dest==Destination::Register((end-2) as usize)
            &&& p.concat==if b_of(w)>2 {Some((a_of(w) as usize,(end-1) as usize))} else {None}
        }),
{
    let ins=r.fetch().unwrap();
    concat(l,r,s,ins.a(),ins.a()+ins.b())
}

// These are reports from the callee/coroutine driver. A yield report is
// possible only on that driver's yieldable path. In synchronous use the
// driver instead supplies an error (e.g. a C-call yield barrier).
enum Reply { Return(Vec<Value>), Error(Value), Yield(Vec<Value>) }
enum Stop {
    Continue(Window),
    Error(Value,usize,usize),
    Suspended(Pending,Vec<Value>),
}

spec fn first(values:Seq<Value>) -> Value {
    if values.len()==0 { Value::Nil } else { values[0] }
}

spec fn commit(d:Destination, cells:Seq<Value>, value:Value) -> Seq<Value> {
    match d {
        Destination::Register(i) => cells.update(i as int,value),
        _ => cells,
    }
}

spec fn successor(d:Destination, pc:int, code:Seq<u32>, value:Value) -> int {
    match d {
        Destination::Test(k) => pc+1+if live(value)==k {delta(code[pc])} else {0int},
        _ => pc,
    }
}

// Take ownership of the continuation. Only Yield returns it to the
// driver; an arbitrary number of such reports preserves the same site.
// The supplied effects are the *current* store, not a pre-call snapshot.
fn deliver(l:&Layout, r:&mut Frame, s:&mut State, p:Pending, effects:State, reply:Reply) -> (out:Stop)
    requires
        interleave::coherent(l,old(r),old(s)), accepts(&p,old(r)),
        l.regs.len() <= effects.cells.len(),
    ensures
        interleave::coherent(l,final(r),final(s)), final(r).code@==old(r).code@,
        final(s).log@==effects.log@, final(s).next==effects.next,
        match reply {
            Reply::Return(v) => {
                &&& out==Stop::Continue(p.concat)
                &&& final(s).cells@==commit(p.dest,effects.cells@,first(v@))
                &&& final(r).pc==successor(p.dest,old(r).pc as int,old(r).code@,first(v@))
            },
            Reply::Error(e) => {
                &&& out==Stop::Error(e,p.pc,p.limit)
                &&& final(s).cells@==effects.cells@ && final(r).pc==old(r).pc
            },
            Reply::Yield(v) => {
                &&& out==Stop::Suspended(p,v)
                &&& final(s).cells@==effects.cells@ && final(r).pc==old(r).pc
                &&& accepts(&p,final(r))
            },
        },
{
    *s=effects;
    interleave::mirror(&mut r.regs,&s.cells,l.regs.len());
    assert(r.regs@ =~= s.cells@.take(l.regs.len() as int));
    match reply {
        Reply::Error(e) => Stop::Error(e,p.pc,p.limit),
        Reply::Yield(v) => Stop::Suspended(p,v),
        Reply::Return(values) => {
            let value=if values.len()==0 {Value::Nil} else {values[0]};
            match p.dest {
                Destination::Register(i) => {
                    r.write(i,value).unwrap();
                    s.cells.set(i,value);
                    assert(r.regs@ =~= s.cells@.take(l.regs.len() as int));
                },
                Destination::Test(k) => {
                    if truth(&value)==k { r.next_jump().unwrap(); } else { r.jump(1).unwrap(); }
                },
                Destination::Discard => {},
            }
            Stop::Continue(p.concat)
        },
    }
}

// The next mixed step checks validity and executes on the post-callback
// store, including writes to the table log or to captured cells.
fn return_then_step(l:&Layout, r:&mut Frame, s:&mut State, p:Pending, effects:State, values:Vec<Value>)
    requires
        interleave::coherent(l,old(r),old(s)), accepts(&p,old(r)), p.concat.is_none(),
        l.regs.len() <= effects.cells.len(),
        interleave::valid(l,commit(p.dest,effects.cells@,first(values@)),effects.log@,effects.next,
            successor(p.dest,old(r).pc as int,old(r).code@,first(values@)),old(r).code@),
    ensures
        interleave::coherent(l,final(r),final(s)), final(r).code@==old(r).code@,
        interleave::transition(l,commit(p.dest,effects.cells@,first(values@)),effects.log@,effects.next,
            successor(p.dest,old(r).pc as int,old(r).code@,first(values@)),old(r).code@)
            == (final(s).cells@,final(s).log@,final(s).next,final(r).pc as int),
{
    let out=deliver(l,r,s,p,effects,Reply::Return(values));
    assert(out==Stop::Continue(None));
    interleave::step(l,r,s).unwrap();
}
}
