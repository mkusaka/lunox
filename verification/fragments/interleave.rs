//! A common store for both verified interpreters. The prefix of the
//! cell vector is the register window. Upvalues may name any cell.
use crate::{Frame, Value};
use crate::bindings as bind;
use crate::branch::threading::{corresponding_exit, has_exit, is_jump, register_observation, same_jump_exits, unchanged_non_jump};
use super::{strings,numeric,capture,calls,constructor,variadic};
use super::{Action, Entry, Layout, State};
use vstd::prelude::*;

#[path = "metamethod_dispatch.rs"]
mod metamethod_dispatch;

#[path = "expression.rs"]
pub(super) mod expression;

verus! {
spec fn coherent(l:&Layout, r:&Frame, s:&State) -> bool {
    &&& l.constants@ == r.constants@
    &&& l.regs.len() <= s.cells.len()
    &&& r.regs@ == s.cells@.take(l.regs.len() as int)
    &&& forall |i:int| 0 <= i < l.regs.len() ==> #[trigger] l.regs@[i] == i
}

// CLOSE replaces slots at and above A. Projecting that replacement
// away is valid only when no observable upvalue names those slots.
spec fn detached(l:&Layout, base:int) -> bool {
    forall |i:int| 0 <= i < l.up.len() ==> !(base <= #[trigger] l.up@[i] < l.regs.len())
}

spec fn address(base:int, n:int, i:int) -> int {
    if i < base { i } else { n + i - base }
}

// A concrete replacement allocates a fresh copy of the suffix.
// The address renaming preserves every accessible register and
// upvalue read, including equality of addresses for future writes.
proof fn close_projection(l:&Layout, cells:Seq<Value>, base:int)
    requires
        0 <= base <= l.regs.len() <= cells.len(),
        detached(l,base),
    ensures ({
        let n = cells.len() as int;
        let fresh = cells + cells.subrange(base,l.regs.len() as int);
        &&& forall |i:int| 0 <= i < l.regs.len()
            ==> 0 <= #[trigger] address(base,n,i) < fresh.len() && fresh[address(base,n,i)] == cells[i]
        &&& forall |i:int,j:int| 0 <= i < l.regs.len() && 0 <= j < l.regs.len()
            ==> (#[trigger] address(base,n,i) == #[trigger] address(base,n,j)) == (i == j)
        &&& forall |u:int| 0 <= u < l.up.len() && l.up@[u] < n ==>
            fresh[#[trigger] l.up@[u] as int] == cells[l.up@[u] as int]
        &&& forall |i:int,u:int| 0 <= i < l.regs.len() && 0 <= u < l.up.len() && l.up@[u] < n
            ==> (#[trigger] address(base,n,i) == #[trigger] l.up@[u]) == (i == l.up@[u])
    }),
{
}

spec fn valid(l:&Layout, cells:Seq<Value>, log:Seq<Entry>, id:usize, pc:int, code:Seq<u32>) -> bool {
    let w = code[pc];
    &&& 0 <= pc < code.len()
    &&& l.regs.len() <= cells.len()
    &&& (crate::tag(w) == 54 ==> (detached(l,crate::a_of(w)) && capture::detached(l,crate::a_of(w))))
    &&& if crate::tag(w)==53 {
        strings::admitted(l,cells,w)
    } else if numeric::supported(w) {
        &&& pc+1<code.len() && 46<=crate::tag(code[pc+1])<=48
        &&& numeric::admitted(l,cells,w)
    } else if crate::tag(w)==79 {
        capture::admitted(l,cells,log,id,w)
    } else if calls::continuing(w) {
        calls::valid(l,cells,w)
    } else if constructor::supported(w) {
        &&& (constructor::extended(w) ==> pc+1 < code.len() && crate::tag(code[pc+1]) == 84)
        &&& constructor::admitted(l,cells,log,id,w,constructor::high(w,code,pc))
    } else if variadic::supported(w) {
        variadic::valid(l,cells,log,w,pc,code)
    } else if bind::supported(w) {
        bind::valid(l,cells,bind::decode_spec(w))
    } else {
        crate::valid(w,cells.take(l.regs.len() as int),l.constants@,pc,code)
    }
}

type Snapshot = (Seq<Value>,Seq<Entry>,usize,int);

// The argument pack and the hidden entry reserve the same abstract identity.
// Only the packed entry publishes a table at that identity.
pub(crate) open spec fn reserve_vararg_identity(c:Snapshot) -> Snapshot {
    (c.0,c.1,(c.2+1) as usize,c.3)
}

spec fn transition(l:&Layout, cells:Seq<Value>, log:Seq<Entry>, id:usize, pc:int, code:Seq<u32>) -> Snapshot {
    let w = code[pc];
    if crate::tag(w)==53 {
        (strings::writes(l,cells,w),log,id,pc+1)
    } else if numeric::supported(w) {
        (numeric::writes(l,cells,w),log,id,pc+2)
    } else if crate::tag(w)==79 {
        (capture::writes(cells,id,w),log,(id+1) as usize,pc+1)
    } else if calls::continuing(w) {
        (calls::writes(l,cells,w),log,id,pc+1)
    } else if constructor::supported(w) {
        let (result,entries,next) = constructor::effect(cells,log,id,w,constructor::high(w,code,pc));
        (result,entries,next,if constructor::extended(w) {pc+2} else {pc+1})
    } else if variadic::supported(w) {
        (variadic::writes(l,cells,log,w),log,id,pc+1)
    } else if bind::supported(w) {
        let a = bind::decode_spec(w);
        (bind::writes(l,cells,log,a),bind::stores(l,cells,log,a),id,pc+1)
    } else {
        let n = l.regs.len() as int;
        let regs = cells.take(n);
        (crate::update(w,regs,l.constants@,code,pc) + cells.skip(n),
         log,id, crate::next_pc(w,pc,regs,l.constants@,code))
    }
}

proof fn valid_pc_nonnegative(l:&Layout, cells:Seq<Value>, log:Seq<Entry>, id:usize, pc:int, code:Seq<u32>)
    requires valid(l,cells,log,id,pc,code),
    ensures 0<=transition(l,cells,log,id,pc,code).3,
{
    reveal(valid);
    reveal(transition);
    reveal(crate::valid);
    reveal(crate::next_pc);
}

proof fn transition_keeps_registrations(l:&Layout, cells:Seq<Value>, log:Seq<Entry>, id:usize, pc:int, code:Seq<u32>)
    ensures bind::close_slots(transition(l,cells,log,id,pc,code).1) == bind::close_slots(log),
        super::capture::open_slots(transition(l,cells,log,id,pc,code).1)==super::capture::open_slots(log),
{
    let w = code[pc];
    if constructor::supported(w) {
        constructor::effect_keeps_registrations(cells,log,id,w,constructor::high(w,code,pc));
    }
    if bind::supported(w) {
        bind::stores_keep_registrations(l,cells,log,bind::decode_spec(w));
    }
}

proof fn threaded_step(l:&Layout, cells:Seq<Value>, log:Seq<Entry>, id:usize, a:Seq<u32>, b:Seq<u32>, p:int, q:int)
    requires same_jump_exits(a,b), 0<=p<a.len(), !is_jump(a,p),
    ensures valid(l,cells,log,id,p,a)==valid(l,cells,log,id,p,b),
        valid(l,cells,log,id,p,a) ==> ({
            let x=transition(l,cells,log,id,p,a);
            let y=transition(l,cells,log,id,p,b);
            x.0==y.0 && x.1==y.1 && x.2==y.2 && has_exit(a,x.3,q)==has_exit(b,y.3,q)
        }),
{
    unchanged_non_jump(a,b,p);
    unchanged_non_jump(a,b,p+1);
    unchanged_non_jump(a,b,0);
    let w=a[p];
    if p+1<a.len() && crate::tag(a[p+1])==84 {
        assert(a[p+1]==b[p+1]);
    }
    let regs=cells.take(l.regs.len() as int);
    register_observation(a,b,l.constants@,regs,p,q);
    if valid(l,cells,log,id,p,a) {
        let x=transition(l,cells,log,id,p,a);
        let y=transition(l,cells,log,id,p,b);
        if x.3==y.3 { corresponding_exit(a,b,x.3,q); }
    }
}

// Non-JMP positions and their full store. JMPs neither edit that store
// nor contribute an observation; finite prefixes also work for cycles.
closed spec fn mixed_observations(l:&Layout, code:Seq<u32>, s:Snapshot, prefix:Seq<Snapshot>) -> bool
    decreases prefix.len(),
{
    if prefix.len()==0 { true }
    else {
        let p=prefix[0];
        &&& (s.0,s.1,s.2)==(p.0,p.1,p.2) && 0<=p.3<code.len() && has_exit(code,s.3,p.3)
        &&& (prefix.len()>1 ==> valid(l,p.0,p.1,p.2,p.3,code)
            && mixed_observations(l,code,transition(l,p.0,p.1,p.2,p.3,code),prefix.drop_first()))
    }
}

proof fn same_mixed_prefix(l:&Layout, a:Seq<u32>, b:Seq<u32>, x:Snapshot, y:Snapshot, prefix:Seq<Snapshot>)
    requires same_jump_exits(a,b), (x.0,x.1,x.2)==(y.0,y.1,y.2),
        prefix.len()>0 ==> has_exit(a,x.3,prefix[0].3)==has_exit(b,y.3,prefix[0].3),
    ensures mixed_observations(l,a,x,prefix)==mixed_observations(l,b,y,prefix),
    decreases prefix.len(),
{
    unchanged_non_jump(a,b,0);
    if prefix.len()>1 {
        let p=prefix[0];
        if 0<=p.3<a.len() && has_exit(a,x.3,p.3) {
            corresponding_exit(a,b,x.3,p.3);
            let tail=prefix.drop_first();
            threaded_step(l,p.0,p.1,p.2,a,b,p.3,tail[0].3);
            if valid(l,p.0,p.1,p.2,p.3,a) {
                same_mixed_prefix(l,a,b,transition(l,p.0,p.1,p.2,p.3,a),transition(l,p.0,p.1,p.2,p.3,b),tail);
            }
        }
    }
}

proof fn threading_preserves_mixed_trace(l:&Layout, a:Seq<u32>, b:Seq<u32>, s:Snapshot, prefix:Seq<Snapshot>)
    requires same_jump_exits(a,b),
    ensures mixed_observations(l,a,s,prefix)==mixed_observations(l,b,s,prefix),
{
    if prefix.len()>0 { corresponding_exit(a,b,s.3,prefix[0].3); }
    same_mixed_prefix(l,a,b,s,s,prefix);
}

fn thread_function(code:&mut Vec<u32>) -> (out:core::result::Result<(), &'static str>)
    ensures out.is_ok() ==> forall |l:&Layout, s:Snapshot, prefix:Seq<Snapshot>|
        #[trigger] mixed_observations(l,old(code)@,s,prefix)==mixed_observations(l,final(code)@,s,prefix),
{
    crate::branch::thread_jumps(code)?;
    assert forall |l:&Layout, s:Snapshot, prefix:Seq<Snapshot>|
        #[trigger] mixed_observations(l,old(code)@,s,prefix)==mixed_observations(l,code@,s,prefix) by {
        threading_preserves_mixed_trace(l,old(code)@,code@,s,prefix);
    }
    Ok(())
}

proof fn binding_size(l:&Layout, cells:Seq<Value>, log:Seq<Entry>, a:Action)
    requires bind::valid(l,cells,a),
    ensures bind::writes(l,cells,log,a).len() == cells.len(),
{
    match a {
        Action::Copy(_,_,_) => {},
        Action::Load(_,_,_,_) => {},
        Action::Store(_,_,_) => {},
    }
}

proof fn register_size(w:u32, regs:Seq<Value>, k:Seq<Value>, code:Seq<u32>, pc:int)
    requires crate::valid(w,regs,k,pc,code),
    ensures crate::update(w,regs,k,code,pc).len() == regs.len(),
{
    if crate::tag(w) == 8 {
        crate::cleared_cell(regs,crate::a_of(w),(crate::b_of(w)+1) as nat,0);
    }
}

fn mirror(dst:&mut Vec<Value>, src:&Vec<Value>, n:usize)
    requires n <= old(dst).len(), n <= src.len(),
    ensures
        final(dst).len() == old(dst).len(),
        final(dst)@ == src@.take(n as int) + old(dst)@.skip(n as int),
{
    let mut i = 0;
    while i < n
        invariant
            i <= n, n <= dst.len(), n <= src.len(), dst.len() == old(dst).len(),
            forall |j:int| 0 <= j < i ==> #[trigger] dst@[j] == src@[j],
            forall |j:int| i <= j < dst.len() ==> #[trigger] dst@[j] == old(dst)@[j],
        decreases n-i,
    {
        dst.set(i,src[i]);
        i += 1;
    }
    assert(dst@ =~= src@.take(n as int) + old(dst)@.skip(n as int));
}

fn step(l:&Layout, r:&mut Frame, s:&mut State) -> (out:crate::Result<()>)
    requires
        coherent(l,old(r),old(s)),
        valid(l,old(s).cells@,old(s).log@,old(s).next,old(r).pc as int,old(r).code@),
    ensures
        out.is_ok(),
        coherent(l,final(r),final(s)),
        final(r).code@ == old(r).code@,
        transition(l,old(s).cells@,old(s).log@,old(s).next,old(r).pc as int,old(r).code@)
          == (final(s).cells@,final(s).log@,final(s).next,final(r).pc as int),
{
    let word = r.code[r.pc];
    let tag = word & 127;
    let n = l.regs.len();
    if tag==53 {
        r.fetch()?;
        strings::apply(l,&mut s.cells,word);
        mirror(&mut r.regs,&s.cells,n);
    } else if tag==26 || tag==27 || tag==38 || tag==39 {
        r.fetch()?;
        let helper=r.fetch()?;
        if (helper.0 & 127)<46 || (helper.0 & 127)>48 { return Err(()); }
        numeric::apply(l,&mut s.cells,word);
        mirror(&mut r.regs,&s.cells,n);
    } else if tag == 79 {
        r.fetch()?;
        capture::create(l,s,word);
        mirror(&mut r.regs,&s.cells,n);
    } else if tag == 68 || tag == 76 {
        r.fetch()?;
        calls::apply(l,&mut s.cells,word)?;
        mirror(&mut r.regs,&s.cells,n);
    } else if tag == 19 || tag == 78 {
        let ins = r.fetch()?;
        let hi = if tag == 19 || ins.k() { r.extra()? } else { 0 };
        constructor::apply(l,s,word,hi);
        mirror(&mut r.regs,&s.cells,n);
    } else if tag == 80 || tag == 81 || tag == 83 {
        variadic::step(l,&mut s.cells,&s.log,word,r.pc,&r.code);
        r.fetch()?;
        mirror(&mut r.regs,&s.cells,n);
    } else if (9 <= tag && tag <= 18) || tag == 20 {
        proof { binding_size(l,s.cells@,s.log@,bind::decode_spec(word)); }
        bind::step(l,s,word);
        r.fetch()?;
        mirror(&mut r.regs,&s.cells,n);
    } else {
        proof {
            register_size(word,r.regs@,r.constants@,r.code@,r.pc as int);
            if tag == 54 { close_projection(l,s.cells@,crate::a_of(word)); }
        }
        crate::step(r)?;
        mirror(&mut s.cells,&r.regs,n);
        assert(s.cells@ =~= r.regs@ + old(s).cells@.skip(n as int));
    }
    assert(r.regs@ =~= s.cells@.take(n as int));
    Ok(())
}

spec fn trace(l:&Layout, cells:Seq<Value>, log:Seq<Entry>, id:usize, pc:int, code:Seq<u32>, fuel:nat)
    -> Option<Snapshot>
    decreases fuel,
{
    if fuel == 0 {
        Some((cells,log,id,pc))
    } else if !valid(l,cells,log,id,pc,code) {
        None
    } else {
        let (next,stores,fresh,target) = transition(l,cells,log,id,pc,code);
        trace(l,next,stores,fresh,target,code,(fuel-1) as nat)
    }
}

fn execute(l:&Layout, r:&mut Frame, s:&mut State, fuel:usize) -> (out:crate::Result<()>)
    requires
        coherent(l,old(r),old(s)),
        trace(l,old(s).cells@,old(s).log@,old(s).next,old(r).pc as int,old(r).code@,fuel as nat).is_some(),
    ensures
        out.is_ok(),
        coherent(l,final(r),final(s)),
        final(r).code@ == old(r).code@,
        trace(l,old(s).cells@,old(s).log@,old(s).next,old(r).pc as int,old(r).code@,fuel as nat)
          == Some((final(s).cells@,final(s).log@,final(s).next,final(r).pc as int)),
{
    let mut left = fuel;
    let ghost expected = trace(l,s.cells@,s.log@,s.next,r.pc as int,r.code@,fuel as nat);
    while left != 0
        invariant
            coherent(l,r,s), r.code@ == old(r).code@,
            expected.is_some(),
            trace(l,s.cells@,s.log@,s.next,r.pc as int,r.code@,left as nat) == expected,
        decreases left,
    {
        step(l,r,s)?;
        left -= 1;
    }
    Ok(())
}

proof fn hidden_vararg_entry(l:&Layout,c:Snapshot,code:Seq<u32>)
    requires c.3==0, c.2<usize::MAX, l.hidden, l.fixed<l.regs.len()<=c.0.len(),
        l.args.len()<=i64::MAX, code.len()>0, crate::tag(code[0])==83,
    ensures ({let entry=reserve_vararg_identity(c);
        &&& valid(l,entry.0,entry.1,entry.2,0,code)
        &&& transition(l,entry.0,entry.1,entry.2,0,code)==(entry.0,entry.1,entry.2,1int)
        &&& trace(l,entry.0,entry.1,entry.2,0,code,1)==Some((entry.0,entry.1,entry.2,1int))
    }),
{
    variadic::prep_keeps_cells(l,c.0,c.1,code[0]);
    reveal_with_fuel(trace,2);
}

// Couple a finite mixed prefix to its actual terminal instruction.
// The retired register window is not observable after this transition.
spec fn completion(l:&Layout, snapshot:Option<Snapshot>, code:Seq<u32>) -> Option<Seq<Value>> {
    if snapshot.is_none() { None }
    else {
        let (cells,_,_,pc)=snapshot.unwrap();
        if 0<=pc<code.len() && calls::terminal(l,cells,code[pc]) {
            Some(calls::exit_values(l,cells,code[pc]))
        } else { None }
    }
}

fn complete(l:&Layout, r:&mut Frame, s:&mut State, fuel:usize) -> (out:crate::Result<Vec<Value>>)
    requires
        coherent(l,old(r),old(s)),
        completion(l,trace(l,old(s).cells@,old(s).log@,old(s).next,
            old(r).pc as int,old(r).code@,fuel as nat),old(r).code@).is_some(),
    ensures
        out.is_ok(),
        ({
            let prefix=trace(l,old(s).cells@,old(s).log@,old(s).next,
                old(r).pc as int,old(r).code@,fuel as nat);
            &&& completion(l,prefix,old(r).code@)==Some(out.unwrap()@)
            &&& prefix.is_some()
            &&& final(s).log@==prefix.unwrap().1
            &&& final(s).next==prefix.unwrap().2
        }),
{
    execute(l,r,s,fuel)?;
    calls::finish(l,&s.cells,r.code[r.pc])
}
}
