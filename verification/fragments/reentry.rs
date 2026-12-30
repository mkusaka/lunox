//! Backward goto. A source binding log partitions by statement position,
//! while CLOSE partitions by register. Repeated PCs represent one local
//! statement with multiple bindings. Only its first saved depth is used.
use super::{Declaration,CloseStack,Slot,active,first,cells,regs,declare,drain};
use vstd::prelude::*;

verus! {
type Stamp=(usize,usize);

spec fn by_pc(log:Seq<Stamp>) -> bool {
    forall |i:int,j:int| 0<=i<j<log.len() ==> (#[trigger] log[i]).0<=(#[trigger] log[j]).0
}

spec fn boundary(log:Seq<Stamp>,target:usize,i:usize) -> bool {
    &&& i<=log.len()
    &&& forall |j:int| 0<=j<i ==> (#[trigger] log[j]).0<target
    &&& forall |j:int| i<=j<log.len() ==> (#[trigger] log[j]).0>=target
}

// Model the lower-bound contract of the binding log's partition_point.
fn partition(log:&[Stamp],target:usize) -> (out:usize)
    requires by_pc(log@),
    ensures boundary(log@,target,out),
{
    let mut i=0;
    while i<log.len() && log[i].0<target
        invariant
            i<=log.len(),
            forall |j:int| 0<=j<i ==> (#[trigger] log@[j]).0<target,
        decreases log.len()-i,
    {
        i+=1;
    }
    assert forall |j:int| i<=j<log.len() implies (#[trigger] log@[j]).0>=target by {
        assert(log@[i as int].0>=target);
    }
    i
}

// At each new PC the log was saved before extending the closer stack.
// Non-close bindings project to inactive declarations. Only active
// candidates constrain how the compiler assigns the register boundary.
spec fn aligned(ds:Seq<Declaration>,log:Seq<Stamp>,target:usize,base:usize) -> bool {
    &&& log.len()==ds.len() && by_pc(log)
    &&& forall |j:int| 0<=j<log.len() && (j==0 || log[j-1].0<log[j].0) ==>
        (#[trigger] log[j]).1==cells(ds,j as nat).len()
    &&& forall |j:int| 0<=j<ds.len() && active((#[trigger] ds[j]).value) ==>
        ((ds[j].reg<base)==(log[j].0<target))
}

proof fn split(ds:Seq<Declaration>,log:Seq<Stamp>,target:usize,base:usize,
               cut:usize,n:nat)
    requires aligned(ds,log,target,base),boundary(log,target,cut),n<=ds.len(),
    ensures ({
        let m=if n<=cut {n} else {cut as nat};
        let count=cells(ds,m).len();
        let all=regs(ds,n);
        &&& all.len()==cells(ds,n).len()
        &&& count<=all.len()
        &&& all.take(count as int)==regs(ds,m)
        &&& cells(ds,n).take(count as int)==cells(ds,m)
        &&& forall |j:int| 0<=j<all.len() ==> ((#[trigger] all[j]<base)==(j<count))
    }),
    decreases n,
{
    if n>0 {
        let k=(n-1) as nat;
        split(ds,log,target,base,cut,k);
        let all=regs(ds,n);
        let m=if n<=cut {n} else {cut as nat};
        let count=cells(ds,m).len();
        let d=ds[n-1];
        if active(d.value) {
            assert((d.reg<base)==(log[n-1].0<target));
            assert((d.reg<base)==(n<=cut));
        }
        assert(all.take(count as int) =~= regs(ds,m));
        assert(cells(ds,n).take(count as int) =~= cells(ds,m));
        assert forall |j:int| 0<=j<all.len() implies ((#[trigger] all[j]<base)==(j<count)) by {
            if j<regs(ds,k).len() { assert(all[j]==regs(ds,k)[j]); }
            else { assert(all[j]==d.reg); }
        }
    }
}

fn backward(ds:&[Declaration],log:&[Stamp],target:usize,base:usize)
    -> (out:(usize,CloseStack,Vec<Slot>))
    requires first(ds@,ds.len(),None), aligned(ds@,log@,target,base),
    ensures ({
        let (i,stack,calls)=out;
        let slots=cells(ds@,ds@.len());
        let depth=if i<log.len() {log@[i as int].1 as int} else {slots.len() as int};
        &&& boundary(log@,target,i)
        &&& stack.registers@==regs(ds@,i as nat)
        &&& stack.values@==cells(ds@,i as nat)
        &&& stack.values@==slots.take(depth)
        &&& depth+calls.len()==slots.len()
        &&& stack.values.len()==depth
        &&& forall |j:int| 0<=j<calls.len() ==> #[trigger] calls@[j]==slots[slots.len()-1-j]
    }),
{
    let i=partition(log,target);
    let mut stack=CloseStack{registers:Vec::new(),values:Vec::new()};
    let (n,error)=declare(&mut stack,ds);
    proof {
        super::unique(ds@,ds.len(),None,n,error);
        split(ds@,log@,target,base,i,ds@.len());
    }
    let ghost all=stack.registers@;
    let ghost depth=cells(ds@,i as nat).len();
    if i<log.len() && i>0 {
        assert(log@[i-1].0<log@[i as int].0);
    }
    let calls=drain(&mut stack,base);
    let ghost kept=stack.registers.len();
    proof {
        if kept<depth {
            let j=all.len()-1-kept;
            assert(calls@[j]==cells(ds@,ds@.len())[kept as int]);
            assert(all[kept as int]>=base);
        }
        if kept>depth {assert(all[depth as int]<base);}
        assert(kept==depth);
        assert(depth==if i<log.len() {log@[i as int].1 as int} else {cells(ds@,ds@.len()).len() as int});
    }
    (i,stack,calls)
}
}

verus! {
spec fn source(ds:Seq<Declaration>,pcs:Seq<usize>,target:usize,base:usize) -> bool {
    &&& pcs.len()==ds.len()
    &&& forall |i:int,j:int| 0<=i<j<pcs.len() ==> #[trigger] pcs[i]<=#[trigger] pcs[j]
    &&& forall |j:int| 0<=j<ds.len() && active((#[trigger] ds[j]).value) ==>
        ((ds[j].reg<base)==(pcs[j]<target))
}

spec fn recorded(ds:Seq<Declaration>,pcs:Seq<usize>,log:Seq<Stamp>) -> bool {
    forall |j:int| 0<=j<log.len() ==> (
        (#[trigger] log[j]).0==pcs[j]
        && log[j].1==if j==0 || pcs[j-1]<pcs[j] {cells(ds,j as nat).len() as int}
                      else {log[j-1].1 as int})
}

// The AST records all names of a local statement before registering
// its resource. Every binding with the same PC receives the same depth.
fn record(ds:&[Declaration],pcs:&[usize],target:usize,base:usize) -> (out:Vec<Stamp>)
    requires source(ds@,pcs@,target,base),
    ensures aligned(ds@,out@,target,base),recorded(ds@,pcs@,out@),
{
    let mut log:Vec<Stamp>=Vec::new();
    let mut depth=0;
    while log.len()<ds.len()
        invariant
            log.len()<=ds.len(),
            depth==cells(ds@,log@.len()).len()<=log.len(),
            source(ds@,pcs@,target,base),
            recorded(ds@,pcs@,log@),
        decreases ds.len()-log.len(),
    {
        let i=log.len();
        let pc=pcs[i];
        let saved=if i>0 && pcs[i-1]==pc { log[i-1].1 } else { depth };
        let ghost before=log@;
        log.push((pc,saved));
        assert forall |j:int| 0<=j<log.len() implies (
            (#[trigger] log@[j]).0==pcs@[j]
            && log@[j].1==if j==0 || pcs@[j-1]<pcs@[j] {cells(ds@,j as nat).len() as int}
                          else {log@[j-1].1 as int}) by {
            if j<i {assert(before[j]==log@[j]);}
            else if i>0 {assert(pcs@[i-1]<=pcs@[i as int]);}
        }
        if super::truth(&ds[i].value) {depth+=1;}
    }
    assert(by_pc(log@));
    log
}

fn reenter(ds:&[Declaration],pcs:&[usize],target:usize,base:usize)
    -> (out:(usize,CloseStack,Vec<Slot>))
    requires first(ds@,ds.len(),None),source(ds@,pcs@,target,base),
    ensures ({
        let (i,stack,calls)=out;
        let slots=cells(ds@,ds@.len());
        &&& i<=pcs.len()
        &&& forall |j:int| 0<=j<i ==> #[trigger] pcs@[j]<target
        &&& forall |j:int| i<=j<pcs.len() ==> #[trigger] pcs@[j]>=target
        &&& stack.registers@==regs(ds@,i as nat)
        &&& stack.values@==cells(ds@,i as nat)
        &&& stack.values.len()+calls.len()==slots.len()
        &&& forall |j:int| 0<=j<calls.len() ==> #[trigger] calls@[j]==slots[slots.len()-1-j]
    }),
{
    let log=record(ds,pcs,target,base);
    assert(log.len()==pcs.len());
    let (i,stack,calls)=backward(ds,&log,target,base);
    assert forall |j:int| 0<=j<i implies #[trigger] pcs@[j]<target by {
        assert(log@[j].0==pcs@[j]);
    }
    assert forall |j:int| i<=j<pcs.len() implies #[trigger] pcs@[j]>=target by {
        assert(log@[j].0==pcs@[j]);
    }
    (i,stack,calls)
}
}

verus! {
spec fn layout(ds:Seq<Declaration>,offset:usize) -> bool {
    &&& offset+ds.len()<=255
    &&& forall |j:int| 0<=j<ds.len() ==> (#[trigger] ds[j]).reg==offset+j
    &&& forall |j:int| 0<=j<ds.len() && active((#[trigger] ds[j]).value) ==>
        super::field_at(ds[j].vm,ds[j].value,true).is_some()
}

proof fn below(ds:Seq<Declaration>,offset:usize,n:nat)
    requires layout(ds,offset),n<=ds.len(),
    ensures regs(ds,n).len()==0 || regs(ds,n).last()<offset+n,
    decreases n,
{
    if n>0 {
        below(ds,offset,(n-1) as nat);
        assert(ds[n-1].reg==offset+n-1);
        if active(ds[n-1].value) {assert(regs(ds,n).last()==ds[n-1].reg);}
    }
}

proof fn admitted(ds:Seq<Declaration>,offset:usize,n:usize)
    requires layout(ds,offset),ds.len()==n,
    ensures first(ds,n,None),
{
    assert forall |j:nat| j<n implies #[trigger] super::reason(ds,j).is_none() by {
        below(ds,offset,j);
        assert(ds[j as int].reg==offset+j);
    }
}

// Flattening each Local to one PC per name, and each LocalFunction to one
// PC, projects the nonterminal label pre-scan to a count of bindings.
fn compiled(ds:&[Declaration],pcs:&[usize],target:usize,offset:usize)
    -> (out:(usize,CloseStack,Vec<Slot>))
    requires
        layout(ds@,offset),
        pcs.len()==ds.len(),
        forall |i:int,j:int| 0<=i<j<pcs.len() ==> #[trigger] pcs@[i]<=#[trigger] pcs@[j],
    ensures ({
        let (level,stack,calls)=out;
        let slots=cells(ds@,ds@.len());
        let prefix=(level-offset) as nat;
        &&& offset<=level<=offset+ds.len()
        &&& forall |j:int| 0<=j<prefix ==> #[trigger] pcs@[j]<target
        &&& forall |j:int| prefix<=j<pcs.len() ==> #[trigger] pcs@[j]>=target
        &&& stack.registers@==regs(ds@,prefix)
        &&& stack.values@==cells(ds@,prefix)
        &&& stack.values.len()+calls.len()==slots.len()
        &&& forall |j:int| 0<=j<calls.len() ==> #[trigger] calls@[j]==slots[slots.len()-1-j]
        &&& level==offset+ds.len() ==> calls.len()==0
    }),
{
    let mut i=0;
    while i<pcs.len() && pcs[i]<target
        invariant
            i<=pcs.len(),
            forall |j:int| 0<=j<i ==> #[trigger] pcs@[j]<target,
        decreases pcs.len()-i,
    {
        i+=1;
    }
    assert forall |j:int| i<=j<pcs.len() implies #[trigger] pcs@[j]>=target by {
        assert(pcs@[i as int]>=target);
    }
    let level=offset+i;
    proof {
        assert forall |j:int| 0<=j<ds.len() && active((#[trigger] ds@[j]).value)
            implies ((ds@[j].reg<level)==(pcs@[j]<target)) by {
            assert(ds@[j].reg==offset+j);
        }
        admitted(ds@,offset,ds.len());
    }
    let (cut,stack,calls)=reenter(ds,pcs,target,level);
    proof {
        if cut<i {assert(pcs@[cut as int]<target);}
        if i<cut {assert(pcs@[i as int]>=target);}
        assert(i==cut);
    }
    (level,stack,calls)
}
}

#[path = "shadow.rs"]
mod shadow;
