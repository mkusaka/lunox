//! Pointwise refinement of env.locals for successful backward goto.
//! A name is an interned identity here. A slot denotes an address, not
//! the object currently in the cell. Mutating a captured cell is allowed.
use super::{Declaration,CloseStack,Slot,compiled,layout,cells,regs};
use vstd::prelude::*;

verus! {
type Entry=Option<Slot>;
type Log=(usize,Entry);

spec fn lookup(ds:Seq<Declaration>,names:Seq<usize>,key:usize,initial:Entry,n:nat) -> Entry
    decreases n,
{
    if n==0 {initial}
    else if names[n-1]==key {Some(ds[n-1].cell)}
    else {lookup(ds,names,key,initial,(n-1) as nat)}
}

spec fn saved(ds:Seq<Declaration>,names:Seq<usize>,pcs:Seq<usize>,
              key:usize,initial:Entry,i:nat) -> Entry
    decreases i,
{
    if i==0 || pcs[i-1]!=pcs[i as int] {lookup(ds,names,key,initial,i)}
    else {saved(ds,names,pcs,key,initial,(i-1) as nat)}
}

spec fn recorded(ds:Seq<Declaration>,names:Seq<usize>,pcs:Seq<usize>,
                 key:usize,initial:Entry,log:Seq<Log>) -> bool {
    forall |j:int| 0<=j<log.len() ==> (
        (#[trigger] log[j]).0==names[j]
        && (names[j]==key ==> log[j].1==saved(ds,names,pcs,key,initial,j as nat)))
}

fn bind(ds:&[Declaration],names:&[usize],pcs:&[usize],key:usize,initial:Entry)
    -> (out:(Entry,Vec<Log>))
    requires names.len()==ds.len()==pcs.len(),
    ensures
        out.0==lookup(ds@,names@,key,initial,ds@.len()),
        out.1.len()==ds.len(),
        recorded(ds@,names@,pcs@,key,initial,out.1@),
{
    let mut current=initial;
    let mut before=initial;
    let mut log:Vec<Log>=Vec::new();
    while log.len()<names.len()
        invariant
            log.len()<=names.len()==ds.len()==pcs.len(),
            current==lookup(ds@,names@,key,initial,log@.len()),
            log.len()>0 ==> before==saved(ds@,names@,pcs@,key,initial,(log.len()-1) as nat),
            recorded(ds@,names@,pcs@,key,initial,log@),
        decreases names.len()-log.len(),
    {
        let i=log.len();
        if i==0 || pcs[i-1]!=pcs[i] { before=current; }
        assert(before==saved(ds@,names@,pcs@,key,initial,i as nat));
        let ghost earlier=log@;
        log.push((names[i],before));
        if names[i]==key { current=Some(ds[i].cell); }
        assert forall |j:int| 0<=j<log.len() implies (
            (#[trigger] log@[j]).0==names@[j]
            && (names@[j]==key ==> log@[j].1==saved(ds@,names@,pcs@,key,initial,j as nat))) by {
            if j<i {assert(earlier[j]==log@[j]);}
        }
    }
    (current,log)
}

spec fn clean(names:Seq<usize>,key:usize,cut:nat,n:nat) -> bool {
    forall |j:int| cut<=j<n ==> #[trigger] names[j]!=key
}

// The first occurrence in the removed suffix carries the binding at
// the target. The same holds for repeated names within that statement.
proof fn first_saved(ds:Seq<Declaration>,names:Seq<usize>,pcs:Seq<usize>,
                     key:usize,initial:Entry,cut:nat,n:nat)
    requires
        names.len()==ds.len()==pcs.len(),
        cut<=n<=ds.len(),
        0<cut<pcs.len() ==> pcs[cut-1]!=pcs[cut as int],
        clean(names,key,cut,n),
    ensures
        lookup(ds,names,key,initial,n)==lookup(ds,names,key,initial,cut),
        n<ds.len() ==> saved(ds,names,pcs,key,initial,n)==lookup(ds,names,key,initial,cut),
    decreases n,
{
    if n>cut {
        first_saved(ds,names,pcs,key,initial,cut,(n-1) as nat);
        assert(names[n-1]!=key);
    }
}

// Reverse drain. An unmatched name leaves the visible binding intact.
fn rollback(log:&[Log],key:usize,cut:usize,current:Entry) -> (out:Entry)
    requires cut<=log.len(),
    ensures
        (forall |j:int| cut<=j<log.len() ==> (#[trigger] log@[j]).0!=key) ==> out==current,
        forall |j:int| cut<=j<log.len() && (#[trigger] log@[j]).0==key
            && (forall |k:int| cut<=k<j ==> (#[trigger] log@[k]).0!=key)
            ==> out==log@[j].1,
{
    let mut i=log.len();
    let mut result=current;
    while i>cut
        invariant
            cut<=i<=log.len(),
            (forall |j:int| i<=j<log.len() ==> (#[trigger] log@[j]).0!=key) ==> result==current,
            forall |j:int| i<=j<log.len() && (#[trigger] log@[j]).0==key
                && (forall |k:int| i<=k<j ==> (#[trigger] log@[k]).0!=key)
                ==> result==log@[j].1,
        decreases i-cut,
    {
        i-=1;
        if log[i].0==key {result=log[i].1;}
        assert forall |j:int| i<=j<log.len() && (#[trigger] log@[j]).0==key
            && (forall |k:int| i<=k<j ==> (#[trigger] log@[k]).0!=key)
            implies result==log@[j].1 by {
            if j>i {assert(log@[i as int].0!=key);}
        }
    }
    result
}
}

verus! {
proof fn earliest(names:Seq<usize>,key:usize,cut:nat,n:nat)
    requires cut<=n<=names.len(),!clean(names,key,cut,n),
    ensures exists |j:int| cut<=j<n && #[trigger] names[j]==key && clean(names,key,cut,j as nat),
    decreases n,
{
    assert(cut<n);
    if clean(names,key,cut,(n-1) as nat) {
        assert(names[n-1]==key) by {
            if names[n-1]!=key {
                assert forall |j:int| cut<=j<n implies #[trigger] names[j]!=key by {
                    if j<n-1 {assert(names[j]!=key);}
                }
            }
        }
    } else {
        earliest(names,key,cut,(n-1) as nat);
    }
}

fn restore(ds:&[Declaration],names:&[usize],pcs:&[usize],key:usize,initial:Entry,cut:usize)
    -> (out:Entry)
    requires
        names.len()==ds.len()==pcs.len(),
        cut<=ds.len(),
        0<cut<pcs.len() ==> pcs@[cut-1]!=pcs@[cut as int],
    ensures out==lookup(ds@,names@,key,initial,cut as nat),
{
    let (current,log)=bind(ds,names,pcs,key,initial);
    let result=rollback(&log,key,cut,current);
    proof {
        if clean(names@,key,cut as nat,names@.len()) {
            first_saved(ds@,names@,pcs@,key,initial,cut as nat,names@.len());
            assert forall |j:int| cut<=j<log.len() implies (#[trigger] log@[j]).0!=key by {
                assert(names@[j]!=key);
            }
        } else {
            earliest(names@,key,cut as nat,names@.len());
            let j=choose |j:int| cut<=j<names.len() && #[trigger] names@[j]==key
                && clean(names@,key,cut as nat,j as nat);
            first_saved(ds@,names@,pcs@,key,initial,cut as nat,j as nat);
            assert(log@[j].0==key);
            assert forall |k:int| cut<=k<j implies (#[trigger] log@[k]).0!=key by {
                assert(names@[k]!=key);
            }
            assert(result==log@[j].1);
        }
    }
    result
}

// A callback error exits the block before any replay. This projection
// describes the joint post-state when the entire suffix closes successfully.
fn after_jump(ds:&[Declaration],names:&[usize],pcs:&[usize],key:usize,initial:Entry,
              target:usize,offset:usize) -> (out:(Entry,usize,CloseStack,Vec<Slot>))
    requires
        layout(ds@,offset),
        names.len()==pcs.len()==ds.len(),
        forall |i:int,j:int| 0<=i<j<pcs.len() ==> #[trigger] pcs@[i]<=#[trigger] pcs@[j],
    ensures ({
        let (entry,cut,stack,calls)=out;
        let slots=cells(ds@,ds@.len());
        &&& cut<=ds.len()
        &&& forall |j:int| 0<=j<cut ==> #[trigger] pcs@[j]<target
        &&& forall |j:int| cut<=j<pcs.len() ==> #[trigger] pcs@[j]>=target
        &&& entry==lookup(ds@,names@,key,initial,cut as nat)
        &&& stack.registers@==regs(ds@,cut as nat)
        &&& stack.values@==cells(ds@,cut as nat)
        &&& stack.values.len()+calls.len()==slots.len()
        &&& forall |j:int| 0<=j<calls.len() ==> #[trigger] calls@[j]==slots[slots.len()-1-j]
    }),
{
    let (level,stack,calls)=compiled(ds,pcs,target,offset);
    let cut=level-offset;
    if cut>0 && cut<pcs.len() {
        assert(pcs@[cut-1]<target);
        assert(pcs@[cut as int]>=target);
    }
    let entry=restore(ds,names,pcs,key,initial,cut);
    (entry,cut,stack,calls)
}
}
