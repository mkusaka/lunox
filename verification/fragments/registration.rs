//! Admission and order of to-be-closed locals. Errors preserve the
//! already committed prefix. Only diagnostic formatting is projected.
use super::{Fault,capacity,current_error,handled,recover_tables,ready,sample};
use super::{Lua,Value,Slot,CloseStack,field_at,sorted};
use crate::closing::{close_register_in_order, push_close_register};
use crate::drain;
use vstd::prelude::*;
use Value::{Nil,Bool};

verus! {
enum Reason { Order, NotClosable }
type Result<T> = core::result::Result<T,Reason>;

spec fn active(value:Value) -> bool { value!=Nil && value!=Bool(false) }

    fn truth(v: &Value) -> (out: bool)
        ensures out==active(*v),
    {
        // START RUST
        !matches!(v, Nil | Bool(false))
        // END RUST
    }

impl Lua {
    fn needs_close(&self, name: &str, value: &Value) -> (out: Result<bool>)
        ensures out==if !active(*value) {Ok(false)}
            else if field_at(*self,*value,true).is_none() {Err(Reason::NotClosable)}
            else {Ok(true)},
    {
        // START RUST
        if !truth(value) {
            return Ok(false);
        }
        if self.metamethod(value, "__close").is_none() {
            return Err(Reason::NotClosable);
        }
        Ok(true)
        // END RUST
    }
}

spec fn allowed(regs:Seq<usize>,reg:usize) -> bool {
    regs.len()==0 || regs.last()<reg
}

impl CloseStack {
    fn add(&mut self, vm: &Lua, reg: usize, cell: &Slot, value: &Value, name: &str) -> (out: Result<()>)
        requires old(self).values.len()==old(self).registers.len()<usize::MAX,
        ensures ({
            let regs=old(self).registers@;
            let cells=old(self).values@;
            &&& out==if !allowed(regs,reg) {Err(Reason::Order)}
                else if active(*value) && field_at(*vm,*value,true).is_none() {Err(Reason::NotClosable)}
                else {Ok(())}
            &&& if out.is_ok() && active(*value) {
                final(self).registers@==regs.push(reg) && final(self).values@==cells.push(*cell)
            } else {
                final(self).registers@==regs && final(self).values@==cells
            }
        }),
    {
        if !close_register_in_order(&self.registers, reg) {
            return Err(Reason::Order);
        }
        if vm.needs_close(name, value)? {
            push_close_register(&mut self.registers, &mut self.values, reg, cell.clone());
        }
        Ok(())
    }
}
// TBC selects both the live value and slot identity from A. The
// registration gate commits neither vector on order or closability error.
fn register_tbc_slot(
    stack: &mut CloseStack, vm: &Lua, reg: usize, register_cells: &[Slot],
    register_values: &[Value], name: &str,
) -> (out: Result<()>)
    requires
        reg < register_cells@.len() == register_values@.len(),
        old(stack).values.len() == old(stack).registers.len() < usize::MAX,
    ensures ({
        let value = register_values@[reg as int];
        let cell = register_cells@[reg as int];
        let regs = old(stack).registers@;
        let cells = old(stack).values@;
        &&& out == if !allowed(regs, reg) { Err(Reason::Order) }
            else if active(value) && field_at(*vm, value, true).is_none() {
                Err(Reason::NotClosable)
            } else { Ok(()) }
        &&& final(stack).registers@ == if out.is_ok() && active(value) {
            regs.push(reg)
        } else { regs }
        &&& final(stack).values@ == if out.is_ok() && active(value) {
            cells.push(cell)
        } else { cells }
    }),
{
    stack.add(vm, reg, &register_cells[reg], &register_values[reg], name)
}

}

verus! {
struct Declaration {
    vm:Lua,
    reg:usize,
    cell:Slot,
    value:Value,
}

spec fn regs(ds:Seq<Declaration>,n:nat) -> Seq<usize>
    decreases n,
{
    if n==0 {Seq::empty()}
    else {
        let prior=regs(ds,(n-1) as nat);
        if active(ds[n-1].value) {prior.push(ds[n-1].reg)} else {prior}
    }
}

spec fn cells(ds:Seq<Declaration>,n:nat) -> Seq<Slot>
    decreases n,
{
    if n==0 {Seq::empty()}
    else {
        let prior=cells(ds,(n-1) as nat);
        if active(ds[n-1].value) {prior.push(ds[n-1].cell)} else {prior}
    }
}

spec fn reason(ds:Seq<Declaration>,i:nat) -> Option<Reason> {
    let d=ds[i as int];
    if !allowed(regs(ds,i),d.reg) {Some(Reason::Order)}
    else if active(d.value) && field_at(d.vm,d.value,true).is_none() {Some(Reason::NotClosable)}
    else {None}
}

spec fn first(ds:Seq<Declaration>,i:usize,err:Option<Reason>) -> bool {
    &&& i<=ds.len()
    &&& (forall |j:nat| j<i ==> #[trigger] reason(ds,j).is_none())
    &&& err==if i<ds.len() {reason(ds,i as nat)} else {None}
    &&& err.is_none()==(i==ds.len())
}

proof fn extend(prior:Seq<usize>,next:usize)
    requires sorted(prior),allowed(prior,next),
    ensures sorted(prior.push(next)),
{
    let all=prior.push(next);
    assert forall |i:int,j:int| 0<=i<j<all.len() implies
        #[trigger] all[i]<#[trigger] all[j] by {
        if j==prior.len() {
            if i<prior.len()-1 { assert(prior[i]<prior[prior.len()-1]); }
            assert(all[i]==prior[i]);
        } else {
            assert(prior[i]<prior[j]);
        }
    }
}

fn declare(stack:&mut CloseStack,ds:&[Declaration]) -> (out:(usize,Option<Reason>))
    requires old(stack).registers.len()==0 && old(stack).values.len()==0,
    ensures
        first(ds@,out.0,out.1),
        sorted(final(stack).registers@),
        final(stack).registers@==regs(ds@,out.0 as nat),
        final(stack).values@==cells(ds@,out.0 as nat),
        final(stack).registers.len()==final(stack).values.len()<=out.0,
{
    let mut i=0;
    while i<ds.len()
        invariant
            stack.registers.len()==stack.values.len()<=i<=ds.len(),
            sorted(stack.registers@),
            stack.registers@==regs(ds@,i as nat),
            stack.values@==cells(ds@,i as nat),
            forall |j:nat| j<i ==> #[trigger] reason(ds@,j).is_none(),
        decreases ds.len()-i,
    {
        let d=&ds[i];
        let ghost prev=stack.registers@;
        if let Err(e)=stack.add(&d.vm,d.reg,&d.cell,&d.value,"v") {
            assert(reason(ds@,i as nat)==Some(e));
            return (i,Some(e));
        }
        assert(reason(ds@,i as nat).is_none());
        proof {
            if active(d.value) { extend(prev,d.reg); }
        }
        i+=1;
    }
    (i,None)
}

// Resolve the declarations up to the earliest failure. On either exit,
// unwind only the committed prefix, in reverse registration order.
fn ordered(ds:&[Declaration]) -> (out:(usize,Option<Reason>,Vec<Slot>))
    ensures
        first(ds@,out.0,out.1),
        out.2.len()==cells(ds@,out.0 as nat).len(),
        forall |j:int| 0<=j<out.2.len() ==> #[trigger] out.2@[j]==
            cells(ds@,out.0 as nat)[out.2.len()-1-j],
{
    let mut stack=CloseStack{registers:Vec::new(),values:Vec::new()};
    let (n,err)=declare(&mut stack,ds);
    let ghost registered=stack.registers@;
    let calls=drain(&mut stack,0);
    if stack.registers.len()!=0 {
        assert(registered[0]<0);
    }
    (n,err,calls)
}
}

verus! {

proof fn unique(ds:Seq<Declaration>,i:usize,e:Option<Reason>,j:usize,f:Option<Reason>)
    requires first(ds,i,e),first(ds,j,f),
    ensures i==j && e==f,
{
    if i<j {assert(reason(ds,i as nat).is_none());}
    if j<i {assert(reason(ds,j as nat).is_none());}
}

// Compose the earliest rejected declaration with the mutable protected
// recovery trace. The failed declaration and the suffix have no methods
// to invoke. Registered cells may have changed since declaration time.
fn rejected(ds:&[Declaration],stop:usize,why:Reason,current:&[Slot],heaps:&[Vec<Value>],
            handler:Value,initial:&Fault,states:&[Lua],faults:Vec<Option<Fault>>,
            depth:usize,thread:usize,finalizing:bool,overflow:Value,exhausted:Value)
    -> (out:Option<(Vec<(bool,Value)>,Vec<super::super::super::Call>,Value)>)
    requires
        first(ds@,stop,Some(why)),
        regs(ds@,stop as nat).len()==states.len()==faults.len()<usize::MAX,
        states.len()<=heaps.len(),ready(current@,heaps@),
        forall |j:int| 0<=j<states.len() ==> #[trigger] regs(ds@,stop as nat)[j]<current.len(),
        initial.replies.len()>=capacity(depth as int),
        forall |j:int| 0<=j<states.len() && (#[trigger] faults@[j]).is_some() ==>
            faults@[j].unwrap().replies.len()>=capacity(depth as int),
    ensures
        out.is_some(),
        ({
            let start=handled(*initial,depth,exhausted).handled;
            let (events,calls,result)=out.unwrap();
            &&& calls.len()==regs(ds@,stop as nat).len()
            &&& events.len()==calls.len()+1 && events@.last().1==result
            &&& result==current_error(start,faults@,depth,exhausted,states@.len())
            &&& forall |j:int| 0<=j<states.len() ==> (
                #[trigger] calls@[j].value==sample(regs(ds@,stop as nat),current@,heaps@,j)
                && calls@[j].error==current_error(start,faults@,depth,exhausted,j as nat)
                && events@[j].1==calls@[j].error
                && events@[j+1].0==faults@[j].is_some())
        }),
{
    let mut stack=CloseStack{registers:Vec::new(),values:Vec::new()};
    let (n,err)=declare(&mut stack,ds);
    proof { unique(ds@,stop,Some(why),n,err); }
    recover_tables(&mut stack,current,heaps,handler,initial,states,faults,depth,depth,
                   thread,finalizing,overflow,exhausted)
}
}

#[path = "reentry.rs"]
mod reentry;
