//! Dense address model of the fresh slots allocated by CLOSE.
//! Allocation extends the heap, so retained aliases keep their addresses.
use super::{Value,Slot,CloseStack,covers,sorted,rebind_closers};
use vstd::prelude::*;

verus! {
spec fn valid(heap:Seq<Value>,regs:Seq<Slot>) -> bool {
    forall |j:int| 0<=j<regs.len() ==> covers(heap,#[trigger] regs[j])
}

spec fn read(heap:Seq<Value>,addr:Slot) -> Value {
    heap[addr->Token_0 as int]
}

spec fn copied(before:Seq<Value>,old_regs:Seq<Slot>,heap:Seq<Value>,
               regs:Seq<Slot>,base:usize,end:usize) -> bool {
    &&& base<=end<=regs.len()==old_regs.len()
    &&& heap.len()==before.len()+end-base
    &&& heap.take(before.len() as int)==before
    &&& valid(heap,regs)
    &&& forall |j:int| 0<=j<regs.len() ==> (
        read(heap,#[trigger] regs[j])==read(before,old_regs[j])
        && (if base<=j<end {regs[j]->Token_0==before.len()+j-base}
            else {regs[j]==old_regs[j]}))
}

fn detach(heap:&mut Vec<Value>,regs:&mut [Slot],base:usize)
    requires
        base<=old(regs).len(),
        valid(old(heap)@,old(regs)@),
        old(heap).len()+old(regs).len()-base<=usize::MAX,
        old(heap).len()+old(regs).len()-base<=u64::MAX,
    ensures
        copied(old(heap)@,old(regs)@,final(heap)@,final(regs)@,base,final(regs).len()),
{
    let ghost before=heap@;
    let ghost original=regs@;
    assert(before.take(before.len() as int) =~= before);
    let mut i=base;
    while i<regs.len()
        invariant
            before==old(heap)@,original==old(regs)@,
            valid(before,original),
            before.len()+original.len()-base<=usize::MAX,
            before.len()+original.len()-base<=u64::MAX,
            copied(before,original,heap@,regs@,base,i),
        decreases regs.len()-i,
    {
        let slot=regs[i];
        assert(covers(heap@,slot));
        let id=match slot {
            Value::Token(addr)=>addr as usize,
            _=>{unreachable!()}
        };
        let value=heap[id];
        let next=heap.len();
        let ghost prev=heap@;
        let ghost old_cells=regs@;
        assert(value==read(before,original[i as int]));
        heap.push(value);
        regs[i]=Value::Token(next as u64);
        assert(heap@.take(before.len() as int) =~= before);
        assert forall |j:int| 0<=j<regs.len() implies (
            covers(heap@,#[trigger] regs@[j])
            && read(heap@,regs@[j])==read(before,original[j])
            && (if base<=j<i+1 {regs@[j]->Token_0==before.len()+j-base}
                else {regs@[j]==original[j]})) by {
            if j!=i {
                assert(regs@[j]==old_cells[j]);
                assert(covers(prev,old_cells[j]));
                assert(read(heap@,regs@[j])==read(prev,old_cells[j]));
            }
        }
        i+=1;
    }
}
}

verus! {
spec fn assigned(order:Seq<usize>,slots:Seq<Slot>,regs:Seq<Slot>) -> bool {
    &&& order.len()==slots.len()
    &&& forall |j:int| 0<=j<order.len() ==> (#[trigger] order[j]<regs.len()
        && slots[j]==regs[order[j] as int])
}

// Compose fresh allocation with the runtime's rebind loop. The register
// file and the closer stack designate the same cells after the cut.
fn prepare(stack:&mut CloseStack,heap:&mut Vec<Value>,regs:&mut [Slot],base:usize)
    -> (out:Option<()>)
    requires
        base<=old(regs).len(),
        valid(old(heap)@,old(regs)@),
        old(heap).len()+old(regs).len()-base<=usize::MAX,
        old(heap).len()+old(regs).len()-base<=u64::MAX,
        sorted(old(stack).registers@),
        assigned(old(stack).registers@,old(stack).values@,old(regs)@),
    ensures
        out.is_some(),
        copied(old(heap)@,old(regs)@,final(heap)@,final(regs)@,base,final(regs).len()),
        final(stack).registers@==old(stack).registers@,
        assigned(final(stack).registers@,final(stack).values@,final(regs)@),
        forall |j:int| 0<=j<old(stack).values.len() ==>
            read(final(heap)@,#[trigger] final(stack).values@[j])
            ==read(old(heap)@,old(stack).values@[j]),
{
    detach(heap,regs,base);
    assert forall |j:int| 0<=j<stack.registers.len() implies
        #[trigger] stack.registers@[j]<regs.len() by {
        assert(stack.registers@[j]<old(regs).len());
    }
    rebind_closers(&stack.registers,&mut stack.values,regs,base)?;
    assert forall |j:int| 0<=j<stack.registers.len() implies
        (#[trigger] stack.registers@[j]<regs.len()
            && stack.values@[j]==regs@[stack.registers@[j] as int]) by {
        let r=stack.registers@[j] as int;
        if r<base { assert(regs@[r]==old(regs)@[r]); }
    }
    assert forall |j:int| 0<=j<stack.values.len() implies
        read(heap@,#[trigger] stack.values@[j])==read(old(heap)@,old(stack).values@[j]) by {
        let r=stack.registers@[j] as int;
        assert(stack.values@[j]==regs@[r]);
        assert(old(stack).values@[j]==old(regs)@[r]);
    }
    Some(())
}

// Any write through a detached register changes only that cell. All
// previously captured addresses retain their value, even with aliases
// among the old registers or across the cut.
proof fn isolated(before:Seq<Value>,prior:Seq<Slot>,heap:Seq<Value>,regs:Seq<Slot>,
                  base:usize,end:usize,i:int,replacement:Value)
    requires
        valid(before,prior),copied(before,prior,heap,regs,base,end),
        end==regs.len(),base<=i<end,
    ensures ({
        let updated=heap.update(regs[i]->Token_0 as int,replacement);
        &&& read(updated,regs[i])==replacement
        &&& updated.take(before.len() as int)==before
        &&& forall |j:int| 0<=j<regs.len() && j!=i ==>
            read(updated,#[trigger] regs[j])==read(before,prior[j])
    }),
{
    let idx=regs[i]->Token_0 as int;
    assert(covers(heap,regs[i]));
    assert(idx==before.len()+i-base);
    let updated=heap.update(idx,replacement);
    assert(updated.take(before.len() as int) =~= before);
    assert forall |j:int| 0<=j<regs.len() && j!=i implies
        read(updated,#[trigger] regs[j])==read(before,prior[j]) by {
        if j<base {
            assert(regs[j]==prior[j]);
            assert(covers(before,prior[j]));
        }
        assert(regs[j]->Token_0!=idx);
    }
}
}
