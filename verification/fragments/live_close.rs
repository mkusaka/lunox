//! CLOSE detaches register cells and rebinds only the active suffix.
use super::{Value,Slot,CloseStack,sorted,drain};
use vstd::prelude::*;

verus! {
    fn rebind_closers(
        registers: &[usize],
        cells: &mut [Slot],
        current: &[Slot],
        base: usize,
    ) -> (out: Option<()>)
        requires
            registers.len()==old(cells).len(),
            sorted(registers@),
            forall |j:int| 0<=j<registers.len() ==> #[trigger] registers@[j]<current.len(),
        ensures
            out.is_some(), final(cells).len()==old(cells).len(),
            forall |j:int| 0<=j<registers.len() ==> #[trigger] final(cells)@[j] ==
                if registers@[j]>=base {current@[registers@[j] as int]} else {old(cells)@[j]},
    {
        // START RUST
        let mut i = registers.len();
        while i != 0
            invariant
                i<=registers.len()==cells.len()==old(cells).len(),
                sorted(registers@),
                forall |j:int| 0<=j<registers.len() ==> #[trigger] registers@[j]<current.len(),
                forall |j:int| 0<=j<i ==> #[trigger] cells@[j]==old(cells)@[j],
                forall |j:int| i<=j<registers.len() ==> #[trigger] cells@[j]==current@[registers@[j] as int]
                    && registers@[j]>=base,
            decreases i,
        {
            i -= 1;
            let reg = registers[i];
            if reg < base {
                return Some(());
            }
            *cells.get_mut(i)? = current.get(reg)?.clone();
        }
        Some(())
        // END RUST
    }
}

verus! {
pub(super) open spec fn covers(heap:Seq<Value>,slot:Slot) -> bool {
    slot is Token && slot->Token_0 < heap.len() && slot->Token_0 <= usize::MAX
}

pub(super) open spec fn ready(current:Seq<Slot>,heaps:Seq<Vec<Value>>) -> bool {
    forall |j:int,k:int| 0<=j<current.len() && 0<=k<heaps.len() ==>
        covers(#[trigger] heaps[k]@,#[trigger] current[j])
}

pub(super) open spec fn sample(regs:Seq<usize>,current:Seq<Slot>,heaps:Seq<Vec<Value>>,j:int) -> Value {
    let reg=regs[regs.len()-1-j];
    let slot=current[reg as int];
    heaps[j]@[slot->Token_0 as int]
}

spec fn observed(regs:Seq<usize>,base:usize,current:Seq<Slot>,heaps:Seq<Vec<Value>>,results:Seq<Value>) -> bool {
    forall |j:int| 0<=j<results.len() ==> #[trigger] results[j]==sample(regs,current,heaps,j)
        && regs[regs.len()-1-j]>=base
}

// Each snapshot is taken immediately before the corresponding call.
// The cells can change arbitrarily between callbacks, even if two
// registrations happen to designate the same address.
fn observe(stack:&mut CloseStack,base:usize,current:&[Slot],heaps:&[Vec<Value>])
    -> (out:Option<Vec<Value>>)
    requires
        old(stack).registers.len()==old(stack).values.len()<=heaps.len(),
        sorted(old(stack).registers@),ready(current@,heaps@),
        forall |j:int| 0<=j<old(stack).registers.len() ==>
            #[trigger] old(stack).registers@[j]<current.len(),
    ensures
        out.is_some(),
        out.unwrap().len()+final(stack).registers.len()==old(stack).registers.len(),
        final(stack).registers@==old(stack).registers@.take(final(stack).registers.len() as int),
        final(stack).values@==old(stack).values@.take(final(stack).registers.len() as int),
        forall |j:int| 0<=j<final(stack).registers.len() ==> #[trigger] old(stack).registers@[j]<base,
        observed(old(stack).registers@,base,current@,heaps@,out.unwrap()@),
{
    let ghost regs=stack.registers@;
    rebind_closers(&stack.registers,&mut stack.values,current,base)?;
    let ghost cells=stack.values@;
    let order=drain(stack,base);
    let ghost n=stack.registers.len();
    assert(stack.values@ =~= old(stack).values@.take(n as int));
    assert forall |j:int| 0<=j<order.len() implies
        #[trigger] order@[j]==current@[regs[regs.len()-1-j] as int] by {
        assert(order@[j]==cells[regs.len()-1-j]);
    }
    let mut results=Vec::new();
    while results.len()<order.len()
        invariant
            ready(current@,heaps@),
            results.len()<=order.len()<=regs.len()<=heaps.len(),
            forall |j:int| 0<=j<regs.len() ==> #[trigger] regs[j]<current.len(),
            forall |j:int| 0<=j<order.len() ==>
                #[trigger] order@[j]==current@[regs[regs.len()-1-j] as int],
            forall |j:int| 0<=j<results.len() ==>
                #[trigger] results@[j]==heaps@[j]@[order@[j]->Token_0 as int],
        decreases order.len()-results.len(),
    {
        let i=results.len();
        proof {
            let k=regs.len()-1-i;
            assert(order@[i as int]==current@[regs[k] as int]);
            assert(covers(heaps@[i as int]@,current@[regs[k] as int]));
            assert(covers(heaps@[i as int]@,order@[i as int]));
        }
        let Value::Token(id)=order[i] else { return None; };
        assert(id < heaps[i as int]@.len());
        assert(id as usize as int == id as int);
        results.push(heaps[i][id as usize]);
        assert(results@[i as int]==heaps@[i as int]@[order@[i as int]->Token_0 as int]);
    }
    assert forall |j:int| 0<=j<results.len() implies #[trigger] results@[j]==sample(regs,current@,heaps@,j)
        && regs[regs.len()-1-j]>=base by {
        assert(order@[j]==current@[regs[regs.len()-1-j] as int]);
        assert(results@[j]==heaps@[j]@[order@[j]->Token_0 as int]);
    }
    assert(observed(regs,base,current@,heaps@,results@));
    Some(results)
}
}

verus! {
// Re-index the observations for a stack that pops from the end. This
// is a projection used by the recovery proof, not a runtime allocation.
pub(super) fn project(stack:&mut CloseStack,current:&[Slot],heaps:&[Vec<Value>])
    -> (out:Option<CloseStack>)
    requires
        old(stack).registers.len()==old(stack).values.len()<=heaps.len(),
        sorted(old(stack).registers@),ready(current@,heaps@),
        forall |j:int| 0<=j<old(stack).registers.len() ==>
            #[trigger] old(stack).registers@[j]<current.len(),
    ensures
        out.is_some(), final(stack).registers.len()==0, final(stack).values.len()==0,
        out.unwrap().registers@==old(stack).registers@,
        out.unwrap().values.len()==old(stack).registers.len(),
        forall |j:int| 0<=j<old(stack).registers.len() ==>
            #[trigger] out.unwrap().values@[j]==sample(old(stack).registers@,current@,heaps@,
                old(stack).registers.len()-1-j),
{
    let registers=stack.registers.clone();
    let mut order=observe(stack,0,current,heaps)?;
    if stack.registers.len()!=0 {
        assert(old(stack).registers@[0]<0);
    }
    let mut values=Vec::new();
    while !order.is_empty()
        invariant
            values.len()+order.len()==registers.len(),
            forall |j:int| 0<=j<order.len() ==>
                #[trigger] order@[j]==sample(registers@,current@,heaps@,j),
            forall |j:int| 0<=j<values.len() ==>
                #[trigger] values@[j]==sample(registers@,current@,heaps@,registers.len()-1-j),
        decreases order.len(),
    {
        let item=order.pop()?;
        assert(item==sample(registers@,current@,heaps@,order.len() as int));
        values.push(item);
    }
    Some(CloseStack{registers,values})
}
}

#[path = "detach.rs"]
mod detach;
