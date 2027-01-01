//! Delivery for exiting tail calls and native tails that retain the Lua frame.
use super::*;

verus! {

// The heap transition identifies `caller` as the surviving Lua activation.
// Its callee reply is supplied whole, before adaptation to the caller's
// pending destination. The popped frame never receives that reply.
#[verifier::spinoff_prover]
fn exiting_tail_return(vm: &mut Lua,r: &mut Frame,caller: &mut Frame,ins: Instruction,reply: Values)
    -> (out: (Result<Option<Step>>,Result<()>))
    requires ins_ok(ins), 0 < old(r).pc < 1_000_000_000, old(r).no_closers,
        ins.ra < old(r).regs@.len(),
        old(r).regs@[ins.ra as int] is Function || old(r).regs@[ins.ra as int] is Native || old(vm).unit is Ok,
        ins.rb == 0 ==> old(r).top is Some,
        in_stack(*old(r),ins.ra+1,if ins.rb == 0 { old(r).top->0 as int } else { ins.ra+ins.rb }),
        old(vm).keeps_caller ==> old(r).tail_return is Ok && !old(r).tail_return->Ok_0,
        can_accept(*old(caller),reply@),
    ensures ({
        let base = ins.ra;
        let callee = old(r).regs@[base as int];
        let end = if ins.rb == 0 { old(r).top->0 as int } else { base + ins.rb };
        &&& out.0 matches Ok(Some(Step::End(ByteExit::TailCall(f,args)))) && f == callee
            && args@ == stack(*old(r)).subrange(base+1,end)
        &&& delivered(*old(caller),*final(caller),reply@,out.1)
    }),
{
    let exit = tail_window(vm,r,ins);
    let result = deliver_lua_return(caller,reply);
    (exit,result)
}

// The stack kernel realizes the destination consumed by deliver_lua_return.
// `r` projects that stack; only the model's arbitrary result-store answer
// is replaced. The following RETURN is fetched from the retained PC.
#[verifier::spinoff_prover]
fn retained_tail_return<C: stacks::Cells>(vm: &mut Lua, r: &mut Frame,
    c: &mut C, spill: &mut stacks::Spill, extent: &mut usize, top: &mut Option<usize>,
    code: &[(Opcode, Instruction)], base: usize, reply: Values) -> (out: Result<Option<Step>>)
    requires inv(*old(r)), code.len() == old(r).codelen, old(r).pc < code.len(),
        forall |i: int| 0 <= i < code.len() ==> ins_ok(#[trigger] code@[i].1),
        code@[old(r).pc as int].0 == Opcode::Return,
        code@[old(r).pc as int].1.ra == base && code@[old(r).pc as int].1.rb == 0,
        old(r).suspension.waiting == Some(Destination::Results(base, 0)),
        old(r).no_closers,
        refines(*old(c), *old(spill), *old(extent), *old(top), *old(r)),
        base <= old(c).view().len(), old(c).view().len() + *old(extent) + reply@.len() <= usize::MAX,
    ensures (returns(out, reply@)), final(r).suspension.waiting is None,
{
    let ghost values = reply@;
    let incoming = copy(&reply);
    let stored = transfer_refines(c, spill, extent, top, r, Transfer::Owned(base, 0, reply));
    assert(stored.0 && r.store_ok);
    // This calls return_to and accept_return in the dispatch model.
    let delivery = deliver_lua_return(r, incoming);
    assert(delivery.is_ok() && stored_as(*r, base, 0, values));

    r.regs = cells_view(c);
    r.spill = spill_view(spill);
    r.top = *top;
    assert(refines(*c, *spill, *extent, *top, *r));
    assert(in_stack(*r, base as int, base + values.len()));
    assert(stack(*r).subrange(base as int, base + values.len()) == values);
    let ghost ready = *r;
    let step = register_step(vm, r, code);
    assert(return_post(*old(vm), *vm, fetched(ready), *r, base, 0, step));
    step
}

} // verus!
