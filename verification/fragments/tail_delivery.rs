//! Delivery to the Lua caller retained by a native tail call.
use super::*;

verus! {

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
