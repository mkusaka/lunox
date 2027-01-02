//! Delivery to the Lua caller retained by a native tail call.
use super::*;

verus! {

// The shared result store and the RETURN fetched from the retained PC.
#[verifier::spinoff_prover]
fn retained_tail_return(vm: &mut Lua, r: &mut Frame, base: usize, reply: Values) -> (out: Result<Option<Step>>)
    requires inv(*old(r)), old(r).pc < old(r).code.len(),
        old(r).code@[old(r).pc as int].0 == Opcode::Return,
        old(r).code@[old(r).pc as int].1.ra == base && old(r).code@[old(r).pc as int].1.rb == 0,
        old(r).suspension.waiting == Some(Destination::NativeTail(base)),
        old(r).no_closers,
        store_valid(*old(r), base, 0, reply@),
    ensures (returns(out, reply@)), final(r).suspension.waiting is None,
{
    reveal(result_contents);
    let ghost values = reply@;
    resume_native_tail(&mut r.suspension.waiting);
    let delivery = deliver_lua_return(r, reply);
    assert(delivery.is_ok() && stored_as(*r, base, 0, values));
    assert(in_stack(*r, base as int, base + values.len()));
    assert(stack(*r).subrange(base as int, base + values.len()) == values);
    let ghost ready = *r;
    let step = register_step(vm, r);
    assert(return_post(*old(vm), *vm, fetched(ready), *r, base, 0, step));
    step
}

} // verus!
