verus! {

// The closer succeeds, possibly after suspending. Its VM-side effects on
// the result cells (for example debug.setlocal) are outside this projection.
type CloseReply = (Value, Option<Values>, Values);

#[verifier::spinoff_prover]
fn finish_open_return(frames: &mut Vec<Frame>, slots: &mut CloseStack, replies: &Vec<CloseReply>,
                      count: usize) -> (out: Result<Option<Step>>)
    requires old(frames).len() == 1, old(frames)@.last().closing == Some((0, Some(count))),
        saved_return(old(frames)@.last()) is Some,
        saved_return(old(frames)@.last())->0 + count <= stack(old(frames)@.last()).len() <= usize::MAX,
        old(slots).values.len() == old(slots).registers.len() == replies.len(), replies.len() > 0,
    ensures (returns(out, stack(old(frames)@.last()).subrange(saved_return(old(frames)@.last())->0 as int,
                saved_return(old(frames)@.last())->0 + count))),
        final(slots).registers.len() == 0, final(slots).values.len() == 0,
        final(frames).len() == 1, final(frames)@.last().closing is None,
{
    let ghost origin = old(frames)@.last();
    let mut i = 0;
    while i < replies.len()
        invariant i <= replies.len(), replies.len() > 0,
            slots.registers.len() == slots.values.len() == replies.len() - i,
            frames.len() == 1, frames@.last().closing == Some((0, Some(count))),
            frames@.last().pc == origin.pc, frames@.last().code == origin.code,
            saved_return(origin) is Some,
            stack(frames@.last()) == stack(origin), stack(origin).len() <= usize::MAX,
            i > 0 ==> frames@.last().spill.len() == 0,
        decreases replies.len() - i,
    {
        let ghost before = frames@.last();
        let (method, y, values) = &replies[i];
        let completed = Completion::Return(copy(values));
        let reply = match y {
            Some(y) => CalleeReply::Yield(copy(y), Some(completed)),
            None => CalleeReply::Complete(completed),
        };
        let ghost given = reply;
        let call = closer_call_outcome(frames, slots, Some(*method), vec![Value::Nil; count],
            0, 0, false, reply, false);
        let ghost parked = call.2@.parked.last();
        assert(call.2@.step matches Ok(Some(Step::Call(..))));
        assert(call.0 is Some && call.0->0 is Enter);
        assert(parked.suspension.waiting == Some(Destination::Discard));
        assert(received(call.2@.parked, frames@, given, false, call.1));
        assert(frames@.last() == Frame {
            suspension: Suspension { waiting: None, ..parked.suspension }, ..parked
        });
        assert(stack(frames@.last()) =~= stack(before));
        i += 1;
    }
    let r = frames.last_mut().unwrap();
    assert(r.regs@ =~= stack(origin));
    normal_close_step(r, slots, None, vec![Value::Nil; count])
}

spec fn return_end(r: Frame, i: Instruction) -> int {
    if i.rb == 0 { r.top->0 as int } else { i.ra + i.rb - 1 }
}

// Fetch the originating RETURN. The count and A are both from this step,
// not supplied again by the close scheduler.
#[verifier::spinoff_prover]
fn return_with_closers(vm: &mut Lua, frames: &mut Vec<Frame>, slots: &mut CloseStack,
                       replies: &Vec<CloseReply>) -> (out: Result<Option<Step>>)
    requires old(frames).len() == 1, inv(old(frames)@.last()), old(vm).unit is Ok,
        ({
            let r = old(frames)@.last();
            let i = r.code@[r.pc as int].1;
            &&& r.pc < r.code.len() && r.code@[r.pc as int].0 == Opcode::Return
            &&& !r.no_closers && r.captured is Ok && (i.rb == 0 ==> r.top is Some)
            &&& in_stack(r, i.ra as int, return_end(r, i)) && stack(r).len() <= usize::MAX
        }),
        old(slots).values.len() == old(slots).registers.len() == replies.len(), replies.len() > 0,
    ensures ({
            let r = old(frames)@.last();
            let i = r.code@[r.pc as int].1;
            returns(out, stack(r).subrange(i.ra as int, return_end(r, i)))
        }),
        final(slots).registers.len() == 0, final(slots).values.len() == 0,
        final(frames).len() == 1, final(frames)@.last().closing is None,
{
    let ghost origin = old(frames)@.last();
    let r = frames.last_mut().unwrap();
    let step = register_step(vm, r);
    assert(step == Ok(None));
    assert(saved_return(*r) is Some);
    let Some((_, Some(count))) = r.closing else { unreachable!() };
    assert(stack(*r) == stack(origin));
    finish_open_return(frames, slots, replies, count)
}

}
