// Composition at the Lua caller boundary; guest execution is a reply.

verus! {

enum Completion {
    Return(Values),
    Err(Error),
}

enum CalleeReply {
    Complete(Completion),
    Yield(Values, Option<Completion>),
}

enum CompletedCall {
    Accepted,
    Returned(Values),
    Recovery(Error, Option<Frame>),
}

// The downstream dispatcher answers after `follow`. A leaving tail call
// has left its frame at this boundary but has not yet entered its target.
enum DispatchRefusal {
    Overflow(&'static str, usize),
    InvalidCharge,
}

enum CallEffect {
    NotEntered(CalleeReply),
    DispatchRefused(DispatchRefusal, CalleeReply),
    Finished(CompletedCall),
    Yielded(Values, Option<CompletedCall>, Ghost<Seq<Frame>>),
}

// Project the completed pop, not the timing of runtime recovery or reset.
spec fn recovered(before: Seq<Frame>, after: Seq<Frame>, e: Error, out: CompletedCall) -> bool {
    if before.len() != 0 {
        out == CompletedCall::Recovery(e, Some(before.last())) && after == before.drop_last()
    } else {
        out == CompletedCall::Recovery(e, None) && after == before
    }
}

fn recover_call(stack: &mut Vec<Frame>, e: Error) -> (out: CompletedCall)
    ensures recovered(old(stack)@, final(stack)@, e, out),
{
    CompletedCall::Recovery(e, pop_frame(stack))
}

spec fn replaced(before: Seq<Frame>, after: Seq<Frame>) -> bool {
    before.len() > 0 && after.len() == before.len() && after.drop_last() == before.drop_last()
}

spec fn settled(before: Seq<Frame>, after: Seq<Frame>, reply: Completion, out: CompletedCall) -> bool {
    match reply {
        Completion::Err(e) => recovered(before, after, e, out),
        Completion::Return(v) => if before.len() == 0 {
            out == CompletedCall::Returned(v) && after == before
        } else if out is Accepted {
            replaced(before, after) && delivered(before.last(), after.last(), v@, Ok(()))
        } else {
            exists |used: Seq<Frame>, e: Error| #[trigger] recovered(used, after, e, out)
                && replaced(before, used) && delivered(before.last(), used.last(), v@, Err(e))
        },
    }
}

fn complete_call(stack: &mut Vec<Frame>, reply: Completion) -> (out: CompletedCall)
    ensures settled(old(stack)@, final(stack)@, reply, out),
{
    match reply {
        Completion::Err(e) => recover_call(stack, e),
        Completion::Return(values) => {
            let ghost before = stack@;
            let ghost vals = values@;
            let Some(frame) = stack.last_mut() else {
                assert(stack@ =~= before);
                if let ReturnTo::Done = return_to(FrameKind::Empty) {
                    return CompletedCall::Returned(values);
                }
                unreachable!()
            };
            let result = deliver_lua_return(frame, values);
            assert(replaced(before, stack@)) by { assert(stack@.drop_last() =~= before.drop_last()); }
            if let Err(e) = result {
                let ghost used = stack@;
                let out = recover_call(stack, e);
                assert(recovered(used, stack@, e, out));
                assert(delivered(before.last(), used.last(), vals, Err(e)));
                out
            } else {
                CompletedCall::Accepted
            }
        },
    }
}

spec fn received(parked: Seq<Frame>, after: Seq<Frame>, reply: CalleeReply, out: CallEffect) -> bool {
    match reply {
        CalleeReply::Complete(done) => out matches CallEffect::Finished(result)
            && settled(parked, after, done, result),
        CalleeReply::Yield(values, later) => out matches CallEffect::Yielded(y, end, held)
            && y == values && held@ == parked && match later {
                Some(done) => end is Some && settled(held@, after, done, end->0),
                None => end is None && after == held@,
            },
    }
}

fn receive_call(stack: &mut Vec<Frame>, reply: CalleeReply) -> (out: CallEffect)
    ensures received(old(stack)@, final(stack)@, reply, out),
{
    match reply {
        CalleeReply::Complete(done) => CallEffect::Finished(complete_call(stack, done)),
        CalleeReply::Yield(values, later) => {
            let ghost held = stack@;
            let end = match later {
                Some(done) => Some(complete_call(stack, done)),
                None => None,
            };
            CallEffect::Yielded(values, end, Ghost(held))
        },
    }
}

spec fn dispatched(parked: Seq<Frame>, after: Seq<Frame>, refusal: Option<DispatchRefusal>,
                   reply: CalleeReply, out: CallEffect) -> bool {
    match refusal {
        Some(why) => out == CallEffect::DispatchRefused(why, reply) && after == parked,
        None => received(parked, after, reply, out),
    }
}

fn dispatch_reply(stack: &mut Vec<Frame>, refusal: Option<DispatchRefusal>, reply: CalleeReply) -> (out: CallEffect)
    ensures dispatched(old(stack)@, final(stack)@, refusal, reply, out),
{
    match refusal {
        Some(why) => CallEffect::DispatchRefused(why, reply),
        None => receive_call(stack, reply),
    }
}

spec fn call_effect(step: Result<Option<Step>>, parked: Seq<Frame>, after: Seq<Frame>,
                    action: Option<Follow<Error>>, reply: CalleeReply, refusal: Option<DispatchRefusal>, out: CallEffect) -> bool {
    match step {
        Ok(Some(Step::Call(..))) => match action {
            Some(Follow::Enter(..)) => dispatched(parked, after, refusal, reply, out),
            Some(Follow::Overflow(..) | Follow::InvalidCharge) => out == CallEffect::NotEntered(reply) && after == parked,
            _ => false,
        },
        Ok(Some(Step::End(ByteExit::TailCall(..)))) => dispatched(parked.drop_last(), after, refusal, reply, out),
        _ => out == CallEffect::NotEntered(reply) && after == parked,
    }
}

struct Admission {
    step: Result<Option<Step>>, parked: Seq<Frame>, depth: usize, charged: bool,
}

type CallRun = (Option<Follow<Error>>, CallEffect, Ghost<Admission>);

spec fn call_run(before: Seq<Frame>, after: Seq<Frame>, depth: usize, pending: usize, charged: bool,
                 reply: CalleeReply, refusal: Option<DispatchRefusal>, out: CallRun) -> bool {
    let a = out.2@;
    &&& replaced(before, a.parked)
    &&& routed(a.step, out.0, depth, a.depth, pending, charged, a.charged)
    &&& call_effect(a.step, a.parked, after, out.0, reply, refusal, out.1)
}

fn compose_call(stack: &mut Vec<Frame>, step: Result<Option<Step>>, depth: usize, pending: usize,
                charged: bool, reply: CalleeReply, refusal: Option<DispatchRefusal>) -> (out: CallRun)
    requires old(stack).len() > 0,
    ensures out.2@.step == step, out.2@.parked == old(stack)@,
        call_run(old(stack)@, final(stack)@, depth, pending, charged, reply, refusal, out),
{
    let (mut next_depth, mut next_charge) = (depth, charged);
    let ghost selected = step;
    let action = follow_result(step, &mut next_depth, pending, &mut next_charge);
    let ghost admission = Admission { step: selected, parked: stack@, depth: next_depth, charged: next_charge };
    let result = match &action {
        Some(Follow::Enter(..)) => dispatch_reply(stack, refusal, reply),
        Some(Follow::Leave(ByteExit::TailCall(..))) => {
            pop_frame(stack);
            dispatch_reply(stack, refusal, reply)
        },
        _ => CallEffect::NotEntered(reply),
    };
    (action, result, Ghost(admission))
}

// R: compose the selected call of the word at PC.
fn register_call_outcome(vm: &mut Lua, stack: &mut Vec<Frame>, depth: usize, pending: usize,
                         charged: bool, reply: CalleeReply, refusal: Option<DispatchRefusal>) -> (out: CallRun)
    requires old(stack).len() > 0, inv(old(stack)@.last()),
    ensures call_run(old(stack)@, final(stack)@, depth, pending, charged, reply, refusal, out),
        fetched_post(*old(vm), *final(vm), old(stack)@.last(), out.2@.parked.last(),
            old(stack)@.last().code@, out.2@.step),
{
    let ghost before = stack@;
    let step = register_step(vm, stack.last_mut().unwrap());
    assert(stack@.drop_last() =~= before.drop_last());
    compose_call(stack, step, depth, pending, charged, reply, refusal)
}

// T: the fetched TAILCALL either retains this receiver or removes it
// before consuming the reply in the lower Lua frame (or at the root).
fn tail_call_outcome(vm: &mut Lua, stack: &mut Vec<Frame>, depth: usize, pending: usize,
                     charged: bool, reply: CalleeReply, refusal: Option<DispatchRefusal>) -> (out: CallRun)
    requires old(stack).len() > 0, inv(old(stack)@.last()),
        old(stack)@.last().pc < old(stack)@.last().code.len(),
        old(stack)@.last().code@[old(stack)@.last().pc as int].0 == Opcode::Tailcall,
    ensures call_run(old(stack)@, final(stack)@, depth, pending, charged, reply, refusal, out),
        ({
            let r = old(stack)@.last();
            let i = r.code@[r.pc as int].1;
            transfer_post(*old(vm), *final(vm), fetched(r), out.2@.parked.last(),
                Opcode::Tailcall, i.ra, i.rb, i.rc, out.2@.step)
        }),
{
    register_call_outcome(vm, stack, depth, pending, charged, reply, refusal)
}

spec fn took_pause(r0: Frame) -> Frame {
    Frame { suspension: Suspension { waiting: None, paused_hook: None }, ..r0 }
}

// H starts on the very frame the arithmetic hook paused (`math_post`).
fn helper_call_outcome(vm: &mut Lua, stack: &mut Vec<Frame>, depth: usize, pending: usize,
                       charged: bool, hook_values: Values, reply: CalleeReply) -> (out: CallRun)
    requires old(stack).len() > 0, old(stack)@.last().suspension.waiting == Some(Destination::Discard),
        old(stack)@.last().suspension.paused_hook matches Some(Pause::Arithmetic(..)),
    ensures call_run(old(stack)@, final(stack)@, depth, pending, charged, reply, None, out),
        ({
            let r = old(stack)@.last();
            let (h, a) = (r.suspension.paused_hook->0->Arithmetic_0, r.suspension.paused_hook->0->Arithmetic_1);
            helper_selected(*old(vm), *final(vm), took_pause(r), out.2@.parked.last(), old(vm).log@,
                h, Destination::Register(a), out.2@.step)
        }),
{
    let ghost before = stack@;
    let r = stack.last_mut().unwrap();
    let ghost held = *r;
    let ghost incoming = hook_values@;
    assert(held.suspension.waiting == Some(Destination::Discard));
    let resumed = deliver_lua_return(r, hook_values);
    assert(delivered(held, *r, incoming, resumed));
    assert(resumed is Ok);
    let pause = r.suspension.paused_hook.take();
    assert(pause matches Some(Pause::Arithmetic(..)));
    let Some(Pause::Arithmetic(h, a)) = pause else { unreachable!() };
    assert(*r == took_pause(before.last()));
    let step = retry_arithmetic(vm, r, h, a);
    assert(stack@.drop_last() =~= before.drop_last());
    compose_call(stack, step, depth, pending, charged, reply, None)
}

// K takes the window installed by CONCAT, not a scheduler-supplied pair.
fn concat_call_outcome(vm: &mut Lua, stack: &mut Vec<Frame>, depth: usize, pending: usize,
                       charged: bool, reply: CalleeReply) -> (out: CallRun)
    requires old(stack).len() > 0, pending_concat(*old(vm), old(stack)@.last()),
    ensures call_run(old(stack)@, final(stack)@, depth, pending, charged, reply, None, out),
        pending_concat_post(*old(vm), *final(vm), old(stack)@.last(), out.2@.parked.last(), out.2@.step),
{
    let ghost before = stack@;
    let step = pending_concat_step(vm, stack.last_mut().unwrap());
    assert(stack@.drop_last() =~= before.drop_last());
    compose_call(stack, step, depth, pending, charged, reply, None)
}

// D takes the top slot at the threshold installed by CLOSE or RETURN.
fn closer_call_outcome(stack: &mut Vec<Frame>, slots: &mut CloseStack, handler: Option<Value>,
                       scratch: Values, depth: usize, pending: usize, charged: bool,
                       reply: CalleeReply) -> (out: CallRun)
    requires old(stack).len() > 0, old(slots).registers.len() == old(slots).values.len(),
        crate::stack(old(stack)@.last()).len() <= usize::MAX,
        old(stack)@.last().closing matches Some((_, Some(n))) ==>
            scratch.len() == n && saved_return(old(stack)@.last()) is Some,
    ensures call_run(old(stack)@, final(stack)@, depth, pending, charged, reply, None, out),
        closing_step(old(stack)@.last(), out.2@.parked.last(), *old(slots), *final(slots), handler, out.2@.step),
{
    let ghost before = stack@;
    let step = normal_close_step(stack.last_mut().unwrap(), slots, handler, scratch);
    assert(stack@.drop_last() =~= before.drop_last());
    compose_call(stack, step, depth, pending, charged, reply, None)
}

// A fetched CLOSE installs the threshold that D uses on the same frame.
// A fetched RETURN connects to D through return_with_closers.
fn register_close_outcome(vm: &mut Lua, stack: &mut Vec<Frame>, slots: &mut CloseStack,
                          handler: Option<Value>, depth: usize, pending: usize, charged: bool,
                          reply: CalleeReply) -> (out: (CallRun, Ghost<Seq<Frame>>))
    requires old(stack).len() > 0, inv(old(stack)@.last()), old(vm).unit is Ok,
        old(stack)@.last().pc < old(stack)@.last().code.len(),
        old(stack)@.last().code@[old(stack)@.last().pc as int].0 == Opcode::Close,
        crate::stack(old(stack)@.last()).len() <= usize::MAX,
        old(slots).registers.len() == old(slots).values.len(),
    ensures fetched_post(*old(vm), *final(vm), old(stack)@.last(), out.1@.last(),
            old(stack)@.last().code@, Ok(None)),
        replaced(old(stack)@, out.1@),
        call_run(out.1@, final(stack)@, depth, pending, charged, reply, None, out.0),
        closing_step(out.1@.last(), out.0.2@.parked.last(), *old(slots), *final(slots), handler, out.0.2@.step),
{
    let ghost before = stack@;
    let ghost origin = before.last();
    let step = register_step(vm, stack.last_mut().unwrap());
    assert(step == Ok(None));
    assert(stack@.last().closing == Some((origin.code@[origin.pc as int].1.ra, None)));
    assert(stack@.drop_last() =~= before.drop_last());
    let ghost installed = stack@;
    let run = closer_call_outcome(stack, slots, handler, Vec::new(), depth, pending, charged, reply);
    (run, Ghost(installed))
}

}
