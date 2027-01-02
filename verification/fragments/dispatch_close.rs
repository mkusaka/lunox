verus! {

struct CloseReply {
    method: Option<Value>, callee: CalleeReply,
    depth: usize, pending: usize, charged: bool,
}

spec fn close_returns(reply: CloseReply) -> bool {
    reply.method is Some && !reply.charged && native_call_error_at(reply.depth + reply.pending + 1) is None
        && (reply.callee matches CalleeReply::Complete(Completion::Return(_))
            || reply.callee matches CalleeReply::Yield(_, Some(Completion::Return(_))))
}

struct CloseVisit { before: Seq<Frame>, after: Seq<Frame>, out: CallRun }

#[verifier::opaque]
spec fn close_visit(v: CloseVisit, target: Value, reply: CloseReply) -> bool {
    let parked = v.out.2@.parked.last();
    &&& v.before.len() == 1
    &&& call_run(v.before, v.after, reply.depth, reply.pending, reply.charged, reply.callee, None, v.out)
    &&& match reply.method {
        None => v.out.2@.step == Err::<Option<Step>, Error>(blamed(Blame::MissingClose, raw(), 0)),
        Some(f) => v.out.2@.step matches Ok(Some(Step::Call(callee, args, name)))
            && callee == f && args@ == seq![target] && name == Some(("close", "metamethod"))
            && parked.suspension.waiting == Some(Destination::Discard),
    }
    &&& next_reduction(v.out) == close_returns(reply)
    &&& next_reduction(v.out) ==> {
        let before = v.before.last();
        let after = v.after.last();
        &&& v.after.len() == 1 && after.spill.len() == 0
        &&& stack(after) == stack(before) && after.closing == before.closing
        &&& after.pc == before.pc && after.code == before.code
    }
}

#[verifier::spinoff_prover]
fn run_close_reply(frames: &mut Vec<Frame>, slots: &mut CloseStack, reply: CloseReply, count: usize)
    -> (out: CallRun)
    requires old(frames).len() == 1, old(frames)@.last().closing == Some((0, Some(count))),
        saved_return(old(frames)@.last()) is Some, stack(old(frames)@.last()).len() <= usize::MAX,
        0 < old(slots).values.len() == old(slots).registers.len(),
    ensures close_visit(CloseVisit { before: old(frames)@, after: final(frames)@, out },
            old(slots).values@.last(), reply),
        final(slots).values@ == old(slots).values@.drop_last(),
        final(slots).registers@ == old(slots).registers@.drop_last(),
{
    reveal(close_visit);
    let ghost before = frames@;
    let ghost offered = reply;
    let out = closer_call_outcome(frames, slots, reply.method, vec![Value::Nil; count],
        reply.depth, reply.pending, reply.charged, reply.callee);
    proof {
        let parked = out.2@.parked.last();
        if out.0 matches Some(Follow::Enter(..)) {
            assert(received(out.2@.parked, frames@, offered.callee, out.1));
            if next_reduction(out) {
                assert(frames@.last() == Frame {
                    suspension: Suspension { waiting: None, ..parked.suspension }, ..parked
                });
                assert(stack(frames@.last()) =~= stack(before.last()));
            }
        }
    }
    out
}

enum DeferredReturn { Returned(Result<Option<Step>>), Interrupted(CallRun) }
type CloseRun = (DeferredReturn, Ghost<Seq<CloseVisit>>);

// On interruption the still-unused replies and registered slots remain
// with the caller. Each visited slot has exactly the outcome of D.
spec fn close_history(initial: Seq<Frame>, rest: Seq<Frame>, targets: Seq<Value>, replies: Seq<CloseReply>,
                      left: Seq<CloseReply>, h: Seq<CloseVisit>) -> bool {
    &&& left.len() + h.len() == replies.len() == targets.len()
    &&& left == replies.take(left.len() as int)
    &&& if h.len() == 0 { rest == initial } else { rest == h.last().after }
    &&& forall |k: int| 0 <= k < h.len() ==> {
        let v = #[trigger] h[k];
        let i = replies.len() - 1 - k;
        &&& v.before == if k == 0 { initial } else { h[k - 1].after }
        &&& close_visit(v, targets[i], replies[i])
        &&& next_reduction(v.out) ==> stack(v.after.last()) == stack(initial.last())
        &&& k + 1 < h.len() ==> next_reduction(v.out)
    }
}

proof fn close_visit_preserves_stack(v: CloseVisit, target: Value, reply: CloseReply)
    requires close_visit(v, target, reply), next_reduction(v.out),
    ensures stack(v.after.last()) == stack(v.before.last()),
{
    reveal(close_visit);
}

#[verifier::spinoff_prover]
#[verifier::rlimit(35)]
proof fn append_close_visit(initial: Seq<Frame>, targets: Seq<Value>, replies: Seq<CloseReply>,
                            left: Seq<CloseReply>, h: Seq<CloseVisit>, v: CloseVisit)
    requires close_history(initial, v.before, targets, replies, left, h),
        h.len() > 0 ==> next_reduction(h.last().out), left.len() > 0,
        close_visit(v, targets[left.len() - 1], left.last()),
    ensures close_history(initial, v.after, targets, replies, left.drop_last(), h.push(v)),
{
    let next = h.push(v);
    assert(left.drop_last() =~= replies.take(left.len() - 1));
    assert(replies[left.len() - 1] == left.last());
    if next_reduction(v.out) {
        close_visit_preserves_stack(v, targets[left.len() - 1], left.last());
        if h.len() > 0 {
            assert(h.last() == h[h.len() - 1]);
            assert(stack(h.last().after.last()) == stack(initial.last()));
        }
        assert(stack(v.after.last()) == stack(initial.last()));
    }
    assert forall |k: int| 0 <= k < next.len() implies {
        let item = #[trigger] next[k];
        let i = replies.len() - 1 - k;
        &&& item.before == if k == 0 { initial } else { next[k - 1].after }
        &&& close_visit(item, targets[i], replies[i])
        &&& next_reduction(item.out) ==> stack(item.after.last()) == stack(initial.last())
        &&& k + 1 < next.len() ==> next_reduction(item.out)
    } by {
        if k < h.len() {
            assert(next[k] == h[k]);
            if k > 0 { assert(next[k - 1] == h[k - 1]); }
        } else {
            assert(k == h.len() && next[k] == v);
            if k > 0 { assert(next[k - 1] == h.last()); }
        }
    }
}

spec fn closed_return(start: usize, count: usize, initial: Seq<Frame>, final_frames: Seq<Frame>, slots: CloseStack,
                      new_slots: CloseStack, offered: Seq<CloseReply>, left: Seq<CloseReply>, result: CloseRun) -> bool {
    let h = result.1@;
    &&& h.len() > 0
    &&& new_slots.values@ == slots.values@.take(left.len() as int)
    &&& new_slots.registers@ == slots.registers@.take(left.len() as int)
    &&& close_history(initial, h.last().after, slots.values@, offered, left, h)
    &&& if next_reduction(h.last().out) {
        &&& result.0 matches DeferredReturn::Returned(step)
        &&& returns(step, stack(initial.last()).subrange(start as int, start + count))
        &&& left.len() == 0 && final_frames.len() == 1
        &&& final_frames.last() == (Frame { closing: None, ..h.last().after.last() })
    } else {
        &&& result.0 == DeferredReturn::Interrupted(h.last().out)
        &&& final_frames == h.last().after
    }
    &&& (forall |i: int| 0 <= i < offered.len() ==> close_returns(#[trigger] offered[i]))
            ==> result.0 is Returned
}

#[verifier::spinoff_prover]
fn finish_open_return(frames: &mut Vec<Frame>, slots: &mut CloseStack, replies: &mut Vec<CloseReply>,
                      count: usize) -> (out: CloseRun)
    requires old(frames).len() == 1, old(frames)@.last().closing == Some((0, Some(count))),
        saved_return(old(frames)@.last()) is Some,
        saved_return(old(frames)@.last())->0 + count <= stack(old(frames)@.last()).len() <= usize::MAX,
        old(slots).values.len() == old(slots).registers.len() == old(replies).len(), old(replies).len() > 0,
    ensures closed_return(saved_return(old(frames)@.last())->0, count, old(frames)@, final(frames)@,
        *old(slots), *final(slots), old(replies)@, final(replies)@, out),
{
    let ghost initial = frames@;
    let ghost origin = initial.last();
    let ghost registered = slots.values@;
    let ghost order = slots.registers@;
    let ghost offered = replies@;
    let mut h: Ghost<Seq<CloseVisit>> = Ghost(Seq::empty());
    assert(offered.take(offered.len() as int) =~= offered);
    assert(registered.take(offered.len() as int) =~= registered);
    assert(order.take(offered.len() as int) =~= order);
    while !replies.is_empty()
        invariant initial == old(frames)@, offered == old(replies)@, offered.len() > 0,
            registered == old(slots).values@, order == old(slots).registers@, order.len() == offered.len(),
            close_history(initial, frames@, registered, offered, replies@, h@),
            h@.len() > 0 ==> next_reduction(h@.last().out),
            slots.values@ == registered.take(replies.len() as int), slots.registers@ == order.take(replies.len() as int),
            frames.len() == 1, frames@.last().closing == Some((0, Some(count))),
            frames@.last().pc == origin.pc, frames@.last().code == origin.code,
            saved_return(origin) is Some,
            stack(frames@.last()) == stack(origin), stack(origin).len() <= usize::MAX,
            h@.len() > 0 ==> frames@.last().spill.len() == 0,
        decreases replies.len(),
    {
        let ghost was = replies@;
        let ghost before = frames@;
        let ghost target = slots.values@.last();
        let supplied = replies.pop().unwrap();
        let ghost reply = supplied;
        let call = run_close_reply(frames, slots, supplied, count);
        let ghost visit = CloseVisit { before, after: frames@, out: call };
        proof {
            assert(target == registered[was.len() - 1]);
            append_close_visit(initial, registered, offered, was, h@, visit);
            assert(slots.values@ =~= registered.take(replies.len() as int));
            assert(slots.registers@ =~= order.take(replies.len() as int));
        }
        h = Ghost(h@.push(visit));
        assert(h@.last() == visit);
        reveal(close_visit);
        if !can_reduce_next(&call) {
            assert(!close_returns(reply));
            assert(offered[was.len() - 1] == reply);
            return (DeferredReturn::Interrupted(call), h);
        }
    }
    let r = frames.last_mut().unwrap();
    assert(r.regs@ =~= stack(origin));
    let step = normal_close_step(r, slots, None, vec![Value::Nil; count]);
    (DeferredReturn::Returned(step), h)
}

spec fn return_end(r: Frame, i: Instruction) -> int {
    if i.rb == 0 { r.top->0 as int } else { i.ra + i.rb - 1 }
}

// Fetch the originating RETURN. Both the count and A come from this step.
#[verifier::spinoff_prover]
fn return_with_closers(vm: &mut Lua, frames: &mut Vec<Frame>, slots: &mut CloseStack,
                       replies: &mut Vec<CloseReply>) -> (out: (CloseRun, Ghost<Seq<Frame>>))
    requires old(frames).len() == 1, inv(old(frames)@.last()), old(vm).unit is Ok,
        ({
            let r = old(frames)@.last();
            let i = r.code@[r.pc as int].1;
            &&& r.pc < r.code.len() && r.code@[r.pc as int].0 == Opcode::Return
            &&& !r.no_closers && r.captured is Ok && (i.rb == 0 ==> r.top is Some)
            &&& in_stack(r, i.ra as int, return_end(r, i)) && stack(r).len() <= usize::MAX
        }),
        old(slots).values.len() == old(slots).registers.len() == old(replies).len(), old(replies).len() > 0,
    ensures ({
            let r = old(frames)@.last();
            let i = r.code@[r.pc as int].1;
            let end = return_end(r, i);
            &&& fetched_post(*old(vm), *final(vm), r, out.1@.last(), r.code@, Ok(None))
            &&& closed_return(i.ra, (end - i.ra) as usize, out.1@, final(frames)@,
                  *old(slots), *final(slots), old(replies)@, final(replies)@, out.0)
            &&& out.0.0 matches DeferredReturn::Returned(step) ==> returns(step, stack(r).subrange(i.ra as int, end))
        }),
{
    let ghost origin = old(frames)@.last();
    let r = frames.last_mut().unwrap();
    let step = register_step(vm, r);
    assert(step == Ok(None));
    assert(saved_return(*r) is Some);
    let Some((_, Some(count))) = r.closing else { unreachable!() };
    assert(stack(*r) == stack(origin));
    let ghost installed = frames@;
    (finish_open_return(frames, slots, replies, count), Ghost(installed))
}

struct SpillCloser {
    handler: Value,
    edit: usize,
    value: Value,
    reply: Values,
}

spec fn closer_edits(window: Seq<Value>, start: usize, answers: Seq<SpillCloser>) -> Seq<Value>
    decreases answers.len(),
{
    if answers.len() == 0 { window } else {
        let answer = answers.last();
        closer_edits(window, start, answers.drop_last()).update(answer.edit - start, answer.value)
    }
}

// One admitted closer edits a register after materialization and before
// its supplied return is discarded. The model does not execute the closer.
#[verifier::spinoff_prover]
fn edit_with_closer(r: &mut Frame, slots: &mut CloseStack, answer: &SpillCloser, count: usize)
    -> (target: Value)
    requires 0 < old(slots).registers.len() == old(slots).values.len(),
        old(r).closing == Some((0, Some(count))), saved_return(*old(r)) is Some,
        answer.edit < stack(*old(r)).len() <= usize::MAX,
    ensures
        target == old(slots).values@.last(),
        final(slots).registers@ == old(slots).registers@.drop_last(),
        final(slots).values@ == old(slots).values@.drop_last(),
        final(r).regs@ == stack(*old(r)).update(answer.edit as int, answer.value),
        final(r).spill.len() == 0, final(r).suspension.waiting is None,
        final(r).pc == old(r).pc, final(r).code == old(r).code,
        final(r).closing == old(r).closing, final(r).top == old(r).top,
{
    let (mut depth, mut charged) = (0, false);
    let (action, _) = closer_follow(r, slots, Some(answer.handler), vec![Value::Nil; count],
        &mut depth, 0, &mut charged);
    let Some(Follow::Enter(ByteExit::TailCall(_, args), _)) = action else { unreachable!() };
    let target = args[0];
    assert(r.regs@ == stack(*old(r)));
    apply_callback_edit(r, Some((answer.edit, answer.value)));
    let ghost edited = *r;
    let reply = copy(&answer.reply);
    let out = deliver_lua_return(r, reply);
    assert(edited.suspension.waiting == Some(Destination::Discard) && out is Ok);
    target
}

// Fetch open RETURN over a spilled window, visit the admitted closers
// newest first, and commit the same window with all callback edits applied.
#[verifier::spinoff_prover]
fn spilled_closer_return(vm: &mut Lua, r: &mut Frame, slots: &mut CloseStack,
    answers: &Vec<SpillCloser>) -> (out: (Result<Option<Step>>, Vec<Value>))
    requires inv(*old(r)), old(r).pc < old(r).code.len(),
        old(r).code@[old(r).pc as int].0 == Opcode::Return,
        old(r).code@[old(r).pc as int].1.rb == 0,
        !old(r).no_closers, old(r).captured is Ok, old(vm).unit is Ok,
        old(r).top is Some,
        old(r).code@[old(r).pc as int].1.ra <= old(r).regs.len() < old(r).top->0 <= stack(*old(r)).len() <= usize::MAX,
        0 < answers.len() == old(slots).registers.len() == old(slots).values.len(),
        forall |j: int| 0 <= j < answers.len() ==>
            old(r).code@[old(r).pc as int].1.ra <= (#[trigger] answers@[j]).edit < old(r).top->0,
    ensures ({
        let start = old(r).code@[old(r).pc as int].1.ra;
        let end = old(r).top->0;
        &&& returns(out.0, closer_edits(stack(*old(r)).subrange(start as int, end as int), start, answers@))
        &&& out.1@ == old(slots).values@.reverse()
        &&& final(r).spill.len() == 0 && final(r).top is None && final(r).closing is None
        &&& final(r).suspension.waiting is None
        &&& final(slots).registers.len() == 0 && final(slots).values.len() == 0
    }),
{
    let (_, ins) = r.code[r.pc];
    let start = ins.a();
    let Some(end) = r.top else { unreachable!() };
    let count = end - start;
    let ghost window = stack(*old(r)).subrange(start as int, end as int);
    let ghost targets = slots.values@;
    let started = register_step(vm, r);
    assert(started == Ok(None));
    let ghost installed = *r;
    let mut calls = Vec::new();
    let mut i = 0;
    reveal_with_fuel(closer_edits, 2);
    while i < answers.len()
        invariant
            i <= answers.len(), 0 < answers.len() == targets.len() == old(slots).values.len(),
            targets == old(slots).values@,
            slots.registers.len() == slots.values.len() == answers.len() - i,
            slots.values@ == targets.take(answers.len() - i),
            calls@ == targets.reverse().take(i as int),
            start == old(r).code@[old(r).pc as int].1.ra, end == old(r).top->0, count == end - start,
            window == stack(*old(r)).subrange(start as int, end as int),
            forall |j: int| 0 <= j < answers.len() ==> start <= (#[trigger] answers@[j]).edit < end,
            saved_return(installed) == Some(start), r.pc == installed.pc, r.code == installed.code,
            r.top is None, r.closing == Some((0, Some(count))),
            end <= stack(*r).len() <= usize::MAX,
            stack(*r).subrange(start as int, end as int) == closer_edits(window, start, answers@.take(i as int)),
            i > 0 ==> r.spill.len() == 0 && r.suspension.waiting is None,
        decreases answers.len() - i,
    {
        let ghost preceding = answers@.take(i as int);
        let ghost live = stack(*r);
        let answer = &answers[i];
        let target = edit_with_closer(r, slots, answer, count);
        assert(target == targets[targets.len() - i - 1]);
        assert(target == targets.reverse()[i as int]);
        calls.push(target);
        i += 1;
        assert(calls@ =~= targets.reverse().take(i as int));
        assert(slots.values@ =~= targets.take(answers.len() - i));
        assert(answers@.take(i as int).drop_last() =~= preceding);
        assert(answers@.take(i as int).last() == *answer);
        assert(stack(*r).subrange(start as int, end as int) =~=
            live.subrange(start as int, end as int).update(answer.edit - start, answer.value));
    }
    assert(answers@.take(i as int) =~= answers@);
    assert(calls@ =~= targets.reverse());
    assert(r.regs@ =~= stack(*r));
    (normal_close_step(r, slots, None, vec![Value::Nil; count]), calls)
}

}
