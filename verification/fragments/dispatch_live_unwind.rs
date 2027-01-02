verus! {

// An admitted native tail has the post-fetch PC and the destination
// selected by its actual TAILCALL. The catch/search adapter supplies the
// live stack, including any intervening edits, not a second destination.
spec fn saved_tail(r: Frame, a: usize) -> bool {
    &&& inv(r) && 0 < r.pc < r.code.len()
    &&& r.code@[r.pc - 1].0 == Opcode::Tailcall && r.code@[r.pc - 1].1.ra == a
}

proof fn open_tail_interval(from: Frame, placed: Frame, a: usize, reply: Seq<Value>, j: int)
    requires 0 <= j <= a <= placed.regs.len(), a <= stack(from).len(),
        result_contents(from.regs@, from.spill@, placed, a, 0, reply),
    ensures in_stack(placed, j, a + reply.len()),
        stack(placed).subrange(j, a + reply.len()) == stack(from).subrange(j, a as int) + reply,
{
    reveal(result_contents);
    let bank = stack(placed);
    assert forall |i: int| j <= i < a implies #[trigger] bank[i] == stack(from)[i] by {
        assert(bank.take(a as int)[i] == bank[i]);
        assert(stack(from).take(a as int)[i] == stack(from)[i]);
    }
    assert(bank.subrange(j, a as int) =~= stack(from).subrange(j, a as int));
    assert(bank.subrange(j, a + reply.len()) =~= bank.subrange(j, a as int) + reply);
}

struct TailWord { placed: LiveView, step: Result<Option<Step>> }

spec fn tail_word(before: LiveView, after: LiveView, a: usize, reply: Seq<Value>, word: TailWord) -> bool {
    let r = active(before);
    let ready = active(word.placed);
    let (op, ins) = r.code@[r.pc as int];
    &&& word.placed.frames =~= before.frames.drop_last().push(Receiver::Lua(ready))
    &&& delivered(r, ready, reply, Ok(()))
    &&& word.placed.vm == before.vm && word.placed.slots == before.slots
    &&& ready.suspension.waiting is None
    &&& ready.pc == r.pc && ready.code == r.code && ready.top == Some((a + reply.len()) as usize)
    &&& result_contents(r.regs@, r.spill@, ready, a, 0, reply)
    &&& source_step(word.placed, after, CallSource::Word, word.step)
    &&& (op == Opcode::Return && ins.rb == 0 && ins.ra <= a && r.no_closers ==>
        returns(word.step, stack(r).subrange(ins.ra as int, a as int) + reply))
    &&& ((op == Opcode::Call || op == Opcode::Tailcall) && ins.rb == 0 && ins.ra < a ==>
        match word.step {
            Ok(Some(Step::Call(_, args, _))) | Ok(Some(Step::End(ByteExit::TailCall(_, args)))) =>
                args@ == stack(r).subrange(ins.ra + 1, a as int) + reply,
            _ => true,
        })
}

// This step does not search for a catcher or infer that the native was
// interrupted. The actual saved destination must already have been rebased.
#[verifier::spinoff_prover]
fn continue_rebased_tail(s: &mut Live, reply: Values, base: Ghost<usize>)
    -> (out: (Result<Option<Step>>, Ghost<TailWord>))
    requires lua_top(view(*old(s))), saved_tail(active(view(*old(s))), base@),
        active(view(*old(s))).suspension.waiting == Some(Destination::Results(base@, 0)),
        store_valid(active(view(*old(s))), base@, 0, reply@),
    ensures out.0 == out.1@.step, tail_word(view(*old(s)), view(*final(s)), base@, reply@, out.1@),
{
    let ghost before = view(*s);
    let ghost r = active(before);
    let ghost values = reply;
    let delivered_end = route_live_return(s, Recovery::Retain, reply);
    let ghost placed = view(*s);
    let ghost ready = active(placed);
    proof {
        if delivered_end is Fault {
            let (used, e) = choose |v: LiveView, e: Error|
                #[trigger] live_fault(v, placed, Recovery::Retain, e, delivered_end)
                && v.frames =~= before.frames.drop_last().push(Receiver::Lua(active(v)))
                && delivered(r, active(v), values@, Err(e)) && v.vm == before.vm && v.slots == before.slots;
            assert(false);
        }
        assert(delivered_end is Accepted && inv(ready));
        reveal(result_contents);
        assert(ready.pc == r.pc && ready.top == Some((base@ + values.len()) as usize));
        let (op, ins) = r.code@[r.pc as int];
        if op == Opcode::Return && ins.rb == 0 && ins.ra <= base@ && r.no_closers {
            open_tail_interval(r, ready, base@, values@, ins.ra as int);
        }
        if (op == Opcode::Call || op == Opcode::Tailcall) && ins.rb == 0 && ins.ra < base@ {
            open_tail_interval(r, ready, base@, values@, ins.ra + 1);
        }
    }
    let step = selected_live_step(s, CallSource::Word);
    assert(tail_word(before, view(*s), base@, values@, TailWord { placed, step }));
    (step, Ghost(TailWord { placed, step }))
}

struct TailUnwind { rebased: LiveView, receiver: LiveView, word: Option<TailWord> }

spec fn unwind_tail_outcome(before: LiveView, after: LiveView, fault: Error, recovery: TailRecovery,
    out: TailEnd, t: TailUnwind) -> bool {
    &&& tail_delivered(before, before, LiveEnd::Fault(fault, None), recovery, out)
    &&& t.rebased.vm == before.vm && t.rebased.slots == before.slots
    &&& match out {
        TailEnd::FaultOut(_) => t.rebased == before && t.receiver == before && after == before && t.word is None,
        TailEnd::RecoveryPending(_, index, _, _) => rebased_tails(before.frames, t.rebased.frames, index as int)
            && after == t.rebased && t.receiver == t.rebased && t.word is None,
        TailEnd::ProtectedError(_, index, reply) => {
            let r = before.frames[index - 1]->Lua_0;
            let a = r.code@[r.pc - 1].1.ra;
            &&& rebased_tails(before.frames, t.rebased.frames, index as int)
            &&& t.receiver == LiveView { frames: t.rebased.frames.take(index as int), ..t.rebased }
            &&& t.word is Some && tail_word(t.receiver, after, a, reply@, t.word->0)
        },
        _ => false,
    }
}

// Stop at the recovery adapter for pending closer work. A completed
// recovery removes the catch/suffix and delivers its actual error reply.
#[verifier::spinoff_prover]
fn unwind_native_tail(s: &mut Live, fault: Error, recovery: TailRecovery)
    -> (out: (TailEnd, Option<Result<Option<Step>>>, Ghost<TailUnwind>))
    requires tail_recovery_ready(old(s).frames@, recovery),
        match if recovery.closing_self { None } else { recovery.found } {
            Some((i, TailRecoveryStep::Complete(e))) => {
                let r = old(s).frames@[i - 1]->Lua_0;
                &&& 0 < i < old(s).frames.len() && old(s).frames@[i - 1] is Lua
                &&& (r.suspension.waiting matches Some(Destination::NativeTail(a))
                    && saved_tail(r, a) && store_valid(r, a, 0, seq![Value::Bool(false), e]))
            },
            _ => true,
        },
    ensures unwind_tail_outcome(view(*old(s)), view(*final(s)), fault, recovery, out.0, out.2@),
        out.1 == if out.2@.word is Some { Some(out.2@.word->0.step) } else { None },
{
    let ghost before = view(*s);
    let out = route_tail_receiver(s, LiveEnd::Fault(fault, None), recovery);
    let index = match &out {
        TailEnd::FaultOut(_) => return (out, None, Ghost(TailUnwind { rebased: before, receiver: before, word: None })),
        TailEnd::RecoveryPending(_, i, ..) | TailEnd::ProtectedError(_, i, _) => *i,
        _ => { assert(false); unreachable!() },
    };
    rebase_native_tails(s.frames.as_mut_slice(), index);
    let ghost rebased = view(*s);
    if let TailEnd::ProtectedError(_, _, reply) = &out {
        s.frames.truncate(index);
        let ghost receiver = view(*s);
        let ghost r = before.frames[index - 1]->Lua_0;
        let ghost a = r.code@[r.pc - 1].1.ra;
        proof {
            reveal(rebased_tails); reveal(resumed_receiver);
            assert(receiver.frames =~= rebased.frames.take(index as int));
            assert(receiver.frames.last() == rebased.frames[index - 1]);
        }
        let (step, Ghost(word)) = continue_rebased_tail(s, copy(reply), Ghost(a));
        (out, Some(step), Ghost(TailUnwind { rebased, receiver, word: Some(word) }))
    } else {
        (out, None, Ghost(TailUnwind { rebased, receiver: rebased, word: None }))
    }
}

} // verus!
