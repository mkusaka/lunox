verus! {

spec fn boundary_route(k: OtherReceiver) -> ReturnTo {
    match k {
        OtherReceiver::Substitution => ReturnTo::Substitute,
        OtherReceiver::Api => ReturnTo::Api,
        OtherReceiver::HostCall => ReturnTo::HostCall,
        OtherReceiver::Pairs | OtherReceiver::Forward => ReturnTo::Leave,
        OtherReceiver::Closing => ReturnTo::RaiseClose,
        OtherReceiver::Closers => ReturnTo::RaiseMissing,
    }
}

enum TailRecoveryStep { Complete(Value), Pending(ByteExit, Option<Error>) }
struct TailRecovery { closing_self: bool, found: Option<(usize, TailRecoveryStep)> }

spec fn tail_recovery_ready(frames: Seq<Receiver>, recovery: TailRecovery) -> bool {
    recovery.closing_self || match recovery.found {
        None => forall |i: int| 0 <= i < frames.len() ==> !(#[trigger] frames[i] is Protected),
        Some((index, _)) => index < frames.len() && frames[index as int] is Protected
            && (forall |i: int| index < i < frames.len() ==> !(#[trigger] frames[i] is Protected)),
    }
}

enum TailEnd {
    Guest(LiveEnd), Done(Values), Boundary(ReturnTo, usize, Values), ProtectedReturn(Values),
    FaultOut(Error), ProtectedError(Error, usize, Values), RecoveryPending(Error, usize, ByteExit, Option<Error>),
}

spec fn tail_delivered(from: LiveView, after: LiveView, end: LiveEnd, recovery: TailRecovery, out: TailEnd) -> bool {
    &&& after.vm == from.vm && after.slots == from.slots
    &&& match end {
        LiveEnd::Forward(values) => if from.frames.len() == 0 {
            out == TailEnd::Done(values) && after.frames == from.frames
        } else { match from.frames.last() {
            Receiver::Protected(_, _) => out matches TailEnd::ProtectedReturn(result)
                && result@ == seq![Value::Bool(true)] + values@ && after.frames == from.frames.drop_last(),
            Receiver::Other(id, k) => match k {
                OtherReceiver::HostCall => out matches TailEnd::Boundary(ReturnTo::HostCall, target, result)
                    && target == id && result@ == seq![Value::Bool(true)] + values@
                    && after.frames == from.frames.drop_last(),
                OtherReceiver::Api | OtherReceiver::Forward => out == TailEnd::Boundary(boundary_route(k), id, values)
                    && after.frames == from.frames.drop_last(),
                _ => out == TailEnd::Boundary(boundary_route(k), id, values) && after.frames == from.frames,
            },
            _ => false,
        } },
        LiveEnd::Fault(error, None) => {
            &&& after.frames == from.frames
            &&& tail_recovery_ready(from.frames, recovery)
            &&& match if recovery.closing_self { None } else { recovery.found } {
                None => out == TailEnd::FaultOut(error),
                Some((index, TailRecoveryStep::Complete(final_error))) => {
                    &&& out matches TailEnd::ProtectedError(original, boundary, values)
                    &&& original == error && boundary == index && values@ =~= seq![Value::Bool(false), final_error]
                },
                Some((index, TailRecoveryStep::Pending(next, refusal))) =>
                    out == TailEnd::RecoveryPending(error, index, next, refusal),
            }
        },
        _ => out == TailEnd::Guest(end) && after.frames == from.frames,
    }
}

// A completed Lua return first removes its frame, then delivers to the
// lower receiver. The next Lua continuation (if any) remains external.
spec fn tail_exits(from: LiveView, after: LiveView, end: LiveEnd, recovery: TailRecovery, out: TailEnd) -> bool {
    match end {
        LiveEnd::DirectTail(values) => {
            let lower = LiveView { frames: from.frames.drop_last(), ..from };
            exists |used: LiveView, routed: LiveEnd|
                #[trigger] live_return(lower, used, Recovery::Retain, values, routed)
                && tail_delivered(used, after, routed, recovery, out)
        },
        _ => tail_delivered(from, after, end, recovery, out),
    }
}

struct TailTrace { receiver: LiveView, completion: LiveView, run: LiveRun }

fn live_other_kind(kind: OtherReceiver) -> (out: FrameKind)
    ensures match kind {
        OtherReceiver::Substitution => out is Substitution,
        OtherReceiver::Api => out is Api,
        OtherReceiver::HostCall => out is Call,
        OtherReceiver::Pairs => out is Pairs,
        OtherReceiver::Forward => out is Forward,
        OtherReceiver::Closing => out is Closing,
        OtherReceiver::Closers => out is Closers,
    },
{
    match kind {
        OtherReceiver::Substitution => FrameKind::Substitution,
        OtherReceiver::Api => FrameKind::Api,
        OtherReceiver::HostCall => FrameKind::Call,
        OtherReceiver::Pairs => FrameKind::Pairs,
        OtherReceiver::Forward => FrameKind::Forward,
        OtherReceiver::Closing => FrameKind::Closing,
        OtherReceiver::Closers => FrameKind::Closers,
    }
}

#[verifier::spinoff_prover]
fn route_tail_receiver(s: &mut Live, end: LiveEnd, recovery: TailRecovery) -> (out: TailEnd)
    requires end matches LiveEnd::Forward(values) ==> !lua_top(view(*old(s))) && values.len() < usize::MAX,
        end is Fault ==> end->Fault_1 is None && tail_recovery_ready(old(s).frames@, recovery),
    ensures tail_delivered(view(*old(s)), view(*final(s)), end, recovery, out),
{
    match end {
        LiveEnd::Forward(mut values) => {
            let ghost incoming = values@;
            match s.frames.last() {
                None => {
                    let route = return_to(FrameKind::Empty);
                    assert(route is Done);
                    TailEnd::Done(values)
                },
                Some(Receiver::Protected(..)) => {
                    let route = return_to(FrameKind::Protected);
                    assert(route is Leave);
                    pop_frame(&mut s.frames);
                    values.insert(0, Value::Bool(true));
                    assert(values@ =~= seq![Value::Bool(true)] + incoming);
                    TailEnd::ProtectedReturn(values)
                },
                Some(Receiver::Other(id, kind)) => {
                    let (id, kind) = (*id, *kind);
                    let route = return_to(live_other_kind(kind));
                    assert(route == boundary_route(kind));
                    match kind {
                        OtherReceiver::HostCall => {
                            pop_frame(&mut s.frames);
                            values.insert(0, Value::Bool(true));
                            assert(values@ =~= seq![Value::Bool(true)] + incoming);
                        },
                        OtherReceiver::Api | OtherReceiver::Forward => { pop_frame(&mut s.frames); },
                        _ => {},
                    }
                    TailEnd::Boundary(route, id, values)
                },
                Some(Receiver::Lua(_)) => { assert(false); unreachable!() },
            }
        },
        // This is the input stack for recovery, not a projection of the
        // stack after an externally executed handler or unwind.
        LiveEnd::Fault(error, None) => {
            if !return_route::protected_recovery_enabled(recovery.closing_self) {
                TailEnd::FaultOut(error)
            } else {
                match recovery.found {
                    None => TailEnd::FaultOut(error),
                    Some((index, TailRecoveryStep::Complete(final_error))) =>
                        TailEnd::ProtectedError(error, index, vec![Value::Bool(false), final_error]),
                    Some((index, TailRecoveryStep::Pending(next, refusal))) =>
                        TailEnd::RecoveryPending(error, index, next, refusal),
                }
            }
        },
        _ => TailEnd::Guest(end),
    }
}

// Before recovery the only mutable activation is a Lua receiver. Its
// register edits (or a rejected destination) cannot change who catches.
spec fn same_catcher_spine(before: Seq<Receiver>, after: Seq<Receiver>) -> bool {
    before == after || (before.len() == after.len() && before.len() > 0 && before.last() is Lua
        && after.last() is Lua && before.drop_last() == after.drop_last())
}

proof fn replace_lua_spine(before: Seq<Receiver>, after: Seq<Receiver>)
    requires before.len() > 0, before.last() is Lua,
        after =~= before.drop_last().push(Receiver::Lua(after.last()->Lua_0)),
    ensures same_catcher_spine(before, after),
{
    assert(before.drop_last().len() == before.len() - 1);
    assert(after.len() == before.len());
    assert(after.last() == Receiver::Lua(after.last()->Lua_0));
    assert(after.drop_last() =~= before.drop_last());
}

proof fn observed_catcher_spine(before: LiveView, after: LiveView, reply: LiveReply)
    requires observed(before, after, reply),
    ensures same_catcher_spine(before.frames, after.frames),
{
    if lua_top(before) { replace_lua_spine(before.frames, after.frames); }
}

#[verifier::spinoff_prover]
proof fn spine_after_yields(initial: LiveView, id: CallId, script: GuestScript, h: Seq<CallEdge>, n: int)
    requires exchanges(initial, id, None, script.stops@, h), 0 <= n <= h.len(),
    ensures same_catcher_spine(initial.frames, preceding(initial, None, h, n).0.frames),
    decreases n,
{
    reveal(resumed_view);
    reveal(exchanges);
    if n > 0 {
        spine_after_yields(initial, id, script, h, n - 1);
        let edge = h[n - 1];
        assert(edge.before == preceding(initial, None, h, n - 1).0);
        assert(edge.taken == preceding(initial, None, h, n).0);
        observed_catcher_spine(edge.before, edge.held, script.stops@[script.stops.len() - n].state);
        if edge.taken != edge.held {
            replace_lua_spine(edge.held.frames, edge.taken.frames);
        }
        assert(same_catcher_spine(initial.frames, edge.taken.frames));
    }
}

#[verifier::spinoff_prover]
proof fn tail_fault_keeps_spine(initial: LiveView, after: LiveView, id: CallId, offer: GuestOffer, d: DispatchOutcome)
    requires offer.budget.recovery is Retain, dispatched_live(initial, after, id, offer, d), d.end is Fault,
    ensures d.end->Fault_1 is None && same_catcher_spine(initial.frames, after.frames),
{
    if offer.budget.refusal is None {
        let t = d.guest@->0;
        let script = offer.reply;
        spine_after_yields(initial, id, script, t.yields, t.yields.len() as int);
        match script.end {
            GuestEnd::Park(..) => { assert(false); },
            GuestEnd::Error(error, reply) => {
                let live = choose |v: LiveView| observed(t.before_end, v, reply)
                    && #[trigger] live_fault(v, after, Recovery::Retain, error, d.end);
                observed_catcher_spine(t.before_end, live, reply);
                assert(after.frames == live.frames);
            },
            GuestEnd::Return(values, reply) => {
                let live = choose |v: LiveView| observed(t.before_end, v, reply)
                    && #[trigger] live_return(v, after, Recovery::Retain, values, d.end);
                observed_catcher_spine(t.before_end, live, reply);
                assert(lua_top(live));
                let (used, error) = choose |v: LiveView, e: Error| #[trigger] live_fault(v, after, Recovery::Retain, e, d.end)
                    && v.frames =~= live.frames.drop_last().push(Receiver::Lua(active(v)))
                    && delivered(active(live), active(v), values@, Err(e))
                    && v.vm == live.vm && v.slots == live.slots;
                replace_lua_spine(live.frames, used.frames);
                assert(after.frames == used.frames);
            },
        }
    }
}

proof fn keep_tail_recovery(before: Seq<Receiver>, after: Seq<Receiver>, recovery: TailRecovery)
    requires same_catcher_spine(before, after), tail_recovery_ready(before, recovery),
    ensures tail_recovery_ready(after, recovery),
{
    assert(before.len() == after.len());
    assert forall |i: int| 0 <= i < after.len() implies
        ((#[trigger] after[i] is Protected) == (before[i] is Protected)) by {
        if before != after {
            if i + 1 < after.len() {
                assert(before.drop_last()[i] == before[i]);
                assert(after.drop_last()[i] == after[i]);
            } else {
                assert(before[i] == before.last() && after[i] == after.last());
            }
        }
    }
}

#[verifier::spinoff_prover]
fn route_tail_exit(s: &mut Live, end: LiveEnd, recovery: TailRecovery) -> (out: TailEnd)
    requires end matches LiveEnd::DirectTail(values) ==> lua_top(view(*old(s)))
            && values.len() < usize::MAX && tail_recovery_ready(old(s).frames@.drop_last(), recovery),
        end matches LiveEnd::Forward(values) ==> !lua_top(view(*old(s))) && values.len() < usize::MAX,
        end is Fault ==> end->Fault_1 is None && tail_recovery_ready(old(s).frames@, recovery),
    ensures tail_exits(view(*old(s)), view(*final(s)), end, recovery, out),
{
    let ghost from = view(*s);
    match end {
        LiveEnd::DirectTail(values) => {
            pop_frame(&mut s.frames);
            let ghost lower = view(*s);
            let ghost reply = values;
            let routed = route_live_return(s, Recovery::Retain, values);
            let ghost used = view(*s);
            proof {
                if routed is Fault {
                    assert(lua_top(lower));
                    let (updated, e) = choose |v: LiveView, e: Error|
                        #[trigger] live_fault(v, used, Recovery::Retain, e, routed)
                        && v.frames =~= lower.frames.drop_last().push(Receiver::Lua(active(v)))
                        && delivered(active(lower), active(v), reply@, Err(e))
                        && v.vm == lower.vm && v.slots == lower.slots;
                    replace_lua_spine(lower.frames, updated.frames);
                    keep_tail_recovery(lower.frames, used.frames, recovery);
                }
            }
            let out = route_tail_receiver(s, routed, recovery);
            assert(tail_exits(from, view(*s), end, recovery, out));
            out
        },
        other => route_tail_receiver(s, other, recovery),
    }
}

spec fn live_tail_site(before: LiveView) -> bool {
    let r = active(before);
    let i = r.code@[r.pc as int].1;
    &&& lua_top(before) && inv(r) && r.pc < r.code.len()
    &&& r.code@[r.pc as int].0 == Opcode::Tailcall
    &&& i.ra < r.regs.len() && (i.rb == 0 ==> r.top is Some)
    &&& in_stack(r, i.ra + 1, if i.rb == 0 { r.top->0 as int } else { i.ra + i.rb })
    &&& (r.regs@[i.ra as int] is Function || r.regs@[i.ra as int] is Native || before.vm.unit is Ok)
    &&& r.no_closers
}

// The native offer here is uninterrupted: a protected coroutine unwind
// that restarts a native continuation is not a synchronous reply.
#[verifier::spinoff_prover]
fn departing_tail_receiver(s: &mut Live, offer: GuestOffer, recovery: TailRecovery)
    -> (out: (TailEnd, Ghost<TailTrace>))
    requires live_tail_site(view(*old(s))),
        old(s).vm.keeps_caller ==> offer.reply.stops.len() == 0,
        offer.reply.end matches GuestEnd::Return(values, _) ==> values.len() < usize::MAX
            && (old(s).vm.keeps_caller ==> stack(active(view(*old(s)))).len() + values.len() <= usize::MAX),
        tail_recovery_ready(old(s).frames@.drop_last(), recovery),
        old(s).vm.keeps_caller ==> tail_recovery_ready(old(s).frames@, recovery),
    ensures ({
        let before = view(*old(s));
        let t = out.1@;
        let a = t.run.trace@.admission;
        let b = offer.budget;
        let lower = t.receiver;
        let adjusted = GuestOffer { budget: CallBudget { recovery: Recovery::Retain, ..b }, ..offer };
        &&& source_step(before, a.selected, CallSource::Word, a.step)
        &&& routed(a.step, t.run.action, b.depth, a.depth, b.pending, b.charged, a.charged)
        &&& if before.vm.keeps_caller {
            &&& t.run.action matches Some(Follow::Enter(ByteExit::TailCall(f, args), None))
            &&& lower == a.selected && active(lower).pc == active(before).pc + 1
            &&& active(lower).suspension.waiting == Some(Destination::NativeTail(active(before).code@[active(before).pc as int].1.ra))
            &&& entered(lower, t.completion, call_id(f, args, None, a), adjusted, t.run)
            &&& (b.refusal is None && offer.reply.end is Return ==> {
                let (values, edits) = (offer.reply.end->Return_0, offer.reply.end->Return_1);
                let base = active(before).code@[active(before).pc as int].1.ra;
                let departed = active(t.completion);
                &&& t.run.end == LiveEnd::DirectTail(values)
                &&& departed.pc == active(before).pc + 1 && departed.suspension.waiting is None
                &&& exists |live: LiveView| #[trigger] observed(lower, live, edits)
                    && result_contents(active(live).regs@, active(live).spill@, departed, base, 0, values@)
            })
        } else {
            &&& t.run.action matches Some(Follow::Leave(ByteExit::TailCall(f, args)))
            &&& lower.frames == before.frames.drop_last() && lower.vm == a.selected.vm && lower.slots == a.selected.slots
            &&& entered(lower, t.completion, call_id(f, args, None, a), adjusted, t.run)
        }
        &&& t.run.end is Fault ==> t.run.end->Fault_1 is None
        &&& if before.vm.keeps_caller { tail_exits(t.completion, view(*final(s)), t.run.end, recovery, out.0) }
            else { tail_delivered(t.completion, view(*final(s)), t.run.end, recovery, out.0) }
    }),
{
    let ghost start = view(*s);
    let step = selected_live_step(s, CallSource::Word);
    let ghost saved = step;
    let (mut depth, mut charged) = (offer.budget.depth, offer.budget.charged);
    let action = follow_result(step, &mut depth, offer.budget.pending, &mut charged);
    let ghost a = LiveAdmission { selected: view(*s), step: saved, depth, charged };
    let (target, args) = match &action {
        Some(Follow::Leave(ByteExit::TailCall(target, args))) => {
            pop_frame(&mut s.frames);
            (target, args)
        },
        Some(Follow::Enter(ByteExit::TailCall(target, args), None)) => (target, args),
        _ => { assert(false); unreachable!() },
    };
    let ghost receiver = view(*s);
    // Do not pop a failed receiver before the external boundary search.
    let mut offered = offer;
    offered.budget.recovery = Recovery::Retain;
    let ghost input = offered;
    let id: Ghost<CallId> = Ghost(call_id(*target, *args, None, a));
    let d = dispatch_live_offer(s, id, offered);
    let ghost completion = view(*s);
    proof {
        if start.vm.keeps_caller {
            replace_lua_spine(start.frames, receiver.frames);
            keep_tail_recovery(start.frames, receiver.frames, recovery);
            if input.budget.refusal is None && input.reply.end is Return {
                let script = input.reply;
                let trace = d.guest@->0;
                assert(trace.before_end == receiver);
                let seen = choose |v: LiveView| observed(trace.before_end, v, script.end->Return_1)
                    && #[trigger] live_return(v, completion, Recovery::Retain, script.end->Return_0, d.end);
                let frame = active(seen);
                let base = active(start).code@[active(start).pc as int].1.ra;
                let values = script.end->Return_0;
                assert(lua_top(seen) && frame.suspension.waiting == Some(Destination::NativeTail(base)));
                assert(stack(frame).len() <= stack(active(start)).len());
                if d.end is Fault {
                    let (used, e) = choose |v: LiveView, e: Error|
                        #[trigger] live_fault(v, completion, Recovery::Retain, e, d.end)
                        && v.frames =~= seen.frames.drop_last().push(Receiver::Lua(active(v)))
                        && delivered(frame, active(v), values@, Err(e)) && v.vm == seen.vm && v.slots == seen.slots;
                    assert(false);
                }
                assert(d.end == LiveEnd::DirectTail(values));
                assert(result_contents(frame.regs@, frame.spill@, active(completion), base, 0, values@));
                assert(completion.frames.drop_last() =~= start.frames.drop_last());
            }
        }
        if d.end is Fault {
            tail_fault_keeps_spine(receiver, completion, id@, input, d);
            keep_tail_recovery(receiver.frames, completion.frames, recovery);
        }
    }
    let ghost run = LiveRun { action, end: d.end, unused: d.unused, downstream: d.downstream,
        trace: Ghost(LiveTrace { admission: a, guest: d.guest@ }) };
    let out = if matches!(action, Some(Follow::Enter(..))) {
        route_tail_exit(s, d.end, recovery)
    } else {
        route_tail_receiver(s, d.end, recovery)
    };
    (out, Ghost(TailTrace { receiver, completion, run }))
}

struct InterruptedTail { run: LiveRun, receipt: LiveView, placed: LiveView, returned: Values, exit: LiveView }

#[verifier::spinoff_prover]
fn interrupted_native_tail(s: &mut Live, offer: GuestOffer, recovery: TailRecovery)
    -> (out: (TailEnd, Ghost<InterruptedTail>))
    requires live_tail_site(view(*old(s))), old(s).vm.keeps_caller,
        ({ let r = active(view(*old(s)));
           r.pc + 1 < r.code.len() && {
               let j = r.code@[r.pc + 1];
               j.0 == Opcode::Return && j.1.rb == 0 && j.1.ra <= r.code@[r.pc as int].1.ra
           } }),
        offer.budget.refusal is None, offer.reply.stops.len() > 0,
        offer.reply.end matches GuestEnd::Return(values, _)
            && stack(active(view(*old(s)))).len() + values.len() < usize::MAX,
        tail_recovery_ready(old(s).frames@.drop_last(), recovery),
    ensures ({
        let start = view(*old(s));
        let r = active(start);
        let a = r.code@[r.pc as int].1.ra;
        let j = r.code@[r.pc + 1].1.ra;
        let t = out.1@;
        let reply = offer.reply.end->Return_0@;
        &&& live_call(start, t.placed, CallSource::Word, offer, t.run)
        &&& t.run.end is Accepted
        &&& active(t.run.trace@.admission.selected).suspension.waiting == Some(Destination::NativeTail(a))
        &&& observed(t.run.trace@.guest->0.before_end, t.receipt, offer.reply.end->Return_1)
        &&& active(t.receipt).suspension.waiting == Some(Destination::Results(a, 0))
        &&& active(t.placed).suspension.waiting is None
        &&& active(t.placed).pc == r.pc + 1 && active(t.placed).top == Some((a + reply.len()) as usize)
        &&& stack(active(t.placed)).subrange(a as int, a + reply.len()) == reply
        &&& t.returned@ == stack(active(t.receipt)).subrange(j as int, a as int) + reply
        &&& t.exit.frames =~= start.frames.drop_last().push(Receiver::Lua(active(t.exit)))
        &&& active(t.exit).pc == r.pc + 2
        &&& tail_exits(t.exit, view(*final(s)), LiveEnd::DirectTail(t.returned), recovery, out.0)
    }),
{
    let ghost start = view(*s);
    let ghost r = active(start);
    let ghost a = r.code@[r.pc as int].1.ra;
    let ghost j = r.code@[r.pc + 1].1.ra;
    let ghost supplied = offer;
    let run = selected_call_resume(s, CallSource::Word, offer);
    let ghost placed = view(*s);
    let ghost selected = run.trace@.admission.selected;
    let ghost script = supplied.reply;
    let ghost trace = run.trace@.guest->0;
    let ghost reply = script.end->Return_0;
    proof {
        let admission = run.trace@.admission;
        assert(run.action matches Some(Follow::Enter(ByteExit::TailCall(f, args), None)));
        let id = match &run.action {
            Some(Follow::Enter(ByteExit::TailCall(f, args), None)) => call_id(*f, *args, None, admission),
            _ => arbitrary(),
        };
        assert(guest_run(selected, placed, id, None, script, supplied.budget.recovery, (run.end, Ghost(trace))));
        reveal(resumed_view);
        frame_before_exchange(selected, id, None, script.stops@, trace.yields, trace.yields.len() as int);
        spine_after_yields(selected, id, script, trace.yields, trace.yields.len() as int);
    }
    let ghost receipt = choose |v: LiveView| observed(trace.before_end, v, script.end->Return_1)
        && #[trigger] live_return(v, placed, supplied.budget.recovery, reply, run.end);
    proof {
        reveal(resumed_view);
        assert(same_live_frame(resumed_view(selected), receipt));
        let frame = active(receipt);
        assert(frame.suspension.waiting == Some(Destination::Results(a, 0)));
        assert(stack(frame).len() <= stack(r).len());
        let ready = active(placed);
        if run.end is Fault {
            let (used, e) = choose |v: LiveView, e: Error|
                #[trigger] live_fault(v, placed, supplied.budget.recovery, e, run.end)
                && v.frames =~= receipt.frames.drop_last().push(Receiver::Lua(active(v)))
                && delivered(frame, active(v), reply@, Err(e)) && v.vm == receipt.vm && v.slots == receipt.slots;
            assert(false);
        }
        assert(run.end is Accepted);
        reveal(result_contents);
        assert(ready.no_closers && ready.pc == r.pc + 1 && inv(ready));
        open_tail_interval(frame, ready, a, reply@, j as int);
        observed_catcher_spine(trace.before_end, receipt, script.end->Return_1);
        assert(placed.frames.drop_last() =~= start.frames.drop_last());
    }
    let step = selected_live_step(s, CallSource::Word);
    let Ok(Some(Step::End(ByteExit::Return(returned)))) = step else { unreachable!() };
    let ghost exit = view(*s);
    let ghost values = returned;
    let out = route_tail_exit(s, LiveEnd::DirectTail(returned), recovery);
    (out, Ghost(InterruptedTail { run, receipt, placed, returned: values, exit }))
}

}
