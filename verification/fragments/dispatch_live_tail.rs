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

enum TailEnd {
    Guest(LiveEnd), Done(Values), Boundary(ReturnTo, usize, Values),
    ProtectedReturn(Values), ProtectedError(Value, Error, Option<(Value, Value)>),
}

spec fn tail_delivered(from: LiveView, after: LiveView, end: LiveEnd, handler_reply: Value, out: TailEnd) -> bool {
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
        LiveEnd::Fault(error, None) if from.frames.len() > 0 && from.frames.last() is Protected => {
            let handler = from.frames.last()->Protected_1;
            out == TailEnd::ProtectedError(Value::Bool(false), error,
                if handler is Some { Some((handler->0, handler_reply)) } else { None })
                && after.frames == from.frames.drop_last()
        },
        _ => out == TailEnd::Guest(end) && after.frames == from.frames,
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
fn route_tail_receiver(s: &mut Live, end: LiveEnd, handler_reply: Value) -> (out: TailEnd)
    requires end matches LiveEnd::Forward(values) ==> !lua_top(view(*old(s))) && values.len() < usize::MAX,
    ensures tail_delivered(view(*old(s)), view(*final(s)), end, handler_reply, out),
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
        LiveEnd::Fault(error, None) => {
            if let Some(Receiver::Protected(_, handler)) = s.frames.last() {
                let reply = match *handler { Some(f) => Some((f, handler_reply)), None => None };
                pop_frame(&mut s.frames);
                TailEnd::ProtectedError(Value::Bool(false), error, reply)
            } else { TailEnd::Guest(end) }
        },
        _ => TailEnd::Guest(end),
    }
}

#[verifier::spinoff_prover]
fn departing_tail_receiver(s: &mut Live, offer: GuestOffer, handler_reply: Value)
    -> (out: (TailEnd, Ghost<TailTrace>))
    requires ({
        let before = view(*old(s));
        let r = active(before);
        &&& lua_top(before) && inv(r) && r.pc < r.code.len()
        &&& r.code@[r.pc as int].0 == Opcode::Tailcall && !before.vm.keeps_caller
        &&& ({ let i = r.code@[r.pc as int].1; i.ra < r.regs.len()
            && (i.rb == 0 ==> r.top is Some)
            && in_stack(r, i.ra + 1, if i.rb == 0 { r.top->0 as int } else { i.ra + i.rb })
            && (r.regs@[i.ra as int] is Function || r.regs@[i.ra as int] is Native || before.vm.unit is Ok)
            && r.no_closers })
    }),
        offer.reply.end matches GuestEnd::Return(values, _) ==> values.len() < usize::MAX,
    ensures ({
        let before = view(*old(s));
        let t = out.1@;
        let a = t.run.trace@.admission;
        let b = offer.budget;
        let lower = t.receiver;
        let protected = lower.frames.len() > 0 && lower.frames.last() is Protected;
        let adjusted = GuestOffer { budget: if protected { CallBudget { recovery: Recovery::Retain, ..b } } else { b }, ..offer };
        &&& source_step(before, a.selected, CallSource::Word, a.step)
        &&& t.run.action matches Some(Follow::Leave(ByteExit::TailCall(f, args)))
        &&& routed(a.step, t.run.action, b.depth, a.depth, b.pending, b.charged, a.charged)
        &&& lower.frames == before.frames.drop_last() && lower.vm == a.selected.vm && lower.slots == a.selected.slots
        &&& entered(lower, t.completion, call_id(f, args, None, a), adjusted, t.run)
        &&& tail_delivered(t.completion, view(*final(s)), t.run.end, handler_reply, out.0)
    }),
{
    let step = selected_live_step(s, CallSource::Word);
    let ghost saved = step;
    let (mut depth, mut charged) = (offer.budget.depth, offer.budget.charged);
    let action = follow_result(step, &mut depth, offer.budget.pending, &mut charged);
    let ghost a = LiveAdmission { selected: view(*s), step: saved, depth, charged };
    let Some(Follow::Leave(ByteExit::TailCall(target, args))) = &action else { unreachable!() };
    pop_frame(&mut s.frames);
    let ghost receiver = view(*s);
    let mut offered = offer;
    if matches!(s.frames.last(), Some(Receiver::Protected(..))) {
        offered.budget.recovery = Recovery::Retain;
    }
    let d = dispatch_live_offer(s, Ghost(call_id(*target, *args, None, a)), offered);
    let ghost completion = view(*s);
    let ghost run = LiveRun { action, end: d.end, unused: d.unused, downstream: d.downstream,
        trace: Ghost(LiveTrace { admission: a, guest: d.guest@ }) };
    let out = route_tail_receiver(s, d.end, handler_reply);
    (out, Ghost(TailTrace { receiver, completion, run }))
}

}
