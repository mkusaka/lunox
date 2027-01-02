verus! {

fn no_live_edits() -> (e: LiveReply)
    ensures e.regs.len() == 0 && e.varargs.len() == 0 && e.slots.len() == 0 && e.world is None,
{ LiveReply { regs: Vec::new(), varargs: Vec::new(), slots: Vec::new(), world: None } }

fn live_budget() -> (b: CallBudget)
    ensures b.depth == 0 && b.pending == 0 && !b.charged && b.refusal is None && b.recovery is Retain,
{ CallBudget { depth: 0, pending: 0, charged: false, overflow: Error { blame: Blame::Raw, cause: 20, pc: 1 },
    invalid_charge: Error { blame: Blame::Raw, cause: 21, pc: 1 }, refusal: None, recovery: Recovery::Retain } }

fn no_live_slots() -> (s: CloseStack)
    ensures s.values.len() == 0 && s.registers.len() == 0,
{ CloseStack { values: Vec::new(), registers: Vec::new() } }

fn guest_terminal(end: GuestEnd) -> (script: GuestScript)
    ensures script.stops.len() == 0 && script.end == end,
{ GuestScript { stops: Vec::new(), end } }

// Auditor's resume-arguments.lua plus a live edit to a caller local
// and an alternative error ending that must retain the failed frame.
#[verifier::spinoff_prover]
fn witness_live_f(vm: Lua, raises: bool) {
    let f = Value::Function(6);
    let word = example_word(Opcode::Call, 1, 1, 3);
    let frame = example_frame(vec![Value::Int(5), f, Value::Nil], vec![word]);
    let mut s = Live { frames: vec![Receiver::Lua(frame)], vm, slots: no_live_slots() };
    let error = Error { blame: Blame::Raw, cause: 57, pc: 3 };
    let mut edit = no_live_edits();
    edit.regs = vec![Value::Int(88)];
    let first = Exchange { yielded: vec![Value::Int(17)], resume: vec![Value::Int(42)], state: edit };
    let second = Exchange { yielded: vec![Value::Int(44)], resume: Vec::new(), state: no_live_edits() };
    let end = if raises { GuestEnd::Error(error, no_live_edits()) }
        else { GuestEnd::Return(vec![Value::Int(99), Value::Int(42)], no_live_edits()) };
    let script = GuestScript { stops: vec![second, first], end };
    let out = selected_call_resume(&mut s, CallSource::Word, GuestOffer { budget: live_budget(), reply: script });
    proof {
        reveal(result_contents);
        reveal(exchanges);
        assert(out.action matches Some(Follow::Enter(ByteExit::TailCall(f0, args), None)) && f0 == f && args.len() == 0);
        assert(out.unused is None && out.trace@.guest is Some);
        let t = out.trace@.guest->0;
        assert(t.yields.len() == 2);
        let x = t.yields[0]; let y = t.yields[1];
        assert(x.id == y.id && x.id.target == f && !x.id.charged && x.id.depth == 0);
        assert(x.input is None && x.yielded =~= seq![Value::Int(17)]);
        assert(y.input matches Some(v) && v =~= seq![Value::Int(42)]);
        assert(y.yielded =~= seq![Value::Int(44)]);
        reveal(resumed_view);
        assert(active(x.held).suspension.waiting == Some(Destination::Results(1, 3)));
        assert(x.taken == x.held && y.before == x.taken);
        assert(active(y.held).suspension.waiting == Some(Destination::Results(1, 3)));
        assert(active(y.held).regs@[0] == Value::Int(88));
        assert(t.before_end == y.held && (t.last_input matches Some(v) && v.len() == 0));
        let after = view(s);
        if raises {
            assert(out.end == LiveEnd::Fault(error, None));
            assert(active(after).regs@[0] == Value::Int(88));
            assert(active(after).suspension.waiting == Some(Destination::Results(1, 3)));
        } else {
            assert(out.end is Accepted);
            assert(active(after).suspension.waiting is None);
            assert(active(after).regs@ =~= seq![Value::Int(88), Value::Int(99), Value::Int(42)]);
        }
    }
}

#[verifier::spinoff_prover]
fn witness_live_f_resume(vm: Lua, refused: bool, raises: bool) {
    let f = Value::Function(6);
    let word = example_word(Opcode::Call, 1, 1, 2);
    let frame = example_frame(vec![Value::Int(5), f], vec![word]);
    let mut s = Live { frames: vec![Receiver::Lua(frame)], vm, slots: no_live_slots() };
    let e = Error { blame: Blame::Raw, cause: 58, pc: 1 };
    let why = DispatchRefusal::Overflow("stack overflow", 0);
    let mut budget = live_budget();
    if refused { budget.refusal = Some((DispatchRefusal::Overflow("stack overflow", 0), e)); }
    let reply = guest_terminal(GuestEnd::Park(vec![Value::Int(17)], no_live_edits()));
    let ghost offered = reply;
    let run = selected_call_resume(&mut s, CallSource::Word, GuestOffer { budget, reply });
    if refused {
        assert(run.downstream == Some(why) && run.unused == Some(offered));
        assert(run.end == LiveEnd::Fault(e, None) && run.trace@.guest is None);
        assert(view(s) == run.trace@.admission.selected);
        return;
    }
    let LiveEnd::Parked(p) = run.end else { unreachable!() };
    let ghost parked = p;
    assert(p.yielded@ =~= seq![Value::Int(17)]);
    let mut edit = no_live_edits(); edit.regs = vec![Value::Int(88)];
    let last = if raises { GuestEnd::Error(e, edit) } else { GuestEnd::Return(vec![Value::Int(99)], edit) };
    let script = GuestScript {
        stops: vec![Exchange { yielded: vec![Value::Int(44)], resume: Vec::new(), state: no_live_edits() }],
        end: last,
    };
    let (out, Ghost(t)) = resume_live_call(&mut s, p, vec![Value::Int(42)], script, Recovery::Pop);
    proof {
        reveal(result_contents);
        reveal(exchanges);
        assert(t.yields.len() == 1 && t.yields[0].id == parked.id@);
        assert(t.yields[0].input matches Some(args) && args =~= seq![Value::Int(42)]);
        assert(t.yields[0].yielded =~= seq![Value::Int(44)]);
        reveal(resumed_view);
        let edge = t.yields[0];
        assert(active(parked.held@).suspension.waiting == Some(Destination::Results(1, 2)));
        assert(edge.before == parked.held@ && edge.taken == edge.held && t.before_end == edge.held);
        if raises {
            assert(out matches LiveEnd::Fault(error, Some(Receiver::Lua(frame))) && error == e
                && frame.regs@[0] == Value::Int(88) && frame.suspension.waiting == Some(Destination::Results(1,2)));
            assert(s.frames.len() == 0);
        } else {
            assert(out is Accepted && active(view(s)).regs@ =~= seq![Value::Int(88),Value::Int(99)]);
        }
    }
}
// The pcall and xpcall receivers from witness.lua:185–190, plus the
// non-protected lower frame from audit_tail_destination and an API row.
#[verifier::spinoff_prover]
fn witness_live_t(mut vm: Lua, mode: u8) {
    let f = Value::Function(6);
    let handler = Value::Function(8);
    let handled = Value::Bytes(30);
    vm.keeps_caller = false;
    let word = example_word(Opcode::Tailcall, 1, 1, 0);
    let callee = example_frame(vec![Value::Nil, f], vec![word, example_word(Opcode::Return, 0, 0, 0)]);
    let mut parent = example_frame(vec![Value::Int(1), Value::Nil, Value::Nil, Value::Nil], Vec::new());
    parent.suspension.waiting = Some(Destination::Results(2, 0));
    let receiver = if mode == 0 || mode == 1 { Receiver::Protected(99, if mode == 1 { Some(handler) } else { None }) }
        else if mode == 2 { Receiver::Other(98, OtherReceiver::Api) } else { Receiver::Lua(parent) };
    let frames = if mode == 4 { vec![Receiver::Lua(callee)] } else { vec![receiver, Receiver::Lua(callee)] };
    let mut s = Live { frames, vm, slots: no_live_slots() };
    let error = Error { blame: Blame::Raw, cause: 31, pc: 8 };
    let end = if mode == 1 { GuestEnd::Error(error, no_live_edits()) }
        else { GuestEnd::Return(vec![Value::Int(7), Value::Int(42)], no_live_edits()) };
    let mut edit = no_live_edits();
    if mode > 2 { edit.regs = vec![Value::Int(88)]; }
    let reply = GuestScript { stops: vec![Exchange { yielded: vec![Value::Bytes(9)], resume: Vec::new(), state: edit }], end };
    let ghost offered = reply;
    let found = if mode == 0 || mode == 1 { Some((0usize, TailRecoveryStep::Complete(handled))) } else { None };
    let (end, Ghost(t)) = departing_tail_receiver(&mut s, GuestOffer { budget: live_budget(), reply },
        TailRecovery { closing_self: false, found });
    proof {
        reveal(result_contents); reveal(exchanges); reveal(resumed_view);
        assert(t.receiver.frames =~= if mode == 4 { Seq::empty() } else { seq![receiver] });
        assert(t.run.action matches Some(Follow::Leave(ByteExit::TailCall(target, args))) && target == f && args.len() == 0);
        if mode == 0 {
            assert(end matches TailEnd::ProtectedReturn(values) && values@ =~= seq![Value::Bool(true), Value::Int(7), Value::Int(42)]);
            assert(s.frames.len() == 0);
        } else if mode == 1 {
            assert(end matches TailEnd::ProtectedError(original, 0, values)
                && original == error && values@ =~= seq![Value::Bool(false), handled]);
            assert(view(s) == t.completion && s.frames@ =~= seq![receiver]);
        } else if mode == 2 {
            assert(end matches TailEnd::Boundary(ReturnTo::Api, 98, values) && values@ =~= seq![Value::Int(7), Value::Int(42)]);
            assert(s.frames.len() == 0);
        } else if mode == 4 {
            assert(end matches TailEnd::Done(values) && values@ =~= seq![Value::Int(7), Value::Int(42)]);
            assert(s.frames.len() == 0);
        } else {
            assert(end == TailEnd::Guest(LiveEnd::Accepted));
            let guest = t.run.trace@.guest->0;
            assert(guest.yields.len() == 1);
            let edge = guest.yields[0];
            assert(edge.before == t.receiver);
            assert(active(edge.held).regs@[0] == Value::Int(88));
            let pre = choose |v: LiveView| observed(edge.held, v, offered.end->Return_1)
                && #[trigger] live_return(v, t.completion, Recovery::Retain, offered.end->Return_0, t.run.end);
            assert(active(pre).regs@[0] == Value::Int(88));
            assert(result_contents(active(pre).regs@, active(pre).spill@, active(t.completion), 2, 0,
                offered.end->Return_0@));
            assert(view(s) == t.completion);
            assert(active(view(s)).top == Some(4));
            assert(stack(active(view(s))).subrange(2,4) =~= seq![Value::Int(7), Value::Int(42)]);
            let bank = stack(active(view(s))).take(2);
            assert(bank == (active(pre).regs@ + active(pre).spill@).take(2));
            assert(bank[0] == active(pre).regs@[0] && bank[0] == stack(active(view(s)))[0]);
            assert(active(view(s)).regs@[0] == Value::Int(88));
        }
    }
}

proof fn edited_tail_result(from: LiveView, after: LiveView, values: Values,
    recovery: TailRecovery, out: TailEnd, protected: bool)
    requires tail_exits(from, after, LiveEnd::DirectTail(values), recovery, out),
        from.frames.len() == if protected { 2int } else { 1int },
        protected ==> from.frames[0] is Protected,
    ensures after.frames.len() == 0,
        if protected { out matches TailEnd::ProtectedReturn(v) && v@ =~= seq![Value::Bool(true)] + values@ }
        else { out == TailEnd::Done(values) },
{
    let lower = LiveView { frames: from.frames.drop_last(), ..from };
    assert(!lua_top(lower));
    let (used, routed) = choose |used: LiveView, routed: LiveEnd|
        #[trigger] live_return(lower, used, Recovery::Retain, values, routed)
        && tail_delivered(used, after, routed, recovery, out);
}

// native-tail-resume.lua: the same edited chunk has two exits. Only
// the interrupted call reads RETURN's J and exposes the prefix.
#[verifier::spinoff_prover]
fn witness_edited_native_tail(mut vm: Lua, protected: bool, interrupted: bool, matching: bool) {
    vm.keeps_caller = true;
    let j = if matching { 1 } else { 0 };
    let frame = example_frame(vec![Value::Int(5), Value::Native(7)],
        vec![example_word(Opcode::Tailcall, 1, 1, 0), example_word(Opcode::Return, j, 0, 0)]);
    let top = Receiver::Lua(frame);
    let receiver = Receiver::Protected(1, None);
    let frames = if protected { vec![receiver, top] } else { vec![top] };
    let mut s = Live { frames, vm, slots: no_live_slots() };
    let values = vec![Value::Int(7), Value::Nil, Value::Int(9)];
    let ghost reply = values;
    let end = GuestEnd::Return(values, no_live_edits());
    let recovery = TailRecovery { closing_self: false, found: if protected {
        Some((0, TailRecoveryStep::Complete(Value::Nil)))
    } else { None } };
    if interrupted {
        let script = GuestScript { stops: vec![Exchange { yielded: vec![Value::Int(5)],
            resume: vec![Value::Int(7), Value::Nil, Value::Int(9)], state: no_live_edits() }], end };
        let (out, Ghost(t)) = interrupted_native_tail(&mut s, GuestOffer { budget: live_budget(), reply: script }, recovery);
        proof {
            reveal(resumed_view);
            reveal(exchanges);
            let trace = t.run.trace@;
            let exchange = trace.guest->0.yields[0];
            assert(exchange.before == trace.admission.selected);
            assert(active(exchange.before).regs@[0] == Value::Int(5));
            assert(active(exchange.held).regs@[0] == Value::Int(5));
            assert(active(t.receipt).regs@[0] == Value::Int(5));
            assert(stack(active(t.receipt)).subrange(0, 1) =~= seq![Value::Int(5)]);
            assert(t.returned@ =~= if matching { reply@ } else { seq![Value::Int(5)] + reply@ });
            edited_tail_result(t.exit, view(s), t.returned, recovery, out, protected);
        }
    } else {
        let offer = GuestOffer { budget: live_budget(), reply: guest_terminal(end) };
        let (out, Ghost(t)) = departing_tail_receiver(&mut s, offer, recovery);
        proof {
            assert(t.run.end == LiveEnd::DirectTail(reply));
            reveal(result_contents);
            let departed = active(t.completion);
            assert(departed.pc == 1 && departed.top == Some(4) && departed.suspension.waiting is None);
            assert(stack(departed).subrange(1, 4) == reply@);
            assert(t.completion.frames =~= if protected {
                seq![receiver, Receiver::Lua(active(t.completion))]
            } else { seq![Receiver::Lua(active(t.completion))] });
            edited_tail_result(t.completion, view(s), reply, recovery, out, protected);
        }
    }
}

// tail-self.lua: the immediate xpcall receiver is bypassed during self-close.
// Also exercise the same candidate when enabled, and a pending deeper catch.
#[verifier::spinoff_prover]
fn witness_tail_fault_boundary(mut vm: Lua, mode: u8, refused: bool) {
    let callee = Value::Function(7);
    let protected = Receiver::Protected(1, Some(Value::Function(8)));
    let pairs = Receiver::Other(2, OtherReceiver::Pairs);
    let error = Error { blame: Blame::Raw, cause: 37, pc: 1 };
    let handled = Value::Bytes(30);
    vm.keeps_caller = false;
    let top = Receiver::Lua(example_frame(vec![Value::Nil, callee], vec![example_word(Opcode::Tailcall, 1, 1, 0)]));
    let frames = if mode == 2 { vec![protected, pairs, top] } else if mode == 3 { vec![top] } else { vec![protected, top] };
    let mut s = Live { frames, vm, slots: no_live_slots() };
    let mut budget = live_budget();
    if refused { budget.refusal = Some((DispatchRefusal::Overflow("stack overflow", 0), error)); }
    let reply = guest_terminal(GuestEnd::Error(error, no_live_edits()));
    let ghost offered = reply;
    let next = ByteExit::TailCall(Value::Function(19), vec![Value::Table(3)]);
    let ghost pending = next;
    let found = if mode == 2 { Some((0usize, TailRecoveryStep::Pending(next, None))) }
        else if mode == 3 { None } else { Some((0usize, TailRecoveryStep::Complete(handled))) };
    let (out, Ghost(t)) = departing_tail_receiver(&mut s, GuestOffer { budget, reply },
        TailRecovery { closing_self: mode == 0, found });
    assert(t.run.end == LiveEnd::Fault(error, None) && view(s) == t.completion);
    assert(t.run.action matches Some(Follow::Leave(ByteExit::TailCall(f, _))) && f == callee);
    if refused { assert(t.run.unused == Some(offered)); }
    else { assert(t.run.unused is None); }
    if mode == 0 {
        assert(out == TailEnd::FaultOut(error) && s.frames@ =~= seq![protected]);
    } else if mode == 2 {
        assert(out == TailEnd::RecoveryPending(error, 0, pending, None));
        assert(s.frames@ =~= seq![protected, pairs]);
    } else if mode == 3 {
        assert(out == TailEnd::FaultOut(error) && s.frames.len() == 0);
    } else {
        assert(out matches TailEnd::ProtectedError(original, 0, values)
            && original == error && values@ =~= seq![Value::Bool(false), handled]);
    }
}

#[verifier::spinoff_prover]
fn witness_tail_acceptance_fault(mut vm: Lua) {
    vm.keeps_caller = false;
    let frame = example_frame(vec![Value::Nil, Value::Function(7)], vec![example_word(Opcode::Tailcall, 1, 1, 0)]);
    // A malformed continuation with no saved destination rejects delivery.
    let lower = example_frame(vec![Value::Int(9)], Vec::new());
    let mut s = Live { frames: vec![Receiver::Protected(1, None), Receiver::Lua(lower), Receiver::Lua(frame)],
        vm, slots: no_live_slots() };
    let reply = guest_terminal(GuestEnd::Return(vec![Value::Int(7)], no_live_edits()));
    let final_error = Value::Bytes(31);
    let (out, Ghost(t)) = departing_tail_receiver(&mut s, GuestOffer { budget: live_budget(), reply },
        TailRecovery { closing_self: false, found: Some((0, TailRecoveryStep::Complete(final_error))) });
    assert(t.run.end == LiveEnd::Fault(raw(), None) && t.run.unused is None);
    assert(view(s) == t.completion);
    assert(active(t.completion).regs@ =~= seq![Value::Int(9)]);
    assert(active(t.completion).suspension.waiting is None);
    assert(out matches TailEnd::ProtectedError(original, 0, values)
        && original == raw() && values@ =~= seq![Value::Bool(false), final_error]);
}

// concat-resumed-method.lua. The first __concat stops twice, replacing
// the method between stops. Use the nonzero A/three-register shape.
#[verifier::spinoff_prover]
fn witness_live_concat(mut vm: Lua, mut changed: Lua) {
    let t = Value::Table(9);
    let first = Value::Function(6);
    let second = Value::Function(7);
    let e = Error { blame: Blame::Raw, cause: 31, pc: 8 };
    vm.unit = Ok(()); vm.meta = vec![t]; vm.methods = vec![(t, "__concat", first)];
    changed.unit = Ok(()); changed.meta = vec![t]; changed.methods = vec![(t, "__concat", second)];
    let ghost expected = changed.methods@;
    let f = example_frame(vec![t,t,t,t,t,t], vec![example_word(Opcode::Concat, 3, 3, 0)]);
    let mut s = Live { frames: vec![Receiver::Lua(f)], vm, slots: no_live_slots() };
    let mut update = no_live_edits(); update.world = Some(changed);
    let a = GuestOffer { budget: live_budget(), reply: GuestScript {
        stops: vec![
            Exchange { yielded: vec![Value::Bytes(2)], resume: vec![Value::Int(11)], state: update },
            Exchange { yielded: vec![Value::Bytes(1)], resume: vec![Value::Int(10)], state: no_live_edits() },
        ],
        end: GuestEnd::Return(vec![t], no_live_edits()),
    } };
    let b = GuestOffer { budget: live_budget(), reply: GuestScript {
        stops: vec![Exchange { yielded: vec![Value::Bytes(3)], resume: vec![Value::Int(12)], state: no_live_edits() }],
        end: GuestEnd::Return(vec![Value::Bytes(88)], no_live_edits()),
    } };
    let right = LiveConcatOffer { run: Ok(None), primitive: Err(e), miss: Err(e), call: a };
    let left = LiveConcatOffer { run: Ok(None), primitive: Err(e), miss: Err(e), call: b };
    let mut offers = vec![left, right];
    let (out, Ghost(installed), Ghost(h)) = live_concat(&mut s, &mut offers);
    proof {
        reveal_strlit(".."); reveal_strlit("__concat"); reveal_with_fuel(probe, 3); reveal(prepared_binary);
        reveal(concat_visit);
        reveal(exchanges); reveal(resumed_view);
        assert(h.len() > 0);
        let edge = h[0];
        assert(active(edge.before).concat == Some((3, 6)) && active(edge.before).regs@[4] == t && active(edge.before).regs@[5] == t);
        assert(edge.run.action matches Some(Follow::Enter(ByteExit::TailCall(f, args), _)) && f == first && args@ =~= seq![t,t]);
        assert(concat_visit(edge, right, 3));
        assert(edge.run.trace@.guest is Some);
        let stops = edge.run.trace@.guest->0.yields;
        assert(stops.len() == 2);
        assert(stops[0].yielded =~= seq![Value::Bytes(1)] && stops[1].yielded =~= seq![Value::Bytes(2)]);
        assert(stops[0].id.target == first && stops[1].id == stops[0].id);
        assert(stops[1].input == Some(seq![Value::Int(10)]));
        assert(edge.run.trace@.guest->0.last_input == Some(seq![Value::Int(11)]));
        assert(stops[1].held.vm.methods@ == expected);
        assert(active(stops[0].held).concat == Some((3, 5)) && active(stops[1].held).concat == Some((3, 5)));
        assert(active(stops[0].held).suspension.waiting == Some(Destination::Register(4))
            && active(stops[1].held).suspension.waiting == Some(Destination::Register(4)));
        assert(keep_reducing(edge.run));
        assert(active(edge.after).concat == Some((3,5)));
        assert(edge.after.vm.methods@ == expected);
        assert(h.len() == 2);
        let next = h[1];
        assert(active(next.before).regs@[3] == t && active(next.before).regs@[4] == t);
        assert(next.run.action matches Some(Follow::Enter(ByteExit::TailCall(f, args), _)) && f == second && args@ =~= seq![t,t]);
        assert(concat_visit(next, left, 3));
        let last = next.run.trace@.guest->0;
        assert(next.run.trace@.guest is Some && last.yields.len() == 1);
        assert(last.yields[0].id.target == second && last.yields[0].yielded =~= seq![Value::Bytes(3)]);
        assert(last.last_input == Some(seq![Value::Int(12)]));
        assert(out == LiveConcatEnd::Value(Value::Bytes(88)));
    }
}
// extra-runtime.lua:42–56. The first closer rewrites a still-registered
// cell. A registration below A is never selected by this instruction.
#[verifier::spinoff_prover]
fn witness_live_close(mut vm: Lua) {
    let below = Value::Table(1);
    let old = Value::Table(2);
    let newer = Value::Table(3);
    let replacement = Value::Table(99);
    let f = Value::Function(6); let g = Value::Function(7);
    vm.unit = Ok(());
    vm.methods = vec![(newer, "__close", f), (replacement, "__close", g), (old, "__close", f)];
    let frame = example_frame(vec![below, old, newer], vec![example_word(Opcode::Close, 1, 0, 0)]);
    let mut s = Live { frames: vec![Receiver::Lua(frame)], vm,
        slots: CloseStack { registers: vec![0usize, 1, 2], values: vec![below, old, newer] } };
    let mut edit = no_live_edits();
    edit.regs = vec![below, replacement]; edit.slots = vec![below, replacement];
    let first = GuestOffer { budget: live_budget(), reply: guest_terminal(GuestEnd::Return(Vec::new(), edit)) };
    let second = GuestOffer { budget: live_budget(), reply: guest_terminal(GuestEnd::Return(Vec::new(), no_live_edits())) };
    let mut offers = vec![second, first];
    let (end, Ghost(trace)) = live_close(&mut s, &mut offers);
    proof {
        reveal_with_fuel(probe, 4);
        reveal(closed_scope); reveal(close_visits); reveal(close_visit_live);
        let h = trace.visits;
        assert(h.len() > 0);
        assert(h[0].run.action matches Some(Follow::Enter(ByteExit::TailCall(callee, args), _))
            && callee == f && args@ =~= seq![newer]);
        assert(h[0].run.end is Accepted);
        assert(h[0].after.slots.values@ =~= seq![below, replacement]);
        assert(h.len() == 2);
        assert(h[1].run.action matches Some(Follow::Enter(ByteExit::TailCall(callee, args), _))
            && callee == g && args@ =~= seq![replacement]);
        assert(h[1].run.end is Accepted);
        assert(end is Closed);
        assert(s.slots.registers@ =~= seq![0usize]);
        assert(s.slots.values@ =~= seq![below]);
        assert(active(view(s)).closing is None && active(view(s)).pc == 1);
    }
}
// witness.lua:136–148: A=8, twelve results crossing the physical bank,
// and a closer changes the second result from 42 to 99 after a yield.
#[verifier::spinoff_prover]
fn witness_live_return(mut vm: Lua) {
    let t = Value::Table(10);
    let f = Value::Function(6);
    vm.unit = Ok(()); vm.methods = vec![(t, "__close", f)];
    let mut frame = example_frame(vec![t,t,t,t,t,t,t,t,Value::Int(7)], vec![example_word(Opcode::Return, 8, 0, 0)]);
    frame.no_closers = false; frame.top = Some(20);
    frame.spill = vec![Value::Int(42),Value::Int(3),Value::Int(4),Value::Int(5),Value::Int(6),Value::Int(7),
        Value::Int(8),Value::Int(9),Value::Int(10),Value::Int(11),Value::Int(12)];
    let ghost origin = frame;
    let mut s = Live { frames: vec![Receiver::Lua(frame)], vm,
        slots: CloseStack { registers: vec![1usize], values: vec![t] } };
    let answer = SpillCloser { handler: f, edit: 9, value: Value::Int(99), reply: vec![Value::Int(80)] };
    let mut update = no_live_edits();
    update.regs = vec![t,t,t,t,t,t,t,t,Value::Int(7),answer.value];
    let script = GuestScript {
        stops: vec![Exchange { yielded: vec![Value::Bytes(9)], resume: Vec::new(), state: no_live_edits() }],
        end: GuestEnd::Return(copy(&answer.reply), update),
    };
    let offer = GuestOffer { budget: live_budget(), reply: script };
    let mut offers = vec![offer];
    let (end, Ghost(trace)) = live_return_with_closers(&mut s, &mut offers);
    proof {
        reveal_with_fuel(probe, 3);
        reveal(closed_scope); reveal(close_visits); reveal(close_visit_live);
        reveal_with_fuel(closer_edits, 2);
        reveal(exchanges); reveal(resumed_view);
        let h = trace.visits;
        assert(h.len() == 1);
        let v = h[0];
        assert(v.before == trace.installed);
        assert(close_visit_live(v, offer, 12));
        assert(live_close_method(v.before) == Some(f));
        assert(v.run.action matches Some(Follow::Enter(ByteExit::TailCall(callee, args), label))
            && callee == f && args@ =~= seq![t] && label == Some(("close", "metamethod")));
        assert(v.run.end is Accepted);
        assert(active(v.after).regs@[9] == Value::Int(99));
        assert(end matches LiveCloseEnd::Committed(step)
            && returns(step, closer_edits(stack(origin).subrange(8,20), 8, seq![answer])));
    }
}

#[verifier::spinoff_prover]
fn witness_live_return_interrupt(mut vm: Lua) {
    let t = Value::Table(10);
    vm.unit = Ok(()); vm.methods = vec![(t, "__close", Value::Function(6))];
    let mut frame = example_frame(vec![t,t,Value::Int(7)], vec![example_word(Opcode::Return, 2, 0, 0)]);
    frame.no_closers = false; frame.top = Some(4); frame.spill = vec![Value::Int(42)];
    let mut s = Live { frames: vec![Receiver::Lua(frame)], vm,
        slots: CloseStack { registers: vec![0usize, 1], values: vec![t,t] } };
    let mut update = no_live_edits(); update.regs = vec![t,t,Value::Int(7),Value::Int(99)];
    let error = Error { blame: Blame::Raw, cause: 71, pc: 1 };
    let older = GuestOffer { budget: live_budget(), reply: guest_terminal(GuestEnd::Return(Vec::new(), no_live_edits())) };
    let newer = GuestOffer { budget: live_budget(), reply: guest_terminal(GuestEnd::Error(error, update)) };
    let mut offers = vec![older, newer];
    let (end, Ghost(trace)) = live_return_with_closers(&mut s, &mut offers);
    proof {
        reveal_with_fuel(probe, 3);
        reveal(closed_scope); reveal(close_visits); reveal(close_visit_live);
        let h = trace.visits;
        assert(h.len() > 0);
        assert(h[0].run.end == LiveEnd::Fault(error, None));
        assert(h.len() == 1 && end is Interrupted && offers@ =~= seq![older]);
        assert(s.slots.registers@ =~= seq![0usize]);
        assert(active(view(s)).regs@[3] == Value::Int(99));
        assert(active(view(s)).closing == Some((0, Some(2))));
    }
}

// independent.lua: RETURN 1 3 0k in three slots or RETURN 1 0 0k in ten.
#[verifier::spinoff_prover]
fn witness_live_return_in_bank(mut vm: Lua, open: bool) {
    let t = Value::Table(10);
    let f = Value::Function(6);
    vm.unit = Ok(()); vm.methods = vec![(t, "__close", f)];
    let regs = if open { vec![t, Value::Int(7), Value::Int(42), Value::Nil, Value::Nil,
        Value::Nil, Value::Nil, Value::Nil, Value::Nil, Value::Nil] }
        else { vec![t, Value::Int(7), Value::Int(42)] };
    let word = example_word(Opcode::Return, 1, if open { 0 } else { 3 }, 0);
    let mut frame = example_frame(regs, vec![word]);
    frame.no_closers = false;
    if open { frame.top = Some(3); }
    let mut s = Live { frames: vec![Receiver::Lua(frame)], vm,
        slots: CloseStack { registers: vec![0usize], values: vec![t] } };
    let mut edit = no_live_edits();
    edit.regs = vec![t, Value::Int(7), Value::Int(99)];
    let first = Exchange { yielded: vec![Value::Bytes(1)], state: no_live_edits(), resume: Vec::new() };
    let second = Exchange { yielded: vec![Value::Bytes(2)], state: no_live_edits(), resume: Vec::new() };
    let reply = GuestScript { stops: vec![second, first], end: GuestEnd::Return(vec![Value::Int(80)], edit) };
    let offer = GuestOffer { budget: live_budget(), reply };
    let mut offers = vec![offer];
    let (end, Ghost(trace)) = live_return_with_closers(&mut s, &mut offers);
    proof {
        reveal_with_fuel(probe, 3);
        reveal(closed_scope); reveal(close_visits); reveal(close_visit_live);
        reveal(resumed_view);
        reveal(exchanges);
        assert(active(trace.installed).closing == Some((0, Some(2))));
        let h = trace.visits;
        assert(h.len() == 1);
        let v = h[0];
        assert(v.before == trace.installed);
        assert(close_visit_live(v, offer, 2));
        assert(live_close_method(v.before) == Some(f));
        assert(v.run.action matches Some(Follow::Enter(ByteExit::TailCall(callee, args), label))
            && callee == f && args@ =~= seq![t] && label == Some(("close", "metamethod")));
        assert(v.run.end is Accepted);
        assert(h[0].run.trace@.guest->0.yields.len() == 2);
        assert(active(h[0].after).regs@[2] == Value::Int(99));
        assert(end matches LiveCloseEnd::Committed(step) && returns(step, seq![Value::Int(7), Value::Int(99)]));
    }
}

// Build each outstanding tail by executing the actual decoded opcode.
fn pending_unwind_frame(vm: &mut Lua, prefix: Value) -> (r: Frame)
    requires old(vm).keeps_caller,
    ensures final(vm).keeps_caller, saved_tail(r, 1), r.pc == 1, r.no_closers,
        r.suspension.waiting == Some(Destination::NativeTail(1)),
        r.regs@ =~= seq![prefix, Value::Native(7)], r.spill.len() == 0,
        r.code@[1].0 == Opcode::Return && r.code@[1].1.ra == 0 && r.code@[1].1.rb == 0,
{
    let mut r = example_frame(vec![prefix, Value::Native(7)],
        vec![example_word(Opcode::Tailcall, 1, 1, 0), example_word(Opcode::Return, 0, 0, 0)]);
    let out = register_step(vm, &mut r);
    let (mut depth, mut charged) = (0, false);
    let action = follow_result(out, &mut depth, 0, &mut charged);
    assert(action matches Some(Follow::Enter(ByteExit::TailCall(Value::Native(7), args), None))
        && args.len() == 0 && depth == 0 && !charged);
    r
}

// No yield token or synthetic resume: an xpcall error abandons all three
// native calls. The intervening protected receivers decorate their replies.
#[verifier::spinoff_prover]
fn witness_three_unwound_tails(mut vm: Lua, placement: u8) {
    vm.keeps_caller = true;
    let root = placement == 0;
    let lua = placement == 2;
    let outer = Receiver::Lua(pending_unwind_frame(&mut vm, Value::Int(5)));
    let middle = Receiver::Lua(pending_unwind_frame(&mut vm, Value::Int(6)));
    let inner = Receiver::Lua(pending_unwind_frame(&mut vm, Value::Int(7)));
    let mut parent = example_frame(vec![Value::Int(4), Value::Nil], Vec::new());
    parent.suspension.waiting = Some(Destination::Results(1, 0));
    let guard = if lua { Receiver::Lua(parent) } else { Receiver::Protected(0, None) };
    let mid = Receiver::Protected(1, None);
    let outside = Receiver::Protected(2, None);
    let catch = Receiver::Protected(3, Some(Value::Function(8)));
    let frames = if root { vec![outer, outside, middle, mid, inner, catch] }
        else { vec![guard, outer, outside, middle, mid, inner, catch] };
    let mut s = Live { frames, vm, slots: no_live_slots() };
    let caught = if root { 5 } else { 6 };
    let recovery = TailRecovery { closing_self: false,
        found: Some((caught, TailRecoveryStep::Complete(Value::Int(99)))) };
    let fault = Error { blame: Blame::Raw, cause: 37, pc: 1 };
    let (Ghost(err), step, Ghost(t)) = unwind_native_tail(&mut s, fault, recovery);
    proof {
        reveal(rebased_tails); reveal(resumed_receiver);
        assert(err matches TailEnd::ProtectedError(original, index, reply) && original == fault
            && index == caught && reply@ =~= seq![Value::Bool(false), Value::Int(99)]);
        assert(t.receiver.frames.len() == caught);
        assert(active(t.receiver).regs@[0] == Value::Int(7));
        assert(step matches Some(o) && returns(o, seq![Value::Int(7), Value::Bool(false), Value::Int(99)]));
    }
    let Some(Ok(Some(Step::End(ByteExit::Return(value))))) = step else { unreachable!() };
    let r1 = TailRecovery { closing_self: false, found: Some((caught - 2, TailRecoveryStep::Complete(Value::Nil))) };
    let TailEnd::ProtectedReturn(values) = route_tail_exit(&mut s, LiveEnd::DirectTail(value), r1) else { unreachable!() };
    let (step, _) = continue_rebased_tail(&mut s, values, Ghost(1));
    assert(returns(step, seq![Value::Int(6), Value::Bool(true), Value::Int(7), Value::Bool(false), Value::Int(99)]));
    let Ok(Some(Step::End(ByteExit::Return(value)))) = step else { unreachable!() };
    let r2 = TailRecovery { closing_self: false, found: Some((caught - 4, TailRecoveryStep::Complete(Value::Nil))) };
    let TailEnd::ProtectedReturn(values) = route_tail_exit(&mut s, LiveEnd::DirectTail(value), r2) else { unreachable!() };
    let (step, _) = continue_rebased_tail(&mut s, values, Ghost(1));
    assert(returns(step, seq![Value::Int(5), Value::Bool(true), Value::Int(6), Value::Bool(true),
        Value::Int(7), Value::Bool(false), Value::Int(99)]));
    let Ok(Some(Step::End(ByteExit::Return(value)))) = step else { unreachable!() };
    let ghost from = view(s);
    let ghost reply = value;
    let top = TailRecovery { closing_self: false, found: if root || lua { None } else { Some((0, TailRecoveryStep::Complete(Value::Nil))) } };
    let end = route_tail_exit(&mut s, LiveEnd::DirectTail(value), top);
    proof {
        if lua {
            let lower = LiveView { frames: from.frames.drop_last(), ..from };
            let (used, routed) = choose |v: LiveView, routed: LiveEnd|
                #[trigger] live_return(lower, v, Recovery::Retain, reply, routed)
                && tail_delivered(v, view(s), routed, top, end);
            reveal(result_contents);
            assert(lower.frames =~= seq![guard]);
            assert(stack(active(lower))[0] == Value::Int(4));
            assert(routed is Accepted && end == TailEnd::Guest(LiveEnd::Accepted));
            let bank = stack(active(view(s)));
            assert(bank.subrange(1, 1 + reply.len()) == reply@);
            assert(bank.take(1)[0] == stack(active(lower)).take(1)[0]);
            assert(bank[0] == Value::Int(4));
        } else {
            edited_tail_result(from, view(s), reply, top, end, !root);
        }
    }
}

#[verifier::spinoff_prover]
fn witness_unwind_stops(mut vm: Lua, pending: bool) {
    vm.keeps_caller = true;
    let f = pending_unwind_frame(&mut vm, Value::Int(5));
    let catch = Receiver::Protected(3, None);
    let frames = if pending { vec![Receiver::Lua(f), catch] } else { vec![Receiver::Lua(f)] };
    let mut s = Live { frames, vm, slots: no_live_slots() };
    let original = Error { blame: Blame::Raw, cause: 7, pc: 1 };
    let refusal = Error { blame: Blame::Raw, cause: 8, pc: 2 };
    let next = ByteExit::TailCall(Value::Function(9), Vec::new());
    let ghost saved = next;
    let recovery = TailRecovery { closing_self: false, found: if pending {
        Some((1, TailRecoveryStep::Pending(next, Some(refusal))))
    } else { None } };
    let (Ghost(end), step, Ghost(t)) = unwind_native_tail(&mut s, original, recovery);
    proof {
        assert(step is None && view(s) == t.rebased);
        if pending {
            reveal(rebased_tails); reveal(resumed_receiver);
            assert(end == TailEnd::RecoveryPending(original, 1, saved, Some(refusal)));
            assert(s.frames@[1] == catch);
            assert(s.frames@[0]->Lua_0.suspension.waiting == Some(Destination::Results(1, 0)));
        } else {
            assert(end == TailEnd::FaultOut(original));
            assert(s.frames@[0]->Lua_0.suspension.waiting == Some(Destination::NativeTail(1)));
        }
    }
}

// A normal CALL receives the recovery reply first. Its return still reaches
// the older native tail with the open destination installed by this unwind.
#[verifier::spinoff_prover]
fn witness_unwind_through_call(mut vm: Lua) {
    vm.keeps_caller = true;
    let outer = Receiver::Lua(pending_unwind_frame(&mut vm, Value::Int(5)));
    let protected = Receiver::Protected(0, None);
    let mut direct = example_frame(vec![Value::Int(4), Value::Native(7), Value::Nil],
        vec![example_word(Opcode::Call, 1, 1, 3), example_word(Opcode::Return, 1, 3, 0)]);
    let admission = register_step(&mut vm, &mut direct);
    assert(admission matches Ok(Some(Step::Call(Value::Native(7), _, None))));
    let frames = vec![outer, protected, Receiver::Lua(direct), Receiver::Protected(1, None)];
    let mut s = Live { frames, vm, slots: no_live_slots() };
    let error = Error { blame: Blame::Raw, cause: 7, pc: 1 };
    let (Ghost(end), step, Ghost(t)) = unwind_native_tail(&mut s, error, TailRecovery {
        closing_self: false, found: Some((3, TailRecoveryStep::Complete(Value::Int(99)))),
    });
    proof {
        reveal(rebased_tails); reveal(resumed_receiver); reveal(result_contents);
        assert(end matches TailEnd::ProtectedError(original, 3, values) && original == error
            && values@ =~= seq![Value::Bool(false), Value::Int(99)]);
        assert(step is None && t.delivery == Some(LiveEnd::Accepted));
        assert(t.receiver.frames[2] == Receiver::Lua(direct));
        assert(s.frames@[0]->Lua_0.suspension.waiting == Some(Destination::Results(1, 0)));
        assert(active(view(s)).regs@.subrange(1, 3) =~= seq![Value::Bool(false), Value::Int(99)]);
    }
    let step = selected_live_step(&mut s, CallSource::Word);
    let Ok(Some(Step::End(ByteExit::Return(values)))) = step else { unreachable!() };
    let TailEnd::ProtectedReturn(reply) = route_tail_exit(&mut s, LiveEnd::DirectTail(values), TailRecovery {
        closing_self: false, found: Some((1, TailRecoveryStep::Complete(Value::Nil))),
    }) else { unreachable!() };
    let (step, _) = continue_rebased_tail(&mut s, reply, Ghost(1));
    assert(returns(step, seq![Value::Int(5), Value::Bool(true), Value::Bool(false), Value::Int(99)]));
}

// The other accepted shape consumes the open window as CALL's arguments.
#[verifier::spinoff_prover]
fn witness_unwind_open_call(mut vm: Lua) {
    vm.keeps_caller = true;
    vm.select_name = false;
    let consumer = Value::Function(10);
    let mut f = example_frame(vec![consumer, Value::Int(5), Value::Native(7)],
        vec![example_word(Opcode::Tailcall, 2, 1, 0), example_word(Opcode::Call, 0, 0, 2)]);
    let admission = register_step(&mut vm, &mut f);
    assert(admission matches Ok(Some(Step::Call(Value::Native(7), _, None))));
    assert(f.regs@[0] == consumer);
    let ghost saved = f;
    let mut s = Live { frames: vec![Receiver::Lua(f), Receiver::Protected(0, None)], vm, slots: no_live_slots() };
    let error = Error { blame: Blame::Raw, cause: 7, pc: 1 };
    let (Ghost(end), step, Ghost(t)) = unwind_native_tail(&mut s, error, TailRecovery {
        closing_self: false, found: Some((1, TailRecoveryStep::Complete(Value::Int(99)))),
    });
    proof {
        reveal(rebased_tails); reveal(resumed_receiver);
        assert(end matches TailEnd::ProtectedError(original, 1, _) && original == error);
        assert(t.word is Some && active(t.word->0.placed).top == Some(4));
        reveal(result_contents);
        let ready = active(t.word->0.placed);
        assert(t.receiver.frames.last() == resumed_receiver(Receiver::Lua(saved)));
        assert(!t.word->0.placed.vm.select_name);
        assert(stack(ready).take(2)[0] == stack(active(t.receiver)).take(2)[0]);
        assert(ready.regs@[0] == consumer);
        assert(step matches Some(Ok(Some(Step::Call(target, args, None)))) && target == consumer
            && args@ =~= seq![Value::Int(5), Value::Bool(false), Value::Int(99)]);
    }
}

}
