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
        assert(out.action matches Some(Follow::Enter(ByteExit::TailCall(f0, args), None)) && f0 == f && args.len() == 0);
        assert(out.unused is None && out.trace@.guest is Some);
        let t = out.trace@.guest->0;
        assert(t.yields.len() == 2);
        let x = t.yields[0]; let y = t.yields[1];
        assert(x.id == y.id && x.id.target == f && !x.id.charged && x.id.depth == 0);
        assert(x.input is None && x.yielded =~= seq![Value::Int(17)]);
        assert(y.input matches Some(v) && v =~= seq![Value::Int(42)]);
        assert(y.yielded =~= seq![Value::Int(44)]);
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
        assert(t.yields.len() == 1 && t.yields[0].id == parked.id@);
        assert(t.yields[0].input matches Some(args) && args =~= seq![Value::Int(42)]);
        assert(t.yields[0].yielded =~= seq![Value::Int(44)]);
        if raises {
            assert(out matches LiveEnd::Fault(error, Some(Receiver::Lua(frame))) && error == e
                && frame.regs@[0] == Value::Int(88) && frame.suspension.waiting == Some(Destination::Results(1,2)));
            assert(s.frames.len() == 0);
        } else {
            assert(out is Accepted && active(view(s)).regs@ =~= seq![Value::Int(88),Value::Int(99)]);
        }
    }
}

}
