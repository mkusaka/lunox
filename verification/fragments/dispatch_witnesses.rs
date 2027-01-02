verus! {

fn example_frame(regs: Values, code: Vec<Word>) -> (r: Frame)
    ensures r.regs == regs, r.code == code, r.pc == 0, r.max_stack == regs.len(), r.spill.len() == 0,
        r.top is None, r.suspension == (Suspension { waiting: None, paused_hook: None }),
        r.concat is None, r.closing is None, r.no_closers, r.captured == Ok(()),
{
    let max_stack = regs.len();
    Frame { regs, consts: Vec::new(), pc: 0, code, max_stack, top: None,
        suspension: Suspension { waiting: None, paused_hook: None }, concat: None, closing: None,
        stored: Ghost(None), detached: Ghost(Set::empty()), spill: Vec::new(),
        is_variadic: false, is_vatab: false, params: 0, no_closers: true,
        captured: Ok(()), tail_return: Ok(false), dropped: Ghost(false), varargs: Vec::new() }
}

fn example_word(op: Opcode, a: u8, b: u8, c: u8) -> (w: Word)
    ensures decoded(w), w.0 == op, w.1.ra == a, w.1.rb == b, w.1.rc == c, !w.1.flag,
{
    let tag = op as u32;
    let raw = tag | ((a as u32) << 7) | ((b as u32) << 16) | ((c as u32) << 24);
    proof {
        assert(tag <= 84);
        assert(raw & 127u32 == tag && (raw >> 7) & 255u32 == a as u32
            && (raw >> 16) & 255u32 == b as u32 && (raw >> 24) & 255u32 == c as u32
            && raw & (1u32 << 15) == 0 && (raw >> 15) < 131072u32)
        by (bit_vector) requires tag <= 84,
            raw == tag | ((a as u32) << 7) | ((b as u32) << 16) | ((c as u32) << 24);
    }
    let ubx = ((raw >> 15) & 131071) as usize;
    let uvb = ((raw >> 16) & 63) as usize;
    let ax = ((raw >> 7) & 33554431) as i64;
    assert(ubx < 131072 && uvb < 64) by (bit_vector)
        requires ubx == ((raw >> 15) & 131071u32) as usize, uvb == ((raw >> 16) & 63u32) as usize;
    (op, Instruction { raw, ra: a as usize, rb: b as usize, rc: c as usize, flag: false,
        ubx, uvb, ssbx: ubx as i64 - 65535, ssj: ax - 16777215, ssb: b as i64 - 127, ssc: c as i64 - 127,
        tag: Some(op) })
}

// A variadic function forwarding its hidden list in open or fixed form.
#[verifier::spinoff_prover]
fn example_vararg(vm: &mut Lua, open: bool) {
    reveal(result_contents);
    let word = if open { example_word(Opcode::Vararg, 1, 0, 0) }
        else { example_word(Opcode::Vararg, 1, 0, 4) };
    let mut f = example_frame(vec![Value::Int(9), Value::Nil, Value::Nil, Value::Int(3)], vec![word]);
    f.is_variadic = true;
    f.varargs = vec![Value::Int(7), Value::Int(42)];
    let out = register_step(vm, &mut f);
    assert(out == Ok(None));
    if open {
        assert(f.top == Some(3));
        assert(stack(f).subrange(1, 3) =~= seq![Value::Int(7), Value::Int(42)]);
    } else {
        assert(f.regs@ =~= seq![Value::Int(9), Value::Int(7), Value::Int(42), Value::Nil]);
    }
}

// An ordinary ADD consumes a supplied successful primitive result after
// fetching its MMBIN suffix, without selecting a call.
#[verifier::spinoff_prover]
fn example_primitive_add(vm: &mut Lua) {
    let add = example_word(Opcode::Add, 0, 1, 2);
    let helper = example_word(Opcode::Mmbin, 1, 2, 6);
    let mut f = example_frame(vec![Value::Nil, Value::Int(15), Value::Int(27)], vec![add, helper]);
    vm.primary = Some(Value::Int(42));
    let ghost before = f;
    assert(helper_at(fetched(before)) == Some(helper.1));
    let out = register_suffix_step(vm, &mut f);
    assert(out == Ok(None) && f.pc == 2 && f.regs@[0] == Value::Int(42));
}

// The retry reads the live operands after an arithmetic hook suspended.
// Threads can have __add without participating in table/userdata __eq.
#[verifier::spinoff_prover]
fn example_helper(vm: &mut Lua) {
    let x = Value::Thread(7);
    let y = Value::Thread(4);
    let live = Value::Thread(9);
    let method = Value::Function(6);
    let add = example_word(Opcode::Add, 0, 1, 2);
    let helper = example_word(Opcode::Mmbin, 1, 2, 6);
    let mut f = example_frame(vec![Value::Nil, x, y], vec![add, helper]);
    vm.primary = None;
    vm.hook_on = true;
    vm.yielded = Ok(true);
    vm.edited = vec![Value::Nil, live, y];
    let paused = register_suffix_step(vm, &mut f);
    assert(paused == Ok(Some(Step::HookYield)));
    assert(f.suspension.paused_hook == Some(Pause::Arithmetic(helper.1, 0)) && f.regs@[1] == live);
    vm.methods = vec![(live, "__add", method), (live, "__eq", method)];
    vm.unit = Ok(());
    vm.made = Ok(Value::Bool(false));
    let eq = binary_fallback(vm, "==", live, y);
    proof { reveal_strlit("=="); reveal_strlit("+"); reveal_with_fuel(probe, 3); }
    assert(eq == Ok(Operation::Ready(Value::Bool(false))));
    let mut frames = vec![f];
    let e = Error { blame: Blame::Raw, cause: 5, pc: 1 };
    let out = helper_call_outcome(vm, &mut frames, 0, 0, false, vec![Value::Int(5)],
        CalleeReply::Complete(Completion::Err(e)));
    assert(out.0 matches Some(Follow::Enter(ByteExit::TailCall(Value::Function(6), args), _))
        && args@ == seq![live, y]);
    assert(out.2@.parked.last().suspension.paused_hook is None);
    assert(out.1 == CallEffect::Finished(CompletedCall::Recovery(e, Some(out.2@.parked.last()))));
}

// Three operands, two actual __concat requests. The second reply is
// either the string result or the original error object.
#[verifier::spinoff_prover]
#[verifier::rlimit(30)]
fn example_concat(vm: &mut Lua, errors: bool) {
    let t = Value::Table(1);
    let f = Value::Function(6);
    let e = Error { blame: Blame::Raw, cause: 21, pc: 5 };
    let word = example_word(Opcode::Concat, 0, 3, 0);
    let r = example_frame(vec![t, t, t], vec![word]);
    let mut frames = vec![r];
    vm.unit = Ok(());
    vm.methods = vec![(t, "__concat", f)];
    vm.meta = vec![t];
    let first = ConcatAnswer { run: Ok(None), primitive: Err(e), miss: Err(e),
        callee: CalleeReply::Complete(Completion::Return(vec![t])) };
    let second = ConcatAnswer { run: Ok(None), primitive: Err(e), miss: Err(e),
        callee: CalleeReply::Complete(if errors { Completion::Err(e) } else { Completion::Return(vec![Value::Bytes(123)]) }) };
    let mut replies = vec![second, first];
    let ghost vm0 = *vm;
    let ((out, Ghost(h)), Ghost(before)) = register_concat_outcome(vm, &mut frames, &mut replies, 0, 0);
    assert(before.last().concat == Some((0, 3)) && before.last().regs@ =~= seq![t, t, t]);
    proof {
        reveal(reduction_effect);
        reveal(prepared_binary);
        reveal_strlit("..");
        reveal_with_fuel(probe, 3);
        assert(h.len() > 0);
        let a = h[0];
        assert(a.before == before);
        assert(a.vm.methods == vm0.methods && a.vm.meta == vm0.meta && a.vm.unit == Ok(()));
        assert(a.out.0 matches Some(Follow::Enter(ByteExit::TailCall(Value::Function(6), args), _)) && args@ == seq![t,t]);
        assert(next_reduction(a.out) && a.after.last().concat == Some((0, 2)));
        assert(h.len() == 2);
        let b = h[1];
        assert(b.vm.methods == vm0.methods && b.vm.meta == vm0.meta && b.vm.unit == Ok(()));
        assert(b.out.0 matches Some(Follow::Enter(ByteExit::TailCall(Value::Function(6), args), _)) && args@ == seq![t,t]);
        if errors {
            assert(out is Interrupted);
            assert(b.out.1 == CallEffect::Finished(CompletedCall::Recovery(e, Some(b.out.2@.parked.last()))));
            assert(frames.len() == 0);
        } else {
            assert(out == ConcatStop::Value(Value::Bytes(123)));
        }
    }
}

// A closure writes a captured cell reached through a joined binding.
#[verifier::spinoff_prover]
fn example_setupval(vm: &mut Lua, errors: bool) {
    let word = example_word(Opcode::Setupval, 0, 1, 0);
    let mut f = example_frame(vec![Value::Int(7), Value::Nil, Value::Int(42)], vec![word]);
    let e = Error { blame: Blame::Upvalue(1), cause: 12, pc: 1 };
    let ghost log = vm.log@;
    vm.alias = Some(2);
    vm.unit = if errors { Err(e) } else { Ok(()) };
    let out = register_setupval(vm, &mut f);
    assert(vm.log@ == log.push(Ev::WriteUp(1, Value::Int(7))));
    if errors {
        assert(out == Err(e) && f.regs@ =~= seq![Value::Int(7), Value::Nil, Value::Int(42)]);
    } else {
        assert(out == Ok(None) && f.regs@ =~= seq![Value::Int(7), Value::Nil, Value::Int(7)]);
    }
}

#[verifier::spinoff_prover]
fn example_spilled_closer_edits(vm: &mut Lua) {
    let word = example_word(Opcode::Return, 2, 0, 0);
    let older = Value::Table(10);
    let newer = Value::Table(11);
    let mut f = example_frame(vec![older, newer, Value::Int(7)], vec![word]);
    f.no_closers = false;
    f.top = Some(4);
    f.spill = vec![Value::Int(42)];
    let mut slots = CloseStack { registers: vec![0usize, 1], values: vec![older, newer] };
    let method = Value::Function(2);
    let answers = vec![
        SpillCloser { handler: method, edit: 3, value: Value::Int(80), reply: vec![Value::Nil] },
        SpillCloser { handler: method, edit: 3, value: Value::Int(99), reply: vec![Value::Nil] },
    ];
    vm.unit = Ok(());
    let (step, calls) = spilled_closer_return(vm, &mut f, &mut slots, &answers);
    proof {
        reveal_with_fuel(closer_edits, 3);
        assert(calls@ =~= seq![newer, older]);
        assert(returns(step, seq![Value::Int(7), Value::Int(99)]));
    }
}

// An open return with three closers and one result above the registers.
#[verifier::spinoff_prover]
fn example_open_return(vm: &mut Lua, mode: u8) {
    let word = example_word(Opcode::Return, 3, 0, 0);
    let mut f = example_frame(vec![Value::Table(10), Value::Table(11), Value::Table(12), Value::Int(7)], vec![word]);
    f.no_closers = false;
    f.top = Some(5);
    f.spill = vec![Value::Int(42)];
    let mut frames = vec![f];
    let mut slots = CloseStack { registers: vec![0usize, 1, 2],
        values: vec![Value::Table(10), Value::Table(11), Value::Table(12)] };
    let e = Error { blame: Blame::Raw, cause: 23, pc: 9 };
    let first = CloseReply { method: Some(Value::Function(2)), depth: 0, pending: 0, charged: false,
        callee: CalleeReply::Yield(vec![Value::Bool(true)], Some(Completion::Return(vec![Value::Int(99)]))) };
    let second = CloseReply { method: if mode == 4 { None } else { Some(Value::Function(2)) },
        depth: if mode == 3 { 199 } else { 0 }, pending: 0, charged: false, callee:
        if mode == 1 { CalleeReply::Complete(Completion::Err(e)) }
        else if mode == 2 { CalleeReply::Yield(vec![Value::Int(9)], None) }
        else { CalleeReply::Complete(Completion::Return(vec![Value::Int(80)])) } };
    let last = CloseReply { method: Some(Value::Function(2)), depth: 0, pending: 0, charged: false,
        callee: CalleeReply::Complete(Completion::Return(Vec::new())) };
    let mut replies = vec![last, second, first];
    vm.unit = Ok(());
    let ((out, Ghost(h)), _) = return_with_closers(vm, &mut frames, &mut slots, &mut replies);
    proof {
        reveal(close_visit);
        assert(h.len() > 0 && next_reduction(h[0].out));
        assert(stack(h[0].after.last()).subrange(3, 5) =~= seq![Value::Int(7), Value::Int(42)]);
        assert(h.len() >= 2);
        if 1 <= mode <= 4 {
            assert(!next_reduction(h[1].out));
            assert(h.len() == 2 && replies@ =~= seq![last] && slots.registers@ =~= seq![0usize]);
        } else {
            assert(h.len() == 3 && replies.len() == 0);
            assert(stack(h[1].after.last()).subrange(3, 5) =~= seq![Value::Int(7), Value::Int(42)]);
            assert(stack(h[2].after.last()).subrange(3, 5) =~= seq![Value::Int(7), Value::Int(42)]);
        }
        if mode == 1 {
            assert(out matches DeferredReturn::Interrupted(run)
                && run.1 == CallEffect::Finished(CompletedCall::Recovery(e, Some(run.2@.parked.last()))));
            assert(frames.len() == 0);
        } else if mode == 2 {
            assert(out matches DeferredReturn::Interrupted(run)
                && run.1 matches CallEffect::Yielded(y, None, parked)
                && y@ == seq![Value::Int(9)] && frames@ == parked@);
        } else if mode == 3 {
            assert(out matches DeferredReturn::Interrupted(run)
                && run.0 == Some(Follow::Overflow("C stack overflow", 1)) && run.1 is NotEntered);
        } else if mode == 4 {
            assert(out matches DeferredReturn::Interrupted(run) && run.0 matches Some(Follow::Raise(_)));
        } else {
            assert(out matches DeferredReturn::Returned(step) && returns(step, seq![Value::Int(7), Value::Int(42)]));
        }
    }
}

// CLOSE selects the slot at its fetched threshold and preserves the
// error of that close method, rather than treating it as Discard success.
#[verifier::spinoff_prover]
fn example_close_error(vm: &mut Lua) {
    let word = example_word(Opcode::Close, 1, 0, 0);
    let mut frames = vec![example_frame(vec![Value::Table(1), Value::Table(2)], vec![word])];
    let mut slots = CloseStack { registers: vec![0usize, 1], values: vec![Value::Table(1), Value::Table(2)] };
    vm.unit = Ok(());
    let e = Error { blame: Blame::Raw, cause: 17, pc: 8 };
    let (run, _) = register_close_outcome(vm, &mut frames, &mut slots, Some(Value::Function(6)),
        0, 0, false, CalleeReply::Complete(Completion::Err(e)));
    assert(run.0 matches Some(Follow::Enter(ByteExit::TailCall(Value::Function(6), args), _))
        && args@ == seq![Value::Table(2)]);
    assert(run.1 == CallEffect::Finished(CompletedCall::Recovery(e, Some(run.2@.parked.last()))));
    assert(frames.len() == 0 && slots.registers@ =~= seq![0usize]);
}

// A tail transfer forwards to the waiting Lua frame below the one that left.
#[verifier::spinoff_prover]
fn example_tail(vm: &mut Lua, errors: bool) {
    reveal(result_contents);
    let word = example_word(Opcode::Tailcall, 0, 1, 0);
    let tail = example_frame(vec![Value::Function(22)], vec![word]);
    let mut parent = example_frame(vec![Value::Int(11), Value::Nil], Vec::new());
    parent.suspension.waiting = Some(Destination::Results(1, 0));
    let mut frames = vec![parent, tail];
    vm.keeps_caller = false;
    let e = Error { blame: Blame::Raw, cause: 12, pc: 4 };
    let reply = if errors { Completion::Err(e) } else { Completion::Return(vec![Value::Int(20), Value::Int(30)]) };
    let out = tail_call_outcome(vm, &mut frames, 1, 0, false, CalleeReply::Complete(reply), None);
    assert(out.0 matches Some(Follow::Leave(ByteExit::TailCall(Value::Function(22), args))) && args@.len() == 0);
    if errors {
        assert(out.1 == CallEffect::Finished(CompletedCall::Recovery(e, Some(parent))));
        assert(frames.len() == 0);
    } else {
        assert(out.1 == CallEffect::Finished(CompletedCall::Accepted));
        assert(frames.len() == 1 && frames@.last().top == Some(3));
        assert(stack(frames@.last()).subrange(0, 3) =~= seq![Value::Int(11), Value::Int(20), Value::Int(30)]);
    }
}

// A tail call to a callable object leaves before the driver decides entry.
#[verifier::spinoff_prover]
fn example_tail_refusal(vm: &mut Lua, invalid_charge: bool) {
    let word = example_word(Opcode::Tailcall, 0, 1, 0);
    let tail = example_frame(vec![Value::Table(22)], vec![word]);
    let mut parent = example_frame(vec![Value::Int(11)], Vec::new());
    parent.suspension.waiting = Some(Destination::Results(0, 0));
    let mut frames = vec![parent, tail];
    vm.keeps_caller = false;
    vm.unit = Ok(());
    let why = if invalid_charge { DispatchRefusal::InvalidCharge } else { DispatchRefusal::Overflow("C stack overflow", 1) };
    let reply = CalleeReply::Complete(Completion::Err(Error { blame: Blame::Raw, cause: 3, pc: 7 }));
    let ghost offered = reply;
    let ghost refusal = why;
    let out = tail_call_outcome(vm, &mut frames, 199, 0, false, reply, Some(why));
    assert(out.0 matches Some(Follow::Leave(ByteExit::TailCall(Value::Table(22), args))) && args@.len() == 0);
    assert(out.1 == CallEffect::DispatchRefused(refusal, offered));
    assert(frames@ =~= seq![parent]);
}

// An ordinary generic-for iterator Call is refused before executing it.
#[verifier::spinoff_prover]
fn example_refusal(vm: &mut Lua, charged: bool) {
    let word = example_word(Opcode::Tforcall, 0, 0, 1);
    let iter = example_frame(vec![Value::Function(4), Value::Nil, Value::Nil, Value::Int(1)], vec![word]);
    let mut frames = vec![iter];
    vm.unit = Ok(());
    let e = Error { blame: Blame::Raw, cause: 17, pc: 21 };
    let out = register_call_outcome(vm, &mut frames, 199, 0, charged,
        CalleeReply::Complete(Completion::Err(e)), None);
    if charged { assert(out.0 == Some(Follow::InvalidCharge)); }
    else { assert(out.0 == Some(Follow::Overflow("C stack overflow", 2))); }
    assert(out.1 == CallEffect::NotEntered(CalleeReply::Complete(Completion::Err(e))));
    assert(frames@ == out.2@.parked);
}

// The native select fast path consumes the supplied suffix without a
// callee, then stores the exact vector and open top in the same frame.
#[verifier::spinoff_prover]
fn example_select(vm: &mut Lua) {
    reveal(result_contents);
    let word = example_word(Opcode::Call, 0, 0, 0);
    let mut r = example_frame(vec![Value::Native(6), Value::Int(1)], vec![word]);
    r.top = Some(4);
    r.spill = vec![Value::Int(7), Value::Int(42)];
    vm.select_name = true;
    vm.selected = Some(vec![Value::Int(7), Value::Int(42)]);
    let out = register_step(vm, &mut r);
    assert(out == Ok(None) && r.top == Some(2));
    assert(stack(r).subrange(0, 2) =~= seq![Value::Int(7), Value::Int(42)]);
}

// A one-argument CALL in a protected caller; the callee can suspend and
// then return one result (with nil padding), or raise an object instead.
#[verifier::spinoff_prover]
fn example_call(vm: &mut Lua, errors: bool) {
    reveal(result_contents);
    let word = example_word(Opcode::Call, 0, 2, 3);
    let r = example_frame(vec![Value::Function(6), Value::Int(4), Value::Int(9)], vec![word]);
    let mut frames = vec![r];
    let e = Error { blame: Blame::Raw, cause: 17, pc: 21 };
    let end = if errors { Completion::Err(e) } else { Completion::Return(vec![Value::Int(42)]) };
    let out = register_call_outcome(vm, &mut frames, 0, 0, false,
        CalleeReply::Yield(vec![Value::Int(5)], Some(end)), None);
    let ghost parked = out.2@.parked;
    assert(out.0 matches Some(Follow::Enter(ByteExit::TailCall(Value::Function(6), args), None))
        && args@ == seq![Value::Int(4)]);
    assert(parked.last().suspension.waiting == Some(Destination::Results(0, 3)));
    assert(out.1 matches CallEffect::Yielded(y, done, held) && y@ == seq![Value::Int(5)]
        && held@ == parked && done is Some);
    let ghost result = out.1->Yielded_1->0;
    if errors {
        assert(result == CompletedCall::Recovery(e, Some(parked.last())));
        assert(frames@.len() == 0);
    } else {
        assert(result is Accepted);
        assert(frames@.last().regs@[0] == Value::Int(42) && frames@.last().regs@[1] == Value::Nil);
    }
}

}
