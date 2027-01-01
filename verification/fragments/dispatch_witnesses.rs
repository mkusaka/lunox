verus! {

fn example_frame(regs: Values, code: Vec<Word>) -> (r: Frame)
    ensures r.regs == regs, r.code == code, r.pc == 0, r.max_stack == regs.len(), r.spill.len() == 0,
        r.top is None, r.suspension == (Suspension { waiting: None, paused_hook: None }),
        r.concat is None, r.closing is None, r.no_closers, r.captured == Ok(()),
{
    let max_stack = regs.len();
    Frame { regs, consts: Vec::new(), pc: 0, code, max_stack, top: None,
        suspension: Suspension { waiting: None, paused_hook: None }, concat: None, closing: None,
        stored: Ghost(None), store_ok: true, detached: Ghost(Set::empty()), spill: Vec::new(),
        is_variadic: false, is_vatab: false, params: 0, no_closers: true,
        captured: Ok(()), tail_return: Ok(false), dropped: Ghost(false), varargs_stored: Ghost(None) }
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

// Three operands, two actual __concat requests. The second reply is
// either the string result or the original error object.
#[verifier::spinoff_prover]
#[verifier::rlimit(30)]
fn example_concat(vm: &mut Lua, errors: bool) {
    let t = Value::Table(1);
    let f = Value::Function(6);
    let e = Error { blame: Blame::Raw, cause: 21, pc: 5 };
    let word = example_word(Opcode::Concat, 0, 3, 0);
    let mut r = example_frame(vec![t, t, t], vec![word]);
    let installed = register_step(vm, &mut r);
    assert(installed == Ok(None));
    assert(r.concat == Some((0, 3)) && r.regs@ =~= seq![t, t, t]);
    let mut frames = vec![r];
    vm.unit = Ok(());
    vm.methods = vec![(t, "__concat", f)];
    vm.meta = vec![t];
    let first = ConcatAnswer { run: Ok(None), primitive: Err(e), miss: Err(e),
        callee: CalleeReply::Complete(Completion::Return(vec![t])) };
    let second = ConcatAnswer { run: Ok(None), primitive: Err(e), miss: Err(e),
        callee: CalleeReply::Complete(if errors { Completion::Err(e) } else { Completion::Return(vec![Value::Bytes(123)]) }) };
    let mut replies = vec![second, first];
    let ghost before = frames@;
    let ghost vm0 = *vm;
    let (out, Ghost(h)) = reduce_concat(vm, &mut frames, &mut replies, 0, 0);
    proof {
        reveal(reduction_effect);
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
            assert(b.out.1 == CallEffect::Finished(CompletedCall::Recovery(e, None)));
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
    let out = register_step(vm, &mut f);
    assert(vm.log@ == log.push(Ev::WriteUp(1, Value::Int(7))));
    if errors {
        assert(out == Err(e) && f.regs@ =~= seq![Value::Int(7), Value::Nil, Value::Int(42)]);
    } else {
        assert(out == Ok(None) && f.regs@ =~= seq![Value::Int(7), Value::Nil, Value::Int(7)]);
    }
}

// An open return with two closers and one result above the registers.
#[verifier::spinoff_prover]
fn example_open_return(vm: &mut Lua) {
    let word = example_word(Opcode::Return, 2, 0, 0);
    let mut f = example_frame(vec![Value::Table(10), Value::Table(11), Value::Int(7)], vec![word]);
    f.no_closers = false;
    f.top = Some(4);
    f.spill = vec![Value::Int(42)];
    let mut frames = vec![f];
    let mut slots = CloseStack { registers: vec![0usize, 1], values: vec![Value::Table(10), Value::Table(11)] };
    let replies = vec![(Value::Function(2), Some(vec![Value::Bool(true)]), vec![Value::Int(99)]),
                       (Value::Function(2), None, vec![Value::Int(80)])];
    vm.unit = Ok(());
    let out = return_with_closers(vm, &mut frames, &mut slots, &replies);
    assert(returns(out, seq![Value::Int(7), Value::Int(42)]));
}

// A one-argument CALL in a protected caller; the callee can suspend and
// then return one result (with nil padding), or raise an object instead.
#[verifier::spinoff_prover]
fn example_call(vm: &mut Lua, errors: bool) {
    let word = example_word(Opcode::Call, 0, 2, 3);
    let r = example_frame(vec![Value::Function(6), Value::Int(4), Value::Int(9)], vec![word]);
    let mut frames = vec![r];
    let e = Error { blame: Blame::Raw, cause: 17, pc: 21 };
    let end = if errors { Completion::Err(e) } else { Completion::Return(vec![Value::Int(42)]) };
    let out = register_call_outcome(vm, &mut frames, 0, 0, false,
        CalleeReply::Yield(vec![Value::Int(5)], Some(end)), true);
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
