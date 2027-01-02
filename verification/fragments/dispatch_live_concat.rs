verus! {

struct LiveConcatOffer { run: Result<Option<(usize, Value)>>, primitive: Result<Value>, miss: Result<Value>, call: GuestOffer }
struct LiveVisit { before: LiveView, run: LiveRun, after: LiveView }

spec fn keep_reducing(r: LiveRun) -> bool {
    r.end is Accepted || (r.end is Local && r.action is None)
}

spec fn next_before(start: LiveView, visits: Seq<LiveVisit>, i: int) -> LiveView {
    if i == 0 { start } else { visits[i - 1].after }
}

spec fn prepare_concat(v: LiveView, a: LiveConcatOffer) -> LiveView {
    LiveView { vm: Lua { run: a.run, made: a.primitive, miss: a.miss, ..v.vm }, ..v }
}

#[verifier::opaque]
spec fn concat_visit(v: LiveVisit, offer: LiveConcatOffer, base: usize) -> bool {
    let (start, end) = active(v.before).concat->0;
    &&& lua_top(v.before) && concat_window_live(active(v.before)) && start == base
    &&& if run_in_window(offer.run, start, end) {
        &&& live_call(prepare_concat(v.before, offer), v.after, CallSource::Concat, offer.call, v.run)
        &&& keep_reducing(v.run) ==> lua_top(v.after) && active(v.after).regs.len() == active(v.before).regs.len()
            && (active(v.after).concat matches Some((a, b)) ==> a == base && base + 2 <= b < end)
    } else { false }
}

spec fn concat_visits(start: LiveView, offers: Seq<LiveConcatOffer>, left: Seq<LiveConcatOffer>,
    visits: Seq<LiveVisit>, a: usize) -> bool {
    &&& visits.len() + left.len() == offers.len() && left == offers.take(left.len() as int)
    &&& forall |i: int| 0 <= i < visits.len() ==> {
        let v = #[trigger] visits[i];
        &&& v.before == next_before(start, visits, i)
        &&& concat_visit(v, offers[offers.len() - 1 - i], a)
        &&& i + 1 < visits.len() ==> keep_reducing(v.run)
    }
}

enum LiveConcatEnd { Value(Value), NeedAnswer, BadRun, Interrupted }

// Guest code may edit the values but not resize the saved caller or
// alter its control state. This transports the layout through all yields.
spec fn same_live_frame(before: LiveView, after: LiveView) -> bool {
    let r = active(before);
    let a = active(after);
    &&& lua_top(before) && lua_top(after)
    &&& a == Frame { regs: a.regs, varargs: a.varargs, ..r }
    &&& a.regs.len() == r.regs.len() && a.varargs.len() == r.varargs.len()
}

#[verifier::spinoff_prover]
proof fn frame_before_exchange(initial: LiveView, id: CallId, input: Option<Seq<Value>>,
    offers: Seq<Exchange>, h: Seq<CallEdge>, n: int)
    requires lua_top(initial), exchanges(initial, id, input, offers, h), 0 <= n <= h.len(),
    ensures same_live_frame(if n == 0 { initial } else { resumed_view(initial) }, preceding(initial, input, h, n).0),
        preceding(initial, input, h, n).0.slots.registers@ == initial.slots.registers@,
        preceding(initial, input, h, n).0.slots.values.len() == initial.slots.values.len(),
    decreases n,
{
    reveal(resumed_view);
    reveal(exchanges);
    if n > 0 {
        frame_before_exchange(initial, id, input, offers, h, n - 1);
        let edge = h[n - 1];
        assert(observed(edge.before, edge.held, offers[offers.len() - n].state));
        if n == 1 {
            assert(same_live_frame(resumed_view(initial), resumed_view(edge.held)));
        } else {
            assert(resumed_view(edge.held) == edge.held);
        }
    }
}

#[verifier::spinoff_prover]
proof fn live_acceptance(initial: LiveView, after: LiveView, id: CallId, script: GuestScript,
    recovery: Recovery, run: GuestRun)
    requires lua_top(initial), !(active(initial).suspension.waiting matches Some(Destination::NativeTail(_))),
        guest_run(initial, after, id, None, script, recovery, run), run.0 is Accepted,
    ensures lua_top(after), exists |live: LiveView, values: Values|
        same_live_frame(initial, live) && #[trigger] delivered(active(live), active(after), values@, Ok(())),
{
    reveal(resumed_view);
    let t = run.1@;
    frame_before_exchange(initial, id, None, script.stops@, t.yields, t.yields.len() as int);
    assert(script.end is Return);
    let (vals, reply) = (script.end->Return_0, script.end->Return_1);
    let live = choose |v: LiveView| observed(t.before_end, v, reply)
        && #[trigger] live_return(v, after, recovery, vals, run.0);
    assert(same_live_frame(initial, live));
    assert(delivered(active(live), active(after), vals@, Ok(())));
}

#[verifier::spinoff_prover]
proof fn concat_selected_shape(v0: Lua, v1: Lua, before: Frame, after: Frame, step: Result<Option<Step>>)
    requires concat_window_live(before), pending_concat(v0, before),
        pending_concat_post(v0, v1, before, after, step), step is Ok,
    ensures ({
        let (start, end) = before.concat->0;
        &&& after.regs.len() == before.regs.len()
        &&& after.concat matches Some((left, right)) ==> left == start && start + 2 <= right < end
        &&& step matches Ok(Some(Step::Call(..))) ==> after.suspension.waiting == Some(Destination::Register((end - 2) as usize))
    }),
{
    let (start, end) = before.concat->0;
    let r = Frame { concat: None, ..before };
    if end - start > 2 { assert(v0.run is Ok); }
    if end - start > 2 && v0.run->Ok_0 is Some {
        let (first, value) = v0.run->Ok_0->0;
        assert(start <= first < end - 1 && first < before.regs.len());
        assert(after.regs@ == before.regs@.update(first as int, value));
    } else {
        let left = (end - 2) as usize;
        let right = (end - 1) as usize;
        let rm = if left > start { Frame { concat: Some((start, right)), ..r } } else { r };
        let l = r.regs@[left as int];
        let x = r.regs@[right as int];
        let bad = if l is Int || l is Float || l is Bytes { right } else { left };
        let ran = if end - start > 2 { v0.log@.push(Ev::ConcatRun(start, end)) } else { v0.log@ };
        let log = ran.push(Ev::Binary("..", l, x));
        let ans = choose |ans: Result<Operation>| #[trigger] prepared_binary(binary_answers(v0), "..", l, x, ans)
            && match ans {
                Err(e) => step == Err::<Option<Step>, Error>(blamed(Blame::Register(bad),e,r.pc))
                    && after == rm && v1.log@ == log,
                Ok(op) => finished(match op { Operation::Ready(v) => log.push(Ev::Charge(v)), _ => log },
                    v1, rm, after, op, Destination::Register(left), Some(left), step),
            };
        match ans {
            Ok(Operation::Ready(_)) => { assert(framed(rm, after)); },
            Ok(Operation::Call(..)) => { assert(after.regs == rm.regs && after.concat == rm.concat); },
            Err(_) => { assert(false); },
        }
    }
}

#[verifier::spinoff_prover]
fn live_reduce_pair(s: &mut Live, a: LiveConcatOffer, base: usize) -> (run: LiveRun)
    requires lua_top(view(*old(s))), concat_window_live(active(view(*old(s)))),
        (active(view(*old(s))).concat->0).0 == base,
        run_in_window(a.run, base, (active(view(*old(s))).concat->0).1),
    ensures concat_visit(LiveVisit { before: view(*old(s)), run, after: view(*final(s)) }, a, base),
{
    let ghost initial = view(*old(s));
    s.vm.run = a.run;
    s.vm.made = a.primitive;
    s.vm.miss = a.miss;
    let run = selected_call_resume(s, CallSource::Concat, a.call);
    let ghost action = run.action;
    proof {
        reveal(concat_visit);
        let p = run.trace@.admission;
        let saved = active(p.selected);
        let r = active(initial);
        let (start, end) = r.concat->0;
        if keep_reducing(run) {
            assert(p.step is Ok);
            concat_selected_shape(prepare_concat(initial, a).vm, p.selected.vm, r, saved, p.step);
            if run.end is Accepted {
                let (f, args, label) = match action {
                    Some(Follow::Enter(ByteExit::TailCall(f, args), label)) => (f, args, label),
                    _ => { assert(false); arbitrary() },
                };
                let id = call_id(f, args, label, p);
                let result = (run.end, Ghost(run.trace@.guest->0));
                assert(saved.suspension.waiting == Some(Destination::Register((end - 2) as usize)));
                live_acceptance(p.selected, view(*s), id, a.call.reply, a.call.budget.recovery, result);
                let (live, vals) = choose |v: LiveView, vs: Values| same_live_frame(p.selected, v)
                    && #[trigger] delivered(active(v), active(view(*s)), vs@, Ok(()));
                assert(active(view(*s)).concat == saved.concat && active(view(*s)).regs.len() == saved.regs.len());
            }
        }
    }
    run
}

#[verifier::spinoff_prover]
proof fn append_concat_visit(start: LiveView, offers: Seq<LiveConcatOffer>, left: Seq<LiveConcatOffer>,
    h: Seq<LiveVisit>, a: usize, v: LiveVisit)
    requires concat_visits(start, offers, left, h, a), left.len() > 0,
        h.len() > 0 ==> keep_reducing(h.last().run),
        v.before == next_before(start, h, h.len() as int), concat_visit(v, left.last(), a),
    ensures concat_visits(start, offers, left.drop_last(), h.push(v), a),
{
    assert(left.drop_last() =~= offers.take(left.len() - 1));
    assert(left.last() == offers[left.len() - 1]);
    assert forall |i: int| 0 <= i < h.push(v).len() implies {
        let x = #[trigger] h.push(v)[i];
        &&& x.before == next_before(start, h.push(v), i)
        &&& concat_visit(x, offers[offers.len() - 1 - i], a)
        &&& i + 1 < h.push(v).len() ==> keep_reducing(x.run)
    } by {
        if i < h.len() {
            assert(h.push(v)[i] == h[i]);
            if i + 1 == h.len() { assert(h[i] == h.last()); }
        } else { assert(h.push(v)[i] == v); }
    }
}

#[verifier::spinoff_prover]
fn live_concat(s: &mut Live, offers: &mut Vec<LiveConcatOffer>)
    -> (out: (LiveConcatEnd, Ghost<LiveView>, Ghost<Seq<LiveVisit>>))
    requires ({
        let before = view(*old(s));
        let r = active(before);
        let i = r.code@[r.pc as int].1;
        lua_top(before) && inv(r) && r.pc < r.code.len() && r.code@[r.pc as int].0 == Opcode::Concat
            && i.rb >= 2 && i.ra + i.rb <= r.regs.len()
    }),
    ensures ({
        let before = view(*old(s));
        let after = view(*final(s));
        let start = active(before);
        let i = start.code@[start.pc as int].1;
        let installed = out.1@;
        let visits = out.2@;
        &&& source_step(before, installed, CallSource::Word, Ok(None))
        &&& active(installed).concat == Some((i.ra, (i.ra + i.rb) as usize))
        &&& concat_visits(installed, old(offers)@, final(offers)@, visits, i.ra)
        &&& after == next_before(installed, visits, visits.len() as int)
        &&& if visits.len() > 0 && !keep_reducing(visits.last().run) { out.0 is Interrupted }
            else if active(after).concat is None { out.0 == LiveConcatEnd::Value(active(after).regs@[i.ra as int]) }
            else if final(offers).len() == 0 { out.0 is NeedAnswer }
            else { out.0 is BadRun && !run_in_window(final(offers)@.last().run,
                (active(after).concat->0).0, (active(after).concat->0).1) }
    }),
{
    let ghost before = view(*old(s));
    let Some(Receiver::Lua(r)) = s.frames.last() else { unreachable!() };
    let a = r.code[r.pc].1.a();
    let word = selected_live_step(s, CallSource::Word);
    assert(word == Ok(None));
    let installed = Ghost(view(*s));
    let ghost offered = offers@;
    let mut h: Ghost<Seq<LiveVisit>> = Ghost(Seq::empty());
    assert(offers@.take(offers.len() as int) =~= offers@);
    loop
        invariant before == view(*old(s)), a == active(before).code@[active(before).pc as int].1.ra,
            source_step(before, installed@, CallSource::Word, Ok(None)),
            active(installed@).concat == Some((a, (a + active(before).code@[active(before).pc as int].1.rb) as usize)),
            offered == old(offers)@, concat_visits(installed@, offered, offers@, h@, a),
            view(*s) == next_before(installed@, h@, h@.len() as int),
            h@.len() > 0 ==> keep_reducing(h@.last().run),
            lua_top(view(*s)), a < active(view(*s)).regs.len(),
            active(view(*s)).concat matches Some((start, _)) ==> start == a && concat_window_live(active(view(*s))),
        decreases offers.len(),
    {
        let Some(Receiver::Lua(r)) = s.frames.last() else { unreachable!() };
        let Some((left, end)) = r.concat else { return (LiveConcatEnd::Value(r.regs[a]), installed, h); };
        let Some(offer) = offers.last() else { return (LiveConcatEnd::NeedAnswer, installed, h); };
        if !valid_concat_run(offer.run, left, end) { return (LiveConcatEnd::BadRun, installed, h); }
        let ghost now = view(*s);
        let ghost remaining = offers@;
        let offer = offers.pop().unwrap();
        let run = live_reduce_pair(s, offer, a);
        let ghost visit = LiveVisit { before: now, run, after: view(*s) };
        proof {
            append_concat_visit(installed@, offered, remaining, h@, a, visit);
        }
        h = Ghost(h@.push(visit));
        assert(h@.last() == visit);
        reveal(concat_visit);
        if !matches!(run.end, LiveEnd::Accepted) && !(matches!(run.end, LiveEnd::Local) && run.action.is_none()) {
            return (LiveConcatEnd::Interrupted, installed, h);
        }
    }
}

}
