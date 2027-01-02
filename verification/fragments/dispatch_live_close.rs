verus! {

spec fn ordered_slots(s: CloseStack) -> bool {
    &&& s.registers.len() == s.values.len()
    &&& forall |i: int, j: int| 0 <= i < j < s.registers.len() ==>
        #[trigger] s.registers@[i] < #[trigger] s.registers@[j]
}

enum LiveCloseEnd { Closed, Committed(Result<Option<Step>>), NeedAnswer, Interrupted }
struct LiveCloseTrace { installed: LiveView, visits: Seq<LiveVisit> }

#[verifier::opaque]
spec fn close_visit_live(v: LiveVisit, offer: GuestOffer, count: usize) -> bool {
    let r = active(v.before);
    let a = active(v.after);
    &&& close_candidate(v.before) && lua_top(v.before)
    &&& live_call(v.before, v.after, CallSource::Close(count), offer, v.run)
    &&& v.after.slots.registers@ == v.before.slots.registers@.drop_last()
    &&& v.after.slots.values.len() == v.after.slots.registers.len()
    &&& (v.run.action matches Some(Follow::Enter(ByteExit::TailCall(..), _))
        && offer.budget.refusal is None && offer.reply.end is Return ==> v.run.end is Accepted)
    &&& v.run.end is Accepted ==> {
        &&& lua_top(v.after) && a.regs.len() == stack(r).len() && a.spill.len() == 0
        &&& a.closing == r.closing && a.pc == r.pc && a.code == r.code
        &&& a.top == r.top && a.suspension.waiting is None
    }
}

#[verifier::opaque]
spec fn close_visits(installed: LiveView, offers: Seq<GuestOffer>, left: Seq<GuestOffer>,
    visits: Seq<LiveVisit>, count: usize) -> bool {
    &&& visits.len() + left.len() == offers.len() && left == offers.take(left.len() as int)
    &&& forall |i: int| 0 <= i < visits.len() ==> {
        let v = #[trigger] visits[i];
        let offer = offers[offers.len() - 1 - i];
        &&& v.before == next_before(installed, visits, i)
        &&& v.before.slots.registers@ == installed.slots.registers@.take(installed.slots.registers.len() - i)
        &&& active(v.before).closing == active(installed).closing
        &&& close_visit_live(v, offer, count)
        &&& i + 1 < visits.len() ==> v.run.end is Accepted
    }
}

#[verifier::spinoff_prover]
proof fn guest_scope_indices(initial: LiveView, after: LiveView, id: CallId, script: GuestScript,
    recovery: Recovery, run: GuestRun)
    requires lua_top(initial), guest_run(initial, after, id, None, script, recovery, run),
    ensures after.slots.registers@ == initial.slots.registers@,
        after.slots.values.len() == initial.slots.values.len(),
{
    let t = run.1@;
    reveal(resumed_view);
    frame_before_exchange(initial, id, None, script.stops@, t.yields, t.yields.len() as int);
    match script.end {
        GuestEnd::Park(..) => {},
        GuestEnd::Return(values, reply) => {
            let live = choose |v: LiveView| observed(t.before_end, v, reply)
                && #[trigger] live_return(v, after, recovery, values, run.0);
            if run.0 is Fault {
                let (used, e) = choose |used: LiveView, e: Error|
                    #[trigger] live_fault(used, after, recovery, e, run.0)
                        && used.frames =~= live.frames.drop_last().push(Receiver::Lua(active(used)))
                        && delivered(active(live), active(used), values@, Err(e))
                        && used.vm == live.vm && used.slots == live.slots;
                assert(after.slots == live.slots);
            }
        },
        GuestEnd::Error(error, reply) => {
            let live = choose |v: LiveView| observed(t.before_end, v, reply)
                && #[trigger] live_fault(v, after, recovery, error, run.0);
            assert(after.slots == live.slots);
        },
    }
}

// Resuming a closer preserves the caller's discard destination.
#[verifier::spinoff_prover]
proof fn close_discarded_return(initial: LiveView, after: LiveView, id: CallId,
    script: GuestScript, recovery: Recovery, run: GuestRun)
    requires lua_top(initial), active(initial).suspension.waiting == Some(Destination::Discard),
        script.end is Return, guest_run(initial, after, id, None, script, recovery, run),
    ensures run.0 is Accepted, lua_top(after),
        active(after).regs@ == bank_after(active(run.1@.before_end).regs@, script.end->Return_1.regs@),
{
    let trace = run.1@;
    reveal(resumed_view);
    frame_before_exchange(initial, id, None, script.stops@, trace.yields, trace.yields.len() as int);
    let (values, reply) = (script.end->Return_0, script.end->Return_1);
    let live = choose |v: LiveView| observed(trace.before_end, v, reply)
        && #[trigger] live_return(v, after, recovery, values, run.0);
    assert(active(live).suspension.waiting == Some(Destination::Discard));
    if !(run.0 is Accepted) {
        let (used, e) = choose |used: LiveView, e: Error|
            #[trigger] live_fault(used, after, recovery, e, run.0)
                && used.frames =~= live.frames.drop_last().push(Receiver::Lua(active(used)))
                && delivered(active(live), active(used), values@, Err(e))
                && used.vm == live.vm && used.slots == live.slots;
        assert(false);
    }
}

#[verifier::spinoff_prover]
fn live_close_one(s: &mut Live, offer: GuestOffer, count: usize) -> (run: LiveRun)
    requires source_ready(view(*old(s)), CallSource::Close(count)), close_candidate(view(*old(s))),
    ensures close_visit_live(LiveVisit { before: view(*old(s)), run, after: view(*final(s)) }, offer, count),
{
    let run = selected_call_resume(s, CallSource::Close(count), offer);
    let ghost action = run.action;
    proof {
        reveal(close_visit_live);
        let initial = view(*old(s));
        let r = active(initial);
        let a = run.trace@.admission;
        let p = active(a.selected);
        if let Some(Follow::Enter(ByteExit::TailCall(f, args), label)) = action {
            if offer.budget.refusal is None {
                let id = call_id(f, args, label, a);
                let result = (run.end, Ghost(run.trace@.guest->0));
                guest_scope_indices(a.selected, view(*s), id, offer.reply, offer.budget.recovery, result);
                assert(p.suspension.waiting == Some(Destination::Discard));
                if offer.reply.end is Return {
                    close_discarded_return(a.selected, view(*s), id, offer.reply, offer.budget.recovery, result);
                }
                if run.end is Accepted {
                    live_acceptance(a.selected, view(*s), id, offer.reply, offer.budget.recovery, result);
                    let (live, vals) = choose |v: LiveView, vs: Values| same_live_frame(a.selected, v)
                        && #[trigger] delivered(active(v), active(view(*s)), vs@, Ok(()));
                    assert(active(view(*s)) == Frame {
                        suspension: Suspension { waiting: None, ..active(live).suspension }, ..active(live)
                    });
                }
            }
        }
    }
    run
}

#[verifier::spinoff_prover]
proof fn append_live_close(installed: LiveView, offers: Seq<GuestOffer>, left: Seq<GuestOffer>,
    h: Seq<LiveVisit>, count: usize, v: LiveVisit)
    requires close_visits(installed, offers, left, h, count), left.len() > 0,
        h.len() > 0 ==> h.last().run.end is Accepted,
        v.before == next_before(installed, h, h.len() as int),
        v.before.slots.registers@ == installed.slots.registers@.take(installed.slots.registers.len() - h.len()),
        active(v.before).closing == active(installed).closing, close_visit_live(v, left.last(), count),
    ensures close_visits(installed, offers, left.drop_last(), h.push(v), count),
{
    reveal(close_visits);
    assert(left.drop_last() =~= offers.take(left.len() - 1));
    assert(left.last() == offers[left.len() - 1]);
    assert forall |i: int| 0 <= i < h.push(v).len() implies {
        let x = #[trigger] h.push(v)[i];
        &&& x.before == next_before(installed, h.push(v), i)
        &&& x.before.slots.registers@ == installed.slots.registers@.take(installed.slots.registers.len() - i)
        &&& active(x.before).closing == active(installed).closing
        &&& close_visit_live(x, offers[offers.len() - 1 - i], count)
        &&& i + 1 < h.push(v).len() ==> x.run.end is Accepted
    } by {
        if i < h.len() {
            assert(h.push(v)[i] == h[i]);
            if i + 1 == h.len() { assert(h[i] == h.last()); }
        } else { assert(h.push(v)[i] == v); }
    }
}

#[verifier::opaque]
spec fn closed_scope(installed: LiveView, after: LiveView, offers: Seq<GuestOffer>, left: Seq<GuestOffer>,
    threshold: usize, interval: Option<(usize,usize)>, visits: Seq<LiveVisit>, end: LiveCloseEnd) -> bool {
    let r = active(installed);
    let live = next_before(installed, visits, visits.len() as int);
    &&& r.closing == Some((threshold, match interval { Some((_, count)) => Some(count), None => None }))
    &&& close_visits(installed, offers, left, visits, if interval is Some { (interval->0).1 } else { 0 })
    &&& visits.len() <= installed.slots.registers.len()
    &&& after.slots.registers@ == installed.slots.registers@.take(installed.slots.registers.len() - visits.len())
    &&& forall |i: int| after.slots.registers.len() <= i < installed.slots.registers.len() ==>
        #[trigger] installed.slots.registers@[i] >= threshold
    &&& if visits.len() > 0 && !(visits.last().run.end is Accepted) {
        end is Interrupted && after == live
    } else if close_candidate(live) {
        end is NeedAnswer && left.len() == 0 && after == live
    } else {
        &&& after.vm == live.vm && after.slots.registers@ == live.slots.registers@
        &&& after.slots.values@ == live.slots.values@
        &&& after.frames =~= live.frames.drop_last().push(Receiver::Lua(Frame { closing: None, ..active(live) }))
        &&& forall |i: int| 0 <= i < after.slots.registers.len() ==> #[trigger] after.slots.registers@[i] < threshold
        &&& match interval {
            None => end is Closed,
            Some((a, count)) => end matches LiveCloseEnd::Committed(step)
                && returns(step, active(live).regs@.subrange(a as int, a + count)),
        }
    }
}

spec fn live_close_result(initial: LiveView, after: LiveView, offers: Seq<GuestOffer>, left: Seq<GuestOffer>,
    threshold: usize, interval: Option<(usize,usize)>, out: (LiveCloseEnd, Ghost<LiveCloseTrace>)) -> bool {
    &&& source_step(initial, out.1@.installed, CallSource::Word, Ok(None))
    &&& closed_scope(out.1@.installed, after, offers, left, threshold, interval, out.1@.visits, out.0)
}

#[verifier::spinoff_prover]
#[verifier::rlimit(35)]
fn advance_live_closes(s: &mut Live, offers: &mut Vec<GuestOffer>, threshold: usize,
    interval: Option<(usize, usize)>) -> (out: (LiveCloseEnd, Ghost<Seq<LiveVisit>>))
    requires ({
        let s = view(*old(s));
        let r = active(s);
        &&& lua_top(s) && ordered_slots(s.slots) && stack(r).len() <= usize::MAX
        &&& r.closing == Some((threshold, match interval { Some((_, count)) => Some(count), None => None }))
        &&& interval matches Some((a, count)) ==> saved_return(r) == Some(a)
            && a + count <= stack(r).len() && close_candidate(s)
    }),
    ensures closed_scope(view(*old(s)), view(*final(s)), old(offers)@, final(offers)@,
        threshold, interval, out.1@, out.0),
{
    let count = match interval { Some((_, count)) => count, None => 0 };
    let ghost initial = view(*old(s));
    let ghost origin = active(initial);
    let ghost offered = old(offers)@;
    let ghost registrations = initial.slots.registers@;
    let mut h: Ghost<Seq<LiveVisit>> = Ghost(Seq::empty());
    assert(offers@.take(offers.len() as int) =~= offers@);
    assert(registrations.take(registrations.len() as int) =~= registrations);
    proof {
        reveal(close_visits);
        assert(close_visits(initial, offered, offers@, h@, count));
    }
    loop
        invariant initial == view(*old(s)), origin == active(initial), lua_top(view(*s)),
            registrations == initial.slots.registers@, ordered_slots(initial.slots),
            offered == old(offers)@, close_visits(initial, offered, offers@, h@, count),
            h@.len() > 0 ==> h@.last().run.end is Accepted,
            s.slots.registers@ == registrations.take(registrations.len() - h@.len()),
            h@.len() <= registrations.len(), s.slots.values.len() == s.slots.registers.len(),
            forall |i: int| s.slots.registers.len() <= i < registrations.len() ==> #[trigger] registrations[i] >= threshold,
            view(*s) == next_before(initial, h@, h@.len() as int),
            origin.closing == Some((threshold, match interval { Some((_, n)) => Some(n), None => None })),
            count == if interval is Some { (interval->0).1 } else { 0 },
            interval matches Some((a, n)) ==> saved_return(origin) == Some(a)
                && a + n <= stack(origin).len() && close_candidate(initial),
            active(view(*s)).closing == origin.closing && active(view(*s)).pc == origin.pc
                && active(view(*s)).code == origin.code,
            stack(active(view(*s))).len() == stack(origin).len() <= usize::MAX,
            h@.len() > 0 ==> active(view(*s)).spill.len() == 0,
        decreases offers.len(),
    {
        let n = s.slots.registers.len();
        if n == 0 || s.slots.registers[n - 1] < threshold {
            let ghost last = view(*s);
            assert(!close_candidate(last));
            if interval.is_some() { assert(h@.len() > 0); }
            let step = selected_live_step(s, CallSource::Close(count));
            proof {
                assert forall |i: int| 0 <= i < last.slots.registers.len() implies
                    #[trigger] last.slots.registers@[i] < threshold by {
                    assert(last.slots.registers@[i] == registrations[i]);
                    if i < n - 1 { assert(registrations[i] < registrations[n - 1]); }
                }
            }
            let end = if interval.is_some() { LiveCloseEnd::Committed(step) } else { LiveCloseEnd::Closed };
            reveal(closed_scope);
            return (end, h);
        }
        let ghost pre = view(*s);
        let ghost left = offers@;
        let Some(offer) = offers.pop() else {
            reveal(closed_scope);
            return (LiveCloseEnd::NeedAnswer, h);
        };
        let run = live_close_one(s, offer, count);
        let ghost visit = LiveVisit { before: pre, run, after: view(*s) };
        proof {
            append_live_close(initial, offered, left, h@, count, visit);
            reveal(close_visit_live);
            assert(s.slots.registers@ =~= registrations.take(registrations.len() - h@.len() - 1));
            assert(pre.slots.registers@.last() == registrations[n - 1]);
        }
        h = Ghost(h@.push(visit));
        assert(h@.last() == visit);
        if !matches!(run.end, LiveEnd::Accepted) {
            reveal(closed_scope);
            return (LiveCloseEnd::Interrupted, h);
        }
    }
}

#[verifier::spinoff_prover]
fn live_close(s: &mut Live, offers: &mut Vec<GuestOffer>) -> (out: (LiveCloseEnd, Ghost<LiveCloseTrace>))
    requires ({
        let s = view(*old(s));
        let r = active(s);
        lua_top(s) && inv(r) && r.pc < r.code.len() && r.code@[r.pc as int].0 == Opcode::Close
            && s.vm.unit is Ok && ordered_slots(s.slots) && stack(r).len() <= usize::MAX
    }),
    ensures ({
        let before = view(*old(s));
        let r = active(before);
        live_close_result(before, view(*final(s)), old(offers)@, final(offers)@,
            r.code@[r.pc as int].1.ra, None, out)
    }),
{
    let Some(Receiver::Lua(r)) = s.frames.last() else { unreachable!() };
    let a = r.code[r.pc].1.a();
    let step = selected_live_step(s, CallSource::Word);
    assert(step == Ok(None));
    let ghost installed = view(*s);
    let (end, visits) = advance_live_closes(s, offers, a, None);
    (end, Ghost(LiveCloseTrace { installed, visits: visits@ }))
}
// The first materialization preserves the identities of the existing
// cells in addition to publishing the spilled values into the live bank.
spec fn same_materialized_cells(before: Frame, after: Frame) -> bool {
    let live = Frame { regs: after.regs, spill: after.spill, ..before };
    &&& materialized_for_close(before, live)
    &&& stacks::Cells::ids(&ModelCells(after.regs)).take(before.regs.len() as int)
        =~= stacks::Cells::ids(&ModelCells(before.regs))
}

proof fn checked_return_commit(installed: LiveView, after: LiveView, offers: Seq<GuestOffer>,
    left: Seq<GuestOffer>, visits: Seq<LiveVisit>, a: usize, count: usize, result: LiveCloseEnd)
    requires closed_scope(installed, after, offers, left, 0, Some((a, count)), visits, result),
    ensures result matches LiveCloseEnd::Committed(step) ==>
        returns(step, active(next_before(installed, visits, visits.len() as int)).regs@.subrange(a as int, a + count)),
{
    reveal(closed_scope);
}

#[verifier::spinoff_prover]
fn live_return_with_closers(s: &mut Live, offers: &mut Vec<GuestOffer>) -> (out: (LiveCloseEnd, Ghost<LiveCloseTrace>))
    requires ({
        let s = view(*old(s));
        let r = active(s);
        let i = r.code@[r.pc as int].1;
        &&& lua_top(s) && inv(r) && r.pc < r.code.len() && r.code@[r.pc as int].0 == Opcode::Return
        &&& !r.no_closers && r.captured is Ok && s.vm.unit is Ok && (i.rb == 0 ==> r.top is Some)
        &&& in_stack(r, i.ra as int, return_end(r, i)) && stack(r).len() <= usize::MAX
        &&& ordered_slots(s.slots) && s.slots.registers.len() > 0
    }),
    ensures ({
        let before = view(*old(s));
        let r = active(before);
        let i = r.code@[r.pc as int].1;
        let count = (return_end(r, i) - i.ra) as usize;
        let visits = out.1@.visits;
        &&& live_close_result(before, view(*final(s)), old(offers)@, final(offers)@, 0, Some((i.ra, count)), out)
        &&& stack(active(out.1@.installed)) == stack(r)
        &&& visits.len() > 0 ==> same_materialized_cells(r, active(visits[0].run.trace@.admission.selected))
    }),
{
    let ghost initial = view(*old(s));
    let ghost origin = active(initial);
    let Some(Receiver::Lua(r)) = s.frames.last() else { unreachable!() };
    let a = r.code[r.pc].1.a();
    let step = selected_live_step(s, CallSource::Word);
    assert(step == Ok(None));
    let Some(Receiver::Lua(r)) = s.frames.last() else { unreachable!() };
    let Some((_, Some(count))) = r.closing else { unreachable!() };
    let ghost installed = view(*s);
    let (finish, visits) = advance_live_closes(s, offers, 0, Some((a, count)));
    let ghost result = finish;
    proof {
        checked_return_commit(installed, view(*s), old(offers)@, offers@, visits@, a, count, result);
        reveal(closed_scope);
        reveal(close_visits);
        reveal(close_visit_live);
        if visits@.len() > 0 {
            let first = visits@[0];
            assert(first.before == installed);
            let selected = active(first.run.trace@.admission.selected);
            assert(selected.regs@ == stack(origin) && selected.spill.len() == 0);
            assert(stacks::Cells::ids(&ModelCells(selected.regs)).take(origin.regs.len() as int)
                =~= stacks::Cells::ids(&ModelCells(origin.regs)));
        }
    }
    (finish, Ghost(LiveCloseTrace { installed, visits: visits@ }))
}

}
