verus! {

// Only the active Lua receiver's editable banks are projected. The rest
// of the stack is retained as scheduler identities, not executed here.
#[derive(Clone, Copy)]
enum OtherReceiver { Substitution, Api, HostCall, Pairs, Forward, Closing, Closers }

enum Receiver {
    Lua(Frame),
    Protected(usize, Option<Value>),
    Other(usize, OtherReceiver),
}

pub(crate) closed spec fn resumed_receiver(entry: Receiver) -> Receiver {
    match entry {
        Receiver::Lua(r) => match r.suspension.waiting {
            Some(Destination::NativeTail(a)) => Receiver::Lua(Frame {
                suspension: Suspension { waiting: Some(Destination::Results(a, 0)), ..r.suspension }, ..r
            }),
            _ => entry,
        },
        _ => entry,
    }
}

pub(crate) closed spec fn rebased_tails(before: Seq<Receiver>, after: Seq<Receiver>, catch: int) -> bool {
    &&& before.len() == after.len()
    &&& forall |i: int| 0 <= i < after.len() ==> #[trigger] after[i] ==
        if i < catch { resumed_receiver(before[i]) } else { before[i] }
}

struct Live { frames: Vec<Receiver>, vm: Lua, slots: CloseStack }
struct LiveView { frames: Seq<Receiver>, vm: Lua, slots: CloseStack }

spec fn view(s: Live) -> LiveView { LiveView { frames: s.frames@, vm: s.vm, slots: s.slots } }
spec fn lua_top(s: LiveView) -> bool { s.frames.len() > 0 && s.frames.last() is Lua }
spec fn active(s: LiveView) -> Frame { s.frames.last()->Lua_0 }

// A supplied bank prefix is the post-guest contents of those cells. A
// shorter prefix leaves the other cells live; excess entries have no cell.
// Slot indices project registrations, not new scope entries. The adapter
// supplies consistent contents for aliases in its two cell projections.
struct LiveReply { regs: Values, varargs: Values, slots: Values, world: Option<Lua> }

spec fn bank_after(bank: Seq<Value>, offered: Seq<Value>) -> Seq<Value> {
    let n = if offered.len() < bank.len() { offered.len() as int } else { bank.len() as int };
    offered.take(n) + bank.skip(n)
}

spec fn observed(before: LiveView, after: LiveView, reply: LiveReply) -> bool {
    let w = match reply.world {
        Some(w) => Lua { log: before.vm.log, ..w },
        None => before.vm,
    };
    &&& after.vm == w
    &&& after.slots.registers@ == before.slots.registers@
    &&& after.slots.values@ == bank_after(before.slots.values@, reply.slots@)
    &&& if lua_top(before) {
        let r0 = active(before);
        let r1 = active(after);
        &&& after.frames =~= before.frames.drop_last().push(Receiver::Lua(r1))
        &&& r1 == Frame { regs: r1.regs, varargs: r1.varargs, ..r0 }
        &&& r1.regs@ == bank_after(r0.regs@, reply.regs@)
        &&& r1.varargs@ == bank_after(r0.varargs@, reply.varargs@)
    } else { after.frames == before.frames }
}

// Each paired stop records the external yield and the arguments used to
// take that same call. The final action is a still-outstanding yield,
// return, or error. The vector is a stack: the first stop is at the end.
struct Exchange { yielded: Values, state: LiveReply, resume: Values }
enum GuestEnd { Park(Values, LiveReply), Return(Values, LiveReply), Error(Error, LiveReply) }
struct GuestScript { stops: Vec<Exchange>, end: GuestEnd }
struct CallId { target: Value, args: Seq<Value>, label: CallName, depth: usize, charged: bool }
struct ParkedCall { id: Ghost<CallId>, held: Ghost<LiveView>, yielded: Values }
struct CallEdge {
    id: CallId, input: Option<Seq<Value>>, before: LiveView, held: LiveView, taken: LiveView,
    yielded: Seq<Value>, resume: Seq<Value>,
}

#[derive(Clone, Copy)]
enum Recovery { Retain, Pop }
struct CallBudget {
    depth: usize, pending: usize, charged: bool,
    overflow: Error, invalid_charge: Error,
    refusal: Option<(DispatchRefusal, Error)>, recovery: Recovery,
}
struct GuestOffer { budget: CallBudget, reply: GuestScript }

enum LiveEnd {
    Local,
    Parked(ParkedCall),
    Accepted,
    DirectTail(Values),
    Forward(Values),
    Fault(Error, Option<Receiver>),
}

spec fn live_fault(before: LiveView, after: LiveView, mode: Recovery, error: Error, end: LiveEnd) -> bool {
    &&& before.vm == after.vm && before.slots == after.slots
    &&& if mode is Pop && before.frames.len() > 0 {
        after.frames == before.frames.drop_last() && end == LiveEnd::Fault(error, Some(before.frames.last()))
    } else { after.frames == before.frames && end == LiveEnd::Fault(error, None) }
}

spec fn live_return(before: LiveView, after: LiveView, mode: Recovery, values: Values, end: LiveEnd) -> bool {
    if lua_top(before) {
        if end is Accepted || end is DirectTail {
            let direct = active(before).suspension.waiting matches Some(Destination::NativeTail(_));
            &&& end == if direct { LiveEnd::DirectTail(values) } else { LiveEnd::Accepted }
            &&& after.frames =~= before.frames.drop_last().push(Receiver::Lua(active(after)))
            &&& call_delivered(active(before), active(after), values, Ok(if direct { Some(values) } else { None }))
            &&& after.vm == before.vm && after.slots == before.slots
        } else {
            exists |used: LiveView, e: Error| #[trigger] live_fault(used, after, mode, e, end)
                && used.frames =~= before.frames.drop_last().push(Receiver::Lua(active(used)))
                && delivered(active(before), active(used), values@, Err(e))
                && used.vm == before.vm && used.slots == before.slots
        }
    } else { end == LiveEnd::Forward(values) && after == before }
}

struct GuestTrace { yields: Seq<CallEdge>, before_end: LiveView, last_input: Option<Seq<Value>> }
type GuestRun = (LiveEnd, Ghost<GuestTrace>);

#[verifier::opaque]
spec fn resumed_view(s: LiveView) -> LiveView {
    if !lua_top(s) { s } else {
        let r = active(s);
        match r.suspension.waiting {
            Some(Destination::NativeTail(a)) => {
                let frame = Frame { suspension: Suspension { waiting: Some(Destination::Results(a, 0)), ..r.suspension }, ..r };
                LiveView { frames: s.frames.drop_last().push(Receiver::Lua(frame)), ..s }
            },
            _ => s,
        }
    }
}

spec fn preceding(initial: LiveView, input: Option<Seq<Value>>, history: Seq<CallEdge>, i: int)
    -> (LiveView, Option<Seq<Value>>) {
    if i == 0 { (initial, input) } else { (history[i - 1].taken, Some(history[i - 1].resume)) }
}

#[verifier::opaque]
spec fn exchanges(initial: LiveView, id: CallId, input: Option<Seq<Value>>, offers: Seq<Exchange>,
    h: Seq<CallEdge>) -> bool {
    &&& h.len() <= offers.len()
    &&& forall |i: int| 0 <= i < h.len() ==> {
        let edge = #[trigger] h[i];
        let provided = offers[offers.len() - 1 - i];
        &&& (edge.before, edge.input) == preceding(initial, input, h, i)
        &&& edge.id == id && edge.yielded == provided.yielded@ && edge.resume == provided.resume@
        &&& observed(edge.before, edge.held, provided.state)
        &&& edge.taken == resumed_view(edge.held)
    }
}

spec fn guest_run(initial: LiveView, after: LiveView, id: CallId, input: Option<Seq<Value>>,
    script: GuestScript, recover: Recovery, run: GuestRun) -> bool {
    let trace = run.1@;
    &&& trace.yields.len() == script.stops.len()
    &&& exchanges(initial, id, input, script.stops@, trace.yields)
    &&& (trace.before_end, trace.last_input) == preceding(initial, input, trace.yields, trace.yields.len() as int)
    &&& match script.end {
        GuestEnd::Park(y, reply) => run.0 matches LiveEnd::Parked(p)
            && p.id@ == id && p.yielded == y && p.held@ == after && observed(trace.before_end, after, reply),
        GuestEnd::Return(values, reply) => exists |live: LiveView|
            observed(trace.before_end, live, reply) && #[trigger] live_return(live, after, recover, values, run.0),
        GuestEnd::Error(error, reply) => exists |live: LiveView|
            observed(trace.before_end, live, reply) && #[trigger] live_fault(live, after, recover, error, run.0),
    }
}

enum CallSource { Word, Arithmetic(Values), Concat, Close(usize) }

spec fn close_candidate(s: LiveView) -> bool {
    let r = active(s);
    r.closing is Some && s.slots.registers.len() > 0 && s.slots.registers@.last() >= (r.closing->0).0
}

spec fn live_close_method(s: LiveView) -> Option<Value> {
    if !close_candidate(s) { None } else {
        match probe(s.vm.methods@, s.slots.values@.last(), "__close") {
            Some(f) => Some(f),
            None => if probe(s.vm.methods@, Value::Nil, "__call") is Some { Some(Value::Nil) } else { None },
        }
    }
}

spec fn source_ready(s: LiveView, src: CallSource) -> bool {
    let r = active(s);
    &&& lua_top(s)
    &&& match src {
        CallSource::Word => inv(r),
        CallSource::Arithmetic(_) => r.suspension.waiting == Some(Destination::Discard)
            && r.suspension.paused_hook matches Some(Pause::Arithmetic(..)),
        CallSource::Concat => pending_concat(s.vm, r),
        CallSource::Close(count) => s.slots.registers.len() == s.slots.values.len()
            && stack(r).len() <= usize::MAX
            && (r.closing matches Some((_, Some(n))) ==> count == n && saved_return(r) is Some),
    }
}

spec fn source_step(s: LiveView, parked: LiveView, src: CallSource, step: Result<Option<Step>>) -> bool {
    let r = active(s);
    let p = active(parked);
    &&& parked.frames =~= s.frames.drop_last().push(Receiver::Lua(p))
    &&& !(src is Close) ==> parked.slots == s.slots
    &&& match src {
        CallSource::Word => fetched_post(s.vm, parked.vm, r, p, r.code@, step),
        CallSource::Arithmetic(_) => {
            let (h, a) = (r.suspension.paused_hook->0->Arithmetic_0, r.suspension.paused_hook->0->Arithmetic_1);
            helper_selected(s.vm, parked.vm, took_pause(r), p, s.vm.log@, h, Destination::Register(a), step)
        },
        CallSource::Concat => pending_concat_post(s.vm, parked.vm, r, p, step),
        CallSource::Close(_) => parked.vm == s.vm
            && closing_step(r, p, s.slots, parked.slots, live_close_method(s), step),
    }
}

struct LiveAdmission { selected: LiveView, step: Result<Option<Step>>, depth: usize, charged: bool }
struct LiveTrace { admission: LiveAdmission, guest: Option<GuestTrace> }
struct LiveRun {
    action: Option<Follow<Error>>, end: LiveEnd, unused: Option<GuestScript>,
    downstream: Option<DispatchRefusal>, trace: Ghost<LiveTrace>,
}

spec fn call_id(target: Value, args: Values, label: CallName, a: LiveAdmission) -> CallId {
    CallId { target, args: args@, label, depth: a.depth, charged: a.charged }
}

spec fn entered(selected: LiveView, after: LiveView, id: CallId, offer: GuestOffer, r: LiveRun) -> bool {
    dispatched_live(selected, after, id, offer, DispatchOutcome {
        end: r.end, unused: r.unused, downstream: r.downstream, guest: Ghost(r.trace@.guest),
    })
}

spec fn live_call(s: LiveView, after: LiveView, src: CallSource, offer: GuestOffer, run: LiveRun) -> bool {
    let a = run.trace@.admission;
    let b = offer.budget;
    &&& source_step(s, a.selected, src, a.step)
    &&& routed(a.step, run.action, b.depth, a.depth, b.pending, b.charged, a.charged)
    &&& match run.action {
        Some(Follow::Enter(ByteExit::TailCall(f, args), label)) => entered(a.selected, after, call_id(f, args, label, a), offer, run),
        action => {
            &&& run.unused == Some(offer.reply) && run.trace@.guest is None && run.downstream is None
            &&& match action {
                Some(Follow::Raise(e)) => live_fault(a.selected, after, b.recovery, e, run.end),
                Some(Follow::Overflow(..)) => live_fault(a.selected, after, b.recovery, b.overflow, run.end),
                Some(Follow::InvalidCharge) => live_fault(a.selected, after, b.recovery, b.invalid_charge, run.end),
                _ => run.end is Local && after == a.selected,
            }
        },
    }
}

fn observe_bank(bank: &mut Values, offered: Values)
    ensures final(bank)@ == bank_after(old(bank)@, offered@),
{
    let n = bank.len().min(offered.len());
    let mut i = 0;
    assert(offered@.take(0) + old(bank)@.skip(0) =~= bank@);
    while i < n
        invariant i <= n, n == if old(bank).len() < offered.len() { old(bank).len() } else { offered.len() },
            bank@ == offered@.take(i as int) + old(bank)@.skip(i as int),
        decreases n - i,
    {
        bank.set(i, offered[i]);
        i += 1;
        assert(bank@ =~= offered@.take(i as int) + old(bank)@.skip(i as int));
    }
}

fn observe_live_reply(s: &mut Live, offered: LiveReply)
    ensures observed(view(*old(s)), view(*final(s)), offered),
{
    let ghost before = view(*old(s));
    if let Some(Receiver::Lua(r)) = s.frames.last_mut() {
        observe_bank(&mut r.regs, offered.regs);
        observe_bank(&mut r.varargs, offered.varargs);
        assert(s.frames@.drop_last() =~= before.frames.drop_last());
        assert(s.frames@ =~= before.frames.drop_last().push(Receiver::Lua(active(view(*s)))));
    } else {
        assert(s.frames@ =~= before.frames);
    }
    observe_bank(&mut s.slots.values, offered.slots);
    if let Some(mut w) = offered.world {
        w.log = s.vm.log;
        s.vm = w;
    }
}

fn route_live_fault(s: &mut Live, mode: Recovery, error: Error) -> (out: LiveEnd)
    ensures live_fault(view(*old(s)), view(*final(s)), mode, error, out),
{
    LiveEnd::Fault(error, if matches!(mode, Recovery::Pop) { pop_frame(&mut s.frames) } else { None })
}

fn route_live_return(s: &mut Live, mode: Recovery, values: Values) -> (out: LiveEnd)
    ensures live_return(view(*old(s)), view(*final(s)), mode, values, out),
{
    if let Some(Receiver::Lua(r)) = s.frames.last_mut() {
        let ghost before = view(*old(s));
        let ghost v = values@;
        let out = accept_call(r, values);
        assert(s.frames@.drop_last() =~= before.frames.drop_last());
        match out {
            Ok(Some(values)) => LiveEnd::DirectTail(values),
            Ok(None) => LiveEnd::Accepted,
            Err(e) => {
                let ghost used = view(*s);
                let out = route_live_fault(s, mode, e);
                assert(live_fault(used, view(*s), mode, e, out));
                assert(delivered(active(before), active(used), v, Err(e)));
                out
            },
        }
    } else {
        assert(s.frames@ =~= old(s).frames@);
        LiveEnd::Forward(values)
    }
}

fn park_live_call(s: &Live, id: Ghost<CallId>, yielded: Values) -> (out: ParkedCall)
    ensures out.id@ == id@ && out.held@ == view(*s) && out.yielded == yielded,
{ ParkedCall { id, held: Ghost(view(*s)), yielded } }

fn take_live_call(s: &mut Live, parked: ParkedCall, args: Values) -> (out: (Ghost<CallId>, Values))
    requires view(*old(s)) == parked.held@,
    ensures out.0@ == parked.id@ && out.1 == args, view(*final(s)) == resumed_view(parked.held@),
{
    reveal(resumed_view);
    if let Some(Receiver::Lua(r)) = s.frames.last_mut() {
        let ghost before = *r;
        assert(before == active(parked.held@));
        resume_native_tail(&mut r.suspension.waiting);
        assert(*r == Frame { suspension: Suspension { waiting: r.suspension.waiting, ..before.suspension }, ..before });
        assert(s.frames@.drop_last() =~= parked.held@.frames.drop_last());
        assert(s.frames@ =~= parked.held@.frames.drop_last().push(Receiver::Lua(active(view(*s)))));
        assert(!(active(parked.held@).suspension.waiting matches Some(Destination::NativeTail(_)))
            ==> s.frames@ =~= parked.held@.frames);
    } else {
        assert(s.frames@ =~= parked.held@.frames);
    }
    (parked.id, args)
}

#[verifier::spinoff_prover]
proof fn push_exchange(initial: LiveView, id: CallId, input: Option<Seq<Value>>, offers: Seq<Exchange>,
    h: Seq<CallEdge>, edge: CallEdge)
    requires exchanges(initial, id, input, offers, h), h.len() < offers.len(),
        ({ let e = offers[offers.len() - 1 - h.len()];
            (edge.before, edge.input) == preceding(initial, input, h, h.len() as int)
                && edge.id == id && edge.yielded == e.yielded@ && edge.resume == e.resume@
                && observed(edge.before, edge.held, e.state) && edge.taken == resumed_view(edge.held) }),
    ensures exchanges(initial, id, input, offers, h.push(edge)),
{
    reveal(exchanges);
    assert forall |i: int| 0 <= i < h.push(edge).len() implies {
        let v = #[trigger] h.push(edge)[i];
        let e = offers[offers.len() - 1 - i];
        &&& (v.before, v.input) == preceding(initial, input, h.push(edge), i)
        &&& v.id == id && v.yielded == e.yielded@ && v.resume == e.resume@
        &&& observed(v.before, v.held, e.state)
        &&& v.taken == resumed_view(v.held)
    } by {
        if i < h.len() { assert(h.push(edge)[i] == h[i]); }
        else { assert(h.push(edge)[i] == edge); }
    }
}

#[verifier::spinoff_prover]
fn run_exchange(s: &mut Live, id: Ghost<CallId>, input: Ghost<Option<Seq<Value>>>, turn: Exchange)
    -> (out: Ghost<CallEdge>)
    ensures out@.before == view(*old(s)), out@.taken == view(*final(s)),
        out@.id == id@ && out@.input == input@ && out@.yielded == turn.yielded@ && out@.resume == turn.resume@,
        observed(out@.before, out@.held, turn.state), out@.taken == resumed_view(out@.held),
{
    let ghost before = view(*s);
    observe_live_reply(s, turn.state);
    let parked = park_live_call(s, id, turn.yielded);
    let ghost held = view(*s);
    let ghost yielded = parked.yielded@;
    let (taken, args) = take_live_call(s, parked, turn.resume);
    Ghost(CallEdge { id: taken@, input: input@, before, held, taken: view(*s), yielded, resume: args@ })
}

#[verifier::spinoff_prover]
fn drive_live_guest(s: &mut Live, id: Ghost<CallId>, input: Ghost<Option<Seq<Value>>>,
    script: GuestScript, recover: Recovery) -> (out: GuestRun)
    ensures guest_run(view(*old(s)), view(*final(s)), id@, input@, script, recover, out),
{
    let ghost initial = view(*old(s));
    let ghost offered = script;
    let GuestScript { mut stops, end } = script;
    let mut h: Ghost<Seq<CallEdge>> = Ghost(Seq::empty());
    let mut current = input;
    assert(stops@.take(stops.len() as int) =~= stops@);
    assert(exchanges(initial, id@, input@, offered.stops@, h@)) by { reveal(exchanges); }
    while !stops.is_empty()
        invariant initial == view(*old(s)), offered == script,
            stops@ == offered.stops@.take(stops.len() as int), stops.len() + h@.len() == offered.stops.len(),
            exchanges(initial, id@, input@, offered.stops@, h@),
            (view(*s), current@) == preceding(initial, input@, h@, h@.len() as int),
        decreases stops.len(),
    {
        let ghost left = stops@;
        let offered_turn = stops.pop().unwrap();
        let edge = run_exchange(s, id, current, offered_turn);
        proof {
            assert(left.last() == offered.stops@[offered.stops.len() - 1 - h@.len()]);
            push_exchange(initial, id@, input@, offered.stops@, h@, edge@);
            assert(stops@ =~= offered.stops@.take(stops.len() as int));
        }
        h = Ghost(h@.push(edge@));
        current = Ghost(Some(edge@.resume));
        assert(h@.last() == edge@);
        assert((view(*s), current@) == preceding(initial, input@, h@, h@.len() as int));
    }
    let ghost before_end = view(*s);
    let trace: Ghost<GuestTrace> = Ghost(GuestTrace { yields: h@, before_end, last_input: current@ });
    let result = match end {
        GuestEnd::Park(values, reply) => {
            observe_live_reply(s, reply);
            LiveEnd::Parked(park_live_call(s, id, values))
        },
        GuestEnd::Return(values, reply) => {
            observe_live_reply(s, reply);
            let ghost live = view(*s);
            let ghost original = values;
            let end = route_live_return(s, recover, values);
            assert(live_return(live, view(*s), recover, original, end));
            end
        },
        GuestEnd::Error(error, reply) => {
            observe_live_reply(s, reply);
            let ghost live = view(*s);
            let end = route_live_fault(s, recover, error);
            assert(live_fault(live, view(*s), recover, error, end));
            end
        },
    };
    (result, trace)
}

fn resume_live_call(s: &mut Live, parked: ParkedCall, args: Values, script: GuestScript,
    recovery: Recovery) -> (run: GuestRun)
    requires view(*old(s)) == parked.held@,
    ensures guest_run(resumed_view(parked.held@), view(*final(s)), parked.id@, Some(args@), script, recovery, run),
{
    let (id, args) = take_live_call(s, parked, args);
    drive_live_guest(s, id, Ghost(Some(args@)), script, recovery)
}

fn selected_live_step(s: &mut Live, src: CallSource) -> (step: Result<Option<Step>>)
    requires source_ready(view(*old(s)), src),
    ensures source_step(view(*old(s)), view(*final(s)), src, step),
{
    let ghost before = view(*old(s));
    let Some(Receiver::Lua(r)) = s.frames.last_mut() else { unreachable!() };
    let step = match src {
        CallSource::Word => register_step(&mut s.vm, r),
        CallSource::Arithmetic(values) => {
            let resumed = deliver_lua_return(r, values);
            assert(resumed is Ok);
            let Some(Pause::Arithmetic(h, a)) = r.suspension.paused_hook.take() else { unreachable!() };
            assert(*r == took_pause(active(before)));
            retry_arithmetic(&mut s.vm, r, h, a)
        },
        CallSource::Concat => pending_concat_step(&mut s.vm, r),
        CallSource::Close(count) => {
            let method = if let Some((level, _)) = r.closing {
                let n = s.slots.registers.len();
                if n > 0 && s.slots.registers[n - 1] >= level {
                    let target = s.slots.values[n - 1];
                    match s.vm.metamethod(&target, "__close") {
                        Some(f) => Some(f),
                        None if s.vm.metamethod(&Value::Nil, "__call").is_some() => Some(Value::Nil),
                        None => None,
                    }
                } else { None }
            } else { None };
            assert(method == live_close_method(before));
            normal_close_step(r, &mut s.slots, method, vec![Value::Nil; count])
        },
    };
    assert(s.frames@.drop_last() =~= before.frames.drop_last());
    step
}

struct DispatchOutcome {
    end: LiveEnd, unused: Option<GuestScript>, downstream: Option<DispatchRefusal>, guest: Ghost<Option<GuestTrace>>,
}

spec fn dispatched_live(initial: LiveView, after: LiveView, id: CallId, offer: GuestOffer, r: DispatchOutcome) -> bool {
    match offer.budget.refusal {
        Some((why, fault)) => r.unused == Some(offer.reply) && r.guest@ is None
            && r.downstream == Some(why) && live_fault(initial, after, offer.budget.recovery, fault, r.end),
        None => r.unused is None && r.guest@ is Some && r.downstream is None
            && guest_run(initial, after, id, None, offer.reply, offer.budget.recovery, (r.end, Ghost(r.guest@->0))),
    }
}

fn dispatch_live_offer(s: &mut Live, id: Ghost<CallId>, offer: GuestOffer) -> (out: DispatchOutcome)
    ensures dispatched_live(view(*old(s)), view(*final(s)), id@, offer, out),
{
    if let Some((why, fault)) = offer.budget.refusal {
        let end = route_live_fault(s, offer.budget.recovery, fault);
        DispatchOutcome { end, unused: Some(offer.reply), downstream: Some(why), guest: Ghost(None) }
    } else {
        let (end, trace) = drive_live_guest(s, id, Ghost(None), offer.reply, offer.budget.recovery);
        DispatchOutcome { end, unused: None, downstream: None, guest: Ghost(Some(trace@)) }
    }
}

#[verifier::spinoff_prover]
fn selected_call_resume(s: &mut Live, src: CallSource, offer: GuestOffer) -> (run: LiveRun)
    requires source_ready(view(*old(s)), src),
    ensures live_call(view(*old(s)), view(*final(s)), src, offer, run),
{
    let step = selected_live_step(s, src);
    let ghost saved = step;
    let (mut depth, mut charged) = (offer.budget.depth, offer.budget.charged);
    let action = follow_result(step, &mut depth, offer.budget.pending, &mut charged);
    let ghost a = LiveAdmission { selected: view(*s), step: saved, depth, charged };
    let fault = match &action {
        Some(Follow::Enter(ByteExit::TailCall(f, args), label)) => {
            let d = dispatch_live_offer(s, Ghost(call_id(*f, *args, *label, a)), offer);
            return LiveRun { action, end: d.end, unused: d.unused, downstream: d.downstream,
                trace: Ghost(LiveTrace { admission: a, guest: d.guest@ }) };
        },
        Some(Follow::Raise(e)) => Some(*e),
        Some(Follow::Overflow(..)) => Some(offer.budget.overflow),
        Some(Follow::InvalidCharge) => Some(offer.budget.invalid_charge),
        _ => None,
    };
    let end = if let Some(error) = fault { route_live_fault(s, offer.budget.recovery, error) }
        else { LiveEnd::Local };
    LiveRun { action, end, unused: Some(offer.reply), downstream: None, trace: Ghost(LiveTrace { admission: a, guest: None }) }
}

}
