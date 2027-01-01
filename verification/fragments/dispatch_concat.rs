verus! {

struct ConcatAnswer {
    run: Result<Option<(usize, Value)>>,
    primitive: Result<Value>,
    miss: Result<Value>,
    callee: CalleeReply,
}

spec fn next_reduction(out: CallRun) -> bool {
    out.0 is None || out.1 matches CallEffect::Finished(CompletedCall::Accepted)
        || out.1 matches CallEffect::Yielded(_, Some(CompletedCall::Accepted), _)
}

fn can_reduce_next(out: &CallRun) -> (yes: bool)
    ensures yes == next_reduction(*out),
{
    out.0.is_none() || matches!(&out.1, CallEffect::Finished(CompletedCall::Accepted)
        | CallEffect::Yielded(_, Some(CompletedCall::Accepted), _))
}

spec fn concat_window_live(r: Frame) -> bool {
    r.concat matches Some((start, end)) && start + 2 <= end <= 511 && end <= r.regs.len()
}

spec fn run_in_window(run: Result<Option<(usize, Value)>>, start: usize, end: usize) -> bool {
    run matches Ok(Some((first, _))) ==> start <= first < end - 1
}

fn valid_concat_run(run: Result<Option<(usize, Value)>>, start: usize, end: usize) -> (yes: bool)
    requires start + 2 <= end,
    ensures yes == run_in_window(run, start, end),
{
    match run { Ok(Some((first, _))) => start <= first && first < end - 1, _ => true }
}

struct Reduction {
    before: Seq<Frame>, after: Seq<Frame>, vm: Lua, next_vm: Lua, out: CallRun,
}

spec fn concat_answers(vm: Lua, answer: ConcatAnswer) -> Lua {
    Lua { run: answer.run, made: answer.primitive, miss: answer.miss, ..vm }
}

#[verifier::opaque]
spec fn reduction_effect(s: Reduction, answer: ConcatAnswer, depth: usize, pending: usize) -> bool {
    let (start, end) = s.before.last().concat->0;
    &&& s.before.len() == 1 && concat_window_live(s.before.last())
    &&& s.vm.run == answer.run && s.vm.made == answer.primitive && s.vm.miss == answer.miss
    &&& pending_concat(s.vm, s.before.last())
    &&& pending_concat_post(s.vm, s.next_vm, s.before.last(), s.out.2@.parked.last(), s.out.2@.step)
    &&& call_run(s.before, s.after, depth, pending, false, answer.callee, false, s.out)
    &&& next_reduction(s.out) ==> {
        let a = s.after.last();
        &&& s.after.len() == 1 && a.regs.len() == s.before.last().regs.len()
        &&& a.concat matches Some((left, right)) ==> left == start && start + 2 <= right < end
    }
}

#[verifier::spinoff_prover]
fn reduce_pair(vm: &mut Lua, frames: &mut Vec<Frame>, answer: ConcatAnswer, depth: usize, pending: usize)
    -> (out: CallRun)
    requires old(frames).len() == 1, concat_window_live(old(frames)@.last()),
        run_in_window(answer.run, (old(frames)@.last().concat->0).0, (old(frames)@.last().concat->0).1),
    ensures reduction_effect(Reduction { before: old(frames)@, after: final(frames)@,
        vm: concat_answers(*old(vm), answer), next_vm: *final(vm), out },
        answer, depth, pending),
{
    reveal(reduction_effect);
    vm.run = answer.run;
    vm.made = answer.primitive;
    vm.miss = answer.miss;
    let ghost before = frames@;
    let ghost oracle = *vm;
    let out = concat_call_outcome(vm, frames, depth, pending, false, answer.callee, false);
    proof {
        if next_reduction(out) {
            let r0 = before.last();
            let r = out.2@.parked.last();
            let (start, end) = r0.concat->0;
            assert(r.regs.len() == r0.regs.len());
            assert(r.concat matches Some((left, right)) ==> left == start && start + 2 <= right < end);
            assert(frames@.len() == 1 && frames@.last().concat == r.concat && frames@.last().regs.len() == r.regs.len());
        }
    }
    out
}

enum ConcatStop {
    Value(Value),
    NeedAnswer,
    BadRun,
    Interrupted,
}

// Every consumed answer has a checked edge, including a failing one. The
// unconsumed input prefix remains with the caller, including on suspension.
spec fn concat_history(initial: Seq<Frame>, rest: Seq<Frame>, answers: Seq<ConcatAnswer>, left: Seq<ConcatAnswer>,
                       h: Seq<Reduction>, vm0: Lua, vm: Lua, depth: usize, pending: usize) -> bool {
    &&& left.len() + h.len() == answers.len() && left == answers.take(left.len() as int)
    &&& if h.len() == 0 { rest == initial && vm == vm0 } else { rest == h.last().after && vm == h.last().next_vm }
    &&& forall |k: int| 0 <= k < h.len() ==> {
        let edge = #[trigger] h[k];
        let answer = answers[answers.len() - k - 1];
        &&& edge.before == if k == 0 { initial } else { h[k - 1].after }
        &&& edge.vm == concat_answers(if k == 0 { vm0 } else { h[k - 1].next_vm }, answer)
        &&& reduction_effect(edge, answer, depth, pending)
        &&& k + 1 < h.len() ==> next_reduction(edge.out)
    }
}

#[verifier::spinoff_prover]
proof fn append_reduction(initial: Seq<Frame>, offered: Seq<ConcatAnswer>, left: Seq<ConcatAnswer>,
                          h: Seq<Reduction>, edge: Reduction, vm0: Lua, prev: Lua, depth: usize, pending: usize)
    requires concat_history(initial, edge.before, offered, left, h, vm0, prev, depth, pending),
        h.len() > 0 ==> next_reduction(h.last().out), left.len() > 0,
        edge.vm == concat_answers(prev, left.last()), reduction_effect(edge, left.last(), depth, pending),
    ensures concat_history(initial, edge.after, offered, left.drop_last(), h.push(edge), vm0, edge.next_vm, depth, pending),
{
    let next = h.push(edge);
    assert(left.drop_last() =~= offered.take(left.len() - 1));
    assert(offered[left.len() - 1] == left.last());
    assert forall |k: int| 0 <= k < next.len() implies {
        let e = #[trigger] next[k];
        let answer = offered[offered.len() - k - 1];
        &&& e.before == if k == 0 { initial } else { next[k - 1].after }
        &&& e.vm == concat_answers(if k == 0 { vm0 } else { next[k - 1].next_vm }, answer)
        &&& reduction_effect(e, answer, depth, pending)
        &&& k + 1 < next.len() ==> next_reduction(e.out)
    } by {
        if k < h.len() {
            assert(next[k] == h[k]);
            if k > 0 { assert(next[k - 1] == h[k - 1]); }
        } else {
            assert(k == h.len() && next[k] == edge);
            if k > 0 { assert(next[k - 1] == h.last()); }
        }
    }
}

type ConcatRun = (ConcatStop, Ghost<Seq<Reduction>>);

spec fn concat_run_post(initial: Seq<Frame>, after: Seq<Frame>, offered: Seq<ConcatAnswer>, left: Seq<ConcatAnswer>,
                        before_vm: Lua, after_vm: Lua, depth: usize, pending: usize, out: ConcatRun) -> bool {
    &&& concat_history(initial, after, offered, left, out.1@, before_vm, after_vm, depth, pending)
    &&& if out.1@.len() > 0 && !next_reduction(out.1@.last().out) {
        out.0 is Interrupted
    } else {
        &&& after.len() == 1
        &&& match after.last().concat {
            None => {
                let start = (initial.last().concat->0).0;
                start < after.last().regs.len() && out.0 == ConcatStop::Value(after.last().regs@[start as int])
            },
            Some((start, end)) => concat_window_live(after.last()) && start == (initial.last().concat->0).0
                && if left.len() == 0 { out.0 is NeedAnswer }
                   else { out.0 is BadRun && !run_in_window(left.last().run, start, end) },
        }
    }
}

#[verifier::spinoff_prover]
fn reduce_concat(vm: &mut Lua, frames: &mut Vec<Frame>, answers: &mut Vec<ConcatAnswer>, depth: usize, pending: usize)
    -> (out: ConcatRun)
    requires old(frames).len() == 1, concat_window_live(old(frames)@.last()),
    ensures concat_run_post(old(frames)@, final(frames)@, old(answers)@, final(answers)@,
        *old(vm), *final(vm), depth, pending, out),
{
    let Some((start, _)) = frames.last().unwrap().concat else { unreachable!() };
    let ghost initial = frames@;
    let ghost offered = answers@;
    let ghost entry_vm = *vm;
    let mut h: Ghost<Seq<Reduction>> = Ghost(Seq::empty());
    assert(offered.take(offered.len() as int) =~= offered);
    loop
        invariant initial == old(frames)@, offered == old(answers)@, entry_vm == *old(vm),
            concat_history(initial, frames@, offered, answers@, h@, entry_vm, *vm, depth, pending),
            h@.len() > 0 ==> next_reduction(h@.last().out),
            frames.len() == 1, frames@.last().regs.len() == initial.last().regs.len(),
            start == (initial.last().concat->0).0, start < frames@.last().regs.len(),
            frames@.last().concat is Some ==> concat_window_live(frames@.last()) && (frames@.last().concat->0).0 == start,
        decreases answers.len(),
    {
        let r = frames.last().unwrap();
        let Some((left, end)) = r.concat else { return (ConcatStop::Value(r.regs[start]), h); };
        let Some(next) = answers.last() else { return (ConcatStop::NeedAnswer, h); };
        if !valid_concat_run(next.run, left, end) { return (ConcatStop::BadRun, h); }
        let ghost before = frames@;
        let ghost was = answers@;
        let ghost vm0 = *vm;
        let answer = answers.pop().unwrap();
        let ghost supplied = answer;
        let step = reduce_pair(vm, frames, answer, depth, pending);
        let ghost edge = Reduction { before, after: frames@, vm: concat_answers(vm0, supplied), next_vm: *vm, out: step };
        proof { append_reduction(initial, offered, was, h@, edge, entry_vm, vm0, depth, pending); }
        h = Ghost(h@.push(edge));
        assert(h@.last() == edge);
        if !can_reduce_next(&step) {
            assert(!next_reduction(h@.last().out));
            return (ConcatStop::Interrupted, h);
        }
        reveal(reduction_effect);
    }
}

// Compose the fetched CONCAT with its own installed window and every
// subsequent reduction. No call outcome or window comes from another frame.
#[verifier::spinoff_prover]
fn register_concat_outcome(vm: &mut Lua, frames: &mut Vec<Frame>, answers: &mut Vec<ConcatAnswer>,
                           depth: usize, pending: usize) -> (out: (ConcatRun, Ghost<Seq<Frame>>))
    requires old(frames).len() == 1, inv(old(frames)@.last()),
        ({
            let r = old(frames)@.last();
            let (tag, i) = r.code@[r.pc as int];
            r.pc < r.code.len() && tag == Opcode::Concat && 2 <= i.rb && i.ra + i.rb <= r.regs.len()
        }),
    ensures ({
            let r = old(frames)@.last();
            let (_, i) = r.code@[r.pc as int];
            &&& out.1@.len() == 1
            &&& fetched_post(*old(vm), *old(vm), r, out.1@.last(), r.code@, Ok(None))
            &&& out.1@.last().concat == Some((i.ra, (i.ra + i.rb) as usize))
            &&& concat_run_post(out.1@, final(frames)@, old(answers)@, final(answers)@,
                  *old(vm), *final(vm), depth, pending, out.0)
        }),
{
    let step = register_step(vm, frames.last_mut().unwrap());
    assert(step == Ok(None));
    let ghost origin = old(frames)@.last();
    let ghost ins = origin.code@[origin.pc as int].1;
    let ghost installed = frames@;
    assert(installed.last().concat == Some((ins.ra, (ins.ra + ins.rb) as usize)));
    (reduce_concat(vm, frames, answers, depth, pending), Ghost(installed))
}

}
