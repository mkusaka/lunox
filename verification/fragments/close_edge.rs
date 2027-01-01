//! The source observation at a closing edge. Targets name registrations;
//! callback execution and its effects are supplied by the closing premise.
use vstd::prelude::*;

verus! {

pub(crate) struct CloseAnswer<V> {
    pub(crate) slots: Seq<usize>,
    pub(crate) targets: Seq<V>,
    pub(crate) error: Option<V>,
}

pub(crate) enum CloseEvent<V> { Closed(CloseAnswer<V>) }

pub(crate) open spec fn cut_at(regs: Seq<usize>, level: usize, n: int) -> bool {
    &&& 0 <= n <= regs.len()
    &&& forall |i: int| 0 <= i < n ==> #[trigger] regs[i] < level
    &&& forall |i: int| n <= i < regs.len() ==> #[trigger] regs[i] >= level
}

pub(crate) open spec fn newest_first<T>(items: Seq<T>) -> Seq<T> {
    Seq::new(items.len(), |i: int| items[items.len() - 1 - i])
}

// An ordinary error consumes the remaining registrations in this frame
// during unwinding. Anything outside this frame belongs to its caller.
pub(crate) open spec fn leave<V>(regs: Seq<usize>, targets: Seq<V>, level: usize, reply: CloseAnswer<V>)
    -> Option<CloseEvent<V>>
{
    if regs.len() != targets.len() { None }
    else if reply.error.is_some() {
        if regs.len() > 0 && regs.last() >= level
            && reply.slots == newest_first(regs) && reply.targets == newest_first(targets) {
            Some(CloseEvent::Closed(reply))
        } else { None }
    } else if exists |n: int| #[trigger] cut_at(regs, level, n) {
        let n = choose |n: int| #[trigger] cut_at(regs, level, n);
        if reply.slots == newest_first(regs.skip(n)) && reply.targets == newest_first(targets.skip(n)) {
            Some(CloseEvent::Closed(reply))
        } else { None }
    } else { None }
}

pub(crate) proof fn unique_cut(regs: Seq<usize>, level: usize, a: int, b: int)
    requires cut_at(regs, level, a), cut_at(regs, level, b),
    ensures a == b,
{
    if a != b {
        let i = if a < b { a } else { b };
        let j = if a < b { b } else { a };
        assert(cut_at(regs, level, i) && cut_at(regs, level, j));
        assert(0 <= i < j <= regs.len());
        assert(regs[i] >= level);
        assert(regs[i] < level);
    }
}

// A return selects its window before leaving, but reads it after the last
// callback. Neither a partial drain nor a failing callback returns a list.
pub(crate) open spec fn returned<V>(event: CloseEvent<V>, live: Seq<V>, start: int, count: int)
    -> Option<Seq<V>>
{
    let CloseEvent::Closed(answer) = event;
    if answer.error.is_none() && 0 <= start <= start + count <= live.len() {
        Some(live.subrange(start, start + count))
    } else { None }
}

// A drain establishes the boundary at the end, not by searching for it
// before calling handlers. Both the normal and error drains use this step.
pub(crate) proof fn closed_request<V>(regs: Seq<usize>, targets: Seq<V>, level: usize, left: int,
                                     calls: Seq<V>, error: Option<V>) -> (reply: CloseAnswer<V>)
    requires regs.len() == targets.len(), 0 <= left <= regs.len(),
        error.is_none() ==> cut_at(regs, level, left),
        error.is_some() ==> left == 0 && regs.len() > 0 && regs.last() >= level,
        calls.len() + left == targets.len(),
        forall |i: int| 0 <= i < calls.len() ==> #[trigger] calls[i] == targets[targets.len() - 1 - i],
    ensures reply.targets == calls && reply.error == error,
        reply.slots == newest_first(regs.skip(left)),
        leave(regs, targets, level, reply) == Some(CloseEvent::Closed(reply)),
{
    assert(calls =~= newest_first(targets.skip(left)));
    let reply = CloseAnswer { slots: newest_first(regs.skip(left)), targets: calls, error };
    if error.is_none() {
        assert(cut_at(regs, level, left));
        let cut = choose |n: int| #[trigger] cut_at(regs, level, n);
        unique_cut(regs, level, cut, left);
    } else {
        assert(regs.skip(left) =~= regs && targets.skip(left) =~= targets);
    }
    reply
}

} // verus!
