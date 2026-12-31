//! What a coroutine does eventually. Each result names the assumptions that
//! it needs. Two counterexamples show that they cannot be dropped.
use super::machine::*;
use super::temporal::*;
use vstd::prelude::*;

verus! {
// A state together with the event that happens in it.
pub(crate) struct Moment { pub(crate) m:Machine, pub(crate) e:Event }

type Trace=Behavior<Moment>;

spec fn history(t:Trace) -> bool {
    &&& sound(t(0).m)
    &&& forall |i:nat| (#[trigger] t(i+1)).m==advance(t(i).m,t(i).e)
}

spec fn enabled(s:Moment) -> bool { step(s.m,s.e).is_some() }

// The VM must act in these phases, or the host while suspended.
spec fn waiting(s:Moment) -> bool {
    s.m.phase is Raising || s.m.phase is Resetting || s.m.phase is Suspended
}

// The VM keeps unwinding. The host keeps resuming, or closes the thread.
spec fn scheduled(t:Trace) -> bool { weakly_fair(t,is_waiting(),is_enabled()) }

spec fn is_waiting() -> spec_fn(Moment)->bool { |s:Moment| waiting(s) }
spec fn is_enabled() -> spec_fn(Moment)->bool { |s:Moment| enabled(s) }

proof fn next_state(t:Trace,i:nat)
    requires history(t),
    ensures t(i+1).m==advance(t(i).m,t(i).e),
{}

proof fn sound_at(t:Trace,i:nat)
    requires history(t),
    ensures sound(t(i).m),
    decreases i,
{
    if i>0 {
        sound_at(t,(i-1) as nat);
        next_state(t,(i-1) as nat);
        preserved(t((i-1) as nat).m,t((i-1) as nat).e);
    }
}

// The state holds still until the first event that can happen.
proof fn still(t:Trace,i:nat,j:nat)
    requires history(t),i<=j,forall |k:nat| i<=k<j ==> !enabled(#[trigger] t(k)),
    ensures t(j).m==t(i).m,
    decreases j-i,
{
    if i<j {
        still(t,i,(j-1) as nat);
        next_state(t,(j-1) as nat);
        assert(!enabled(t((j-1) as nat)));
    }
}

proof fn first_enabled(t:Trace,i:nat,j:nat) -> (k:nat)
    requires history(t),i<=j,enabled(t(j)),
    ensures i<=k<=j,enabled(t(k)),t(k).m==t(i).m,
    decreases j-i,
{
    if enabled(t(i)) {i} else {
        next_state(t,i);
        let k=first_enabled(t,i+1,j);
        assert(t(i+1).m==t(i).m);
        k
    }
}

proof fn acts_next(t:Trace,i:nat) -> (k:nat)
    requires history(t),scheduled(t),waiting(t(i)),
    ensures k>=i,enabled(t(k)),t(k).m==t(i).m,
{
    let on=is_waiting();
    let taken=is_enabled();
    if !eventually(t,i,taken) {
        assert forall |j:nat| j>=i implies on(#[trigger] t(j)) by {
            assert forall |k:nat| i<=k<j implies !enabled(#[trigger] t(k)) by {
                assert(!taken(t(k)));
            }
            still(t,i,j);
        }
        assert(always(t,i,on));
    }
    let j=choose |j:nat| j>=i && taken(#[trigger] t(j));
    first_enabled(t,i,j)
}

// Reset.

spec fn weight(s:Seq<Act>) -> nat { 2*ids(s).len()+s.len() }

spec fn starts_more(s:Moment) -> bool {
    s.e matches Event::CloseNow(Report::ClosedSelf(k)) && k>0
}

spec fn dead(s:Moment) -> bool { s.m.phase is Dead }

proof fn reset_shrinks(m:Machine,e:Event)
    requires m.phase is Resetting,step(m,e).is_some(),!starts_more(Moment{m,e}),
    ensures ({
        let next=advance(m,e);
        next.phase is Dead || next.phase is Resetting && weight(next.stack)<weight(m.stack)
    }),
{
    let next=advance(m,e);
    if m.stack.len()>0 {ids_pop(m.stack);}
    if let Event::CloseNow(report)=e {
        let cut=close_top(m,m.phase->Resetting_0).stack;
        ids_push(m.stack.drop_last(),Act::Frame(top(m).drop_last()));
        if let Report::ClosedSelf(k)=report {
            ids_push(cut,Act::Frame(fresh(m.next,k)));
        }
    }
}

proof fn reset_finishes(t:Trace,i:nat)
    requires
        history(t),scheduled(t),t(i).m.phase is Resetting,
        forall |j:nat| j>=i ==> !starts_more(#[trigger] t(j)),
    ensures eventually(t,i,|s:Moment| dead(s)),
    decreases weight(t(i).m.stack),
{
    let q=|s:Moment| dead(s);
    let k=acts_next(t,i);
    next_state(t,k);
    reset_shrinks(t(k).m,t(k).e);
    if t(k+1).m.phase is Dead {
        assert(q(t(k+1)));
    } else {
        reset_finishes(t,k+1);
        let j=choose |j:nat| j>=k+1 && q(#[trigger] t(j));
        assert(j>=i && q(t(j)));
    }
}

proof fn resets_until(t:Trace,i:nat,j:nat)
    requires history(t),t(i).m.phase is Resetting,i<=j,
    ensures t(j).m.phase is Resetting || exists |k:nat| i<=k<=j && dead(#[trigger] t(k)),
    decreases j-i,
{
    if i<j {
        resets_until(t,i,(j-1) as nat);
        next_state(t,(j-1) as nat);
        let last=t((j-1) as nat);
        if last.m.phase is Resetting && !(t(j).m.phase is Resetting) {
            assert(dead(t(j)));
        }
    }
}

// Closing or resetting ends, if every close method ends and from some
// point on none closes its own thread with new registrations pending.
proof fn reset_terminates(t:Trace,settled:nat)
    requires
        history(t),scheduled(t),
        forall |j:nat| j>=settled ==> !starts_more(#[trigger] t(j)),
    ensures leads_to(t,|s:Moment| s.m.phase is Resetting,|s:Moment| dead(s)),
{
    let p=|s:Moment| s.m.phase is Resetting;
    let q=|s:Moment| dead(s);
    assert forall |i:nat| p(#[trigger] t(i)) implies eventually(t,i,q) by {
        let from=if i>=settled {i} else {settled};
        resets_until(t,i,from);
        if t(from).m.phase is Resetting {
            reset_finishes(t,from);
            let j=choose |j:nat| j>=from && q(#[trigger] t(j));
            assert(j>=i && q(t(j)));
        } else {
            let k=choose |k:nat| i<=k<=from && dead(#[trigger] t(k));
            assert(q(t(k)));
        }
    }
}

// Error unwinding. A call to a close method starts at time i, above n
// frames. It is over when it returned, failed with its own frames gone,
// or lost its thread to a reset or a drop.

spec fn lost(s:Moment) -> bool {
    s.m.phase is Resetting || s.m.phase is Dead || s.m.phase is Dropped
}

spec fn calls(t:Trace,i:nat) -> bool {
    &&& t(i).m.phase is Raising
    &&& t(i).e is Unwind
    &&& t(i+1).m.phase is Running
    &&& t(i+1).m.stack.len()==t(i).m.stack.len()+1
}

spec fn over(t:Trace,i:nat,j:nat) -> bool {
    let called=t(i+1).m.stack;
    let now=t(j).m.stack;
    let n=t(i).m.stack.len() as int;
    ||| lost(t(j))
    ||| t(j).m.phase is Raising && (now==called || now==called.take(n))
}

spec fn pending_call(t:Trace,i:nat,j:nat) -> bool {
    j>i && forall |k:nat| i<k<=j ==> !#[trigger] over(t,i,k)
}

// A callback returns, errors or yields.
spec fn callbacks_stop(t:Trace) -> bool {
    forall |i:nat,j:nat| calls(t,i) && #[trigger] pending_call(t,i,j) ==>
        exists |k:nat| k>=j && (#[trigger] t(k).m.phase is Suspended || over(t,i,k))
}

// It yields finitely many times. bound(i) is past its last yield.
spec fn yields_end(t:Trace,bound:spec_fn(nat)->nat) -> bool {
    forall |i:nat,j:nat| calls(t,i) && #[trigger] pending_call(t,i,j) && j>=bound(i) ==>
        !(t(j).e is Yield)
}

proof fn no_more_yields(t:Trace,bound:spec_fn(nat)->nat,i:nat,j:nat,k:nat)
    requires
        history(t),yields_end(t,bound),calls(t,i),
        i<j<=k,j>=bound(i),pending_call(t,i,k),!(t(j).m.phase is Suspended),
    ensures !(t(k).m.phase is Suspended),
    decreases k-j,
{
    if j<k {
        let last=(k-1) as nat;
        assert(pending_call(t,i,last));
        no_more_yields(t,bound,i,j,last);
        next_state(t,last);
    }
}

proof fn call_ends(t:Trace,bound:spec_fn(nat)->nat,i:nat) -> (j:nat)
    requires history(t),scheduled(t),callbacks_stop(t),yields_end(t,bound),calls(t,i),
    ensures j>i,over(t,i,j),
{
    if exists |j:nat| j>i && #[trigger] over(t,i,j) {
        choose |j:nat| j>i && #[trigger] over(t,i,j)
    } else {
        let from=if bound(i)>i {bound(i)} else {i+1};
        // Leave a suspension, if there is one. The host acts by fairness.
        let awake=if t(from).m.phase is Suspended {
            let k=acts_next(t,from);
            next_state(t,k);
            assert(!over(t,i,k+1));
            k+1
        } else {from};
        assert(!(t(awake).m.phase is Suspended));
        assert(pending_call(t,i,awake));
        let k=choose |k:nat| k>=awake && (#[trigger] t(k).m.phase is Suspended || over(t,i,k));
        assert(!over(t,i,k));
        assert(pending_call(t,i,k));
        no_more_yields(t,bound,i,awake,k);
        assert(false);
        0
    }
}

// Everything above the protection at index at has left. At most the
// frame of pcall itself is there instead.
spec fn closed_down(m:Machine,at:int,later:Machine) -> bool {
    ||| lost(Moment{m:later,e:Event::Drop})
    ||| later.phase is Running && later.stack.len()<=at+1 && later.stack.len()>=at
        && later.stack.take(at)==m.stack.take(at)
        && ids(later.stack)==ids(m.stack.take(at))
}

proof fn region_closes(t:Trace,bound:spec_fn(nat)->nat,i:nat) -> (j:nat)
    requires
        history(t),scheduled(t),callbacks_stop(t),yields_end(t,bound),
        t(i).m.phase is Raising,catcher(t(i).m.stack)>=0,
    ensures j>i,closed_down(t(i).m,catcher(t(i).m.stack),t(j).m),
    decreases weight(t(i).m.stack),
{
    let m=t(i).m;
    let at=catcher(m.stack);
    let k=acts_next(t,i);
    next_state(t,k);
    let after=t(k+1).m;
    catcher_index(m.stack);
    ids_pop(m.stack);
    let cut=m.stack.drop_last();
    if lost(t(k+1)) || after.phase is Running && m.stack.len()==at+1 {
        if !lost(t(k+1)) {
            assert(cut=~=m.stack.take(at));
            assert(after.stack.take(at)=~=cut);
            ids_push(cut,Act::Quiet);
        }
        k+1
    } else {
        assert(catcher(cut)==at);
        let frame=cut.push(Act::Frame(top(m).drop_last()));
        assert(frame.drop_last()=~=cut);
        assert(catcher(frame)==at);
        ids_push(cut,Act::Frame(top(m).drop_last()));
        assert(frame.take(at)=~=m.stack.take(at));
        assert(cut.take(at)=~=m.stack.take(at));
        if after.phase is Raising {
            // A frame left, or its list closed one resource in place.
            assert(after.stack==cut || after.stack==frame);
            region_closes(t,bound,k+1)
        } else {
            // t(k) called a close method.
            let error=m.phase->Raising_0;
            let called=frame.push(Act::Closing(error));
            assert(after.stack==called);
            assert(called.drop_last()=~=frame);
            assert(catcher(called)==at);
            assert(called.take(frame.len() as int)=~=frame);
            assert(called.take(at)=~=m.stack.take(at));
            ids_push(frame,Act::Closing(error));
            let j=call_ends(t,bound,k);
            if lost(t(j)) {j} else {region_closes(t,bound,j)}
        }
    }
}

proof fn log_grows(t:Trace,i:nat,j:nat)
    requires history(t),i<=j,
    ensures t(i).m.next<=t(j).m.next,
        forall |id:nat| ran(t(i).m.log,id) ==> #[trigger] ran(t(j).m.log,id),
    decreases j-i,
{
    if i<j {
        let k=(j-1) as nat;
        log_grows(t,i,k);
        next_state(t,k);
        assert forall |id:nat| ran(t(k).m.log,id) implies #[trigger] ran(t(j).m.log,id) by {
            let x=choose |x:int| 0<=x<t(k).m.log.len() && (#[trigger] t(k).m.log[x]).id==id;
            assert(t(j).m.log[x].id==id);
        }
    }
}

// The registrations of the failed region.
spec fn above_catcher(m:Machine,id:nat) -> bool {
    ids(m.stack).contains(id) && !ids(m.stack.take(catcher(m.stack))).contains(id)
}

// When an error has a protection to go to, its close list is eventually
// empty: every resource above the protection has run, unless the thread
// went to a reset or was dropped.
proof fn close_list_empties(t:Trace,bound:spec_fn(nat)->nat,i:nat)
    requires
        history(t),scheduled(t),callbacks_stop(t),yields_end(t,bound),
        t(i).m.phase is Raising,catcher(t(i).m.stack)>=0,
    ensures exists |j:nat| #![trigger t(j)] j>i && (lost(t(j)) || t(j).m.phase is Running
        && (forall |id:nat| #[trigger] above_catcher(t(i).m,id) ==> ran(t(j).m.log,id))),
{
    let j=region_closes(t,bound,i);
    let m=t(i).m;
    let after=t(j).m;
    let at=catcher(m.stack);
    if !lost(t(j)) {
        sound_at(t,i);
        sound_at(t,j);
        log_grows(t,i,j);
        catcher_index(m.stack);
        let kept=m.stack.take(at);
        assert(after.stack.take(at)==kept);
        assert forall |id:nat| #[trigger] above_catcher(m,id) implies ran(after.log,id) by {
            assert(id<m.next);
        }
    }
    assert(t(j)==t(j));
}

// A close method that yields forever satisfies the scheduler and
// callbacks_stop, but its caller's list is never empty.
spec fn blocked(i:nat) -> Moment {
    let regs=seq![0nat,1nat];
    let base=seq![Act::Protected(true)];
    let failing=Machine{phase:Phase::Raising(7),stack:base.push(Act::Frame(regs)),next:2,
        log:Seq::empty(),yields:0,ends:Seq::empty()};
    let k=(i-1) as nat;
    let called=Machine{phase:Phase::Running,
        stack:base.push(Act::Frame(regs.drop_last())).push(Act::Closing(7)),
        log:seq![Closed{id:1,error:Some(7),next:2}],
        yields:k/2,ends:Seq::new(k/2,|j:int| End::Resumed),..failing};
    if i==0 {Moment{m:failing,e:Event::Unwind}}
    else if k%2==0 {Moment{m:called,e:Event::Yield}}
    else {Moment{m:Machine{phase:Phase::Suspended,yields:k/2+1,..called},e:Event::Resume}}
}

proof fn endless_yields_block()
    ensures
        history(|i:nat| blocked(i)),scheduled(|i:nat| blocked(i)),callbacks_stop(|i:nat| blocked(i)),
        forall |i:nat| ids(#[trigger] blocked(i).m.stack).contains(0),
{
    let t=|i:nat| blocked(i);
    let regs=seq![0nat,1nat];
    let base=seq![Act::Protected(true)];
    let frame=base.push(Act::Frame(regs));
    let left=base.push(Act::Frame(regs.drop_last()));
    ids_push(Seq::empty(),Act::Protected(true));
    assert(Seq::<Act>::empty().push(Act::Protected(true))=~=base);
    ids_push(base,Act::Frame(regs));
    ids_push(base,Act::Frame(regs.drop_last()));
    ids_push(left,Act::Closing(7));
    assert(ids(frame)=~=regs);
    assert(ids(left)=~=seq![0nat]);
    assert forall |i:nat| ids(#[trigger] blocked(i).m.stack).contains(0) by {
        assert(ids(blocked(i).m.stack)[0]==0);
    }
    assert(sound(blocked(0).m));
    assert(frame.drop_last()=~=base);
    assert(catcher(base)==0);
    assert(catcher(frame)==0);
    assert forall |i:nat| (#[trigger] t(i+1)).m==advance(t(i).m,t(i).e) by {
        if i==0 {
            assert(t(1).m.log=~=t(0).m.log.push(Closed{id:1,error:Some(7),next:2}));
            assert(t(1).m.ends=~=t(0).m.ends);
        } else {
            let k=(i-1) as nat;
            if k%2==1 {
                assert((k+1)/2==k/2+1);
                assert(t(i+1).m.ends=~=t(i).m.ends.push(End::Resumed));
            } else {
                assert((k+1)/2==k/2);
            }
        }
    }
    assert forall |i:nat| enabled(#[trigger] t(i)) by {}
    let taken=is_enabled();
    assert forall |i:nat| #[trigger] eventually(t,i,taken) by {
        assert(taken(t(i)));
    }
    assert forall |i:nat,j:nat| calls(t,i) && #[trigger] pending_call(t,i,j) implies
        exists |k:nat| k>=j && (#[trigger] t(k).m.phase is Suspended || over(t,i,k)) by {
        let k=if j%2==0 {j} else {j+1};
        assert(k>0 && (k-1)%2==1);
        assert(t(k).m.phase is Suspended);
    }
}

// A close method that closes its own thread with a new resource pending
// each time returns to the scheduler every time, but the reset never ends.
spec fn renewed(i:nat) -> Moment {
    let pending=seq![Act::Frame(seq![i])];
    Moment{
        m:Machine{phase:Phase::Resetting(None),stack:Seq::new(i,|j:int| Act::Frame(Seq::empty()))+pending,
            next:i+1,log:Seq::new(i,|j:int| Closed{id:j as nat,error:None,next:(j+1) as nat}),
            yields:0,ends:Seq::empty()},
        e:Event::CloseNow(Report::ClosedSelf(1)),
    }
}

proof fn endless_self_closes()
    ensures
        history(|i:nat| renewed(i)),scheduled(|i:nat| renewed(i)),
        forall |i:nat| !dead(#[trigger] renewed(i)),
{
    let t=|i:nat| renewed(i);
    assert forall |i:nat| (#[trigger] renewed(i+1)).m==advance(renewed(i).m,renewed(i).e) by {
        let m=renewed(i).m;
        let next=renewed(i+1).m;
        assert(m.stack.last()==Act::Frame(seq![i]));
        assert(seq![i].drop_last()=~=Seq::<nat>::empty());
        assert(fresh(i+1,1)=~=seq![i+1]);
        assert(next.stack=~=m.stack.drop_last().push(Act::Frame(Seq::empty())).push(Act::Frame(seq![i+1])));
        assert(next.log=~=m.log.push(Closed{id:i,error:None,next:i+1}));
    }
    assert forall |i:nat| enabled(#[trigger] renewed(i)) && !dead(renewed(i)) by {
        assert(renewed(i).m.stack.last()==Act::Frame(seq![i]));
    }
    let first=renewed(0).m;
    ids_push(Seq::empty(),Act::Frame(seq![0nat]));
    assert(first.stack=~=Seq::empty().push(Act::Frame(seq![0nat])));
    assert(ids(first.stack)=~=seq![0nat]);
    assert(sound(t(0).m));
    assert forall |i:nat| (#[trigger] t(i+1)).m==advance(t(i).m,t(i).e) by {
        assert(renewed(i+1).m==advance(renewed(i).m,renewed(i).e));
    }
    let taken=is_enabled();
    assert forall |i:nat| #[trigger] eventually(t,i,taken) by {
        assert(enabled(renewed(i)));
        assert(taken(t(i)));
    }
}
}
