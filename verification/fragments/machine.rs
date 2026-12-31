//! The transition relation of one coroutine. Close registrations are numbered
//! in the order they are made. A callback is an arbitrary report.
use vstd::prelude::*;

verus! {
pub(crate) enum Act {
    // Pairs, Substitution, Forward and Call neither catch nor close.
    Quiet,
    // Lua, Api and Closers, with their pending registrations.
    Frame(Seq<nat>),
    // Whether pcall has a frame of its own that stays after a catch.
    Protected(bool),
    // The error that a running close method was called with.
    Closing(nat),
}

pub(crate) enum Phase {
    New,
    Running,
    Raising(nat),
    Resetting(Option<nat>),
    Suspended,
    Failed(nat),
    Dead,
    // The collector or lua_close dropped the thread.
    Dropped,
}

pub(crate) enum Report {
    Returned,
    Raised(nat),
    // coroutine.close on the running thread. The frames of the callback
    // still own this many registrations.
    ClosedSelf(nat),
}

pub(crate) enum Event {
    Resume,
    Enter(Act),
    Register,
    Close,
    Leave,
    Yield,
    Raise(nat),
    Unwind,
    CloseNow(Report),
    CloseSelf,
    Reset(bool),
    Drop,
}

pub(crate) enum End { Resumed, Discarded }

pub(crate) struct Closed {
    pub(crate) id:nat,
    pub(crate) error:Option<nat>,
    // Registrations made before this call.
    pub(crate) next:nat,
}

pub(crate) struct Machine {
    pub(crate) phase:Phase,
    pub(crate) stack:Seq<Act>,
    pub(crate) next:nat,
    pub(crate) log:Seq<Closed>,
    pub(crate) yields:nat,
    pub(crate) ends:Seq<End>,
}

pub(crate) open spec fn guards(s:Seq<Act>) -> nat
    decreases s.len(),
{
    if s.len()==0 {0}
    else { guards(s.drop_last())+(if s.last() is Protected {1nat} else {0nat}) }
}

// The innermost protection. Its index is s.len() when there is none.
pub(crate) open spec fn catcher(s:Seq<Act>) -> int
    decreases s.len(),
{
    if s.len()==0 {-1}
    else if s.last() is Protected {s.len()-1}
    else {catcher(s.drop_last())}
}

pub(crate) open spec fn ids(s:Seq<Act>) -> Seq<nat>
    decreases s.len(),
{
    if s.len()==0 {Seq::empty()}
    else {
        let rest=ids(s.drop_last());
        if let Act::Frame(regs)=s.last() {rest+regs} else {rest}
    }
}

pub(crate) open spec fn top(m:Machine) -> Seq<nat> {
    if m.stack.len()>0 && m.stack.last() is Frame {m.stack.last()->Frame_0} else {Seq::empty()}
}

pub(crate) open spec fn close_top(m:Machine,error:Option<nat>) -> Machine {
    let regs=top(m);
    Machine {
        stack:m.stack.drop_last().push(Act::Frame(regs.drop_last())),
        log:m.log.push(Closed{id:regs.last(),error,next:m.next}),
        ..m
    }
}

pub(crate) open spec fn fresh(next:nat,n:nat) -> Seq<nat> {
    Seq::new(n,|i:int| (next+i) as nat)
}

pub(crate) open spec fn restart(m:Machine,n:nat) -> Machine {
    Machine {
        phase:Phase::Resetting(None),
        stack:m.stack.push(Act::Frame(fresh(m.next,n))),
        next:m.next+n,
        ..m
    }
}

pub(crate) open spec fn parked(p:Phase) -> bool {
    p is New || p is Suspended || p is Failed || p is Dead
}

// None when the event cannot happen in this state.
pub(crate) open spec fn step(m:Machine,e:Event) -> Option<Machine> {
    let n=m.stack.len();
    let ended=if m.phase is Suspended {m.ends.push(End::Discarded)} else {m.ends};
    match e {
        Event::Resume => if m.phase is New {
            Some(Machine{phase:Phase::Running,..m})
        } else if m.phase is Suspended {
            Some(Machine{phase:Phase::Running,ends:m.ends.push(End::Resumed),..m})
        } else {None},
        Event::Enter(a) => if m.phase is Running
            && (a==Act::Quiet || a is Protected || a==Act::Frame(Seq::empty())) {
            Some(Machine{stack:m.stack.push(a),..m})
        } else {None},
        Event::Register => if m.phase is Running && n>0 && m.stack.last() is Frame {
            Some(Machine{
                stack:m.stack.drop_last().push(Act::Frame(top(m).push(m.next))),
                next:m.next+1,
                ..m
            })
        } else {None},
        // An ordinary scope exit passes no error.
        Event::Close => if m.phase is Running && top(m).len()>0 {
            Some(close_top(m,None))
        } else {None},
        Event::Leave => if !(m.phase is Running) {None}
            else if n==0 {Some(Machine{phase:Phase::Dead,..m})}
            else if top(m).len()>0 {None}
            else if let Act::Closing(error)=m.stack.last() {
                Some(Machine{phase:Phase::Raising(error),stack:m.stack.drop_last(),..m})
            } else {Some(Machine{stack:m.stack.drop_last(),..m})},
        Event::Yield => if m.phase is Running {
            Some(Machine{phase:Phase::Suspended,yields:m.yields+1,..m})
        } else {None},
        Event::Raise(error) => if m.phase is Running {
            Some(Machine{phase:Phase::Raising(error),..m})
        } else {None},
        Event::Unwind => if let Phase::Raising(error)=m.phase {
            let at=catcher(m.stack);
            if at<0 {Some(Machine{phase:Phase::Failed(error),..m})}
            else if n==at+1 {
                let below=m.stack.drop_last();
                let stack=if m.stack.last()->Protected_0 {below.push(Act::Quiet)} else {below};
                Some(Machine{phase:Phase::Running,stack,..m})
            } else if top(m).len()>0 {
                let next=close_top(m,Some(error));
                Some(Machine{phase:Phase::Running,stack:next.stack.push(Act::Closing(error)),..next})
            } else {Some(Machine{stack:m.stack.drop_last(),..m})}
        } else if let Phase::Resetting(_)=m.phase {
            if n==0 {Some(Machine{phase:Phase::Dead,..m})}
            else if top(m).len()==0 {Some(Machine{stack:m.stack.drop_last(),..m})}
            else {None}
        } else {None},
        // A close method that cannot yield, called on a reset or for the
        // list of an API frame.
        Event::CloseNow(report) => if top(m).len()==0 {None}
            else if let Phase::Raising(error)=m.phase {
                if catcher(m.stack)<0 {None} else {
                    let next=close_top(m,Some(error));
                    Some(match report {
                        Report::Returned => next,
                        Report::Raised(e) => Machine{phase:Phase::Raising(e),..next},
                        Report::ClosedSelf(k) => restart(next,k),
                    })
                }
            } else if let Phase::Resetting(error)=m.phase {
                let next=close_top(m,error);
                Some(match report {
                    Report::Returned => next,
                    Report::Raised(e) => Machine{phase:Phase::Resetting(Some(e)),..next},
                    Report::ClosedSelf(k) => restart(next,k),
                })
            } else {None},
        // A message handler runs while the error is still being raised.
        Event::CloseSelf => if m.phase is Running || m.phase is Raising {
            Some(Machine{phase:Phase::Resetting(None),..m})
        } else {None},
        Event::Reset(shutdown) => if !parked(m.phase) {None} else {
            let error=if m.phase is Failed && !shutdown {Some(m.phase->Failed_0)} else {None};
            Some(Machine{phase:Phase::Resetting(error),ends:ended,..m})
        },
        Event::Drop => if parked(m.phase) {
            Some(Machine{phase:Phase::Dropped,stack:Seq::empty(),ends:ended,..m})
        } else {None},
    }
}

pub(crate) open spec fn initial() -> Machine {
    Machine{phase:Phase::New,stack:Seq::empty(),next:0,log:Seq::empty(),yields:0,ends:Seq::empty()}
}

// Events that cannot happen are skipped, so every order is covered.
pub(crate) open spec fn advance(m:Machine,e:Event) -> Machine {
    match step(m,e) {Some(next)=>next,None=>m}
}

pub(crate) open spec fn run(m:Machine,events:Seq<Event>) -> Machine
    decreases events.len(),
{
    if events.len()==0 {m} else {advance(run(m,events.drop_last()),events.last())}
}

pub(crate) open spec fn increasing(s:Seq<nat>) -> bool {
    forall |i:int,j:int| 0<=i<j<s.len() ==> #[trigger] s[i]<#[trigger] s[j]
}

pub(crate) open spec fn below(s:Seq<nat>,n:nat) -> bool {
    forall |i:int| 0<=i<s.len() ==> #[trigger] s[i]<n
}

pub(crate) open spec fn ran(log:Seq<Closed>,id:nat) -> bool {
    exists |i:int| 0<=i<log.len() && (#[trigger] log[i]).id==id
}

pub(crate) open spec fn sound(m:Machine) -> bool {
    let live=ids(m.stack);
    &&& increasing(live) && below(live,m.next)
    // A registration never runs twice.
    &&& forall |i:int,j:int| 0<=i<j<m.log.len() ==> (#[trigger] m.log[i]).id!=(#[trigger] m.log[j]).id
    // Two calls out of registration order mean that the later resource
    // did not exist yet when the earlier one closed.
    &&& forall |i:int,j:int| 0<=i<j<m.log.len()
        && (#[trigger] m.log[i]).id<(#[trigger] m.log[j]).id ==> m.log[i].next<=m.log[j].id
    &&& forall |i:int| 0<=i<m.log.len() ==>
        (#[trigger] m.log[i]).id<m.log[i].next && m.log[i].next<=m.next
    // A pending one has not run. It is older than every call, or newer.
    &&& forall |i:int,j:int| 0<=i<m.log.len() && 0<=j<live.len() ==>
        (#[trigger] live[j])<(#[trigger] m.log[i]).id || m.log[i].next<=live[j]
    // Nothing is lost unless the thread was dropped.
    &&& !(m.phase is Dropped) ==>
        forall |id:nat| #![trigger ran(m.log,id)] id<m.next ==> ran(m.log,id) || live.contains(id)
    &&& m.phase is Dead || m.phase is New || m.phase is Dropped ==> m.stack.len()==0
    // The end of the k-th suspension is ends[k].
    &&& m.ends.len()+(if m.phase is Suspended {1nat} else {0nat})==m.yields
}

pub(crate) proof fn ids_push(s:Seq<Act>,a:Act)
    ensures ids(s.push(a))==if a is Frame {ids(s)+a->Frame_0} else {ids(s)},
{
    assert(s.push(a).drop_last()=~=s);
}

pub(crate) proof fn ids_pop(s:Seq<Act>)
    requires s.len()>0,
    ensures ids(s)==ids(s.drop_last())+(if s.last() is Frame {s.last()->Frame_0} else {Seq::empty()}),
{
    assert(ids(s.drop_last())+Seq::<nat>::empty()=~=ids(s.drop_last()));
}

// The callee of a close method can only be the newest pending one.
proof fn closing(m:Machine,error:Option<nat>)
    requires sound(m),top(m).len()>0,!(m.phase is Dropped),
    ensures
        sound(Machine{phase:Phase::Resetting(None),
            ends:if m.phase is Suspended {m.ends.push(End::Discarded)} else {m.ends},..close_top(m,error)}),
        ids(close_top(m,error).stack)==ids(m.stack).drop_last(),
        ids(m.stack).last()==top(m).last(),
{
    let next=close_top(m,error);
    let live=ids(m.stack);
    let regs=top(m);
    ids_pop(m.stack);
    ids_push(m.stack.drop_last(),Act::Frame(regs.drop_last()));
    assert(ids(next.stack)=~=live.drop_last());
    assert(live.last()==regs.last());
    assert(live[live.len()-1]==regs.last());
    let after=live.drop_last();
    assert forall |id:nat| #![trigger ran(next.log,id)] id<next.next implies
        ran(next.log,id) || after.contains(id) by {
        assert(ran(m.log,id) || live.contains(id));
        if ran(m.log,id) {
            let i=choose |i:int| 0<=i<m.log.len() && (#[trigger] m.log[i]).id==id;
            assert(next.log[i].id==id);
        } else {
            let i=choose |i:int| 0<=i<live.len() && live[i]==id;
            if i<after.len() {assert(after[i]==id);}
            else {assert(next.log[m.log.len() as int].id==id);}
        }
    }
}

// Adding registrations keeps the order and loses none.
proof fn registering(m:Machine,stack:Seq<Act>,n:nat)
    requires sound(m),!(m.phase is Dropped),ids(stack)==ids(m.stack)+fresh(m.next,n),
    ensures sound(Machine{phase:Phase::Resetting(None),stack,next:m.next+n,
        ends:if m.phase is Suspended {m.ends.push(End::Discarded)} else {m.ends},..m}),
{
    let live=ids(m.stack);
    let after=ids(stack);
    assert forall |id:nat| #![trigger ran(m.log,id)] id<m.next+n implies
        ran(m.log,id) || after.contains(id) by {
        if id<m.next {
            if live.contains(id) {
                let i=choose |i:int| 0<=i<live.len() && live[i]==id;
                assert(after[i]==id);
            }
        } else {
            assert(after[live.len()+id-m.next]==id);
        }
    }
}

pub(crate) proof fn preserved(m:Machine,e:Event)
    requires sound(m),
    ensures sound(advance(m,e)),
{
    let next=advance(m,e);
    if step(m,e).is_some() {
        if m.stack.len()>0 {ids_pop(m.stack);}
        match e {
            Event::Enter(a) => {
                ids_push(m.stack,a);
                assert(ids(next.stack)=~=ids(m.stack));
            },
            Event::Register => {
                ids_push(m.stack.drop_last(),Act::Frame(top(m).push(m.next)));
                assert(ids(next.stack)=~=ids(m.stack)+fresh(m.next,1));
                registering(m,next.stack,1);
            },
            Event::Close => {closing(m,None);},
            Event::CloseNow(report) => {
                let error=if let Phase::Raising(e)=m.phase {Some(e)} else {m.phase->Resetting_0};
                closing(m,error);
                if let Report::ClosedSelf(k)=report {
                    let mid=Machine{phase:Phase::Resetting(None),..close_top(m,error)};
                    ids_push(mid.stack,Act::Frame(fresh(mid.next,k)));
                    registering(mid,next.stack,k);
                }
            },
            Event::Unwind => {
                if let Phase::Raising(error)=m.phase {
                    let at=catcher(m.stack);
                    if at>=0 && m.stack.len()==at+1 {
                        catcher_index(m.stack);
                        ids_push(m.stack.drop_last(),Act::Quiet);
                        assert(ids(next.stack)=~=ids(m.stack));
                    } else if at>=0 && top(m).len()>0 {
                        closing(m,Some(error));
                        ids_push(close_top(m,Some(error)).stack,Act::Closing(error));
                    } else {
                        assert(ids(next.stack)=~=ids(m.stack));
                    }
                } else {
                    assert(ids(next.stack)=~=ids(m.stack));
                }
            },
            _ => {assert(ids(next.stack)=~=ids(m.stack) || m.phase is New || e is Drop);},
        }
    }
}

pub(crate) proof fn always_sound(events:Seq<Event>)
    ensures sound(run(initial(),events)),
    decreases events.len(),
{
    if events.len()>0 {
        always_sound(events.drop_last());
        preserved(run(initial(),events.drop_last()),events.last());
    }
}

// The outcome of a finished thread, for every event order.
proof fn finished(events:Seq<Event>)
    ensures ({
        let m=run(initial(),events);
        &&& m.phase is Dead ==> m.log.len()==m.next
            && (forall |id:nat| id<m.next ==> #[trigger] ran(m.log,id))
            && m.ends.len()==m.yields
        &&& m.phase is Dropped ==> m.ends.len()==m.yields
    }),
{
    always_sound(events);
    let m=run(initial(),events);
    if m.phase is Dead {
        assert(ids(m.stack).len()==0);
        assert forall |id:nat| id<m.next implies #[trigger] ran(m.log,id) by {}
        let called=Seq::new(m.log.len(),|i:int| m.log[i].id as int);
        assert(called.no_duplicates());
        called.unique_seq_to_set();
        let all=vstd::set_lib::set_int_range(0,m.next as int);
        vstd::set_lib::lemma_int_range(0,m.next as int);
        assert forall |id:int| called.to_set().contains(id)==#[trigger] all.contains(id) by {
            if all.contains(id) {
                assert(ran(m.log,id as nat));
                let i=choose |i:int| 0<=i<m.log.len() && (#[trigger] m.log[i]).id==id as nat;
                assert(called[i]==id);
            }
        }
        assert(called.to_set()=~=all);
    }
}

// A thread that has finished stays finished and is never entered again.
proof fn dead_stays_dead(m:Machine,events:Seq<Event>)
    requires m.phase is Dead || m.phase is Dropped,sound(m),
    ensures ({
        let after=run(m,events);
        &&& after.phase is Dead || after.phase is Dropped || after.phase is Resetting
        &&& after.stack.len()==0
        &&& after.log==m.log && after.next==m.next
        &&& step(after,Event::Resume).is_none()
    }),
    decreases events.len(),
{
    if events.len()>0 {
        dead_stays_dead(m,events.drop_last());
    }
}

pub(crate) proof fn catcher_index(s:Seq<Act>)
    ensures
        catcher(s)<s.len(),
        (catcher(s)<0)==(guards(s)==0),
        catcher(s)>=0 ==> s[catcher(s)] is Protected,
        forall |i:int| 0<=i<s.len() && i>catcher(s) ==> !((#[trigger] s[i]) is Protected),
    decreases s.len(),
{
    if s.len()>0 {
        catcher_index(s.drop_last());
        if !(s.last() is Protected) {
            assert forall |i:int| 0<=i<s.len() && i>catcher(s) implies !((#[trigger] s[i]) is Protected) by {
                if i<s.len()-1 {assert(s.drop_last()[i]==s[i]);}
            }
        }
    }
}

pub(crate) open spec fn touches(e:Event) -> bool {
    e is Register || e is Close || e is Leave || e is Unwind || e is CloseNow || e is Drop
}

// Work above the first n frames. Only such a step can change frame n-1.
pub(crate) open spec fn above(m:Machine,events:Seq<Event>,n:nat) -> bool {
    forall |k:int| 0<=k<events.len() ==>
        (#[trigger] run(m,events.take(k))).stack.len()>n && !(events[k] is Drop) || !touches(events[k])
}

proof fn undisturbed(m:Machine,events:Seq<Event>,n:nat)
    requires m.stack.len()>=n,above(m,events,n),
    ensures run(m,events).stack.len()>=n,
        run(m,events).stack.take(n as int)==m.stack.take(n as int),
    decreases events.len(),
{
    if events.len()>0 {
        let before=events.drop_last();
        assert(events.take(events.len()-1)=~=before);
        assert forall |k:int| 0<=k<before.len() implies
            (#[trigger] run(m,before.take(k))).stack.len()>n && !(before[k] is Drop) || !touches(before[k]) by {
            assert(before.take(k)=~=events.take(k));
        }
        undisturbed(m,before,n);
        let mid=run(m,before);
        assert(mid==run(m,events.take(events.len()-1)));
        let after=run(m,events);
        catcher_index(mid.stack);
        assert(after.stack.take(n as int)=~=mid.stack.take(n as int));
    }
}

// Unwinding stops at the innermost protection. The frames below it are
// intact, the caught error is the current one, and without a protection
// the thread fails with its frames and registrations in place.
proof fn caught(m:Machine,error:nat)
    requires m.phase==Phase::Raising(error),
    ensures ({
        let next=advance(m,Event::Unwind);
        let at=catcher(m.stack);
        &&& (next.phase is Failed)==(guards(m.stack)==0)
        &&& next.phase is Failed ==> next.phase==Phase::Failed(error) && next.stack==m.stack && next.log==m.log
        &&& at>=0 ==> next.stack.len()>=at && next.stack.take(at)==m.stack.take(at)
        &&& at>=0 && next.stack.len()>at+1 ==> catcher(next.stack)==at
        // Only a new call to a close method uses the error.
        &&& next.log!=m.log ==> next.log.last().error==Some(error)
            && next.stack.last()==Act::Closing(error)
    }),
{
    let next=advance(m,Event::Unwind);
    let at=catcher(m.stack);
    catcher_index(m.stack);
    if at>=0 {
        assert(next.stack.take(at)=~=m.stack.take(at));
        if m.stack.len()>at+1 {
            let cut=m.stack.drop_last();
            assert(catcher(cut)==at);
            if top(m).len()>0 {
                let frame=cut.push(Act::Frame(top(m).drop_last()));
                assert(frame.drop_last()=~=cut);
                assert(catcher(frame)==at);
                assert(next.stack=~=frame.push(Act::Closing(error)));
                assert(next.stack.drop_last()=~=frame);
                assert(catcher(next.stack)==at);
                assert(next.log.last().error==Some(error));
            }
        }
    }
}

// A close method called with an error resumes that error when it returns,
// after any amount of work and any number of yields above it.
proof fn error_survives(m:Machine,error:nat,events:Seq<Event>)
    requires
        m.stack.len()>0,m.stack.last()==Act::Closing(error),
        above(m,events,m.stack.len()),
        run(m,events).phase is Running,
        run(m,events).stack.len()==m.stack.len(),
    ensures advance(run(m,events),Event::Leave).phase==Phase::Raising(error),
{
    undisturbed(m,events,m.stack.len());
    let after=run(m,events).stack;
    assert(after.take(after.len() as int)=~=after);
    assert(m.stack.take(m.stack.len() as int)=~=m.stack);
}
}
