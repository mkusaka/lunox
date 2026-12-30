//! Synchronous xpcall ownership and one transformation per fresh error.
use super::{Value,Failure,Report,latest};
use vstd::prelude::*;

verus! {
// Identity of an optional debugger cell. Handler replies are inputs.
type Slot = u64;

struct CloseHandler {
    function: Value,
    slot: Option<Slot>,
    thread: usize,
    depth: usize,
    finalizing: bool,
    transformed: bool,
}

enum CloseDecision {
    Bypass,
    Reuse,
    Transform(Value),
}

spec fn owns(h:CloseHandler,t:usize,d:usize,f:bool) -> bool {
    h.thread==t && h.depth==d && h.finalizing==f
}

spec fn updated(h:CloseHandler,flag:bool) -> CloseHandler {
    CloseHandler{transformed:flag,..h}
}

    fn begin_close_error(
        active: &mut Option<CloseHandler>,
        thread: usize,
        depth: usize,
        finalizing: bool,
        exiting: bool,
        closing: bool,
    ) -> (out: CloseDecision)
        ensures ({
            let prior=*old(active);
            if prior.is_some() && owns(prior.unwrap(),thread,depth,finalizing) && !exiting && !closing {
                let h=prior.unwrap();
                *final(active)==Some(updated(h,false))
                    && out==if h.transformed { CloseDecision::Reuse } else { CloseDecision::Transform(h.function) }
            } else {
                *final(active)==prior && out==CloseDecision::Bypass
            }
        }),
    {
        // START RUST
        let Some(handler) = active else {
            return CloseDecision::Bypass;
        };
        if handler.thread != thread
            || handler.depth != depth
            || handler.finalizing != finalizing
            || exiting
            || closing
        {
            return CloseDecision::Bypass;
        }
        if handler.transformed {
            handler.transformed = false;
            CloseDecision::Reuse
        } else {
            CloseDecision::Transform(handler.function.clone())
        }
        // END RUST
    }

    fn record_close_success(active: &mut Option<CloseHandler>, transformed: bool) -> (out: ())
        ensures *final(active)==if transformed && old(active).is_some() {
            Some(updated(old(active).unwrap(),true))
        } else { *old(active) },
    {
        // START RUST
        if let (true, Some(handler)) = (transformed, active) {
            handler.transformed = true;
        }
        // END RUST
    }

    fn finish_close_error(active: Option<CloseHandler>) -> (out: Option<Value>)
        ensures out==if active.is_some() && !active.unwrap().transformed {
            Some(active.unwrap().function)
        } else { None },
    {
        // START RUST
        match active {
            Some(handler) if !handler.transformed => Some(handler.function),
            _ => None,
        }
        // END RUST
    }
}

verus! {
spec fn fresh(reports:Seq<Report>,n:nat) -> bool {
    n==0 || reports[n-1].replacement.is_some()
}

// Entry i records whether the handler ran and what error the i-th
// closer observed. The last entry records protection's final result.
spec fn correct(steps:Seq<(bool,Value)>,initial:Failure,reports:Seq<Report>) -> bool {
    forall |j:int| 0<=j<steps.len() ==> (
        #[trigger] steps[j]==(fresh(reports,j as nat),latest(initial,reports,j as nat).handled))
}

fn ordinary(owner:CloseHandler,initial:Failure,reports:&Vec<Report>) -> (out:Vec<(bool,Value)>)
    requires !owner.transformed, reports.len()<usize::MAX,
    ensures out.len()==reports.len()+1, correct(out@,initial,reports@),
{
    let t=owner.thread;
    let d=owner.depth;
    let f=owner.finalizing;
    let mut active=Some(owner);
    let mut current=initial;
    let mut error=initial.raw;
    let mut steps=Vec::new();
    while steps.len()<reports.len()
        invariant
            !owner.transformed, owns(owner,t,d,f),
            steps.len()<=reports.len()<usize::MAX,
            active==Some(updated(owner,!fresh(reports@,steps@.len()))),
            current==latest(initial,reports@,steps@.len()),
            error==if fresh(reports@,steps@.len()) {current.raw} else {current.handled},
            correct(steps@,initial,reports@),
        decreases reports.len()-steps.len(),
    {
        let i=steps.len();
        let action=begin_close_error(&mut active,t,d,f,false,false);
        let applied=match action {
            CloseDecision::Transform(handler) => {
                assert(handler==owner.function);
                error=current.handled;
                true
            }
            CloseDecision::Reuse => false,
            CloseDecision::Bypass => false
        };
        assert(error==current.handled);
        let ghost prior=steps@;
        steps.push((applied,error));
        assert forall |j:int| 0<=j<steps.len() implies (
            #[trigger] steps@[j]==(fresh(reports@,j as nat),latest(initial,reports@,j as nat).handled)) by {
            if j<i { assert(prior[j].0==fresh(reports@,j as nat)); }
        }
        if let Some(next)=reports[i].replacement {
            current=next;
            error=next.raw;
        } else {
            record_close_success(&mut active,true);
        }
    }
    let handler=finish_close_error(active);
    if let Some(h)=handler {
        assert(h==owner.function);
        error=current.handled;
    }
    let ghost prior=steps@;
    steps.push((handler.is_some(),error));
    assert forall |j:int| 0<=j<steps.len() implies (
        #[trigger] steps@[j]==(fresh(reports@,j as nat),latest(initial,reports@,j as nat).handled)) by {
        if j<prior.len() { assert(prior[j].0==fresh(reports@,j as nat)); }
    }
    assert(correct(steps@,initial,reports@));
    steps
}
}

verus! {
// The ordinary owner delays a replacement handler until the next
// resource or the protection boundary. The coroutine processes it
// immediately. Both expose exactly the same sequence of error objects.
pub(super) fn agree(stack:&mut super::CloseStack,handler:Value,depth:usize,thread:usize,finalizing:bool,
                    initial:Failure,reports:&Vec<Report>)
    -> (out:Option<(Vec<(bool,Value)>,Vec<super::Call>,Value)>)
    requires
        reports.len()<usize::MAX,
        old(stack).values.len()==reports.len()==old(stack).registers.len(),
    ensures
        out.is_some(), final(stack).values.len()==0, final(stack).registers.len()==0,
        ({
            let (events,calls,result)=out.unwrap();
            &&& events.len()==reports.len()+1 && calls.len()==reports.len()
            &&& events@[0].0 && events@.last().1==result
            &&& result==latest(initial,reports@,reports@.len()).handled
            &&& super::ordered(calls@,old(stack).values@,reports@,initial,Some(handler))
            &&& forall |j:int| 0<=j<reports.len() ==> (
                #[trigger] events@[j].1==calls@[j].error
                && events@[j+1].0==calls@[j].handler.is_some())
        }),
{
    let mut prefix=Vec::new();
    let owner=CloseHandler{function:handler,slot:None,thread,depth,finalizing,transformed:false};
    let events=ordinary(owner,initial,reports);
    let (calls,result)=super::unwind(&mut prefix,stack,Some(handler),None,initial,reports)?;
    assert(events@[reports.len() as int].1==result);
    assert forall |j:int| 0<=j<reports.len() implies (
        #[trigger] events@[j].1==calls@[j].error
        && events@[j+1].0==calls@[j].handler.is_some()) by {
        assert(calls@[j].method==super::target(reports@[j].method));
        assert(events@[j+1].0==fresh(reports@,(j+1) as nat));
    }
    Some((events,calls,result))
}
}

verus! {
// A normal closer fails before any protected error exists. Calling its
// handler immediately consumes that failure even when no resources remain.
fn first_close_failure(owner:CloseHandler,next:bool) -> (applied:bool)
    requires !owner.transformed,
    ensures applied,
{
    let thread=owner.thread;
    let depth=owner.depth;
    let finalizing=owner.finalizing;
    let mut active=Some(owner);
    let first=begin_close_error(&mut active,thread,depth,finalizing,false,false);
    let CloseDecision::Transform(_) = first else { return false; };
    record_close_success(&mut active,true);
    if next {
        let second=begin_close_error(&mut active,thread,depth,finalizing,false,false);
        let CloseDecision::Reuse = second else { return false; };
        record_close_success(&mut active,true);
    }
    finish_close_error(active).is_none()
}
}
