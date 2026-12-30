//! Scheduling and hook discipline during a finalizer snapshot. A report
//! from a handler can request immediate termination, warn or complete.
//! Callback effects other than those reports are not modeled here.
use vstd::prelude::*;

#[path = "fragments/finalizer_batch.rs"]
mod finalizer_batch;
use finalizer_batch::partition;
#[path = "fragments/host_budget.rs"]
mod host_budget;
use host_budget::{allowance,callback_starts,reserved,residue,sweep_batches,sweep_pause};

verus! {
    fn combine_finalizers(mut fresh: Vec<usize>, deferred: &mut Vec<usize>) -> (out: Vec<usize>)
        requires fresh.len()+old(deferred).len()<=usize::MAX,
        ensures
            final(deferred).len()==0,
            out@==if fresh.len()==0 { old(deferred)@ } else { fresh@+old(deferred)@ },
    {
        // START RUST
        if fresh.is_empty() {
            std::mem::swap(&mut fresh, deferred);
        } else {
            fresh.append(deferred);
        }
        fresh
        // END RUST
    }

    fn pend_finalizer(id: usize, live: bool, pending: &mut Vec<usize>) -> (keep: bool)
        requires old(pending).len()<usize::MAX,
        ensures
            keep==live,
            final(pending)@==if live { old(pending)@ } else { old(pending)@.push(id) },
    {
        // START RUST
        if !live {
            pending.push(id);
        }
        live
        // END RUST
    }

    fn begin_finalization(active: &mut bool, hooks: &mut bool) -> (prior: bool)
        ensures *final(active), *final(hooks), prior==*old(hooks),
    {
        // START RUST
        *active = true;
        let prior = *hooks;
        *hooks = true;
        prior
        // END RUST
    }

fn schedule(ids:&Vec<usize>,live:&Vec<bool>) -> (out:(Vec<usize>,Vec<usize>))
    requires ids.len()==live.len(),
    ensures
        out.0@==partition(ids@,live@,ids@.len(),true),
        out.1@==partition(ids@,live@,ids@.len(),false),
        out.0.len()+out.1.len()==ids.len(),
{
    let mut pending=Vec::new();
    let mut retained=Vec::new();
    let mut i=0usize;
    while i<ids.len()
        invariant
            ids.len()==live.len(), i<=ids.len(),
            retained.len()+pending.len()==i,
            retained@==partition(ids@,live@,i as nat,true),
            pending@==partition(ids@,live@,i as nat,false),
        decreases ids.len()-i,
    {
        if pend_finalizer(ids[i],live[i],&mut pending) { retained.push(ids[i]); }
        i+=1;
    }
    (retained,pending)
}

#[derive(Clone,Copy,PartialEq,Eq,Structural)]
enum Report { Done, Failed, Exit(bool) }

spec fn stop(r:Report) -> bool { r==Report::Exit(false) }

struct Event {
    id:usize,
    suppressed:bool,
    warning:bool,
}

spec fn ordered(ids:Seq<usize>,reports:Seq<Report>,trace:Seq<Event>) -> bool {
    &&& trace.len()<=ids.len()
    &&& forall |i:int| 0<=i<trace.len() ==> (
        (#[trigger] trace[i]).id==ids[ids.len()-1-i] && trace[i].suppressed
        && trace[i].warning==(reports[i]==Report::Failed))
    &&& forall |i:int| 0<=i<trace.len()-1 ==> !stop(#[trigger] reports[i])
}

// Reports are supplied in invocation order. Even a failing finalizer
// does not replace a suspended exception or prevent the next call.
fn dispatch(ids:&Vec<usize>,reports:&Vec<Report>,active:&mut bool,
            hooks:&mut bool,error:&mut Option<usize>) -> (trace:Vec<Event>)
    requires ids.len()==reports.len(), !*old(active),
    ensures
        !*final(active), *final(hooks)==*old(hooks), *final(error)==*old(error),
        ordered(ids@,reports@,trace@),
        trace.len()<ids.len() ==> trace.len()>0 && stop(reports@[trace.len()-1]),
{
    let mut trace=Vec::new();
    let original=error.take();
    let prior=begin_finalization(active,hooks);
    let mut next=ids.len();
    let mut stopped=false;
    while next>0 && !stopped
        invariant
            ids.len()==reports.len(), next+trace.len()==ids.len(),
            *hooks, *active, error.is_none(),
            ordered(ids@,reports@,trace@),
            stopped ==> trace.len()>0 && stop(reports@[trace.len()-1]),
            !stopped ==> (forall |i:int| 0<=i<trace.len() ==> !stop(#[trigger] reports@[i])),
        decreases next,
    {
        let ghost before=trace@;
        next-=1;
        let response=reports[trace.len()];
        if response==Report::Failed { *error=Some(ids[next]); }
        trace.push(Event{id:ids[next],suppressed:*hooks && *active,warning:error.is_some()});
        *error=None;
        stopped=response==Report::Exit(false);
        assert forall |j:int| 0<=j<trace.len() implies (
            (#[trigger] trace@[j]).id==ids@[ids.len()-1-j] && trace@[j].suppressed
            && trace@[j].warning==(reports@[j]==Report::Failed)) by {
            if j<before.len() { assert(before[j].id==ids@[ids.len()-1-j]); }
        }
        assert(trace.len()<=ids.len());
        assert forall |j:int| 0<=j<trace.len()-1 implies !stop(#[trigger] reports@[j]) by {
            assert(j<before.len());
        }
        assert(ordered(ids@,reports@,trace@));
    }
    *hooks=prior;
    *active=false;
    *error=original;
    trace
}


// The pending vectors are stored in registration order. Reverse the
// older batch first, with the fresh batch following in its own reverse
// order. The recorded events may be a prefix after an immediate exit.
spec fn batch_order(fresh:Seq<usize>,older:Seq<usize>,events:Seq<Event>) -> bool {
    &&& events.len()<=fresh.len()+older.len()
    &&& forall |i:int| 0<=i<events.len() ==> (#[trigger] events[i]).id==(
        if i<older.len() { older[older.len()-1-i] }
        else { fresh[fresh.len()-1-(i-older.len())] })
}

proof fn split_batches(fresh:Seq<usize>,older:Seq<usize>,reports:Seq<Report>,events:Seq<Event>)
    requires ordered(fresh+older,reports,events),
    ensures batch_order(fresh,older,events),
{
    let pending=fresh+older;
    assert forall |i:int| 0<=i<events.len() implies (#[trigger] events[i]).id==(
        if i<older.len() { older[older.len()-1-i] }
        else { fresh[fresh.len()-1-(i-older.len())] }) by {
        let j=pending.len()-1-i;
        assert(events[i].id==pending[j]);
        if i<older.len() {
            assert(pending[j]==older[j-fresh.len()]);
        } else {
            assert(pending[j]==fresh[j]);
        }
    }
}

// ready combines the busy check and both reservation results. On
// refusal no registration is dispatched, even when older work exists.
fn attempt(fresh:Vec<usize>,deferred:&mut Vec<usize>,ready:bool,reports:&Vec<Report>,
           active:&mut bool,hooks:&mut bool,error:&mut Option<usize>) -> (events:Vec<Event>)
    requires
        fresh.len()+old(deferred).len()<=usize::MAX,
        ready ==> !*old(active) && reports.len()==fresh.len()+old(deferred).len(),
    ensures
        *final(active)==*old(active),*final(hooks)==*old(hooks),*final(error)==*old(error),
        !ready ==> events.len()==0 && final(deferred)@==fresh@+old(deferred)@,
        ready ==> ({
            let combined=fresh@+old(deferred)@;
            &&& final(deferred).len()==0
            &&& ordered(combined,reports@,events@)
            &&& batch_order(fresh@,old(deferred)@,events@)
            &&& (events.len()<combined.len() ==> events.len()>0 && stop(reports@[events.len()-1]))
        }),
{
    let ghost incoming=fresh@;
    let pending=combine_finalizers(fresh,deferred);
    assert(pending@ =~= incoming+old(deferred)@);
    if pending.is_empty() {
        assert(deferred@ =~= pending@);
        return Vec::new();
    }
    if !ready {
        *deferred=pending;
        return Vec::new();
    }
    let events=dispatch(&pending,reports,active,hooks,error);
    proof { split_batches(incoming,old(deferred)@,reports@,events@); }
    events
}

// The host scheduler reserves a suffix of its queue. A failed
// reservation must restore the entire suffix in its original order.
fn dispatch_suffix(deferred:&mut Vec<usize>,count:usize,ready:bool,reports:&Vec<Report>,
                   active:&mut bool,hooks:&mut bool,error:&mut Option<usize>)
    -> (events:Vec<Event>)
    requires
        count<=old(deferred).len(),
        ready ==> !*old(active) && reports.len()==count,
    ensures
        *final(active)==*old(active),*final(hooks)==*old(hooks),*final(error)==*old(error),
        !ready ==> events.len()==0 && final(deferred)@==old(deferred)@,
        ready ==> ({
            &&& final(deferred)@==old(deferred)@.take(old(deferred).len()-count)
            &&& events.len()<=count
            &&& ordered(old(deferred)@,reports@,events@)
            &&& (events.len()<count ==> events.len()>0 && stop(reports@[events.len()-1]))
        }),
{
    let ghost original=deferred@;
    let pending=deferred.len();
    let mut later=Vec::new();
    std::mem::swap(&mut later,deferred);
    let offset=pending-count;
    let batch=later.split_off(offset);
    let ghost chosen=batch@;
    assert(later@ =~= original.take(offset as int));
    assert(chosen =~= original.skip(offset as int));
    assert(chosen.len()==count);
    let events=attempt(batch,deferred,ready,reports,active,hooks,error);
    if ready {
        proof {
            assert(chosen+Seq::<usize>::empty() =~= chosen);
            assert(ordered(chosen,reports@,events@));
            assert forall |i:int| 0<=i<events.len() implies (
                (#[trigger] events@[i]).id==original[original.len()-1-i]
                && events@[i].suppressed && events@[i].warning==(reports@[i]==Report::Failed)) by {
                assert(events@[i].id==chosen[chosen.len()-1-i]);
                assert(chosen[chosen.len()-1-i]==original[original.len()-1-i]);
            }
            assert(ordered(original,reports@,events@));
        }
    } else {
        assert(deferred@ =~= chosen);
        assert(later@+chosen =~= original);
    }
    later.append(deferred);
    assert(ready ==> later@ =~= original.take(offset as int));
    *deferred=later;
    events
}

// Combine the exact host budget with the queue transition. A callback
// report can stop dispatch early. Charging still uses the selected
// suffix length, with no charge at all on a reservation failure.
fn scheduled_dispatch(available:usize,idle:bool,deferred:&mut Vec<usize>,
                      ready:bool,reports:&Vec<Report>,active:&mut bool,
                      hooks:&mut bool,error:&mut Option<usize>)
    -> (out:(Vec<Event>,bool))
    requires ready ==> !*old(active) &&
        reports.len()==reserved(available,old(deferred).len()),
    ensures
        *final(active)==*old(active),*final(hooks)==*old(hooks),*final(error)==*old(error),
        out.1==(idle && available>(if ready {old(deferred).len()*10} else {0int})),
        !ready ==> out.0.len()==0 && final(deferred)@==old(deferred)@,
        ready ==> ({
            let selected=reserved(available,old(deferred).len());
            &&& final(deferred)@==old(deferred)@.take(old(deferred).len()-selected)
            &&& out.0.len()<=selected
            &&& ordered(old(deferred)@,reports@,out.0@)
            &&& out.0.len()<selected ==> out.0.len()>0 && stop(reports@[out.0.len()-1])
            &&& out.1 ==> final(deferred).len()==0
        }),
{
    let pending=deferred.len();
    let count=callback_starts(available,pending);
    let events=dispatch_suffix(deferred,count,ready,reports,active,hooks,error);
    let charged=if ready {count} else {0usize};
    let pause=sweep_pause(available,charged);
    assert(available>pending*10 ==> count==pending);
    assert(count<pending ==> available<=count*10);
    (events,pause && idle)
}

// One post-atomic call computes the allowance consumed by release_objects
// and dispatches the finalizer suffix selected by the same quota. The
// arena is represented here by the length of its candidate vector.
fn post_atomic_step(quota:usize,remaining:usize,candidates:usize,deferred:&mut Vec<usize>,
                    ready:bool,reports:&Vec<Report>,active:&mut bool,
                    hooks:&mut bool,error:&mut Option<usize>)
    -> (out:(usize,usize,bool,Vec<Event>))
    requires
        quota>0,
        ready ==> !*old(active) &&
            reports.len()==reserved(residue(quota,remaining),old(deferred).len()),
    ensures
        *final(active)==*old(active),*final(hooks)==*old(hooks),*final(error)==*old(error),
        out.0<=remaining,out.1<=candidates,
        out.1==if candidates>allowance(quota) {candidates-allowance(quota)} else {0int},
        !out.2 ==> out.0<remaining || out.1<candidates || final(deferred).len()<old(deferred).len(),
        out.2==(out.1==0 && quota>remaining*20+(if ready {old(deferred).len()*10} else {0int})),
        out.2 ==> out.0==0 && (!ready || final(deferred).len()==0),
        !ready ==> out.3.len()==0 && final(deferred)@==old(deferred)@,
        ready ==> ({
            let selected=reserved(residue(quota,remaining),old(deferred).len());
            &&& final(deferred)@==old(deferred)@.take(old(deferred).len()-selected)
            &&& out.3.len()<=selected
            &&& ordered(old(deferred)@,reports@,out.3@)
            &&& out.3.len()<selected ==> out.3.len()>0 && stop(reports@[out.3.len()-1])
        }),
{
    let (next,available,budget)=sweep_batches(quota,remaining);
    let left=candidates.saturating_sub(budget);
    assert(candidates>0 ==> left<candidates);
    let (events,pause)=scheduled_dispatch(available,left==0,deferred,ready,reports,active,hooks,error);
    if !pause && remaining==0 && candidates==0 {
        assert(available==quota);
        assert(ready && old(deferred).len()>0);
        assert(reserved(available,old(deferred).len())>0);
        assert(deferred.len()<old(deferred).len());
    }
    (next,left,pause,events)
}

// Batches in the ghost history are in chronological order. Each retry
// stores the newest batch at the front of the vector drained from the back.
spec fn queued(batches:Seq<Seq<usize>>) -> Seq<usize>
    decreases batches.len(),
{
    if batches.len()==0 { Seq::empty() }
    else { batches.last()+queued(batches.drop_last()) }
}

proof fn queued_position(b:Seq<Seq<usize>>,k:int,j:int)
    requires 0<=k<b.len(), 0<=j<b[k].len(),
    ensures ({
        let index=queued(b.take(k)).len()+j;
        &&& index<queued(b).len()
        &&& queued(b)[queued(b).len()-1-index]==b[k][b[k].len()-1-j]
    }),
    decreases b.len(),
{
    let prior=b.drop_last();
    let index=queued(b.take(k)).len()+j;
    let slot=queued(b).len()-1-index;
    assert(queued(b)==b.last()+queued(prior));
    if k==b.len()-1 {
        assert(b.take(k) =~= prior);
        assert(b.last()==b[k]);
        assert(queued(b)[slot]==b.last()[slot]);
    } else {
        assert(prior[k]==b[k]);
        assert(prior.take(k) =~= b.take(k));
        queued_position(prior,k,j);
        assert(queued(b)[slot]==queued(prior)[slot-b.last().len()]);
    }
}

spec fn reported_id(events:Seq<Event>,b:Seq<Seq<usize>>,k:int,j:int) -> usize {
    events[queued(b.take(k)).len()+j].id
}

// Composition of the stable partition and one retry. Each failed
// reservation extends the inductive queue invariant for the next pass.
fn collect_batch(ids:&Vec<usize>,live:&Vec<bool>,deferred:&mut Vec<usize>,
                 ready:bool,reports:&Vec<Report>,active:&mut bool,hooks:&mut bool,
                 error:&mut Option<usize>,Ghost(previous):Ghost<Seq<Seq<usize>>>)
    -> (out:(Vec<usize>,Vec<Event>))
    requires
        ids.len()==live.len(),
        old(deferred)@==queued(previous),
        ids.len()+old(deferred).len()<=usize::MAX,
        ready ==> !*old(active) && reports.len()==old(deferred).len()
            +partition(ids@,live@,ids@.len(),false).len(),
    ensures ({
        let b=previous.push(partition(ids@,live@,ids@.len(),false));
        let events=out.1@;
        &&& out.0@==partition(ids@,live@,ids@.len(),true)
        &&& *final(active)==*old(active)
        &&& *final(hooks)==*old(hooks)
        &&& *final(error)==*old(error)
        &&& (!ready ==> events.len()==0 && final(deferred)@==queued(b))
        &&& (ready ==> final(deferred).len()==0 && ordered(queued(b),reports@,events)
            && (events.len()<queued(b).len() ==> events.len()>0 && stop(reports@[events.len()-1])))
        &&& forall |k:int,j:int| 0<=k<b.len() && 0<=j<b[k].len()
            && queued(b.take(k)).len()+j<events.len() ==>
            #[trigger] reported_id(events,b,k,j)==b[k][b[k].len()-1-j]
    }),
{
    let (retained,fresh)=schedule(ids,live);
    let ghost b=previous.push(fresh@);
    assert(b.drop_last() =~= previous);
    assert(b.last()==fresh@);
    assert(queued(b)==fresh@+old(deferred)@);
    let events=attempt(fresh,deferred,ready,reports,active,hooks,error);
    assert forall |k:int,j:int| 0<=k<b.len() && 0<=j<b[k].len()
        && queued(b.take(k)).len()+j<events.len() implies
        #[trigger] reported_id(events@,b,k,j)==b[k][b[k].len()-1-j] by {
        queued_position(b,k,j);
        let index=queued(b.take(k)).len()+j;
        assert(ready);
        assert(events@[index].id==queued(b)[queued(b).len()-1-index]);
    }
    (retained,events)
}

}

verus! {
#[derive(Clone,Copy,Structural,PartialEq,Eq)]
enum Value { Nil, Bool(bool), Token(u64) }
type Values = Vec<Value>;

    fn close_arguments(value: Value, error: Option<Value>) -> (out: Values)
        ensures out@==match error {
            Some(e)=>seq![value,e],
            None=>seq![value],
        },
    {
        // START RUST
        match error {
            Some(error) => vec![value, error],
            None => vec![value],
        }
        // END RUST
    }

// With live close registrations, Slot projects to a cell identity.
// Static traces can equivalently project its value at dispatch.
type Slot = Value;

struct CloseStack {
    registers:Vec<usize>,
    values:Vec<Slot>,
}

spec fn sorted(regs:Seq<usize>) -> bool {
    forall |i:int,j:int| 0<=i<j<regs.len() ==> #[trigger] regs[i]<#[trigger] regs[j]
}

impl CloseStack {
    fn pop_from(&mut self, reg: usize) -> (out: Option<Slot>)
        requires old(self).registers.len()==old(self).values.len(),
        ensures ({
            let regs=old(self).registers@;
            let vals=old(self).values@;
            if regs.len()>0 && regs.last()>=reg {
                &&& out==Some(vals.last())
                &&& final(self).registers@==regs.drop_last()
                &&& final(self).values@==vals.drop_last()
            } else {
                &&& out.is_none()
                &&& final(self).registers@==regs
                &&& final(self).values@==vals
            }
        }),
    {
        // START RUST
        if *self.registers.last()? < reg {
            return None;
        }
        self.registers.pop();
        self.values.pop()
        // END RUST
    }
}

spec fn drained(regs:Seq<usize>,vals:Seq<Value>,base:usize,calls:Seq<Value>) -> bool {
    forall |i:int| 0<=i<calls.len() ==> #[trigger] calls[i]==vals[regs.len()-1-i]
        && regs[regs.len()-1-i]>=base
}

// A CLOSE at base releases precisely the suffix at or above base, in
// reverse order, leaving smaller registrations untouched for outer scopes.
fn drain(stack:&mut CloseStack,base:usize) -> (calls:Vec<Value>)
    requires
        old(stack).registers.len()==old(stack).values.len(), sorted(old(stack).registers@),
    ensures ({
        let n=final(stack).registers.len();
        let vals=old(stack).values@;
        let regs=old(stack).registers@;
        &&& calls.len()+n==regs.len()
        &&& final(stack).values@==vals.take(n as int)
        &&& final(stack).registers@==regs.take(n as int)
        &&& forall |i:int| 0<=i<n ==> #[trigger] regs[i]<base
        &&& drained(regs,vals,base,calls@)
    }),
{
    let mut calls=Vec::new();
    let ghost regs=old(stack).registers@;
    let ghost vals=old(stack).values@;
    while stack.registers.len()>0
        invariant
            regs==old(stack).registers@, vals==old(stack).values@,
            sorted(regs), vals.len()==regs.len(),
            stack.registers.len()+calls.len()==regs.len(),
            stack.registers@==regs.take(stack.registers.len() as int),
            stack.values@==vals.take(stack.registers.len() as int),
            drained(regs,vals,base,calls@),
        decreases stack.registers.len(),
    {
        let ghost n=stack.registers.len();
        assert(stack.registers@.last()==regs[n-1]);
        assert(stack.values@.last()==vals[n-1]);
        let Some(value)=stack.pop_from(base) else {
            assert forall |i:int| 0<=i<n implies #[trigger] regs[i]<base by {
                if i<n-1 { assert(regs[i]<regs[n-1]); }
            }
            assert(stack.registers.len()==n);
            return calls;
        };
        let ghost prefix=calls@;
        calls.push(value);
        assert forall |i:int| 0<=i<calls.len() implies #[trigger] calls@[i]==vals[regs.len()-1-i]
                && regs[regs.len()-1-i]>=base by {
            if i<prefix.len() { assert(prefix[i]==vals[regs.len()-1-i]); }
        }
        assert(stack.registers@ =~= regs.take(n-1));
        assert(stack.values@ =~= vals.take(n-1));
    }
    calls
}
}


verus! {
    fn standard_stream(
        id: usize,
        stdout: usize,
        stdin: Option<usize>,
        stderr: Option<usize>,
    ) -> (directions: (bool, bool))
        ensures directions==(stdin==Some(id),stdout==id || stderr==Some(id)),
    {
        // START RUST
        (stdin == Some(id), stdout == id || stderr == Some(id))
        // END RUST
    }

    fn plain_stream(
        direction: (bool, bool),
        include_input: bool,
        expected: usize,
        actual: Option<usize>,
    ) -> (ok: bool)
        ensures ok==((direction.1 || include_input && direction.0) && actual==Some(expected)),
    {
        // START RUST
        (direction.1 || include_input && direction.0) && actual == Some(expected)
        // END RUST
    }

struct Standard { input:Option<usize>,output:usize,err:Option<usize>,file:usize }

spec fn builtin(std:Standard,id:usize,mt:Option<usize>) -> bool {
    (std.input==Some(id) || std.output==id || std.err==Some(id)) && mt==Some(std.file)
}

// The caller has checked the current FILE* handler is reader.finish.
// In this native branch successful receivers return immediately, without
// executing a tick or calling Lua. Compare the omitted calls with dispatch
// of the entire snapshot, never an independently filtered subsequence.
fn quiet_snapshot(ids:&Vec<usize>,mts:&Vec<Option<usize>>,std:Standard,
                  active:&mut bool,hooks:&mut bool,error:&mut Option<usize>) -> (ok:bool)
    requires ids.len()==mts.len(), !*old(active),
    ensures
        ok==(forall |j:int| 0<=j<ids.len() ==> #[trigger] builtin(std,ids@[j],mts@[j])),
        !*final(active), *final(hooks)==*old(hooks), *final(error)==*old(error),
{
    let mut reports=Vec::new();
    let mut i=0usize;
    while i<ids.len()
        invariant
            i<=ids.len(), ids.len()==mts.len(), reports.len()==i,
            !*active, *hooks==*old(hooks), *error==*old(error),
            forall |j:int| 0<=j<i ==> #[trigger] builtin(std,ids@[j],mts@[j]),
            forall |j:int| 0<=j<i ==> #[trigger] reports@[j]==Report::Done,
        decreases ids.len()-i,
    {
        let direction=standard_stream(ids[i],std.output,std.input,std.err);
        if !plain_stream(direction,true,std.file,mts[i]) {
            assert(!builtin(std,ids@[i as int],mts@[i as int]));
            return false;
        }
        assert(builtin(std,ids@[i as int],mts@[i as int]));
        reports.push(Report::Done);
        i+=1;
    }
    let trace=dispatch(ids,&reports,active,hooks,error);
    assert(trace.len()==ids.len());
    assert forall |j:int| 0<=j<trace.len() implies
        (#[trigger] trace@[j]).suppressed && !trace@[j].warning by {
        assert(reports@[j]==Report::Done);
    }
    true
}
}

#[path = "fragments/protected.rs"]
mod protected;

#[path = "fragments/live_close.rs"]
mod live_close;

#[path = "fragments/shutdown.rs"]
mod shutdown;

// After resolving live slots and applying any error handler, observe
// each closer's outcome as None on success or Some(object) on failure.
// A nil error is still a second argument. Reports are in dispatch order.
verus! {
spec fn carried(initial:Option<Value>, reports:Seq<Option<Value>>, n:int) -> Option<Value>
    decreases n
{
    if n<=0 { initial }
    else if reports[n-1].is_some() { reports[n-1] }
    else { carried(initial,reports,n-1) }
}

proof fn last_failure(initial:Option<Value>, reports:Seq<Option<Value>>, n:int)
    requires 0<=n<=reports.len(),
    ensures
        (forall |j:int| 0<=j<n ==> #[trigger] reports[j]==None)
            ==> carried(initial,reports,n)==initial,
        forall |i:int| 0<=i<n && (#[trigger] reports[i]).is_some()
            && (forall |j:int| i<j<n ==> #[trigger] reports[j]==None)
            ==> carried(initial,reports,n)==reports[i],
    decreases n
{
    if n>0 {
        last_failure(initial,reports,n-1);
        assert forall |i:int| 0<=i<n && (#[trigger] reports[i]).is_some()
            && (forall |j:int| i<j<n ==> #[trigger] reports[j]==None)
            implies carried(initial,reports,n)==reports[i] by {
            if i<n-1 {
                assert(reports[n-1]==None);
                assert(carried(initial,reports,n-1)==reports[i]);
            }
        }
    }
}

// Compose the checked argument constructor with reverse scope order.
// This models completed unwinds without an exit request or frame deferral.
fn unwind_trace(values:&[Value], reports:&[Option<Value>], initial:Option<Value>)
    -> (out:(Vec<Values>,Option<Value>))
    requires values.len()==reports.len(),
    ensures
        out.0.len()==values.len(),
        out.1==carried(initial,reports@,reports.len() as int),
        forall |i:int| 0<=i<values.len() ==> (#[trigger] out.0@[i])@ ==
            match carried(initial,reports@,i) {
                Some(e)=>seq![values@[values.len()-1-i],e],
                None=>seq![values@[values.len()-1-i]],
            },
{
    let mut trace:Vec<Values>=Vec::new();
    let mut pending=initial;
    let mut i=0usize;
    while i<values.len()
        invariant
            i<=values.len(), values.len()==reports.len(), trace.len()==i,
            pending==carried(initial,reports@,i as int),
            forall |j:int| 0<=j<i ==> (#[trigger] trace@[j])@ ==
                match carried(initial,reports@,j) {
                    Some(e)=>seq![values@[values.len()-1-j],e],
                    None=>seq![values@[values.len()-1-j]],
                },
        decreases values.len()-i
    {
        let args=close_arguments(values[values.len()-1-i],pending);
        trace.push(args);
        if let Some(error)=reports[i] { pending=Some(error); }
        assert(pending==carried(initial,reports@,i+1));
        i+=1;
    }
    (trace,pending)
}

// Prefix presence takes priority even when its length is zero.
// An absent backing row has the same selection as an empty row.
spec fn marked_base(slots:Seq<Value>, markers:Seq<usize>, n:int) -> Seq<Value>
    decreases n
{
    if n<=0 { Seq::empty() }
    else {
        let prev=marked_base(slots,markers,n-1);
        let key=markers[n-1];
        if 1<=key<=slots.len() { prev.push(slots[key-1]) } else { prev }
    }
}

fn collect_base(slots:&[Value], markers:&[usize]) -> (base:Values)
    ensures
        base.len()<=markers.len(),
        base@==marked_base(slots@,markers@,markers.len() as int),
{
    let mut base=Vec::new();
    let mut i=0usize;
    while i<markers.len()
        invariant
            i<=markers.len(), base.len()<=i,
            base@==marked_base(slots@,markers@,i as int),
        decreases markers.len()-i
    {
        let key=markers[i];
        if let Some(index)=key.checked_sub(1) {
            if index<slots.len() { base.push(slots[index]); }
        }
        assert(base@==marked_base(slots@,markers@,i+1));
        i+=1;
    }
    base
}

// Entry to the base unwind follows all activation closes, so initial
// is the incoming error at that boundary and not necessarily at reset.
fn base_trace(has_prefix:bool, prefix:&[Value], row:&[Value], markers:&[usize],
              reports:&[Option<Value>], initial:Option<Value>)
    -> (out:(Vec<Values>,Option<Value>))
    requires reports.len()==marked_base(if has_prefix {prefix@} else {row@},
                                      markers@,markers.len() as int).len(),
    ensures ({
        let selected=marked_base(if has_prefix {prefix@} else {row@},
                                 markers@,markers.len() as int);
        &&& out.0.len()==selected.len()
        &&& out.1==carried(initial,reports@,reports.len() as int)
        &&& forall |i:int| 0<=i<selected.len() ==> (#[trigger] out.0@[i])@ ==
            match carried(initial,reports@,i) {
                Some(e)=>seq![selected[selected.len()-1-i],e],
                None=>seq![selected[selected.len()-1-i]],
            }
    }),
{
    let slots=if has_prefix {prefix} else {row};
    let base=collect_base(slots,markers);
    unwind_trace(base.as_slice(),reports,initial)
}
}
