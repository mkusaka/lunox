//! A failure of the message handler can invoke it again. Overflow
//! replaces one argument, and exhausting the reserve stops recursion.
use super::{Failure,Value};
use vstd::prelude::*;

verus! {
const NATIVE_LIMIT: usize = 200;

    pub(super) open spec fn native_protection_fails(attempt: int) -> bool {
        attempt == 200 || attempt >= 220
    }

    pub(super) fn protected_native_error(depth: usize, pending: usize) -> (out: Option<&'static str>)
        ensures
            out.is_some() == native_protection_fails(depth + pending + 1),
    {
        // START RUST
        match depth.saturating_add(pending).saturating_add(1) {
            NATIVE_LIMIT => Some("C stack overflow"),
            depth if depth >= NATIVE_LIMIT / 10 * 11 => Some("error in error handling"),
            _ => None,
        }
        // END RUST
    }

    pub(super) fn reject_protected_overflow(depth: usize, handler: bool) -> (out: bool)
        ensures out == (!handler || depth >= 200),
    {
        // START RUST
        !handler || depth >= NATIVE_LIMIT
        // END RUST
    }

spec fn capacity(d:int) -> int {
    if d<200 {218-d} else if d<219 {219-d} else {0}
}

spec fn level(d:int,n:int) -> int {
    if d<200 && d+n>=200 {d+n+1} else {d+n}
}

    fn next_handler_depth(depth: usize) -> (out: Option<(usize, bool)>)
        ensures
            out.is_none()==(capacity(depth as int)==0),
            out.is_some() ==> ({
                let (next,overflow)=out.unwrap();
                &&& next==level(depth as int,1)
                &&& depth<next<220 && next!=200
                &&& overflow==(depth==199)
                &&& capacity(next as int)+1==capacity(depth as int)
            }),
    {
        // START RUST
        if depth >= NATIVE_LIMIT / 10 * 11 - 1 {
            None
        } else if depth + 1 == NATIVE_LIMIT {
            Some((depth + 2, true))
        } else {
            Some((depth + 1, false))
        }
        // END RUST
    }

struct Lua;
impl Lua {
    pub(super) fn protected_error(value: Value) -> (out: Value)
        ensures out==if value==Value::Nil {Value::Token(0)} else {value},
    {
        // START RUST
        if value == Value::Nil {
            super::bytes("<no error object>")
        } else {
            value
        }
        // END RUST
    }
}

struct Reply { ok:bool, value:Value, returns:Vec<Value> }

spec fn selected(rs:Seq<Value>) -> Value {
    if rs.len()==0 || rs[0]==Value::Nil {Value::Token(0)} else {rs[0]}
}

struct Attempt { depth:usize, arg:Value }

spec fn input(d:int,raw:Value,overflow:Value,replies:Seq<Reply>,i:int) -> Value {
    if d<200 && d+i==199 {overflow}
    else if i==0 {raw}
    else {replies[i-1].value}
}

spec fn trace(d:int,raw:Value,overflow:Value,replies:Seq<Reply>,calls:Seq<Attempt>) -> bool {
    forall |i:int| 0<=i<calls.len() ==> ({
        let call=#[trigger] calls[i];
        &&& call.depth==level(d,i+1)
        &&& call.arg==input(d,raw,overflow,replies,i)
    })
}

// A successful reply contains the entire returned list. Only a failure
// uses the raw pending object in the value field, which may be nil.
fn retry(initial:usize,raw:Value,overflow:Value,exhausted:Value,replies:&[Reply])
    -> (out:(Failure,bool,Vec<Attempt>))
    requires replies.len()>=capacity(initial as int),
    ensures ({
        let (failure,failed,calls)=out;
        let n=calls.len();
        &&& failure.raw==raw
        &&& trace(initial as int,raw,overflow,replies@,calls@)
        &&& n<=capacity(initial as int)
        &&& if failed {
            n==capacity(initial as int) && failure.handled==exhausted
                && forall |i:int| 0<=i<n ==> !(#[trigger] replies@[i]).ok
        } else {
            n>0 && replies@[n-1].ok && failure.handled==selected(replies@[n-1].returns@)
                && forall |i:int| 0<=i<n-1 ==> !(#[trigger] replies@[i]).ok
        }
    }),
{
    let mut calls:Vec<Attempt>=Vec::new();
    let mut current=initial;
    let mut error=raw;
    loop
        invariant
            replies.len()>=capacity(initial as int),
            current==level(initial as int,calls.len() as int),
            calls.len()+capacity(current as int)==capacity(initial as int),
            error==if calls.len()==0 {raw} else {replies@[calls.len()-1].value},
            trace(initial as int,raw,overflow,replies@,calls@),
            forall |i:int| 0<=i<calls.len() ==> !(#[trigger] replies@[i]).ok,
        decreases capacity(current as int),
    {
        let Some((depth,replace))=next_handler_depth(current) else {
            return (Failure{raw,handled:exhausted},true,calls);
        };
        current=depth;
        if replace { error=overflow; }
        let i=calls.len();
        calls.push(Attempt{depth,arg:error});
        assert(calls@[i as int].arg==input(initial as int,raw,overflow,replies@,i as int));
        assert(calls@[i as int].depth==level(initial as int,i+1));
        assert(trace(initial as int,raw,overflow,replies@,calls@));
        let report=&replies[i];
        if report.ok {
            let handled=Lua::protected_error(super::at(&report.returns,0));
            return (Failure{raw,handled},false,calls);
        }
        error=report.value;
    }
}

// A failed reservation has an error message and possibly a pending
// object. Tokens identify live values, independently of printed text.
type Refusal = Option<(u64,Option<Value>)>;

spec fn generated(message:u64,refusal:Refusal) -> Value {
    match refusal {
        None=>Value::Token(message),
        Some((reason,None))=>Value::Token(reason),
        Some((_,Some(error)))=>error,
    }
}

fn diagnostic(message:u64,refusal:Refusal) -> (out:Value)
    ensures out==generated(message,refusal),
{
    if let Some((reason,object))=refusal {
        if let Some(error)=object {return error;}
        return Value::Token(reason);
    }
    Value::Token(message)
}

// Direct protection substitutes the missing-object diagnostic even
// when allocation of that diagnostic itself can fail.
fn take_error(pending:&mut Option<Value>,message:u64,refusal:Refusal) -> (out:Value)
    ensures
        final(pending).is_none(),
        out==match *old(pending) {
            Some(Value::Nil)=>generated(0,refusal),
            Some(v)=>v,
            None=>generated(message,refusal),
        },
{
    match pending.take() {
        Some(Value::Nil)=>diagnostic(0,refusal),
        Some(value)=>value,
        None=>diagnostic(message,refusal),
    }
}

spec fn original(pending:Option<Value>,message:u64,refusal:Refusal) -> Value {
    match pending { Some(v)=>v,None=>generated(message,refusal) }
}

spec fn memory(error:Value,marker:Option<u64>) -> bool {
    match error { Value::Token(id)=>marker==Some(id),_=>false }
}

// In contrast to take_error, a handler sees raw nil. A marked
// allocation error passes through without consuming a callback report.
fn guarded_retry(initial:usize,pending:&mut Option<Value>,message:u64,refusal:Refusal,
                 marker:Option<u64>,overflow:Value,exhausted:Value,replies:&[Reply])
    -> (out:(Failure,bool,Vec<Attempt>))
    requires
        memory(original(*old(pending),message,refusal),marker)
            || replies.len()>=capacity(initial as int),
    ensures ({
        let raw=original(*old(pending),message,refusal);
        let (failure,failed,calls)=out;
        let n=calls.len();
        &&& final(pending).is_none()
        &&& failure.raw==raw
        &&& trace(initial as int,raw,overflow,replies@,calls@)
        &&& if memory(raw,marker) {
            n==0 && !failed && failure.handled==raw
        } else {
            &&& n<=capacity(initial as int)
            &&& failed ==> n==capacity(initial as int) && failure.handled==exhausted
            &&& !failed ==> n>0 && replies@[n-1].ok
                && failure.handled==selected(replies@[n-1].returns@)
        }
    }),
{
    let raw=match pending.take() {
        Some(v)=>v,
        None=>diagnostic(message,refusal),
    };
    if let Value::Token(id)=raw {
        if marker==Some(id) {
            return (Failure{raw,handled:raw},false,Vec::new());
        }
    }
    assert(!memory(raw,marker));
    retry(initial,raw,overflow,exhausted,replies)
}
}

verus! {
struct Fault {
    raw:Value,
    replies:Vec<Reply>,
}

struct Method {
    target:Option<Value>,
    fault:Option<Fault>,
}

// A recursive reference selects the first successful callback among the
// attempts permitted by the native depth. All later reports are ignored.
spec fn pick(rs:Seq<Reply>,start:int,stop:int,exhausted:Value) -> Value
    decreases stop-start,
{
    if start>=stop { exhausted }
    else if rs[start].ok { selected(rs[start].returns@) }
    else { pick(rs,start+1,stop,exhausted) }
}

proof fn first(rs:Seq<Reply>,i:int,stop:int,at:int,exhausted:Value)
    requires
        0<=i<=at<=stop<=rs.len(),
        at<stop ==> rs[at].ok,
        forall |j:int| i<=j<at ==> !(#[trigger] rs[j]).ok,
    ensures pick(rs,i,stop,exhausted)==if at==stop {exhausted} else {selected(rs[at].returns@)},
    decreases at-i,
{
    if i<at {
        assert(!rs[i].ok);
        first(rs,i+1,stop,at,exhausted);
    }
}

spec fn handled(f:Fault,d:usize,exhausted:Value) -> Failure {
    Failure{raw:f.raw,handled:pick(f.replies@,0,capacity(d as int),exhausted)}
}

fn resolve(f:&Fault,d:usize,overflow:Value,exhausted:Value) -> (out:Failure)
    requires f.replies.len()>=capacity(d as int),
    ensures out==handled(*f,d,exhausted),
{
    let (error,failed,calls)=retry(d,f.raw,overflow,exhausted,&f.replies);
    proof {
        let end=capacity(d as int);
        if failed {
            first(f.replies@,0,end,end,exhausted);
        } else {
            first(f.replies@,0,end,calls.len()-1,exhausted);
        }
    }
    error
}

spec fn report(m:Method,d:usize,exhausted:Value) -> super::Report {
    super::Report{method:m.target,replacement:match m.fault {
        Some(f)=>Some(handled(f,d,exhausted)),
        None=>None,
    }}
}

spec fn plan(ms:Seq<Method>,d:usize,exhausted:Value,n:nat) -> Seq<super::Report>
    decreases n,
{
    if n==0 {Seq::empty()}
    else {plan(ms,d,exhausted,(n-1) as nat).push(report(ms[n-1],d,exhausted))}
}

fn resolve_methods(ms:&[Method],d:usize,overflow:Value,exhausted:Value) -> (out:Vec<super::Report>)
    requires
        forall |j:int| 0<=j<ms.len() && (#[trigger] ms@[j]).fault.is_some() ==>
            ms@[j].fault.unwrap().replies.len()>=capacity(d as int),
    ensures out@==plan(ms@,d,exhausted,ms@.len()), out.len()==ms.len(),
{
    let mut reports=Vec::new();
    while reports.len()<ms.len()
        invariant
            reports.len()<=ms.len(),
            reports@==plan(ms@,d,exhausted,reports@.len()),
            forall |j:int| 0<=j<ms.len() && (#[trigger] ms@[j]).fault.is_some() ==>
                ms@[j].fault.unwrap().replies.len()>=capacity(d as int),
        decreases ms.len()-reports.len(),
    {
        let m=&ms[reports.len()];
        let error=match &m.fault {
            Some(f)=>Some(resolve(f,d,overflow,exhausted)),
            None=>None,
        };
        reports.push(super::Report{method:m.target,replacement:error});
        assert(reports@.last()==report(*m,d,exhausted));
    }
    reports
}

// The initial error can occur inside a normal close at a different
// depth. Subsequent replacements occur during protected recovery.
fn recover(stack:&mut super::CloseStack,handler:Value,initial:&Fault,ms:&[Method],
           entry:usize,recovery:usize,thread:usize,finalizing:bool,overflow:Value,exhausted:Value)
    -> (out:Option<(Vec<(bool,Value)>,Vec<super::Call>,Value)>)
    requires
        old(stack).registers.len()==old(stack).values.len()==ms.len()<usize::MAX,
        initial.replies.len()>=capacity(entry as int),
        forall |j:int| 0<=j<ms.len() && (#[trigger] ms@[j]).fault.is_some() ==>
            ms@[j].fault.unwrap().replies.len()>=capacity(recovery as int),
    ensures
        out.is_some(), final(stack).registers.len()==0, final(stack).values.len()==0,
        ({
            let initial=handled(*initial,entry,exhausted);
            let reports=plan(ms@,recovery,exhausted,ms@.len());
            let (events,calls,result)=out.unwrap();
            &&& events.len()==ms.len()+1 && calls.len()==ms.len()
            &&& events@.last().1==result && events@[0].0
            &&& result==super::latest(initial,reports,reports.len()).handled
            &&& super::ordered(calls@,old(stack).values@,reports,initial,Some(handler))
            &&& forall |j:int| 0<=j<ms.len() ==> (
                #[trigger] events@[j].1==calls@[j].error
                && events@[j+1].0==calls@[j].handler.is_some())
        }),
{
    let error=resolve(initial,entry,overflow,exhausted);
    let reports=resolve_methods(ms,recovery,overflow,exhausted);
    super::ordinary::agree(stack,handler,recovery,thread,finalizing,error,&reports)
}
}

verus! {
proof fn at(ms:Seq<Method>,d:usize,exhausted:Value,j:int,n:nat)
    requires 0<=j<n<=ms.len(),
    ensures plan(ms,d,exhausted,n).len()==n, plan(ms,d,exhausted,n)[j]==report(ms[j],d,exhausted),
    decreases n,
{
    if n>1 {
        if j+1<n { at(ms,d,exhausted,j,(n-1) as nat); }
        else { at(ms,d,exhausted,0,(n-1) as nat); }
    } else {
        assert(plan(ms,d,exhausted,0).len()==0);
    }
}

// The stack now contains live cell identities, not pre-selected method
// arguments. The j-th callback observes the heap at that same step.
fn recover_live(stack:&mut super::CloseStack,current:&[crate::Slot],heaps:&[Vec<Value>],
                handler:Value,initial:&Fault,ms:&[Method],entry:usize,recovery:usize,
                thread:usize,finalizing:bool,overflow:Value,exhausted:Value)
    -> (out:Option<(Vec<(bool,Value)>,Vec<super::Call>,Value)>)
    requires
        old(stack).registers.len()==old(stack).values.len()==ms.len()<usize::MAX,
        ms.len()<=heaps.len(),
        crate::sorted(old(stack).registers@),crate::live_close::ready(current@,heaps@),
        forall |j:int| 0<=j<old(stack).registers.len() ==>
            #[trigger] old(stack).registers@[j]<current.len(),
        initial.replies.len()>=capacity(entry as int),
        forall |j:int| 0<=j<ms.len() && (#[trigger] ms@[j]).fault.is_some() ==>
            ms@[j].fault.unwrap().replies.len()>=capacity(recovery as int),
    ensures
        out.is_some(), final(stack).registers.len()==0, final(stack).values.len()==0,
        ({
            let initial=handled(*initial,entry,exhausted);
            let reports=plan(ms@,recovery,exhausted,ms@.len());
            let (events,calls,result)=out.unwrap();
            &&& events.len()==ms.len()+1 && calls.len()==ms.len()
            &&& events@.last().1==result && events@[0].0
            &&& result==super::latest(initial,reports,reports.len()).handled
            &&& forall |j:int| 0<=j<ms.len() ==> (
                #[trigger] calls@[j].value==crate::live_close::sample(old(stack).registers@,current@,heaps@,j)
                && calls@[j].method==super::target(ms@[j].target)
                && calls@[j].error==super::latest(initial,reports,j as nat).handled
                && events@[j].1==calls@[j].error
                && events@[j+1].0==ms@[j].fault.is_some())
        }),
{
    let mut live=crate::live_close::project(stack,current,heaps)?;
    let ghost items=live.values@;
    let (events,calls,result)=recover(&mut live,handler,initial,ms,entry,recovery,
                                       thread,finalizing,overflow,exhausted)?;
    let ghost reports=plan(ms@,recovery,exhausted,ms@.len());
    let ghost start=handled(*initial,entry,exhausted);
    assert forall |j:int| 0<=j<ms.len() implies (
        #[trigger] calls@[j].value==crate::live_close::sample(old(stack).registers@,current@,heaps@,j)
        && calls@[j].method==super::target(ms@[j].target)
        && calls@[j].error==super::latest(start,reports,j as nat).handled
        && events@[j].1==calls@[j].error
        && events@[j+1].0==ms@[j].fault.is_some()) by {
        at(ms@,recovery,exhausted,j,ms@.len());
        assert(calls@[j].method==super::target(reports[j].method));
        assert(events@[j].1==calls@[j].error);
        assert(calls@[j].value==items[items.len()-1-j]);
    }
    Some((events,calls,result))
}
}

verus! {
    fn overflow_site(previous: Option<Vec<u8>>, success: bool, location: Vec<u8>) -> (out: Option<Vec<u8>>)
        ensures out==if success {None} else if previous.is_some() {previous} else {Some(location)},
    {
        // START RUST
        if success {
            None
        } else if previous.is_some() {
            previous
        } else {
            Some(location)
        }
        // END RUST
    }

// Frames are ordered from outermost to innermost. None denotes success,
// which absorbs failures below it. Some(empty) is a native throw.
spec fn origin(frames:Seq<Option<Vec<u8>>>,i:int) -> Option<Vec<u8>>
    decreases frames.len()-i,
{
    if i>=frames.len() || frames[i].is_none() {None}
    else if i+1<frames.len() && frames[i+1].is_some() {origin(frames,i+1)}
    else {frames[i]}
}

proof fn present(frames:Seq<Option<Vec<u8>>>,i:int)
    requires 0<=i<=frames.len(),
    ensures origin(frames,i).is_some()==(i<frames.len() && frames[i].is_some()),
    decreases frames.len()-i,
{
    if i<frames.len() {present(frames,i+1);}
}

fn propagate(mut frames:Vec<Option<Vec<u8>>>) -> (out:Option<Vec<u8>>)
    ensures out==origin(frames@,0),
{
    let ghost all=frames@;
    let mut site=None;
    while !frames.is_empty()
        invariant
            frames.len()<=all.len(), frames@==all.take(frames.len() as int),
            site==origin(all,frames.len() as int),
        decreases frames.len(),
    {
        let event=frames.pop()?;
        proof {
            present(all,frames.len()+1);
            assert(event==all[frames.len() as int]);
            assert(frames@ =~= all.take(frames.len() as int));
        }
        site=match event {
            Some(line)=>overflow_site(site,false,line),
            None=>overflow_site(site,true,Vec::new()),
        };
    }
    site
}
}

#[path = "lookup.rs"]
mod lookup;
