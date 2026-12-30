//! Closing the main thread after os.exit(status,true). The exit guard
//! has been suspended. Each report supplies the resulting error object,
//! including a message for implicit failures. No nested exit is requested.
use super::{Value,Values,close_arguments};
use vstd::prelude::*;

verus! {
spec fn latest(initial:Option<Value>,reports:Seq<Option<Value>>,n:nat) -> Option<Value>
    decreases n,
{
    if n==0 {initial}
    else if reports[n-1].is_some() {reports[n-1]}
    else {latest(initial,reports,(n-1) as nat)}
}

spec fn arguments(resource:Value,error:Option<Value>,diagnostic:Value) -> Seq<Value> {
    match error {
        None=>seq![resource],
        Some(Value::Nil)=>seq![resource,diagnostic],
        Some(e)=>seq![resource,e],
    }
}

spec fn ordered(entries:Seq<Value>,reports:Seq<Option<Value>>,
                initial:Option<Value>,diagnostic:Value,trace:Seq<Values>) -> bool {
    forall |j:int| 0<=j<trace.len() ==> (#[trigger] trace[j])@
        ==arguments(entries[entries.len()-1-j],latest(initial,reports,j as nat),diagnostic)
}

// The runtime carries the exit marker in the error channel. It must
// not become a second argument while clean_exit is true.
fn shutdown(entries:&[Value],reports:&[Option<Value>],initial:Option<Value>,diagnostic:Value)
    -> (out:(Vec<Values>,Option<Value>))
    requires entries.len()==reports.len(), diagnostic!=Value::Nil,
    ensures
        out.0.len()==entries.len(),
        ordered(entries@,reports@,initial,diagnostic,out.0@),
        out.1==latest(initial,reports@,reports@.len()),
{
    let mut pending=initial;
    let mut clean_exit=pending.is_none();
    let mut trace:Vec<Values>=Vec::new();
    while trace.len()<entries.len()
        invariant
            trace.len()<=entries.len()==reports.len(),
            clean_exit==pending.is_none(),
            pending==latest(initial,reports@,trace@.len()),
            ordered(entries@,reports@,initial,diagnostic,trace@),
        decreases entries.len()-trace.len(),
    {
        let i=trace.len();
        let resource=entries[entries.len()-1-i];
        let arg=if clean_exit {None}
            else if matches!(pending,Some(Value::Nil)) {Some(diagnostic)}
            else {pending};
        let args=close_arguments(resource,arg);
        let ghost before=trace@;
        trace.push(args);
        assert forall |j:int| 0<=j<trace.len() implies (#[trigger] trace@[j])@
            ==arguments(entries@[entries.len()-1-j],latest(initial,reports@,j as nat),diagnostic)
            by {
                if j<i {assert(before[j]==trace@[j]);}
            }
        if reports[i].is_some() {
            pending=reports[i];
            clean_exit=false;
        }
    }
    (trace,pending)
}
}
