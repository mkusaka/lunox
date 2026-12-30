//! Debugger view of ordinary xpcall frames, from capture through the
//! protection boundary. A frame projects the function, source position,
//! mutable binding identities and lexical name. None denotes a rendered
//! heap position without an inspectable activation.
use vstd::prelude::*;

verus! {
    type CallSite=(u64,u64); // position and lexical name
    type Frame=(u64,CallSite,u64);

    spec fn restorable(trace:Seq<Option<Frame>>, overflow:bool) -> bool {
        !overflow && forall |i:int| 0<=i<trace.len() ==> #[trigger] trace[i] != None
    }

    spec fn extension(before:Seq<Frame>,added:Seq<Option<Frame>>,after:Seq<Frame>) -> bool {
        &&& after.len()==before.len()+added.len()
        &&& forall |i:int| 0<=i<after.len() ==> {
            let row=#[trigger] after[i];
            if i<before.len() { row==before[i] }
            else { Some(row)==added[after.len()-1-i] }
        }
    }

    // Model the entire finalizer batch as arbitrary writes, including
    // any early exit. The caller retains ownership of all saved objects.
    fn isolate<T,E>(trace:&mut Option<T>, insertion:&mut Option<usize>,
                    overflow:&mut Option<E>, effects:(Option<T>,Option<usize>,Option<E>))
        ensures *final(trace)==*old(trace), *final(insertion)==*old(insertion),
                *final(overflow)==*old(overflow),
    {
        let failed=trace.take();
        let failed_at=insertion.take();
        let overflow_site=overflow.take();
        assert(*trace==None && *insertion==None && *overflow==None);
        *trace=effects.0;
        *insertion=effects.1;
        *overflow=effects.2;
        *trace=failed;
        *insertion=failed_at;
        *overflow=overflow_site;
    }

    fn expose(live:&mut Vec<Frame>,trace:&mut Vec<Option<Frame>>,overflow:bool)
        -> (ok:bool)
        requires old(live).len()+old(trace).len()<=usize::MAX,
        ensures
            ok==restorable(old(trace)@,overflow),
            ok ==> final(trace).len()==0 && extension(old(live)@,old(trace)@,final(live)@),
            !ok ==> final(trace)@==old(trace)@ && final(live)@==old(live)@,
    {
        if overflow {return false;}
        let mut i=0usize;
        while i<trace.len()
            invariant
                !overflow, i<=trace.len(), trace@==old(trace)@, live@==old(live)@,
                forall |j:int| 0<=j<i ==> #[trigger] trace@[j]!=None,
            decreases trace.len()-i,
        {
            if trace[i].is_none() {
                assert(!restorable(trace@,overflow));
                return false;
            }
            i+=1;
        }
        assert(restorable(old(trace)@,overflow));
        let base=live.len();
        let count=trace.len();
        while trace.len()>0
            invariant
                restorable(old(trace)@,overflow),
                base==old(live).len(), count==old(trace).len(),
                base+count<=usize::MAX,
                trace.len()<=count, live.len()+trace.len()==base+count,
                trace@==old(trace)@.take(trace.len() as int),
                forall |j:int| 0<=j<live.len() ==> {
                    let row=#[trigger] live@[j];
                    if j<base {row==old(live)@[j]}
                    else {Some(row)==old(trace)@[base+count-1-j]}
                },
            decreases trace.len(),
        {
            let ghost last=trace.len()-1;
            assert(trace@[last]==old(trace)@[last]);
            assert(trace@[last]!=None);
            let frame=trace.pop().unwrap().unwrap();
            assert(trace@ =~= old(trace)@.take(last));
            live.push(frame);
        }
        true
    }

    // The handler that threw remains below all of its children and
    // above all the original failed calls. This composition can be
    // repeated at any retry depth, including empty child traces.
    proof fn retry(before:Seq<Frame>,first:Seq<Option<Frame>>,active:Seq<Frame>,
                   handler:Frame,children:Seq<Option<Frame>>,after:Seq<Frame>)
        requires
            extension(before,first,active),
            extension(active.push(handler),children,after),
        ensures extension(before,children+seq![Some(handler)]+first,after),
    {
        let combined=children+seq![Some(handler)]+first;
        assert forall |i:int| 0<=i<after.len() implies {
            let row=#[trigger] after[i];
            if i<before.len() {row==before[i]}
            else {Some(row)==combined[after.len()-1-i]}
        } by {
            let j=after.len()-1-i;
            if i<active.len() {
                assert(after[i]==active.push(handler)[i]);
                assert(after[i]==active[i]);
                if i>=before.len() {
                    assert(Some(active[i])==first[active.len()-1-i]);
                    assert(combined[j]==first[active.len()-1-i]);
                }
            } else if i==active.len() {
                assert(after[i]==active.push(handler)[i]);
                assert(combined[j]==Some(handler));
            } else {
                assert(combined[j]==children[j]);
            }
        }
    }

    // Once handler and any recursive attempts return, popping to the
    // original base cannot remove or reorder a protected caller.
    proof fn cleanup(before:Seq<Frame>,trace:Seq<Option<Frame>>,active:Seq<Frame>,
                     attempts:Seq<Frame>)
        requires extension(before,trace,active),
        ensures (active+attempts).take(before.len() as int)==before,
    {
        assert((active+attempts).take(before.len() as int) =~= before);
    }
}

// BEGIN restore_handler_frames
// pub(in crate::vm) fn restore_handler_frames(&mut self) {
//     let state = &mut self.debug_state;
//     let Some(trace) = &mut state.failed else {
//         return;
//     };
//     if state.failed_at.is_some() || trace.iter().any(|entry| entry.activation.is_none()) {
//         return;
//     }
//     // Failed frames arrive innermost first. Materialize shared slots
//     // before publishing the frame so a handler can edit a binding,
//     // collect, and inspect the new value again.
//     while let Some(entry) = trace.pop() {
//         let Some(mut frame) = entry.activation else {
//             break;
//         };
//         frame.locals.materialize();
//         frame.locals.root_for_hook(&mut self.roots);
//         self.roots.value(&frame.function);
//         state.stack.push(frame.function);
//         state.sites.push(frame.site);
//         state.locals.push(frame.locals);
//     }
// }
// END restore_handler_frames
