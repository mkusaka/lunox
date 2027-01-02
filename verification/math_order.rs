//! Ordered selection and the observable C argument window of math.min/max.
//! Values in the caller are opaque identities. A callback can edit every
//! slot but cannot change its caller's arity. It may throw any error.
#![feature(proc_macro_hygiene)]
use vstd::prelude::*;

#[path = "../src/kernels/extreme_scan.rs"]
mod scan;
use scan::ExtremeScan;

verus! {
    spec fn earliest(a:Seq<i64>, maximum:bool, best:int, n:int) -> bool {
        &&& 0<=best<n<=a.len()
        &&& forall |k:int| 0<=k<n ==> {
            let x=#[trigger] a[k];
            &&& (if maximum { x<=a[best] } else { x>=a[best] })
            &&& (x==a[best] ==> best<=k)
        }
    }

    // The fixed integer path has a strict total order. In particular,
    // scanning an equal key cannot change the identity of the first winner.
    fn integers(a:&Vec<i64>, maximum:bool) -> (best:usize)
        requires a.len()>0,
        ensures earliest(a@, maximum, best as int, a.len() as int),
    {
        let mut scan = ExtremeScan::new(maximum);
        assert(earliest(a@, maximum, 0, 1));
        while scan.next<a.len()
            invariant
                1<=scan.next<=a.len(),
                scan.maximum == maximum,
                earliest(a@, maximum, scan.best as int, scan.next as int),
            decreases a.len()-scan.next,
        {
            let i=scan.next;
            let old_best=scan.best;
            let (left,right)=scan.operands();
            let better=a[left]<a[right];
            scan.accept(better);
            let best=scan.best;
            assert forall |k:int| 0<=k<i+1 implies {
                let x=#[trigger] a@[k];
                &&& (if maximum { x<=a@[best as int] } else { x>=a@[best as int] })
                &&& (x==a@[best as int] ==> best<=k)
            } by {
                if k<i {
                    assert(earliest(a@, maximum, old_best as int, i as int));
                    assert(a@[k]==a@[old_best as int] ==> old_best<=k);
                }
            }
        }
        scan.best
    }

    // Slot i is compared against a winner chosen from 0..i. The window
    // is sampled before calling __lt, while the returned index refers to
    // the slots after that call. Individual values need not be stable.
    spec fn selected_index(a:Seq<i64>, maximum:bool, best:int, i:int) -> int {
        let (left,right)=if maximum { (best,i) } else { (i,best) };
        if a[left]<a[right] { i } else { best }
    }

    proof fn compare_next(a:Seq<i64>, maximum:bool, best:int, i:int)
        requires earliest(a, maximum, best, i), i<a.len(),
        ensures earliest(a, maximum, selected_index(a,maximum,best,i), i+1),
                a[best]==a[i] ==> selected_index(a,maximum,best,i)==best,
    {
        let w=selected_index(a,maximum,best,i);
        assert forall |k:int| 0<=k<i+1 implies {
            let x=#[trigger] a[k];
            &&& (if maximum { x<=a[w] } else { x>=a[w] })
            &&& (x==a[w] ==> w<=k)
        } by {
            if k<i {
                assert(a[k]==a[best] ==> best<=k);
            }
        }
    }

    // Restrict only comparisons against the selected slot in the already
    // visited prefix. Unvisited positions can change independently.
    spec fn preserves(a:Seq<i64>,b:Seq<i64>,w:int,n:int) -> bool {
        forall |k:int| 0<=k<n ==> {
            let old_value=#[trigger] a[k];
            &&& (old_value<a[w] ==> b[k]<b[w])
            &&& (old_value>a[w] ==> b[k]>b[w])
            &&& (old_value==a[w] ==> b[k]==b[w])
        }
    }

    proof fn migrate(a:Seq<i64>,b:Seq<i64>,maximum:bool,w:int,n:int)
        requires earliest(a,maximum,w,n), b.len()==a.len(), preserves(a,b,w,n),
        ensures earliest(b,maximum,w,n),
    {
        assert forall |k:int| 0<=k<n implies {
            let x=#[trigger] b[k];
            &&& (if maximum { x<=b[w] } else { x>=b[w] })
            &&& (x==b[w] ==> w<=k)
        } by {
            assert(a[k]==a[w] ==> w<=k);
            assert(a[k]<a[w] ==> b[k]<b[w]);
            assert(a[k]>a[w] ==> b[k]>b[w]);
        }
    }

    spec fn recorded(windows:Seq<Seq<i64>>,choices:Seq<int>,maximum:bool,i:int) -> bool {
        choices[i]==selected_index(windows[i],maximum,choices[i-1],i)
    }

    // windows[i] is the image after i arguments have been processed.
    // At count=choices.len() this establishes the earliest winner of the
    // final window, including the one-argument case without a callback.
    proof fn changing(windows:Seq<Seq<i64>>,choices:Seq<int>,maximum:bool,count:int)
        requires
            1<=count<=choices.len(),
            windows.len()==choices.len()+1,
            choices[0]==0,
            forall |i:int| 1<=i<=choices.len() ==> #[trigger] windows[i].len()==choices.len(),
            forall |i:int| 1<=i<choices.len() ==> #[trigger] recorded(windows,choices,maximum,i),
            forall |i:int| 1<=i<choices.len() ==>
                #[trigger] preserves(windows[i],windows[i+1],choices[i],i+1),
        ensures earliest(windows[count],maximum,choices[count-1],count),
        decreases count,
    {
        if count==1 {
            assert(earliest(windows[1],maximum,0,1));
        } else {
            let i=count-1;
            changing(windows,choices,maximum,i);
            compare_next(windows[i],maximum,choices[i-1],i);
            assert(recorded(windows,choices,maximum,i));
            assert(choices[i]==selected_index(windows[i],maximum,choices[i-1],i));
            assert(preserves(windows[i],windows[i+1],choices[i],i+1));
            migrate(windows[i],windows[i+1],maximum,choices[i],i+1);
        }
    }

    // Without that hypothesis a callback can force a tie after __lt
    // already chose slot 1. The VM cannot replay the callback.
    proof fn tie_after_comparison(maximum:bool)
        ensures ({
            let a=if maximum { seq![0i64,1i64] } else { seq![2i64,1i64] };
            let b=seq![1i64,1i64];
            &&& selected_index(a,maximum,0,1)==1
            &&& !preserves(a,b,1,2)
            &&& !earliest(b,maximum,1,2)
            &&& earliest(b,maximum,0,2)
        }),
    {
        let a=if maximum { seq![0i64,1i64] } else { seq![2i64,1i64] };
        let b=seq![1i64,1i64];
        assert(a[0]!=a[1]);
        assert(b[0]==b[1]);
    }

    // A successful callback supplies zero or more results. Only nil and
    // false are falsey. Other includes zero, empty strings and all objects.
    enum Output { Nil, Bool(bool), Other(int) }
    spec fn truth(v:Output) -> bool {
        match v {
            Output::Nil => false,
            Output::Bool(b) => b,
            Output::Other(_) => true,
        }
    }

    spec fn window(a:Seq<int>, live:Option<Seq<int>>) -> Seq<int> {
        match live { None => a, Some(slots) => slots }
    }

    spec fn operands(a:Seq<int>, live:Option<Seq<int>>, maximum:bool,
                     best:int, i:int) -> (int,int) {
        let (left,right)=if maximum { (best,i) } else { (i,best) };
        let slots=window(a,live);
        (slots[left],slots[right])
    }

    enum Operation {
        Ready(bool),
        Invalid(int),
        Returned(Seq<int>,Seq<Output>),
        Threw(Seq<int>,Seq<int>,int),
    }
    enum Transition {
        Advance(Option<Seq<int>>,int),
        PrimitiveFailure(Seq<int>,int),
        CallbackFailure(Seq<int>,Seq<int>,int),
    }

    spec fn step(a:Seq<int>,live:Option<Seq<int>>,best:int,i:int,
                 op:Operation) -> Transition {
        match op {
            Operation::Ready(better) => Transition::Advance(live, if better {i} else {best}),
            Operation::Invalid(e) => Transition::PrimitiveFailure(window(a,live),e),
            Operation::Threw(after,owned,e) => Transition::CallbackFailure(after,owned,e),
            Operation::Returned(after,values) => {
                let better=values.len()>0 && truth(values[0]);
                Transition::Advance(Some(after), if better {i} else {best})
            }
        }
    }

    // Composition across the first callback, later primitive comparisons
    // and later callbacks. No ordering assumption is made about __lt.
    proof fn advance(a:Seq<int>,live:Option<Seq<int>>,maximum:bool,best:int,i:int,
                     op:Operation)
        requires
            window(a,live).len()==a.len(),
            0<=best<i<a.len(),
            match op {
                Operation::Returned(after,_) => after.len()==a.len(),
                _ => true
            },
        ensures
            match step(a,live,best,i,op) {
                Transition::Advance(next,w) => {
                    let slots=window(a,next);
                    &&& slots.len()==a.len()
                    &&& 0<=w<i+1
                    &&& (i+1<a.len() ==> operands(a,next,maximum,w,i+1)==
                        (if maximum { (slots[w],slots[i+1]) } else { (slots[i+1],slots[w]) }))
                    &&& match op {
                        Operation::Ready(better) => next==live && w==(if better {i} else {best}),
                        Operation::Returned(after,values) => {
                            &&& slots==after
                            &&& if values.len()==0 || values[0]==Output::Nil || values[0]==Output::Bool(false) {
                                w==best && slots[w]==after[best]
                            } else {
                                w==i && slots[w]==after[i]
                            }
                        },
                        _ => false,
                    }
                },
                Transition::PrimitiveFailure(slots,e) =>
                    op==Operation::Invalid(e) && slots==window(a,live),
                Transition::CallbackFailure(after,owned,e) =>
                    op==Operation::Threw(after,owned,e),
            },
    {
        match op {
            Operation::Returned(_,values) => {
                if values.len()>0 {
                    match values[0] {
                        Output::Nil => {},
                        Output::Bool(_) => {},
                        Output::Other(_) => {},
                    }
                }
            },
            _ => {},
        }
    }
}

// BEGIN math_extreme
// fn math_extreme(
//     &mut self,
//     name: &str,
//     args: Values,
//     caller: Option<gc::Mark>,
// ) -> Result<Values> {
//     if args.is_empty() {
//         return self.base_argument(name, args, 1, None);
//     }
//     let mut live: Option<locals::Bindings> = None;
//     let mut scan = ExtremeScan::new(name == "math.max");
//     loop {
//         let step = self.scan_extreme(&mut scan, args.len(), |i| match &live {
//             Some(slots) => slots[i].1.borrow().clone(),
//             None => args[i].clone(),
//         });
//         let (target, operands) = match step {
//             Ok(ExtremeStep::Winner(value)) => return Ok(vec![value]),
//             Ok(ExtremeStep::Compare(target, operands)) => (target, operands),
//             Err(message) => {
//                 let values = live.map_or(args, |slots| {
//                     slots
//                         .iter()
//                         .map(|(_, slot)| slot.borrow().clone())
//                         .collect()
//                 });
//                 return self.primitive_failure(values, message);
//             }
//         };
//         if live.is_none() {
//             if self
//                 .debug_state
//                 .locals
//                 .last()
//                 .is_some_and(|frame| frame.bindings.is_empty())
//             {
//                 self.debug_state.retain_native(args.iter().cloned());
//             }
//             if let Some(frame) = self.debug_state.locals.last()
//                 && frame.bindings.len() == args.len()
//             {
//                 if let Some(caller) = caller {
//                     self.roots.restore(caller);
//                 }
//                 frame.root_for_hook(&mut self.roots);
//                 live = Some(frame.bindings.clone());
//             }
//         }
//         // A native caller has no LT instruction to name __lt.
//         let mark = self.roots.mark();
//         let values = if live.is_some()
//             && self.standalone_library_callbacks()
//             && native_call_full(self.native_depth, self.sync_dispatches).is_none()
//         {
//             self.run_unnamed_library_callback(target, operands)
//         } else {
//             self.native_library_transfer(target, operands, live.is_some())
//         };
//         self.roots.restore(mark);
//         scan.accept(values?.first().is_some_and(truth));
//     }
// }
// END math_extreme
