//! Lua 5.5 stores the __call redirect count in a four-bit field.
//! Prove handler precedence, receiver ordering and the exact boundary.
use vstd::prelude::*;

verus! {
    fn argument_position(index: usize, extra: usize, method: bool) -> (out: Option<usize>)
        ensures
            out.is_none() == (index<=extra),
            (out==Some(0)) == (method && index==extra+1),
            match out {
                None=>true,
                Some(n)=>n+extra+(if method { 1int } else { 0int })==index,
            },
    {
        // START RUST
        if index <= extra {
            None
        } else if method {
            Some(index - extra - 1)
        } else {
            Some(index - extra)
        }
        // END RUST
    }

    fn next_redirect(count: u8) -> (out: Option<u8>)
        ensures
            count>=15 ==> out.is_none(),
            count<15 ==> out==Some((count+1) as u8) && out.unwrap()<=15,
    {
        // START RUST
        if count >= 15 { None } else { Some(count + 1) }
        // END RUST
    }

    // BEGIN REDIRECT
    // pub(super) fn call_redirect(&self, value: &Value, redirects: &mut u8) -> Result<Value, String> {
    //     let next = self
    //         .metamethod(value, "__call")
    //         .ok_or_else(|| self.typed_message(b"attempt to call a ", value, b" value"))?;
    //     *redirects = next_redirect(*redirects).ok_or("'__call' chain too long")?;
    //     Ok(next)
    // }
    // END REDIRECT

    enum Target { Callable, Missing, Forward(int) }
    type Heap = spec_fn(int) -> Target;
    enum Result { Invoke(int,Seq<int>,nat), TypeError(int), TooLong }

    spec fn resolve(h:Heap,callee:int,args:Seq<int>,count:nat) -> Result
        decreases 15-count,
    {
        match h(callee) {
            Target::Callable => Result::Invoke(callee,args,count),
            Target::Missing => Result::TypeError(callee),
            Target::Forward(next) => if count>=15 { Result::TooLong }
                else { resolve(h,next,args.insert(0,callee),count+1) },
        }
    }

    // BEGIN PREFLIGHT
    // pub(super) fn check_call_chain(&self, value: &Value) -> Result<Value, String> {
    //     let mut redirects = 0;
    //     let mut receiver = self.call_redirect(value, &mut redirects)?;
    //     while !matches!(receiver, Value::Function(_) | Value::Native(_)) {
    //         receiver = self.call_redirect(&receiver, &mut redirects)?;
    //     }
    //     Ok(receiver)
    // }
    // END PREFLIGHT

    // A preflight walks the same raw handlers as dispatch without
    // inserting receivers. Only a successful walk can select a C peer.
    spec fn preflight(h:Heap,callee:int,count:nat) -> Option<int>
        decreases 15-count,
    {
        match h(callee) {
            Target::Callable => Some(callee),
            Target::Missing => None,
            Target::Forward(next) => if count>=15 { None }
                else { preflight(h,next,count+1) },
        }
    }

    proof fn preflight_dispatch(h:Heap,callee:int,args:Seq<int>,count:nat)
        requires count<=15,
        ensures preflight(h,callee,count)==match resolve(h,callee,args,count) {
            Result::Invoke(id,_,_) => Some(id),
            Result::TypeError(_) | Result::TooLong => None,
        },
        decreases 15-count,
    {
        if let Target::Forward(next)=h(callee) {
            if count<15 {
                preflight_dispatch(h,next,args.insert(0,callee),count+1);
            }
        }
    }

    proof fn preflight_peer(h:Heap,callee:int,args:Seq<int>,peers:Set<int>)
        ensures
            match preflight(h,callee,0) {
                Some(id)=>peers.contains(id),
                None=>false,
            } == match resolve(h,callee,args,0) {
                Result::Invoke(id,_,_)=>peers.contains(id),
                _=>false,
            },
    {
        preflight_dispatch(h,callee,args,0);
        match resolve(h,callee,args,0) {
            Result::Invoke(_,_,_)=>{},
            _=>{},
        }
    }

    // A path lists forwarded receivers in traversal order, excluding
    // the terminal target. Duplicates are allowed, including cycles.
    spec fn follows(h:Heap,route:Seq<int>,last:int) -> bool {
        forall|i:int| 0<=i<route.len() ==> h(#[trigger] route[i])==
            Target::Forward(if i+1<route.len() { route[i+1] } else { last })
    }

    spec fn head(route:Seq<int>,last:int) -> int {
        if route.len()==0 { last } else { route[0] }
    }

    spec fn arguments(route:Seq<int>,args:Seq<int>) -> Seq<int> {
        Seq::new(route.len(),|i:int| route[route.len()-1-i]) + args
    }

    proof fn prepend(route:Seq<int>,args:Seq<int>)
        requires route.len()>0,
        ensures arguments(route,args)==arguments(route.drop_first(),args.insert(0,route[0])),
    {
        let rest=route.drop_first();
        assert(arguments(route,args) =~= arguments(rest,args.insert(0,route[0]))) by {
            assert forall|i:int| 0<=i<arguments(route,args).len() implies
                #[trigger] arguments(route,args)[i]==arguments(rest,args.insert(0,route[0]))[i] by {
                if i<rest.len() {
                    assert(rest[rest.len()-1-i]==route[route.len()-1-i]);
                } else if i>=route.len() {
                    assert(args.insert(0,route[0])[i-rest.len()]==args[i-route.len()]);
                }
            }
        }
    }

    proof fn route_result(h:Heap,route:Seq<int>,last:int,args:Seq<int>,count:nat)
        requires follows(h,route,last),count<=15,
        ensures
            count+route.len()<=15 ==> resolve(h,head(route,last),args,count)
                ==resolve(h,last,arguments(route,args),count+route.len()),
            count+route.len()>15 ==> resolve(h,head(route,last),args,count)==Result::TooLong,
        decreases route.len(),
    {
        if route.len()==0 {
            assert(arguments(route,args) =~= args);
        } else {
            let rest=route.drop_first();
            assert(h(route[0])==Target::Forward(head(rest,last)));
            if count<15 {
                assert forall|i:int| 0<=i<rest.len() implies h(#[trigger] rest[i])==
                    Target::Forward(if i+1<rest.len() { rest[i+1] } else { last }) by {
                    assert(rest[i]==route[i+1]);
                }
                prepend(route,args);
                route_result(h,rest,last,args.insert(0,route[0]),count+1);
            }
        }
    }

    // BEGIN PEER
    // fn peer_entry(&mut self, mut target: Value, args: &mut Values) -> Result<(Value, u8)> {
    //     let mut redirects = 0;
    //     while !matches!(target, Value::Function(_) | Value::Native(_)) {
    //         let method = self.call_redirect(&target, &mut redirects)?;
    //         args.insert(0, target);
    //         target = method;
    //         self.roots.value(&target);
    //     }
    //     if let Some(frame) = self.debug_state.stack.last_mut() {
    //         *frame = target.clone();
    //     }
    //     if let Some(locals) = self.debug_state.locals.last_mut() {
    //         locals.redirects = redirects;
    //     }
    //     Ok((target, redirects))
    // }
    // END PEER

    // Raw lookup finishes before the entry hook. The hook may change
    // every handler and replace all arguments. A retained C function
    // stays callable and cannot be redirected by the changed heap.
    proof fn peer_hook(before:Heap,after:Heap,route:Seq<int>,peer:int,args:Seq<int>,
                       hook:spec_fn(Seq<int>)->Seq<int>)
        requires follows(before,route,peer),route.len()<=15,
            before(peer)==Target::Callable,after(peer)==Target::Callable,
        ensures
            preflight(before,head(route,peer),0)==Some(peer),
            match resolve(before,head(route,peer),args,0) {
                Result::Invoke(id,actual,extra)=>
                    resolve(after,id,hook(actual),extra)
                    ==Result::Invoke(peer,hook(arguments(route,args)),route.len()),
                _=>false,
            },
    {
        route_result(before,route,peer,args,0);
        preflight_dispatch(before,head(route,peer),args,0);
    }

    // The terminal non-function is preceded by the newly inserted
    // target on exhaustion. A missing raw handler pushes no slot.
    spec fn inserted(h:Heap,last:int) -> Seq<int> {
        match h(last) {
            Target::Forward(next) => seq![next],
            _ => Seq::empty(),
        }
    }

    spec fn failed_base(prefix:Seq<int>,last:int,actual:Seq<int>,error:int,oom:bool) -> Seq<int> {
        let slots=prefix.push(last)+actual;
        if oom {slots} else {slots.push(error)}
    }

    spec fn saved_slot(slots:Seq<int>,start:int,i:int) -> int {
        slots[start+i]
    }

    proof fn failed_resume(h:Heap,prefix:Seq<int>,route:Seq<int>,last:int,args:Seq<int>,error:int,oom:bool)
        requires
            follows(h,route,last),route.len()<=15,
            h(last)==Target::Missing || (route.len()==15 && h(last) is Forward),
        ensures
            resolve(h,head(route,last),args,0)==if h(last)==Target::Missing {
                Result::TypeError(last)
            } else { Result::TooLong },
            ({
                let slots=failed_base(prefix+inserted(h,last),last,arguments(route,args),error,oom).push(error);
                let start=prefix.len() as int+inserted(h,last).len()+1;
                &&& slots.len()==start+route.len()+args.len()+(if oom {1int} else {2int})
                &&& slots.take(prefix.len() as int)==prefix
                &&& slots[start-1]==last
                &&& match h(last) {
                    Target::Forward(next) => start==prefix.len()+2 && slots[prefix.len() as int]==next,
                    _ => start==prefix.len()+1,
                }
                &&& forall |i:int| 0<=i<route.len() ==> #[trigger] saved_slot(slots,start,i)==route[route.len()-1-i]
                &&& forall |i:int| 0<=i<args.len() ==> #[trigger] saved_slot(slots,start+route.len(),i)==args[i]
                &&& slots.last()==error
                &&& (!oom ==> slots[slots.len()-2]==error)
            }),
    {
        route_result(h,route,last,args,0);
        let actual=arguments(route,args);
        let slots=failed_base(prefix+inserted(h,last),last,actual,error,oom).push(error);
        let start=prefix.len() as int+inserted(h,last).len()+1;
        let front=prefix+inserted(h,last);
        let before=front.push(last)+actual;
        assert(slots.take(before.len() as int) =~= before);
        assert(slots.take(prefix.len() as int) =~= prefix);
        assert(slots[start-1]==last);
        if let Target::Forward(next)=h(last) {
            assert(inserted(h,last)[0]==next);
            assert(front[prefix.len() as int]==next);
            assert(slots[prefix.len() as int]==next);
        }
        assert forall |i:int| 0<=i<route.len() implies
            #[trigger] saved_slot(slots,start,i)==route[route.len()-1-i] by {
            assert(slots[start+i]==actual[i]);
            assert(actual[i]==route[route.len()-1-i]);
        }
        assert forall |i:int| 0<=i<args.len() implies
            #[trigger] saved_slot(slots,start+route.len(),i)==args[i] by {
            assert(slots[start+route.len()+i]==actual[route.len()+i]);
            assert(actual[route.len()+i]==args[i]);
        }
    }

    // BEGIN SEARCHER
    // pub(super) fn rejected_searcher(&self, target: &Value) -> Option<super::Values> {
    //     let base = self.debug_state.require_base?;
    //     if matches!(target, Value::Function(_) | Value::Native(_))
    //         || base != self.debug_state.stack.len().checked_sub(1)?
    //     {
    //         return None;
    //     }
    //     let mut chain = vec![target.clone()];
    //     let mut redirects = 0;
    //     while let Some(next) = self.metamethod(chain.last()?, "__call") {
    //         chain.push(next);
    //         // The receiver is already on the stack at the chain limit.
    //         let Some(depth) = next_redirect(redirects) else {
    //             break;
    //         };
    //         if matches!(chain.last()?, Value::Function(_) | Value::Native(_)) {
    //             return None;
    //         }
    //         redirects = depth;
    //     }
    //     chain.reverse();
    //     Some(chain)
    // }
    // END SEARCHER

    // A rejected module searcher has a four-slot prefix and a
    // single name argument. Reverse the observed lookup path, including
    // the terminal insertion, to reconstruct luaD_precall's slots.
    proof fn rejected_searcher(h:Heap,prefix:Seq<int>,route:Seq<int>,last:int,
                               name:int,error:int,oom:bool)
        requires
            prefix.len()==4, follows(h,route,last), route.len()<=15,
            h(last)==Target::Missing || (route.len()==15 && h(last) is Forward),
        ensures ({
            let path=route.push(last)+inserted(h,last);
            let row=prefix+arguments(path,seq![name]);
            let slots=failed_base(prefix+inserted(h,last),last,arguments(route,seq![name]),error,oom).push(error);
            &&& slots.take(row.len() as int)==row
            &&& slots[3]==prefix[3]
            &&& slots[row.len()-1]==name
            &&& slots.len()==row.len()+(if oom {1int} else {2int})
            &&& h(last) is Forward && !oom ==> slots.len()==24
        }),
    {
        failed_resume(h,prefix,route,last,seq![name],error,oom);
        let path=route.push(last)+inserted(h,last);
        let row=prefix+arguments(path,seq![name]);
        let slots=failed_base(prefix+inserted(h,last),last,arguments(route,seq![name]),error,oom).push(error);
        assert(inserted(h,last).len()<=1);
        assert(slots.take(row.len() as int) =~= row) by {
            assert forall |i:int| 0<=i<row.len() implies #[trigger] row[i]==slots[i] by {
                if i<4 {
                    assert(slots.take(4)[i]==prefix[i]);
                } else if i==row.len()-1 {
                    assert(saved_slot(slots,path.len() as int+4,0)==name);
                } else {
                    let index=path.len()+3-i;
                    assert(row[i]==path[index]);
                    if index<route.len() {
                        assert(path[index]==route[index]);
                        let start=5int+inserted(h,last).len();
                        assert(saved_slot(slots,start,i-start)==route[index]);
                    } else if index==route.len() {
                        assert(path[index]==last);
                    } else {
                        assert(h(last) is Forward);
                        assert(path[index]==inserted(h,last)[0]);
                    }
                }
            }
        }
    }

    proof fn last_receiver(h:Heap,route:Seq<int>,last:int,args:Seq<int>)
        requires follows(h,route,last),route.len()==15,
        ensures resolve(h,head(route,last),args,0)==match h(last) {
            Target::Callable => Result::Invoke(last,arguments(route,args),15),
            Target::Missing => Result::TypeError(last),
            Target::Forward(_) => Result::TooLong,
        },
    {
        route_result(h,route,last,args,0);
    }
}

verus! {
// A normal close omits the error argument. A saved error, even a value
// encoding nil, occupies a separate slot after the resource.
spec fn close_args(resource:int,error:Option<int>) -> Seq<int> {
    match error {
        None=>seq![resource],
        Some(value)=>seq![resource,value],
    }
}

spec fn close_target(method:Option<int>,nil:int) -> int {
    match method {Some(value)=>value,None=>nil}
}

// The resolved arguments have a precise split: reversed forwarding
// receivers followed by the original close operands, in order.
spec fn close_layout(args:Seq<int>,route:Seq<int>,resource:int,error:Option<int>) -> bool {
    &&& args.len()==route.len()+if error.is_some() {2int} else {1int}
    &&& args[route.len() as int]==resource
    &&& error.is_some() ==> args[route.len() as int+1]==error.unwrap()
    &&& forall |j:int| 0<=j<route.len() ==> #[trigger] args[j]==route[route.len()-1-j]
}

// Prove the sequence facts without expanding any heap traversal.
proof fn close_operands(route:Seq<int>,resource:int,error:Option<int>)
    ensures ({
        let actual=arguments(route,close_args(resource,error));
        &&& close_layout(actual,route,resource,error)
        &&& route.len()>0 ==> actual[route.len()-1]==route[0]
    }),
{
    let args=close_args(resource,error);
    let actual=arguments(route,args);
    let n=route.len() as int;
    assert forall |j:int| 0<=j<n implies #[trigger] actual[j]==route[n-1-j] by {}
    match error {
        None => { assert(args.len()==1 && args[0]==resource); },
        Some(e) => {
            assert(args.len()==2 && args[0]==resource && args[1]==e);
            assert(actual[n+1]==args[1]);
        },
    }
    assert(actual[n]==args[0]);
    if n>0 { assert(actual[n-1]==route[0]); }
}

proof fn close_dispatch(h:Heap,method:Option<int>,nil:int,route:Seq<int>,last:int,
                        resource:int,error:Option<int>)
    requires
        follows(h,route,last), head(route,last)==close_target(method,nil),
        route.len()>=15 || !(h(last) is Forward),
    ensures ({
        let args=close_args(resource,error);
        let result=resolve(h,close_target(method,nil),args,0);
        let actual=arguments(route,args);
        &&& close_layout(actual,route,resource,error)
        &&& if route.len()>15 {result==Result::TooLong}
            else {match h(last) {
                Target::Callable=>result==Result::Invoke(last,actual,route.len()),
                Target::Missing=>result==Result::TypeError(last),
                Target::Forward(_)=>result==Result::TooLong,
            }}
        &&& (method.is_none() && route.len()>0) ==> actual[route.len()-1]==nil
    }),
{
    let args=close_args(resource,error);
    close_operands(route,resource,error);
    route_result(h,route,last,args,0);
    if route.len()<=15 {
        let actual=arguments(route,args);
        assert(resolve(h,close_target(method,nil),args,0)==resolve(h,last,actual,route.len()));
        match h(last) {
            Target::Forward(_) => { assert(route.len()==15); },
            _ => {},
        }
    }

}

// Removing __close permits an early type error only if nil has no
// __call. Otherwise the first argument of the forwarded call is nil,
// followed by the resource and any saved error.
proof fn deleted_close(h:Heap,nil:int,resource:int,error:Option<int>)
    requires !(h(nil) is Callable),
    ensures ({
        let args=close_args(resource,error);
        let result=resolve(h,nil,args,0);
        match h(nil) {
            Target::Missing=>result==Result::TypeError(nil),
            Target::Forward(method)=>result==resolve(h,method,seq![nil]+args,1),
            _=>false,
        }
    }),
{
    let args=close_args(resource,error);
    assert(args.insert(0,nil) =~= seq![nil]+args);
}

// Nil forwards to a table whose __call points back to itself.
proof fn nil_cycle(h:Heap,nil:int,receiver:int,resource:int,error:Option<int>)
    requires
        h(nil)==Target::Forward(receiver), receiver!=nil,
        h(receiver)==Target::Forward(receiver),
    ensures resolve(h,nil,close_args(resource,error),0)==Result::TooLong,
{
    let route=Seq::new(16,|i:int| if i==0 {nil} else {receiver});
    assert forall |i:int| 0<=i<route.len() implies h(#[trigger] route[i])==
        Target::Forward(if i+1<route.len() {route[i+1]} else {receiver}) by {
        if i+1<route.len() {assert(route[i+1]==receiver);}
    }
    close_dispatch(h,None,nil,route,receiver,resource,error);
}
}
