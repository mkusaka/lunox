//! Lua 5.5 stores the __call redirect count in a four-bit field.
//! Prove handler precedence, receiver ordering and the exact boundary.
use vstd::prelude::*;

verus! {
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
    //         .ok_or_else(|| format!("attempt to call a {} value", self.diagnostic_type(value)))?;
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
