//! A failure of the message handler can invoke it again. Overflow
//! replaces one argument, and exhausting the reserve stops recursion.
use super::{Failure,Value};
use vstd::prelude::*;

verus! {
const NATIVE_LIMIT: usize = 200;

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

#[derive(Clone, Copy)]
struct Reply { ok:bool, value:Value }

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

// A successful reply represents its first return after the protected
// nil substitution. A failure carries the original pending error object.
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
            n>0 && replies@[n-1].ok && failure.handled==replies@[n-1].value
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
        let report=replies[i];
        if report.ok {
            return (Failure{raw,handled:report.value},false,calls);
        }
        error=report.value;
    }
}
}
