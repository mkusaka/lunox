//! The part of temporal logic that the progress proofs need: behaviors,
//! always, eventually, leads-to and weak fairness.
use vstd::prelude::*;

verus! {
pub(crate) type Behavior<S> = spec_fn(nat) -> S;

pub(crate) open spec fn always<S>(b:Behavior<S>,from:nat,p:spec_fn(S)->bool) -> bool {
    forall |i:nat| i>=from ==> p(#[trigger] b(i))
}

pub(crate) open spec fn eventually<S>(b:Behavior<S>,from:nat,p:spec_fn(S)->bool) -> bool {
    exists |i:nat| i>=from && p(#[trigger] b(i))
}

pub(crate) open spec fn leads_to<S>(b:Behavior<S>,p:spec_fn(S)->bool,q:spec_fn(S)->bool) -> bool {
    forall |i:nat| p(#[trigger] b(i)) ==> eventually(b,i,q)
}

// If an action stays enabled, it is taken at some later point.
pub(crate) open spec fn weakly_fair<S>(b:Behavior<S>,enabled:spec_fn(S)->bool,taken:spec_fn(S)->bool) -> bool {
    forall |i:nat| always(b,i,enabled) ==> #[trigger] eventually(b,i,taken)
}
}
