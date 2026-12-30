//! Stable partition used both by scheduling and atomic marking.
use vstd::prelude::*;

verus! {
    pub open spec fn partition(ids:Seq<usize>,live:Seq<bool>,n:nat,keep:bool) -> Seq<usize>
        decreases n,
    {
        if n==0 { Seq::empty() }
        else {
            let prefix=partition(ids,live,(n-1) as nat,keep);
            if live[n-1]==keep { prefix.push(ids[n-1]) } else { prefix }
        }
    }
}
