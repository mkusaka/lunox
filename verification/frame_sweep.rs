//! LP64 call-frame sweep, projected to original chain positions.
//! Active records form a prefix. Count only successful releases.
//! The bounded C proof checks the concrete links and client calls.
use vstd::prelude::*;

verus! {
spec fn retained(i:int,active:int) -> bool {
    i<active || (i-active)%2==0
}

// Scan the active prefix, then retain one vacant record for each pair.
// A live bit belongs to the original position, so repeated sweeps can
// be modeled by indexing the survivor list in its original order.
fn sweep(live:&mut Vec<bool>,active:usize) -> (charge:Option<usize>)
    requires
        active<=old(live).len(),old(live).len()*64<=i64::MAX,
        old(live).len()*64<=usize::MAX,
        forall |i:int| 0<=i<old(live).len() ==> #[trigger] old(live)@[i],
    ensures
        final(live).len()==old(live).len(),
        forall |i:int| 0<=i<final(live).len() ==> #[trigger] final(live)@[i]==retained(i,active as int),
        charge.is_some()==(active+1<old(live).len()),
        charge.is_some() ==> charge.unwrap()==(active+(old(live).len()-active+1)/2)*64,
        charge.is_some() ==> 0<charge.unwrap()<=i64::MAX,
{
    let n=live.len();
    if n-active<2 {
        assert forall |i:int| 0<=i<n implies retained(i,active as int) by {
            if i>=active {assert(i==active);}
        }
        return None;
    }
    let mut count=active;
    let mut keep=active;
    while keep<n
        invariant
            n==old(live).len(),active+1<n,
            active<=keep<=n, active<=count<=keep,
            n==live.len(), n*64<=i64::MAX,n*64<=usize::MAX,
            keep-active==2*(count-active),
            forall |i:int| 0<=i<n ==> #[trigger] live@[i]==(i>=keep || retained(i,active as int)),
        decreases n-keep,
    {
        count+=1;
        assert(retained(keep as int,active as int));
        if keep+1==n {
            assert(count==active+(n-active+1)/2);
            return Some(count*64);
        }
        assert(!retained(keep+1,active as int));
        assert(live@[keep+1]);
        live.set(keep+1,false);
        keep+=2;
    }
    Some(count*64)
}
}
