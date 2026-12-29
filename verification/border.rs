//! Model table membership by a boolean slice, with index 0 reserved.
//! The search is valid even when the keys are not a contiguous sequence.
use vstd::prelude::*;

verus! {
    fn border(keys: &[bool], upper: usize, witness: Ghost<int>) -> (n: usize)
        requires
            upper < keys.len(),
            1 <= witness@ <= upper,
            !keys@[witness@],
        ensures
            n < upper,
            n == 0 || keys@[n as int],
            !keys@[n as int + 1],
    {
        let mut lo: usize = 0;
        let mut hi = upper;
        while keys[hi]
            invariant
                1 <= witness@ <= hi <= upper,
                upper < keys.len(),
                !keys@[witness@],
            decreases hi,
        {
            assert(hi != witness@);
            hi -= 1;
        }
        while hi - lo > 1
            invariant
                lo < hi <= upper,
                upper < keys.len(),
                lo == 0 || keys@[lo as int],
                !keys@[hi as int],
            decreases hi - lo,
        {
            let mid = lo + (hi - lo) / 2;
            if keys[mid] {
                lo = mid;
            } else {
                hi = mid;
            }
        }
        lo
    }
}
