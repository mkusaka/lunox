//! Signed mathematical loop bounds once FORPREP has rounded the limit.
//! Distance and magnitude are nonnegative, even for a minimum i64 step.
use vstd::prelude::*;

verus! {
    proof fn increasing(start:int, end:int, step:int)
        requires start <= end, step > 0,
        ensures
            start + ((end-start)/step)*step <= end,
            start + ((end-start)/step + 1)*step > end,
    {
        let distance = end-start;
        assert(distance == (distance/step)*step + distance%step)
            by (nonlinear_arith) requires step > 0;
        assert(0 <= distance%step < step)
            by (nonlinear_arith) requires step > 0;
        assert((distance/step + 1)*step == (distance/step)*step + step)
            by (nonlinear_arith);
    }

    proof fn decreasing(start:int, end:int, magnitude:int)
        requires start >= end, magnitude > 0,
        ensures
            start - ((start-end)/magnitude)*magnitude >= end,
            start - ((start-end)/magnitude + 1)*magnitude < end,
    {
        increasing(-start,-end,magnitude);
    }
}
