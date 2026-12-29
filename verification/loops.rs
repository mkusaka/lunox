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

// Moving a single integer self-update into a temporary is valid only
// when no other operation observes its destination during the loop.
// slots[dst] denotes the original binding, including any aliases of it.
verus! {
    spec fn immediate(slots:Seq<i64>, dst:int, indices:Seq<i64>, f:spec_fn(i64,i64)->i64) -> Seq<i64>
        recommends 0 <= dst < slots.len(),
        decreases indices.len()
    {
        if indices.len() == 0 { slots }
        else {
            let next = slots.update(dst, f(slots[dst],indices[0]));
            immediate(next, dst, indices.drop_first(), f)
        }
    }

    spec fn accumulate(acc:i64, indices:Seq<i64>, f:spec_fn(i64,i64)->i64) -> i64
        decreases indices.len()
    {
        if indices.len() == 0 { acc }
        else { accumulate(f(acc,indices[0]), indices.drop_first(), f) }
    }

    proof fn write_back(slots:Seq<i64>, dst:int, indices:Seq<i64>, f:spec_fn(i64,i64)->i64)
        requires 0 <= dst < slots.len(),
        ensures immediate(slots,dst,indices,f)
            == slots.update(dst,accumulate(slots[dst],indices,f)),
        decreases indices.len()
    {
        if indices.len() == 0 {
            assert(slots.update(dst,slots[dst]) =~= slots);
        } else {
            let next = slots.update(dst, f(slots[dst],indices[0]));
            write_back(next,dst,indices.drop_first(),f);
            let last = accumulate(slots[dst],indices,f);
            assert(next.update(dst,last) =~= slots.update(dst,last));
        }
    }
}
