//! Kernels proved by verification/table_sort.rs.
#[cfg(verus_keep_ghost)]
use super::*;

// The sort entry point bounds every index below INT_MAX. Re-randomize
// only after a badly skewed partition, without consuming math.random.
#[cfg_attr(verus_keep_ghost, verus_spec(p =>
    requires 1<=lo,lo+2<=hi,hi<i32::MAX,
    ensures
        lo<p<hi,
        hi-lo<100 || seed==0 ==> p==lo+(hi-lo)/2,
        hi-lo>=100 && seed!=0 ==> lo+(hi-lo)/4<=p<=hi-(hi-lo)/4,
))]
pub(crate) fn sort_pivot(lo: u32, hi: u32, seed: u32) -> u32 {
    if hi - lo < 100 || seed == 0 {
        lo + (hi - lo) / 2
    } else {
        let quarter = (hi - lo) / 4;
        lo + quarter + (seed ^ lo ^ hi) % (quarter * 2)
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    requires 1<=lo<pivot<hi<i32::MAX,
    ensures
        ({
            let (small,large)=out;
            let left=(lo,(pivot-1) as u32);
            let right=((pivot+1) as u32,hi);
            (if pivot-lo<hi-pivot { small==left && large==right }
             else { small==right && large==left }) &&
            1<=count(small)<=count(large)<hi-lo+1 &&
            2*count(small)<=hi-lo &&
            count(small)+count(large)==hi-lo &&
            small.1+1<=u32::MAX
        }),
))]
pub(crate) fn sort_halves(lo: u32, pivot: u32, hi: u32) -> ((u32, u32), (u32, u32)) {
    let left = (lo, pivot - 1);
    let right = (pivot + 1, hi);
    if pivot - lo < hi - pivot {
        (left, right)
    } else {
        (right, left)
    }
}
