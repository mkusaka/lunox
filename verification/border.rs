//! Model table membership by a boolean slice, with index 0 reserved.
//! The search is valid even when the keys are not a contiguous sequence.
#![feature(proc_macro_hygiene)]
use vstd::prelude::*;

#[path = "../src/kernels/border.rs"]
mod kernels;
pub(crate) use kernels::*;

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

    // Count only positive integer keys in the potential search range.
    // Non-integer keys can increase live but cannot increase this count.
    spec fn prefix_occupied(keys: Seq<bool>, end: int) -> nat
        decreases end,
    {
        if end <= 0 { 0 } else {
            prefix_occupied(keys, end - 1) + if keys[end] { 1nat } else { 0nat }
        }
    }

    spec fn probe_gap(keys:Seq<bool>,hi:int) -> int
        decreases hi,
    {
        if hi<=1 || !keys[hi] { hi } else { probe_gap(keys,hi-1) }
    }

    spec fn probe_border(keys:Seq<bool>,lo:int,hi:int) -> int
        decreases hi-lo,
    {
        if hi-lo<=1 { lo } else {
            let mid=lo+(hi-lo)/2;
            if keys[mid] { probe_border(keys,mid,hi) }
            else { probe_border(keys,lo,mid) }
        }
    }

    #[derive(Clone, Copy)]
    enum Key { Int(i64) }
    struct Table { live: usize, keys: Vec<bool> }

    impl Table {
        fn len(&self) -> (n: usize)
            ensures n == self.live,
        {
            self.live
        }

        fn contains_key(&self, key: &Key) -> (hit: bool)
            requires match *key { Key::Int(i) => 0 < i < self.keys.len() },
            ensures match *key { Key::Int(i) => hit == self.keys@[i as int] },
        {
            match key {
                Key::Int(i) => self.keys[*i as usize],
            }
        }
    }

}
