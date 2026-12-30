//! Explicit C API stack requests. Count one private function position
//! in addition to the visible values. MAX matches the default 5.5 ABI.
use vstd::prelude::*;

verus! {
    const MAX: usize = 1_000_000;

    fn stack_target(top: usize, n: usize, capacity: usize) -> (result: Option<usize>)
        ensures
            result.is_some() == (top + n + 1 <= MAX && capacity <= MAX),
            result.is_some() ==> top + n + 1 <= result.unwrap() <= MAX,
            result.is_some() ==> capacity <= result.unwrap(),
            result.is_some() && top + n + 1 < capacity ==> result.unwrap() == capacity,
            result.is_some() && top + n + 1 >= capacity ==> result.unwrap()
                == if capacity + capacity / 2 > MAX {
                    MAX as int
                } else if capacity + capacity / 2 >= top + n + 1 {
                    capacity + capacity / 2
                } else {
                    top + n + 1
                },
            result.is_some() ==> (result.unwrap() + 5) * 16 <= u32::MAX,
    {
        // START RUST
        if top >= MAX || n >= MAX - top || capacity > MAX {
            return None;
        }
        let needed = top + 1 + n;
        if needed < capacity {
            Some(capacity)
        } else {
            Some((capacity + capacity / 2).min(MAX).max(needed))
        }
        // END RUST
    }

    proof fn quota_bytes(target: int)
        requires 1 <= target <= MAX,
        ensures
            ((target + 5) * 16) / 16 - 5 == target,
            0 < (target + 5) * 16 <= u32::MAX,
    {}
}
