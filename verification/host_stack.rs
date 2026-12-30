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

    fn thread_baseline(children: usize) -> (total: u128)
        requires children <= u64::MAX,
        ensures total == children * 216 + (children + 1) * ((40 + 5) * 16),
    {
        assert((40int + 5) * 16 == 720);
        assert(children * 216 + (children + 1) * 720 == 720 + children * 936) by(nonlinear_arith);
        // START RUST
        720 + children as u128 * 936
        // END RUST
    }

    fn replace_stack(total: u128, bytes: usize) -> (out: u128)
        requires
            720 <= total,
            total <= u128::MAX - u64::MAX,
            bytes <= u64::MAX,
        ensures out + 720 == total + bytes,
    {
        // START RUST
        total - 720 + bytes as u128
        // END RUST
    }

    // One unique, live override consumes one not-yet-replaced default
    // stack. The bound permits either growth or shrinkage.
    fn replace_live_stack(children: usize, done: usize, charged: u128,
                          total: u128, slots: usize) -> (next: u128)
        requires
            children <= u64::MAX,
            done <= children,
            charged <= done * 16000080,
            total == children * 216 + (children + 1 - done) * 720 + charged,
            1 <= slots <= MAX,
        ensures
            next == children * 216 + (children - done) * 720
                    + charged + (slots + 5) * 16,
            charged + (slots + 5) * 16 <= (done + 1) * 16000080,
    {
        replace_stack(total, (slots + 5) * 16)
    }

    proof fn quota_bytes(target: int)
        requires 1 <= target <= MAX,
        ensures
            ((target + 5) * 16) / 16 - 5 == target,
            0 < (target + 5) * 16 <= u32::MAX,
    {}
}
