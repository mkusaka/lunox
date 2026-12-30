//! C light userdata arrive as negative signed handles, converted to
//! u64 by host_api. Upvalue IDs use the disjoint positive range.
//! The C client's address catalog and its lifetime are outside the model.
use vstd::prelude::*;

verus! {
    fn next_upvalue(current: u64) -> (result: Option<u64>)
        ensures
            result.is_none() == (current >= i64::MAX as u64),
            result.is_some() ==> current < result.unwrap() <= i64::MAX
                && result.unwrap() == current + 1,
    {
        // START RUST
        if current < i64::MAX as u64 {
            Some(current + 1)
        } else {
            None
        }
        // END RUST
    }

    proof fn disjoint(id: u64, address: i64)
        requires 1 <= id <= i64::MAX, address < 0,
        ensures
            id != address as u64,
            (id as i64) > 0,
            ((id as i64) as u64) == id,
            ((address as u64) as i64) == address,
    {
        assert((address as u64) > (i64::MAX as u64)) by(bit_vector)
            requires address < 0;
        assert(((address as u64) as i64) == address) by(bit_vector);
    }

    // Two-way translation even at the largest representable C index.
    proof fn ordinary(index: int)
        requires 0 <= index < i64::MAX,
        ensures i64::MIN < -(index+1) < 0, -(-(index+1)+1) == index,
    {}
}
