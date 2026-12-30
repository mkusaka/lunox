//! Suffix splitting after decoding the C load request's optional sizes.
//! The common source-as-name case has a zero-byte name suffix.
use vstd::prelude::*;

verus! {
    fn load_boundaries(total: usize, name: usize, mode: usize) -> (result: Option<(usize, usize)>)
        ensures
            result.is_some() == (name + mode <= total),
            result.is_some() ==> result.unwrap().0 <= result.unwrap().1 <= total,
            result.is_some() ==> result.unwrap().0 + name == result.unwrap().1,
            result.is_some() ==> result.unwrap().1 + mode == total,
            result.is_some() ==> result.unwrap().0 + name + mode == total,
    {
        // START RUST
        let mode_start = total.checked_sub(mode)?;
        let name_start = mode_start.checked_sub(name)?;
        Some((name_start, mode_start))
        // END RUST
    }
}
