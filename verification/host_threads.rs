//! Result count in lua_resume. An entry refusal leaves *nresults
//! untouched. Once entered, yields expose a suffix, all other stops
//! count the entire visible frame.
use vstd::prelude::*;

verus! {
    fn resume_count(entered: bool, yielded: bool, top: usize, n: usize) -> (out: Option<i64>)
        ensures
            !entered ==> out == Some(-1i64),
            entered && yielded ==> (out.is_some() == (n <= top && n <= i32::MAX)),
            entered && !yielded ==> (out.is_some() == (top <= i32::MAX)),
            entered && out.is_some() ==> 0 <= out.unwrap() <= i32::MAX,
            entered && out.is_some() ==> out.unwrap() <= top,
            entered && out.is_some() && yielded ==> out.unwrap() == n,
            entered && out.is_some() && !yielded ==> out.unwrap() == top,
    {
        // START RUST
        if !entered {
            return Some(-1);
        }
        let count = if yielded { n } else { top };
        if count > i32::MAX as usize || count > top {
            None
        } else {
            Some(count as i64)
        }
        // END RUST
    }
}
