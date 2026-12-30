//! Iterator count after lua_tointeger and the C int conversion.
use vstd::prelude::*;

verus! {
const MAX:usize=1_000_000;
    fn line_fields(raw: i32) -> (out: Option<usize>)
        ensures
            out.is_some() <==> 2*(raw as int)+21 < MAX,
            raw<=0 ==> out==Some(0usize),
            out.is_some() && raw>0 ==> out.unwrap()==raw,
            out.is_some() ==> out.unwrap()+1<MAX,
    {
        // START RUST
        if raw <= 0 {
            return Some(0);
        }
        let n = raw as usize;
        if n > (MAX - 2 - 20) / 2 {
            None
        } else {
            Some(n)
        }
        // END RUST
    }
}
