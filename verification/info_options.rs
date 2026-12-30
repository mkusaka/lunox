//! Lua 5.5 debug.getinfo reads a C string. Any bytes after the first
//! NUL are invisible, including otherwise-invalid flags.
use vstd::prelude::*;

verus! {
    spec fn flag(b:u8) -> bool {
        b==b'f' || b==b'l' || b==b'n' || b==b'S' || b==b'L'
            || b==b'r' || b==b't' || b==b'u'
    }

    spec fn accepted(options:Seq<u8>, n:int) -> bool {
        &&& 0<=n<=options.len()
        &&& n==options.len() || options[n]==0
        &&& forall |j:int| 0<=j<n ==> flag(#[trigger] options[j])
    }

    fn info_extent(options: &[u8]) -> (out: Option<usize>)
        ensures
            match out {
                Some(n)=>accepted(options@,n as int),
                None=>forall |n:int| !accepted(options@,n),
            },
    {
        // START RUST
        let mut i = 0usize;
        while i < options.len() && options[i] != 0
            invariant
                i<=options.len(),
                forall |j:int| 0<=j<i ==> flag(#[trigger] options@[j]),
            decreases options.len()-i,
        {
            if !matches!(
                options[i],
                b'f' | b'l' | b'n' | b'S' | b'L' | b'r' | b't' | b'u'
            ) {
                return None;
            }
            i += 1;
        }
        Some(i)
        // END RUST
    }

    proof fn unique_prefix(options:Seq<u8>, n:int, m:int)
        requires accepted(options,n), accepted(options,m),
        ensures n==m,
    {
        if n<m { assert(flag(options[n])); }
        if m<n { assert(flag(options[m])); }
    }
}
