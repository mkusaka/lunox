//! Lua 5.5 debug.getinfo reads a C string. Any bytes after the first
//! NUL are invisible, including otherwise-invalid flags.
#![feature(proc_macro_hygiene)]
use vstd::prelude::*;

#[path = "../src/kernels/info_options.rs"]
mod kernels;
pub(crate) use kernels::*;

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

    proof fn unique_prefix(options:Seq<u8>, n:int, m:int)
        requires accepted(options,n), accepted(options,m),
        ensures n==m,
    {
        if n<m { assert(flag(options[n])); }
        if m<n { assert(flag(options[m])); }
    }
}
