//! Explicit-base conversion uses the low 64 bits of each digit prefix.
#![feature(proc_macro_hygiene)]
use vstd::prelude::*;

#[path = "../src/kernels/radix.rs"]
mod kernels;
pub(crate) use kernels::*;

verus! {
    spec fn digit(c:u8) -> int {
        if 48<=c<=57 { c-48 }
        else if 65<=c<=90 { c-55 }
        else if 97<=c<=122 { c-87 }
        else { 36 }
    }

    spec fn next(n:u64, base:u32, c:u8) -> Option<u64> {
        if digit(c)<base {
            Some(n.wrapping_mul(base as u64).wrapping_add(digit(c) as u64))
        } else {
            None
        }
    }

    proof fn project(x:u64, b:u64, d:u64)
        ensures x.wrapping_mul(b).wrapping_add(d) as int ==
            (x as int*b as int+d as int)%18446744073709551616int,
    {
        let m=18446744073709551616int;
        let p=x.wrapping_mul(b);
        assert(p as int==(x*b)%m);
        assert(p.wrapping_add(d) as int==(p+d)%m);
        assert((x*b+d)%m==((x*b)%m+d)%m);
    }

    spec fn prefix(bytes:Seq<u8>, n:nat, base:u32) -> Option<u64>
        recommends n<=bytes.len(),
        decreases n,
    {
        if n==0 { Some(0u64) }
        else {
            match prefix(bytes,(n-1) as nat,base) {
                None => None,
                Some(v) => next(v,base,bytes[n-1]),
            }
        }
    }

    proof fn reject(bytes:Seq<u8>, n:nat, end:nat, base:u32)
        requires n<=end<=bytes.len(), prefix(bytes,n,base).is_none(),
        ensures prefix(bytes,end,base).is_none(),
        decreases end-n,
    {
        if n<end { reject(bytes,n,(end-1) as nat,base); }
    }

}
