//! Maximal token prefixes over arbitrary binary input.
#![feature(proc_macro_hygiene)]
use vstd::prelude::*;

#[path = "../src/kernels/lexer.rs"]
mod kernels;
use kernels::*;

verus! {
    spec fn name_byte(b:u8,i:int) -> bool {
        b==95 || 65<=b<=90 || 97<=b<=122 || (i>0 && 48<=b<=57)
    }

    spec fn control(b:u8,delimiter:u8,escape:u8) -> bool {
        b==delimiter || b==escape || b==10 || b==13
    }

}
