//! Refused allocations. The contracts of Staged and Reserving are assumed of
//! src/storage.rs, src/test_memory.rs and src/gc.rs.
#![feature(proc_macro_hygiene)]
use vstd::prelude::*;

#[path = "../src/kernels/refusal.rs"]
mod kernels;
use kernels::*;

verus! {
// The entries of the one table a change can reach.
type Contents = Map<int, int>;

trait Staged {
    type Error;
    spec fn contents(&self) -> Contents;
    // What a complete change leaves. The same as contents for storage growth.
    spec fn intended(&self) -> Contents;
    fn approve(&mut self) -> (out: Result<(), Self::Error>)
        ensures final(self).contents() == old(self).contents(),
            final(self).intended() == old(self).intended();
    // Includes a failure halfway through several reservations.
    fn reserve(&mut self) -> (out: Result<(), Self::Error>)
        ensures final(self).contents() == old(self).contents(),
            final(self).intended() == old(self).intended();
    // No result: whatever commit does cannot be refused.
    fn commit(&mut self)
        ensures final(self).contents() == old(self).intended();
}

trait Reserving {
    spec fn registered(&self) -> Set<usize>;
    spec fn deferred(&self) -> Seq<usize>;
    fn running(&self) -> bool;
    fn reserve_frames(&mut self) -> (out: bool)
        ensures final(self).registered() == old(self).registered(),
            final(self).deferred() == old(self).deferred();
    fn reserve_host(&mut self) -> (out: bool)
        ensures final(self).registered() == old(self).registered(),
            final(self).deferred() == old(self).deferred();
    fn defer(&mut self, pending: Vec<usize>)
        ensures final(self).registered() == old(self).registered(),
            final(self).deferred() == pending@;
}
}

fn main() {}
