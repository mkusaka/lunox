// The boundaries of src/kernels/refusal.rs, shared by the units that read it.
use vstd::prelude::*;

verus! {
// The entries of the one table a change can reach.
pub(crate) type Contents = Map<int, int>;

pub(crate) trait Staged {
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

pub(crate) trait Reserving {
    spec fn registered(&self) -> Set<usize>;
    spec fn deferred(&self) -> Seq<usize>;
    // Finalizers of a running batch that have not started.
    spec fn unrun(&self) -> nat;
    fn running(&self) -> bool;
    fn batch_left(&self) -> (out: usize)
        ensures out == self.unrun();
    fn publish(&mut self, left: usize)
        ensures final(self).registered() == old(self).registered(),
            final(self).deferred() == old(self).deferred(),
            final(self).unrun() == left;
    fn reserve_frames(&mut self) -> (out: bool)
        ensures final(self).registered() == old(self).registered(),
            final(self).deferred() == old(self).deferred(),
            final(self).unrun() == old(self).unrun();
    fn reserve_host(&mut self) -> (out: bool)
        ensures final(self).registered() == old(self).registered(),
            final(self).deferred() == old(self).deferred(),
            final(self).unrun() == old(self).unrun();
    fn defer(&mut self, pending: Vec<usize>)
        ensures final(self).registered() == old(self).registered(),
            final(self).deferred() == pending@,
            final(self).unrun() == old(self).unrun();
}
}
