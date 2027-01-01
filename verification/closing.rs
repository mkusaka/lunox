//! The loop of one unwind over its close list, on the function that
//! vm.unwind runs. The effects are a trait; each contract here is assumed
//! of the implementation in src/vm.rs. An identity names one registration:
//! a detach gives it a new cell and keeps the identity.
#![feature(proc_macro_hygiene)]
use vstd::prelude::*;

#[path = "../src/kernels/closing.rs"]
mod kernels;
pub(crate) use kernels::*;

verus! {
    trait Closing<C>: Sized {
        // The targets this unwind handed to `call`, in order. A call runs the
        // close method, or in a reset past the level limit refuses it.
        spec fn ran(&self) -> Seq<int>;
        // The targets this unwind handed to the thread.
        spec fn kept(&self) -> Seq<int>;

        fn keeps_rest(&mut self) -> bool
            ensures final(self).ran() == old(self).ran(), final(self).kept() == old(self).kept();
        fn exits(&mut self) -> bool
            ensures final(self).ran() == old(self).ran(), final(self).kept() == old(self).kept();
        fn prepare(&mut self)
            ensures final(self).ran() == old(self).ran(), final(self).kept() == old(self).kept();
        fn leaves_rest(&mut self) -> bool
            ensures final(self).ran() == old(self).ran(), final(self).kept() == old(self).kept();
        fn failed(&self) -> bool;
        fn retain(&mut self, rest: Vec<C>)
            ensures final(self).ran() == old(self).ran(),
                final(self).kept() == old(self).kept() + ids(rest@);
        fn detach(&mut self, rest: &mut Vec<C>)
            ensures final(self).ran() == old(self).ran(), final(self).kept() == old(self).kept(),
                ids(final(rest)@) == ids(old(rest)@),
                final(rest)@.len() == old(rest)@.len();
        fn call(&mut self, target: C)
            ensures final(self).ran() == old(self).ran().push(id(target)),
                final(self).kept() == old(self).kept();
    }

    uninterp spec fn id<C>(target: C) -> int;

    spec fn ids<C>(list: Seq<C>) -> Seq<int> {
        list.map_values(|target: C| id(target))
    }

    spec fn newest_first(list: Seq<int>) -> Seq<int> {
        Seq::new(list.len(), |i: int| list[list.len() - 1 - i])
    }

    // Exactly the targets from k up ran, once each and newest first. The
    // k older ones stay in order with the thread, or the exiting state
    // drops them.
    spec fn closed<C, E: Closing<C>>(before: E, after: E, list: Seq<C>, k: int, out: Stopped) -> bool {
        &&& after.ran() == before.ran() + newest_first(ids(list).skip(k))
        &&& match out {
            Stopped::Done => k == 0 && after.kept() == before.kept(),
            Stopped::Retained => after.kept() == before.kept() + ids(list).take(k),
            Stopped::Exited => after.kept() == before.kept(),
        }
    }
}

fn main() {}
