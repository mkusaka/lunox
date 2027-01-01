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
    pub trait Closing<C>: Sized {
        type Id;
        spec fn id(target: C) -> Self::Id;
        spec fn can_stop() -> bool;

        // The targets this unwind handed to `call`, in order. A call runs the
        // close method, or in a reset past the level limit refuses it.
        spec fn ran(&self) -> Seq<Self::Id>;
        // The targets this unwind handed to the thread.
        spec fn kept(&self) -> Seq<Self::Id>;

        fn keeps_rest(&mut self) -> (keep: bool)
            ensures keep ==> Self::can_stop(),
                final(self).ran() == old(self).ran(), final(self).kept() == old(self).kept();
        fn exits(&mut self) -> (exit: bool)
            ensures exit ==> Self::can_stop(),
                final(self).ran() == old(self).ran(), final(self).kept() == old(self).kept();
        fn prepare(&mut self)
            ensures final(self).ran() == old(self).ran(), final(self).kept() == old(self).kept();
        fn leaves_rest(&mut self) -> (leave: bool)
            ensures leave ==> Self::can_stop(),
                final(self).ran() == old(self).ran(), final(self).kept() == old(self).kept();
        fn failed(&self) -> bool;
        fn retain(&mut self, rest: Vec<C>)
            requires Self::can_stop(),
            ensures final(self).ran() == old(self).ran(),
                final(self).kept() == old(self).kept() + rest@.map_values(|target: C| Self::id(target));
        fn detach(&mut self, rest: &mut Vec<C>)
            ensures final(self).ran() == old(self).ran(), final(self).kept() == old(self).kept(),
                final(rest)@.map_values(|target: C| Self::id(target))
                    == old(rest)@.map_values(|target: C| Self::id(target)),
                final(rest)@.len() == old(rest)@.len();
        fn call(&mut self, target: C)
            ensures final(self).ran() == old(self).ran().push(Self::id(target)),
                final(self).kept() == old(self).kept();
    }

    pub open spec fn ids<C, E: Closing<C>>(list: Seq<C>) -> Seq<E::Id> {
        list.map_values(|target: C| E::id(target))
    }

    pub open spec fn newest_first<T>(list: Seq<T>) -> Seq<T> {
        Seq::new(list.len(), |i: int| list[list.len() - 1 - i])
    }

    // Exactly the targets from k up ran, once each and newest first. The
    // k older ones stay in order with the thread, or the exiting state
    // drops them.
    pub(crate) closed spec fn closed<C, E: Closing<C>>(before: E, after: E, list: Seq<C>, k: int, out: Stopped) -> bool {
        &&& after.ran() == before.ran() + newest_first(ids::<C, E>(list).skip(k))
        &&& match out {
            Stopped::Done => k == 0 && after.kept() == before.kept(),
            Stopped::Retained => after.kept() == before.kept() + ids::<C, E>(list).take(k),
            Stopped::Exited => after.kept() == before.kept(),
        }
    }
}

fn main() {}
