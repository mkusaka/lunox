//! Policy fields of Collector and the transition before finalizer discovery.
use std::collections::BTreeSet;
use vstd::pervasive::obeys_clone_eq;
use vstd::prelude::*;
use vstd::std_specs::btree::{axiom_spec_btree_set_len,key_obeys_cmp_spec};

#[path = "fragments/gc_graph.rs"]
mod gc_graph;

verus! {
    struct Collector<K> {
        old: BTreeSet<K>,
        base: usize,
        debt: usize,
        major: bool,
        minors: usize,
        minormajor: usize,
        majorminor: usize,
    }

    spec fn valid<K>(c:&Collector<K>) -> bool {
        c.minors<=8 && (c.minors==8 ==> c.major)
    }

    spec fn clamp(x:int) -> int {
        if x<0 {0} else if x>usize::MAX {usize::MAX as int} else {x}
    }

impl<K: Ord> Collector<K> {
    fn finish_mark(&mut self, full: bool, minor: bool, live: usize) -> (out: ())
        requires
            key_obeys_cmp_spec::<K>(), valid(old(self)),
            minor ==> !full && !old(self).major,
        ensures
            valid(final(self)), final(self).old==old(self).old,
            final(self).debt==old(self).debt,
            final(self).minormajor==old(self).minormajor,
            final(self).majorminor==old(self).majorminor,
            ({
                let base=old(self).base as int;
                let count=old(self).old@.len() as int;
                if minor {
                    &&& final(self).base==base
                    &&& final(self).minors==old(self).minors+1
                    &&& final(self).major==(final(self).minors>=8 ||
                        clamp(clamp(live-base)*100)>clamp(base*old(self).minormajor))
                } else {
                    &&& final(self).base==live
                    &&& final(self).minors==0
                    &&& final(self).major==(full || clamp(clamp(count-live)*100)<
                        clamp(clamp(count-base)*old(self).majorminor))
                }
            }),
    {
        proof { axiom_spec_btree_set_len(&self.old); }
        // START RUST
        if minor {
            self.minors += 1;
            let growth = live.saturating_sub(self.base);
            self.major = self.minors >= 8
                || growth.saturating_mul(100) > self.base.saturating_mul(self.minormajor);
        } else {
            let growth = self.old.len().saturating_sub(self.base);
            let freed = self.old.len().saturating_sub(live);
            self.major = full || freed.saturating_mul(100) < growth.saturating_mul(self.majorminor);
            self.base = live;
            self.minors = 0;
        }
        // END RUST
    }
}

    // The model uses assignment of a clone for Rust's clone_from.
    fn transition<K: Ord + Clone>(
        c:&mut Collector<K>, full:bool, generational:bool, marked:&BTreeSet<K>,
        Ghost(code):Ghost<spec_fn(K)->int>, Ghost(live):Ghost<ISet<int>>,
    ) -> (minor:bool)
        requires
            key_obeys_cmp_spec::<K>(), obeys_clone_eq::<K>(), valid(old(c)),
            gc_graph::marked_exact(code,marked@,live),
        ensures
            valid(final(c)),
            minor==(!full && generational && !old(c).major),
            final(c).minors==(if minor {old(c).minors+1} else {0}),
            minor && old(c).minors==7 ==> final(c).major,
            full ==> final(c).major,
            !minor ==> final(c).base==marked@.len(),
            final(c).old@==(if !full && generational {marked@} else {Set::empty()}),
            gc_graph::marked_exact(code,final(c).old@,gc_graph::tenured(full,generational,live)),
    {
        proof { axiom_spec_btree_set_len(marked); }
        let minor = !full && generational && !c.major;
        c.finish_mark(full, minor, marked.len());
        if !full && generational {
            c.old = marked.clone();
        } else {
            c.old.clear();
        }
        minor
    }

    // Stable arm of string_loop_checkpoint. As on the normal path,
    // Objects in the old set give the cardinality of the next live set.
    fn stable_checkpoint<K: Ord>(c:&mut Collector<K>) -> (out:bool)
        requires
            key_obeys_cmp_spec::<K>(), valid(old(c)),
            old(c).base==old(c).old@.len(),
        ensures
            out, valid(final(c)), final(c).debt==0,
            final(c).old==old(c).old, final(c).base==old(c).base,
            final(c).minors==(if old(c).major {0} else {old(c).minors+1}),
            final(c).major==(final(c).minors==8),
    {
        proof {
            axiom_spec_btree_set_len(&c.old);
            let count=c.old@.len() as int;
            assert(count==c.base);
            assert(clamp(count-c.base)==0);
            assert(clamp(count-count)==0);
            assert(clamp(clamp(count-c.base)*100)==0);
            assert(clamp(clamp(count-c.base)*c.majorminor)==0);
            assert(clamp(clamp(count-count)*100)==0);
            assert(clamp(c.base*c.minormajor)>=0);
        }
        // START RUST
        c.debt = 0;
        let minor = !c.major;
        let live = c.old.len();
        c.finish_mark(false, minor, live);
        true
        // END RUST
    }
}
