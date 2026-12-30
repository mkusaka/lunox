//! A failed register frame lends the overlapping prefix to the C API.
//! Values are representation identities (float bits and byte owners
//! included). Zero denotes nil. Registers denote distinct storage cells.
//! The callee can change any of the live register values through aliases.
use vstd::prelude::*;

verus! {
    struct State {
        regs: Seq<int>,
        stack: Seq<int>,
    }

    spec fn overlap(s: State) -> int {
        if s.regs.len() < s.stack.len() { s.regs.len() as int } else { s.stack.len() as int }
    }

    spec fn load(s: State) -> Seq<int> {
        s.regs.take(overlap(s)) + s.stack.skip(overlap(s))
    }

    spec fn snapshot(s: State) -> Seq<int> {
        load(s).take(overlap(s))
    }

    // The loop has consumed the first n positions of the stack.
    spec fn sync(s: State, saved: Seq<int>, n: int) -> State
        decreases n
    {
        if n <= 0 {
            s
        } else {
            let prev = sync(s, saved, n - 1);
            let i = n - 1;
            State {
                regs: if i < saved.len() && saved[i] == prev.stack[i] {
                    prev.regs
                } else {
                    prev.regs.update(i, prev.stack[i])
                },
                stack: prev.stack.update(i, 0),
            }
        }
    }

    proof fn prefix(s: State, saved: Seq<int>, n: int, i: int)
        requires 0 <= n <= overlap(s), 0 <= i,
        ensures
            sync(s, saved, n).regs.len() == s.regs.len(),
            sync(s, saved, n).stack.len() == s.stack.len(),
            i < s.regs.len() ==> sync(s, saved, n).regs[i] ==
                if i < n && (i >= saved.len() || saved[i] != s.stack[i]) {
                    s.stack[i]
                } else { s.regs[i] },
            i < s.stack.len() ==> sync(s, saved, n).stack[i] ==
                if i < n { 0 } else { s.stack[i] },
        decreases n
    {
        if n > 0 {
            prefix(s, saved, n - 1, i);
            prefix(s, saved, n - 1, n - 1);
        }
    }

    proof fn lend(s: State, i: int)
        requires 0 <= i < s.stack.len(),
        ensures
            load(s).len() == s.stack.len(),
            snapshot(s).len() == overlap(s),
            i < s.regs.len() ==> snapshot(s)[i] == s.regs[i] && load(s)[i] == s.regs[i],
            i >= s.regs.len() ==> load(s)[i] == s.stack[i],
    {}

    // Both the stack length and register contents can change arbitrarily.
    // Newly exposed rows have no previous image and are imported in full.
    proof fn next_request(before: State, after: State, i: int)
        requires 0 <= i < after.stack.len(),
        ensures ({
            let out = sync(after, snapshot(before), overlap(after));
            &&& out.stack[i] == if i < after.regs.len() { 0 } else { after.stack[i] }
            &&& load(out)[i] == if i < after.regs.len() && i < overlap(before)
                                     && before.regs[i] == after.stack[i] {
                after.regs[i]
            } else { after.stack[i] }
        }),
    {
        let out = sync(after, snapshot(before), overlap(after));
        prefix(after, snapshot(before), overlap(after), i);
        lend(out, i);
        if i < before.stack.len() {
            lend(before, i);
        }
    }

    proof fn unchanged_request(s: State)
        ensures ({
            let rebound = State { regs: s.regs, stack: load(s) };
            let out = sync(rebound, snapshot(s), overlap(rebound));
            &&& out.regs == s.regs
            &&& load(out) == load(s)
        }),
    {
        let rebound = State { regs: s.regs, stack: load(s) };
        let out = sync(rebound, snapshot(s), overlap(rebound));
        prefix(rebound, snapshot(s), overlap(rebound), 0);
        assert(out.regs =~= s.regs) by {
            assert forall|i: int| 0 <= i < s.regs.len() implies out.regs[i] == s.regs[i] by {
                prefix(rebound, snapshot(s), overlap(rebound), i);
                if i < s.stack.len() { lend(s, i); }
            }
        }
        assert(load(out) =~= load(s)) by {
            assert forall|i: int| 0 <= i < s.stack.len() implies load(out)[i] == load(s)[i] by {
                next_request(s, rebound, i);
                lend(s, i);
            }
        }
    }
}
