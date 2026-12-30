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

    // During atomic marking, only a reachable failed frame clears
    // registers at or above the last committed API top.
    spec fn clear(s: State, n: int) -> State
        decreases n
    {
        if n <= s.stack.len() {
            s
        } else {
            let prev = clear(s, n - 1);
            State { regs: prev.regs.update(n - 1, 0), stack: prev.stack }
        }
    }

    proof fn clearing(s: State, n: int, i: int)
        requires 0 <= n <= s.regs.len(), 0 <= i,
        ensures
            clear(s, n).stack == s.stack,
            clear(s, n).regs.len() == s.regs.len(),
            i < s.regs.len() ==> clear(s, n).regs[i] ==
                if s.stack.len() <= i < n { 0 } else { s.regs[i] },
        decreases n
    {
        if n > s.stack.len() {
            clearing(s, n - 1, i);
        }
    }

    proof fn atomic_preserves_view(s: State)
        ensures ({
            let out = clear(s, s.regs.len() as int);
            &&& load(out) == load(s)
            &&& forall|i: int| s.stack.len() <= i < s.regs.len() ==> out.regs[i] == 0
            &&& clear(out, out.regs.len() as int) == out
        }),
    {
        let n = s.regs.len() as int;
        let out = clear(s, n);
        clearing(s, n, 0);
        assert(load(out) =~= load(s)) by {
            assert forall|i: int| 0 <= i < s.stack.len() implies load(out)[i] == load(s)[i] by {
                clearing(s, n, i);
                lend(s, i);
                lend(out, i);
            }
        }
        assert forall|i: int| s.stack.len() <= i < s.regs.len() implies out.regs[i] == 0 by {
            clearing(s, n, i);
        }
        clearing(out, n, 0);
        assert(clear(out, n).regs =~= out.regs) by {
            assert forall|i: int| 0 <= i < s.regs.len() implies
                clear(out, n).regs[i] == out.regs[i] by {
                clearing(out, n, i);
                clearing(s, n, i);
            }
        }
    }

    // Non-memory errors are moved out of State::Failed when lua_resume
    // returns them to the host. A nil placeholder contributes no object
    // edge. Memory errors retain the original allocation identity.
    spec fn retained(err: int, memory: bool) -> int {
        if memory { err } else { 0 }
    }

    spec fn closing(s: State, body: int, err: int, memory: bool) -> int {
        if memory { retained(err, memory) }
        else if s.stack.len() == 0 { body }
        else { load(s)[s.stack.len() - 1] }
    }

    proof fn first_exposure(s: State, body: int, err: int, memory: bool)
        ensures ({
            let reply = State { regs: s.regs, stack: s.stack.push(err) };
            let out = sync(reply, Seq::empty(), overlap(reply));
            &&& closing(out, body, err, memory) == err
            &&& load(out)[s.stack.len() as int] == err
        }),
    {
        let empty = State { regs: Seq::empty(), stack: Seq::empty() };
        let reply = State { regs: s.regs, stack: s.stack.push(err) };
        assert(snapshot(empty) =~= Seq::<int>::empty());
        next_request(empty, reply, s.stack.len() as int);
        prefix(reply, Seq::empty(), overlap(reply), s.stack.len() as int);
    }

    proof fn closing_after_edit(before: State, after: State, body: int, err: int)
        ensures ({
            let out = sync(after, snapshot(before), overlap(after));
            let i = after.stack.len() - 1;
            &&& closing(out, body, err, true) == err
            &&& closing(out, body, err, false) == if i < 0 { body }
                else if i < after.regs.len() && i < overlap(before)
                     && before.regs[i] == after.stack[i] { after.regs[i] }
                else { after.stack[i] }
        }),
    {
        prefix(after, snapshot(before), overlap(after), 0);
        if after.stack.len() > 0 {
            next_request(before, after, after.stack.len() - 1);
        }
    }

    // The C-facing register row, API stack and failed error slot do not
    // retain a popped object through either stale image. Other roots,
    // including closure owners and handlers, are separate obligations.
    proof fn no_stale_error(before: State, after: State, err: int)
        requires
            err != 0,
            forall|i: int| 0 <= i < after.stack.len() ==> after.stack[i] != err,
            forall|i: int| 0 <= i < after.regs.len() && i < after.stack.len()
                && i < overlap(before) && before.regs[i] == after.stack[i] ==> after.regs[i] != err,
        ensures ({
            let committed = sync(after, snapshot(before), overlap(after));
            let out = clear(committed, committed.regs.len() as int);
            &&& retained(err, false) != err
            &&& forall|i: int| 0 <= i < out.stack.len() ==> out.stack[i] != err
            &&& forall|i: int| 0 <= i < out.regs.len() ==> out.regs[i] != err
        }),
    {
        let committed = sync(after, snapshot(before), overlap(after));
        let n = committed.regs.len() as int;
        let out = clear(committed, n);
        prefix(after, snapshot(before), overlap(after), 0);
        clearing(committed, n, 0);
        assert forall|i: int| 0 <= i < out.stack.len() implies out.stack[i] != err by {
            next_request(before, after, i);
        }
        assert forall|i: int| 0 <= i < out.regs.len() implies out.regs[i] != err by {
            clearing(committed, n, i);
            if i < after.stack.len() {
                next_request(before, after, i);
                lend(committed, i);
            }
        }
    }

    // These are the three images traced for an exposed failed frame.
    // Other frames, debug bindings, owner functions and earlier marks
    // are independent references. Nil (zero) supplies no object edge.
    spec fn rooted(s: State, err: int, memory: bool, id: int) -> bool {
        s.regs.contains(id) || s.stack.contains(id) || retained(err, memory) == id
    }

    proof fn committed_roots(before: State, after: State, body: int, err: int,
                             memory: bool, id: int)
        requires id != 0,
        ensures ({
            let committed = sync(after, snapshot(before), overlap(after));
            let out = clear(committed, committed.regs.len() as int);
            &&& rooted(out, err, memory, id) ==
                (load(committed).contains(id) || (memory && err == id))
            &&& closing(out, body, err, memory) == closing(committed, body, err, memory)
        }),
    {
        let saved = snapshot(before);
        let committed = sync(after, saved, overlap(after));
        let n = committed.regs.len() as int;
        let out = clear(committed, n);
        let visible = load(committed);
        prefix(after, saved, overlap(after), 0);
        clearing(committed, n, 0);
        atomic_preserves_view(committed);
        assert(visible.len() == committed.stack.len());
        if out.regs.contains(id) {
            let j = choose |j:int| 0 <= j < out.regs.len() && out.regs[j] == id;
            clearing(committed, n, j);
            assert(j < committed.stack.len());
            lend(committed, j);
            assert(visible[j] == id);
            assert(visible.contains(id));
        }
        if out.stack.contains(id) {
            let j = choose |j:int| 0 <= j < out.stack.len() && out.stack[j] == id;
            prefix(after, saved, overlap(after), j);
            assert(j >= n);
            lend(committed, j);
            assert(visible[j] == id);
            assert(visible.contains(id));
        }
        if visible.contains(id) {
            let j = choose |j:int| 0 <= j < visible.len() && visible[j] == id;
            lend(committed, j);
            if j < n {
                clearing(committed, n, j);
                assert(out.regs[j] == id);
                assert(out.regs.contains(id));
            } else {
                assert(out.stack[j] == id);
                assert(out.stack.contains(id));
            }
        }
    }

    // A direct xmove has no intervening guest execution. In particular
    // the live register identities do not change between load and sync.
    spec fn after_move(s: State, row: Seq<int>) -> State {
        let edited = State { regs: s.regs, stack: row };
        sync(edited, snapshot(s), overlap(edited))
    }

    spec fn after_collection(s: State, row: Seq<int>) -> State {
        let out = after_move(s, row);
        clear(out, out.regs.len() as int)
    }

    proof fn edited_view(s: State, row: Seq<int>)
        ensures ({
            let out = after_move(s, row);
            let marked = after_collection(s, row);
            &&& load(out) == row
            &&& load(marked) == row
            &&& marked.regs.len() == s.regs.len()
            &&& forall|i:int| 0 <= i < s.regs.len() ==>
                #[trigger] marked.regs[i] == if i < row.len() { row[i] } else { 0 }
            &&& forall|i:int| 0 <= i < row.len() ==>
                #[trigger] marked.stack[i] == if i < s.regs.len() { 0 } else { row[i] }
        }),
    {
        let edited = State { regs: s.regs, stack: row };
        let out = after_move(s, row);
        let marked = after_collection(s, row);
        prefix(edited, snapshot(s), overlap(edited), 0);
        atomic_preserves_view(out);
        clearing(out, out.regs.len() as int, 0);
        assert(load(out) =~= row) by {
            assert forall|i:int| 0 <= i < row.len() implies load(out)[i] == row[i] by {
                next_request(s, edited, i);
            }
        }
        assert forall|i:int| 0 <= i < s.regs.len() implies
            #[trigger] marked.regs[i] == if i < row.len() { row[i] } else { 0 } by {
            if i < row.len() { lend(marked, i); }
        }
        assert forall|i:int| 0 <= i < row.len() implies
            #[trigger] marked.stack[i] == if i < s.regs.len() { 0 } else { row[i] } by {
            next_request(s, edited, i);
        }
    }

    // Disjoint source and destination frames. Both can hold live open
    // cells, with spill/error positions extending beyond either bank.
    proof fn transfer_and_collect(src: State, dst: State, n: int)
        requires 0 <= n <= src.stack.len(),
        ensures ({
            let cut = src.stack.len() - n;
            let a = after_collection(src, load(src).take(cut));
            let b = after_collection(dst, load(dst) + load(src).skip(cut));
            &&& load(a).len() == cut
            &&& load(b).len() == dst.stack.len() + n
            &&& load(a) + load(b).skip(dst.stack.len() as int) == load(src)
            &&& load(b).take(dst.stack.len() as int) == load(dst)
            &&& forall|i:int| cut <= i < src.regs.len() ==> #[trigger] a.regs[i] == 0
            &&& forall|j:int| 0 <= j < n && dst.stack.len() + j < dst.regs.len() ==>
                #[trigger] b.regs[dst.stack.len()+j] == load(src)[cut+j]
        }),
    {
        let cut = src.stack.len() - n;
        let left = load(src).take(cut);
        let right = load(dst) + load(src).skip(cut);
        let a = after_collection(src, left);
        let b = after_collection(dst, right);
        edited_view(src, left);
        edited_view(dst, right);
        assert(load(b).take(dst.stack.len() as int) =~= load(dst));
        assert(load(b).skip(dst.stack.len() as int) =~= load(src).skip(cut));
        assert(load(a) + load(b).skip(dst.stack.len() as int) =~= load(src));
        assert forall|j:int| 0 <= j < n && dst.stack.len()+j < dst.regs.len() implies
            #[trigger] b.regs[dst.stack.len()+j] == load(src)[cut+j] by {
            assert(right[dst.stack.len()+j] == load(src).skip(cut)[j]);
        }
    }

    proof fn joined_member(left: Seq<int>, right: Seq<int>, id: int)
        ensures (left + right).contains(id) == (left.contains(id) || right.contains(id)),
    {
        let both = left + right;
        if both.contains(id) {
            let i = choose |i:int| 0 <= i < both.len() && both[i] == id;
            if i < left.len() {
                assert(left[i] == id);
                assert(left.contains(id));
            } else {
                assert(right[i-left.len()] == id);
                assert(right.contains(id));
            }
        }
        if left.contains(id) {
            let i = choose |i:int| 0 <= i < left.len() && left[i] == id;
            assert(both[i] == id);
            assert(both.contains(id));
        }
        if right.contains(id) {
            let i = choose |i:int| 0 <= i < right.len() && right[i] == id;
            assert(both[left.len()+i] == id);
            assert(both.contains(id));
        }
    }

    // The moved suffix changes which thread traces its objects. If both
    // failed threads are reachable, their combined non-nil roots are
    // preserved even when a memory error remains parked in either state.
    proof fn transfer_roots(src: State, dst: State, n: int, id: int,
                            src_error: int, src_memory: bool, dst_error: int, dst_memory: bool)
        requires 0 <= n <= src.stack.len(), id != 0,
        ensures ({
            let cut = src.stack.len() - n;
            let a = after_collection(src, load(src).take(cut));
            let b = after_collection(dst, load(dst) + load(src).skip(cut));
            (rooted(a, src_error, src_memory, id) || rooted(b, dst_error, dst_memory, id)) ==
                (load(src).contains(id) || load(dst).contains(id) ||
                 (src_memory && id == src_error) || (dst_memory && id == dst_error))
        }),
    {
        let cut = src.stack.len() - n;
        let left = load(src).take(cut);
        let moved = load(src).skip(cut);
        let right = load(dst) + moved;
        let edited_src = State { regs: src.regs, stack: left };
        let edited_dst = State { regs: dst.regs, stack: right };
        committed_roots(src, edited_src, 0, src_error, src_memory, id);
        committed_roots(dst, edited_dst, 0, dst_error, dst_memory, id);
        edited_view(src, left);
        edited_view(dst, right);
        assert(left + moved =~= load(src));
        joined_member(left, moved, id);
        joined_member(load(dst), moved, id);
    }
}
