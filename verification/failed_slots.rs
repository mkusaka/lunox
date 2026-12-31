//! A failed register frame lends the overlapping prefix to the C API.
//! Values are representation identities (float bits and byte owners
//! included). Zero denotes nil. Registers denote distinct storage cells.
//! The callee can change any of the live register values through aliases.
#![feature(proc_macro_hygiene)]
use vstd::prelude::*;
#[path = "frame_lookup.rs"]
mod frame_lookup;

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

    // Non-memory errors are retaken from the current top at close. The
    // fallback is the failed function when the visible row is empty.
    proof fn close_after_move(src: State, dst: State, n: int, src_body: int, dst_body: int,
                              src_error: int, src_memory: bool, dst_error: int, dst_memory: bool)
        requires 0 < n <= src.stack.len(),
        ensures ({
            let cut = src.stack.len() - n;
            let a = after_collection(src, load(src).take(cut));
            let b = after_collection(dst, load(dst) + load(src).skip(cut));
            &&& closing(a, src_body, src_error, src_memory) == if src_memory {
                src_error
            } else if cut == 0 { src_body } else { load(src)[cut-1] }
            &&& closing(b, dst_body, dst_error, dst_memory) ==
                if dst_memory { dst_error } else { load(src).last() }
        }),
    {
        let cut = src.stack.len() - n;
        let left = load(src).take(cut);
        let moved = load(src).skip(cut);
        let right = load(dst) + moved;
        let a = after_collection(src, left);
        let b = after_collection(dst, right);
        edited_view(src, left);
        edited_view(dst, right);
        assert(load(src).len() == src.stack.len());
        assert(a.stack.len() == cut);
        assert(b.stack.len() == right.len());
        assert(moved[n-1] == load(src).last());
        assert(right[right.len()-1] == moved[n-1]);
        if cut > 0 {
            assert(left[cut-1] == load(src)[cut-1]);
        }
    }

    // Reverse a successful move with a collection after each transfer.
    // Only the exposed rows and close choices must be restored. Unused
    // registers may have been cleared by the first pass.
    proof fn move_back(src: State, dst: State, n: int, body: int, err: int, memory: bool)
        requires 0 <= n <= src.stack.len(),
        ensures ({
            let cut = src.stack.len() - n;
            let a = after_collection(src, load(src).take(cut));
            let b = after_collection(dst, load(dst) + load(src).skip(cut));
            let split = b.stack.len() - n;
            let restored_src = after_collection(a, load(a) + load(b).skip(split));
            let restored_dst = after_collection(b, load(b).take(split));
            &&& load(restored_src) == load(src)
            &&& load(restored_dst) == load(dst)
            &&& closing(restored_src, body, err, memory) == closing(src, body, err, memory)
            &&& closing(restored_dst, body, err, memory) == closing(dst, body, err, memory)
        }),
    {
        let cut = src.stack.len() - n;
        let a = after_collection(src, load(src).take(cut));
        let b = after_collection(dst, load(dst) + load(src).skip(cut));
        transfer_and_collect(src, dst, n);
        assert(load(b).len() == b.stack.len());
        let split = b.stack.len() - n;
        assert(split == dst.stack.len());
        assert(load(a) + load(b).skip(split) == load(src));
        assert(load(b).take(split) == load(dst));
        edited_view(a, load(src));
        edited_view(b, load(dst));
        assert(after_collection(a, load(src)).stack.len() == src.stack.len());
        assert(after_collection(b, load(dst)).stack.len() == dst.stack.len());
    }

    // Project representation identities into the mathematical rows.
    // Token zero denotes nil. Copying a token models cloning the value.
    spec fn tokens(xs: Seq<u64>) -> Seq<int> {
        Seq::new(xs.len(), |i:int| xs[i] as int)
    }

    spec fn image(regs: Seq<u64>, slots: Seq<u64>) -> State {
        State { regs: tokens(regs), stack: tokens(slots) }
    }

    proof fn replace_token(xs: Seq<u64>, i: int, value: u64)
        requires 0 <= i < xs.len(),
        ensures tokens(xs.update(i, value)) == tokens(xs).update(i, value as int),
    {
        assert(tokens(xs.update(i, value)) =~= tokens(xs).update(i, value as int));
    }

    fn load_slots(regs: &[u64], slots: &mut Vec<u64>) -> (copy: Vec<u64>)
        ensures ({
            let s = image(regs@, old(slots)@);
            &&& tokens(final(slots)@) == load(s)
            &&& tokens(copy@) == snapshot(s)
            &&& final(slots).len() == old(slots).len()
        }),
    {
        let ghost s = image(regs@, old(slots)@);
        let count = if regs.len() < slots.len() { regs.len() } else { slots.len() };
        let mut copy = Vec::new();
        let mut i = 0usize;
        while i < count
            invariant
                s == image(regs@, old(slots)@),
                i <= count, count == overlap(s), count <= regs.len(), count <= slots.len(),
                slots.len() == old(slots).len(), copy.len() == i,
                forall |j:int| 0 <= j < i ==> #[trigger] copy@[j] == regs@[j],
                forall |j:int| 0 <= j < slots.len() ==> #[trigger] slots@[j] ==
                    if j < i { regs@[j] } else { old(slots)@[j] },
            decreases count-i,
        {
            let value = regs[i];
            slots.set(i, value);
            copy.push(value);
            i += 1;
        }
        assert(tokens(slots@) =~= load(s)) by {
            assert forall |j:int| 0 <= j < slots.len() implies
                #[trigger] tokens(slots@)[j] == load(s)[j] by {
                lend(s, j);
                assert(slots@[j] == if j < count { regs@[j] } else { old(slots)@[j] });
            }
        }
        assert(tokens(copy@) =~= snapshot(s)) by {
            assert forall |j:int| 0 <= j < count implies
                #[trigger] tokens(copy@)[j] == snapshot(s)[j] by {
                lend(s, j);
                assert(copy@[j] == regs@[j]);
            }
        }
        copy
    }

    // The register values may have changed since load_slots returned.
    // Import edited slots and clear every duplicate API representation.
    fn commit_slots(regs: &mut Vec<u64>, slots: &mut Vec<u64>, saved: &[u64])
        ensures
            image(final(regs)@, final(slots)@) == ({
                let s = image(old(regs)@, old(slots)@);
                sync(s, tokens(saved@), overlap(s))
            }),
            final(regs).len() == old(regs).len(), final(slots).len() == old(slots).len(),
    {
        let ghost s = image(old(regs)@, old(slots)@);
        let count = if regs.len() < slots.len() { regs.len() } else { slots.len() };
        let mut i = 0usize;
        while i < count
            invariant
                s == image(old(regs)@, old(slots)@),
                i <= count, count == overlap(s), count <= regs.len(), count <= slots.len(),
                regs.len() == old(regs).len(), slots.len() == old(slots).len(),
                image(regs@, slots@) == sync(s, tokens(saved@), i as int),
            decreases count-i,
        {
            let ghost j = i as int;
            let ghost prior = sync(s, tokens(saved@), j);
            let next = slots[i];
            assert(prior.stack[j] == next as int);
            proof {
                replace_token(slots@, j, 0);
                replace_token(regs@, j, next);
            }
            slots.set(i, 0);
            if i >= saved.len() || saved[i] != next {
                regs.set(i, next);
            }
            assert(image(regs@, slots@) == sync(s, tokens(saved@), j+1));
            i += 1;
        }
    }

    fn clear_tail(regs: &mut Vec<u64>, slots: &[u64])
        ensures
            image(final(regs)@, slots@) == clear(image(old(regs)@, slots@), old(regs).len() as int),
            final(regs).len() == old(regs).len(),
    {
        let ghost s = image(old(regs)@, slots@);
        let mut i = if regs.len() < slots.len() { regs.len() } else { slots.len() };
        while i < regs.len()
            invariant
                s == image(old(regs)@, slots@),
                overlap(s) <= i <= regs.len(), regs.len() == old(regs).len(),
                image(regs@, slots@) == clear(s, i as int),
            decreases regs.len()-i,
        {
            assert(i >= slots.len());
            proof { replace_token(regs@, i as int, 0); }
            regs.set(i, 0);
            assert(image(regs@, slots@) == clear(s, i+1));
            i += 1;
        }
    }

    // An immediate transfer has no intervening write through an open
    // upvalue. The load image therefore still names the current register
    // bank when the rewritten API row is committed.
    fn commit_and_clear(regs: &mut Vec<u64>, slots: &mut Vec<u64>, saved: &[u64],
                        Ghost(before):Ghost<State>)
        requires before.regs == tokens(old(regs)@), snapshot(before) == tokens(saved@),
        ensures image(final(regs)@, final(slots)@) == after_collection(before, tokens(old(slots)@)),
    {
        let ghost row = tokens(slots@);
        commit_slots(regs, slots, saved);
        assert(image(regs@, slots@) == after_move(before, row));
        clear_tail(regs, slots.as_slice());
    }

    // A debugger request on the failed top Lua activation. The lent
    // values are current register identities even if the API vector
    // still holds nil placeholders. No callback runs during this edit.
    fn failed_local(regs:&mut Vec<u64>,slots:&mut Vec<u64>,depth:usize,
                    ordinal:i64,write:bool) -> (reply:Option<bool>)
        requires
            depth>0,
            0<ordinal<=old(slots).len(),
            !write ==> old(slots).len()<usize::MAX,
        ensures ({
            let before=image(old(regs)@,old(slots)@);
            let after=image(final(regs)@,final(slots)@);
            let source=load(before);
            let observed=load(after);
            &&& reply==Some(true)
            &&& after==after_collection(before,observed)
            &&& !write ==> observed==source.push(source[ordinal-1])
            &&& write ==> observed.len()+1==source.len()
            &&& write ==> forall |j:int| 0<=j<observed.len() ==>
                (#[trigger] observed[j])==if j+1==ordinal {source.last()} else {source[j]}
        }),
    {
        let ghost before=image(regs@,slots@);
        let saved=load_slots(regs.as_slice(),slots);
        let ghost loaded=slots@;
        let reply=frame_lookup::lookup::exposed_request(
            depth,depth,false,false,true,false,ordinal,write,slots,
        );
        assert(reply==Some(true));
        let ghost row=tokens(slots@);
        proof {
            assert(load(before)==tokens(loaded));
            if write {
                assert(row.len()+1==loaded.len());
                assert forall |j:int| 0<=j<row.len() implies
                    (#[trigger] row[j])==if j+1==ordinal {
                        load(before).last()
                    } else {load(before)[j]} by {
                    assert(slots@[j]==if j+1==ordinal {loaded.last()} else {loaded[j]});
                    assert(load(before).last()==loaded.last() as int);
                }
            } else {
                assert(slots@==loaded.push(loaded[ordinal-1]));
                assert(row =~= load(before).push(load(before)[ordinal-1]));
            }
        }
        commit_and_clear(regs,slots,saved.as_slice(),Ghost(before));
        proof { edited_view(before,row); }
        reply
    }

    // Successful transfer between distinct exposed failed frames.
    // The two vectors model the actual source drain and destination
    // append. The host has already reserved space for the full suffix.
    fn move_and_collect(src_regs: &mut Vec<u64>, src_slots: &mut Vec<u64>,
                        dst_regs: &mut Vec<u64>, dst_slots: &mut Vec<u64>, n: usize)
        requires 0 < n <= old(src_slots).len(), old(dst_slots).len() + n <= usize::MAX,
        ensures ({
            let src = image(old(src_regs)@, old(src_slots)@);
            let dst = image(old(dst_regs)@, old(dst_slots)@);
            let a = image(final(src_regs)@, final(src_slots)@);
            let b = image(final(dst_regs)@, final(dst_slots)@);
            let cut = src.stack.len() - n;
            &&& a == after_collection(src, load(src).take(cut))
            &&& b == after_collection(dst, load(dst) + load(src).skip(cut))
            &&& load(a).len() == cut
            &&& load(b).len() == dst.stack.len() + n
            &&& load(a) + load(b).skip(dst.stack.len() as int) == load(src)
            &&& load(b).take(dst.stack.len() as int) == load(dst)
        }),
    {
        let ghost src = image(src_regs@, src_slots@);
        let ghost dst = image(dst_regs@, dst_slots@);
        let a = load_slots(src_regs.as_slice(), src_slots);
        let b = load_slots(dst_regs.as_slice(), dst_slots);
        let cut = src_slots.len() - n;
        let mut moved = src_slots.split_off(cut);
        assert(tokens(src_slots@) =~= load(src).take(cut as int));
        assert(tokens(moved@) =~= load(src).skip(cut as int));
        dst_slots.append(&mut moved);
        assert(tokens(dst_slots@) =~= load(dst) + load(src).skip(cut as int));
        commit_and_clear(src_regs, src_slots, a.as_slice(), Ghost(src));
        commit_and_clear(dst_regs, dst_slots, b.as_slice(), Ghost(dst));
        proof { transfer_and_collect(src, dst, n as int); }
    }
}

// Select the top of the projected load without committing any debugger
// writes. An empty row falls back to the supplied failed function.
verus! {
fn peek_close(regs:&[u64],slots:&[u64],body:u64,err:u64,memory:bool) -> (out:u64)
    ensures out==closing(image(regs@,slots@),body as int,err as int,memory),
{
    if memory {return err;}
    if slots.is_empty() {return body;}
    let i=slots.len()-1;
    proof { lend(image(regs@,slots@),i as int); }
    if i<regs.len() {regs[i]} else {slots[i]}
}

// A positive transfer and its inverse, each followed by collection.
// At both observation points select the close-time error for each side.
// Reading that choice is a probe and does not run a close callback.
fn round_trip(src_regs:&mut Vec<u64>,src_slots:&mut Vec<u64>,
              dst_regs:&mut Vec<u64>,dst_slots:&mut Vec<u64>,n:usize,
              a:(u64,u64,bool),b:(u64,u64,bool)) -> (out:(u64,u64,u64,u64))
    requires 0<n<=old(src_slots).len(),old(dst_slots).len()+n<=usize::MAX,
    ensures ({
        let src=image(old(src_regs)@,old(src_slots)@);
        let dst=image(old(dst_regs)@,old(dst_slots)@);
        let left=image(final(src_regs)@,final(src_slots)@);
        let right=image(final(dst_regs)@,final(dst_slots)@);
        let cut=src.stack.len()-n;
        &&& out.0==if a.2 {a.1 as int} else if cut==0 {a.0 as int} else {load(src)[cut-1]}
        &&& out.1==if b.2 {b.1 as int} else {load(src).last()}
        &&& out.2==closing(src,a.0 as int,a.1 as int,a.2)
        &&& out.3==closing(dst,b.0 as int,b.1 as int,b.2)
        &&& load(left)==load(src)
        &&& load(right)==load(dst)
    }),
{
    let ghost src=image(src_regs@,src_slots@);
    let ghost dst=image(dst_regs@,dst_slots@);
    move_and_collect(src_regs,src_slots,dst_regs,dst_slots,n);
    proof {
        close_after_move(src,dst,n as int,a.0 as int,b.0 as int,a.1 as int,a.2,b.1 as int,b.2);
        move_back(src,dst,n as int,a.0 as int,a.1 as int,a.2);
        move_back(src,dst,n as int,b.0 as int,b.1 as int,b.2);
        assert(src_slots.len()==src.stack.len()-n);
        assert(dst_slots.len()==dst.stack.len()+n);
    }
    let from=peek_close(src_regs.as_slice(),src_slots.as_slice(),a.0,a.1,a.2);
    let to=peek_close(dst_regs.as_slice(),dst_slots.as_slice(),b.0,b.1,b.2);
    move_and_collect(dst_regs,dst_slots,src_regs,src_slots,n);
    let back=peek_close(src_regs.as_slice(),src_slots.as_slice(),a.0,a.1,a.2);
    let other=peek_close(dst_regs.as_slice(),dst_slots.as_slice(),b.0,b.1,b.2);
    (from,to,back,other)
}
}
