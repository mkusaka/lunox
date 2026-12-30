//! Right-associative CONCAT on a nonempty window of byte strings.
//! No host callbacks, pending metamethod or observable allocation failure.
use vstd::prelude::*;

verus! {
    fn concat_pair(start: usize, end: usize) -> (out: (usize, usize, bool))
        requires start + 2 <= end,
        ensures out.0 + 2 == end, out.1 + 1 == end, start <= out.0,
                out.2 == (start < out.0),
    {
        // START RUST
        (end - 2, end - 1, end > start + 2)
        // END RUST
    }

    spec fn suffix(r: Seq<Vec<u8>>, i: int, end: int) -> Seq<u8>
        decreases end - i
    {
        if i >= end { Seq::empty() }
        else if i + 1 == end { r[i]@ }
        else { r[i]@ + suffix(r, i + 1, end) }
    }

    fn reduce(r: &mut Vec<Vec<u8>>, start: usize, end: usize)
        requires start + 2 <= end <= old(r).len(),
        ensures
            final(r).len() == old(r).len(),
            forall |i:int| 0 <= i < old(r).len() ==>
                #[trigger] final(r)@[i]@ ==
                    if start <= i < end { suffix(old(r)@,i,end as int) }
                    else { old(r)@[i]@ },
    {
        let ghost init = r@;
        let mut top = end;
        loop
            invariant
                init == old(r)@, r.len() == old(r).len(),
                start + 2 <= top <= end <= r.len(), r.len() == init.len(),
                forall |i:int| 0 <= i < init.len() ==>
                    #[trigger] r@[i]@ ==
                        if top-1 <= i < end { suffix(init,i,end as int) }
                        else { init[i]@ },
            decreases top,
        {
            let (left, right, more) = concat_pair(start, top);
            let mut joined = r[left].clone();
            joined.extend_from_slice(&r[right]);
            assert(joined@ == suffix(init, left as int, end as int));
            r.set(left, joined);
            if !more { return; }
            top = right;
        }
    }

    // After the backward scan finds a string run, the VM fills a single
    // buffer from left to right. The unconsumed suffix is a ghost value.
    fn grouped(r: &Vec<Vec<u8>>, first: usize, end: usize) -> (out: Vec<u8>)
        requires first < end <= r.len(),
        ensures out@ == suffix(r@, first as int, end as int),
    {
        let mut out = Vec::<u8>::new();
        let mut i = first;
        assert(out@ + suffix(r@, i as int, end as int) == suffix(r@, first as int, end as int));
        while i < end
            invariant
                first <= i <= end <= r.len(),
                out@ + suffix(r@, i as int, end as int) == suffix(r@, first as int, end as int),
            decreases end - i,
        {
            let ghost rest = suffix(r@, i + 1, end as int);
            if i + 1 == end {
                assert(rest == Seq::<u8>::empty());
                assert(r@[i as int]@ + rest == r@[i as int]@);
            }
            assert(suffix(r@, i as int, end as int) == r@[i as int]@ + rest);
            assert((out@ + r@[i as int]@) + rest == out@ + (r@[i as int]@ + rest));
            out.extend_from_slice(&r[i]);
            i += 1;
        }
        assert(suffix(r@, end as int, end as int) == Seq::<u8>::empty());
        out
    }
}
