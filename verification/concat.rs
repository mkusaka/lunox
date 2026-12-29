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
}
