//! Model table membership by a boolean slice, with index 0 reserved.
//! The search is valid even when the keys are not a contiguous sequence.
use vstd::prelude::*;

verus! {
    fn border(keys: &[bool], upper: usize, witness: Ghost<int>) -> (n: usize)
        requires
            upper < keys.len(),
            1 <= witness@ <= upper,
            !keys@[witness@],
        ensures
            n < upper,
            n == 0 || keys@[n as int],
            !keys@[n as int + 1],
    {
        let mut lo: usize = 0;
        let mut hi = upper;
        while keys[hi]
            invariant
                1 <= witness@ <= hi <= upper,
                upper < keys.len(),
                !keys@[witness@],
            decreases hi,
        {
            assert(hi != witness@);
            hi -= 1;
        }
        while hi - lo > 1
            invariant
                lo < hi <= upper,
                upper < keys.len(),
                lo == 0 || keys@[lo as int],
                !keys@[hi as int],
            decreases hi - lo,
        {
            let mid = lo + (hi - lo) / 2;
            if keys[mid] {
                lo = mid;
            } else {
                hi = mid;
            }
        }
        lo
    }

    // Count only positive integer keys in the potential search range.
    // Non-integer keys can increase live but cannot increase this count.
    spec fn prefix_occupied(keys: Seq<bool>, end: int) -> nat
        decreases end,
    {
        if end <= 0 { 0 } else {
            prefix_occupied(keys, end - 1) + if keys[end] { 1nat } else { 0nat }
        }
    }

    spec fn probe_gap(keys:Seq<bool>,hi:int) -> int
        decreases hi,
    {
        if hi<=1 || !keys[hi] { hi } else { probe_gap(keys,hi-1) }
    }

    spec fn probe_border(keys:Seq<bool>,lo:int,hi:int) -> int
        decreases hi-lo,
    {
        if hi-lo<=1 { lo } else {
            let mid=lo+(hi-lo)/2;
            if keys[mid] { probe_border(keys,mid,hi) }
            else { probe_border(keys,lo,mid) }
        }
    }

    #[derive(Clone, Copy)]
    enum Key { Int(i64) }
    struct Table { live: usize, keys: Vec<bool> }

    impl Table {
        fn len(&self) -> (n: usize)
            ensures n == self.live,
        {
            self.live
        }

        fn contains_key(&self, key: &Key) -> (hit: bool)
            requires match *key { Key::Int(i) => 0 < i < self.keys.len() },
            ensures match *key { Key::Int(i) => hit == self.keys@[i as int] },
        {
            match key {
                Key::Int(i) => self.keys[*i as usize],
            }
        }
    }

    // The search derives its own missing index. At each successful
    // downward probe, removing the last key preserves the strict deficit.
    fn sparse_border(table: &Table) -> (n: i64)
        requires
            table.live < i64::MAX,
            table.live + 1 < table.keys.len(),
            prefix_occupied(table.keys@, table.live + 1) <= table.live,
        ensures
            n == probe_border(table.keys@, 0, probe_gap(table.keys@, table.live + 1)),
            0 <= n <= table.live,
            n == 0 || table.keys@[n as int],
            !table.keys@[n + 1],
    {
        // START RUST
        let mut lo = 0;
        let mut hi = table.len() as i64 + 1;
        // A sparse table can have a value at live_count + 1. Walk down
        // to a guaranteed hole before searching for a border.
        while table.contains_key(&Key::Int(hi))
            invariant
                1 <= hi <= table.live + 1,
                table.live < i64::MAX,
                table.live + 1 < table.keys.len(),
                prefix_occupied(table.keys@, hi as int) < hi,
                probe_gap(table.keys@, hi as int) == probe_gap(table.keys@, table.live + 1),
                lo == 0,
            decreases hi,
        {
            proof {
                assert(prefix_occupied(table.keys@, hi as int)
                    == prefix_occupied(table.keys@, hi - 1) + 1);
                assert(hi > 1);
            }
            hi -= 1;
        }
        while hi - lo > 1
            invariant
                0 <= lo < hi <= table.live + 1,
                table.live < i64::MAX,
                table.live + 1 < table.keys.len(),
                lo == 0 || table.keys@[lo as int],
                !table.keys@[hi as int],
                probe_border(table.keys@, lo as int, hi as int)
                    == probe_border(table.keys@, 0, probe_gap(table.keys@, table.live + 1)),
            decreases hi - lo,
        {
            let mid = lo + (hi - lo) / 2;
            if table.contains_key(&Key::Int(mid)) {
                lo = mid;
            } else {
                hi = mid;
            }
        }
        lo
        // END RUST
    }
}
