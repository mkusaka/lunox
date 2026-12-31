//! Kernels proved by verification/border.rs.
#[cfg(verus_keep_ghost)]
use super::*;
#[cfg(not(verus_keep_ghost))]
use crate::vm::Key;
#[cfg(not(verus_keep_ghost))]
use crate::vm::storage::Table;

// The search derives its own missing index. At each successful
// downward probe, removing the last key preserves the strict deficit.
#[cfg_attr(verus_keep_ghost, verus_spec(n =>
    requires
        table.live < i64::MAX,
        table.live + 1 < table.keys.len(),
        prefix_occupied(table.keys@, table.live + 1) <= table.live,
    ensures
        n == probe_border(table.keys@, 0, probe_gap(table.keys@, table.live + 1)),
        0 <= n <= table.live,
        n == 0 || table.keys@[n as int],
        !table.keys@[n + 1],
))]
pub(crate) fn sparse_border(table: &Table) -> i64 {
    let mut lo = 0;
    let mut hi = table.len() as i64 + 1;
    // A sparse table can have a value at live_count + 1. Walk down
    // to a guaranteed hole before searching for a border.
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            1 <= hi <= table.live + 1,
            table.live < i64::MAX,
            table.live + 1 < table.keys.len(),
            prefix_occupied(table.keys@, hi as int) < hi,
            probe_gap(table.keys@, hi as int) == probe_gap(table.keys@, table.live + 1),
            lo == 0,
        decreases hi,
    ))]
    while table.contains_key(&Key::Int(hi)) {
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(prefix_occupied(table.keys@, hi as int)
                == prefix_occupied(table.keys@, hi - 1) + 1);
            assert(hi > 1);
        }
        hi -= 1;
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 <= lo < hi <= table.live + 1,
            table.live < i64::MAX,
            table.live + 1 < table.keys.len(),
            lo == 0 || table.keys@[lo as int],
            !table.keys@[hi as int],
            probe_border(table.keys@, lo as int, hi as int)
                == probe_border(table.keys@, 0, probe_gap(table.keys@, table.live + 1)),
        decreases hi - lo,
    ))]
    while hi - lo > 1 {
        let mid = lo + (hi - lo) / 2;
        if table.contains_key(&Key::Int(mid)) {
            lo = mid;
        } else {
            hi = mid;
        }
    }
    lo
}
