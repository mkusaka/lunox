//! Kernels proved by verification/table_move.rs.
#[cfg(verus_keep_ghost)]
use super::*;

// Validate both inclusive endpoints before running an equality handler
// or performing any reads. The error carries the Lua argument number.
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    ensures out==if last<first {
        Ok(0)
    } else if last-first+1>i64::MAX {
        Err(3)
    } else if target as int+(last-first)>i64::MAX {
        Err(4)
    } else { Ok((last-first+1) as i64) },
))]
pub(crate) fn move_count(first: i64, last: i64, target: i64) -> std::result::Result<i64, u8> {
    if last < first {
        return Ok(0);
    }
    if first <= 0 && last >= i64::MAX + first {
        return Err(3);
    }
    let count = last - first + 1;
    if target > i64::MAX - count + 1 {
        return Err(4);
    }
    Ok(count)
}

// Lua's library validates a position with unsigned arithmetic. A length
// metamethod can return negative values or the maximum signed integer.
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    ensures
        out==if insert { unsigned(pos-1)<unsigned(end as int) }
            else { pos==end || unsigned(pos-1)<=unsigned(end as int) },
        end>=0 && insert ==> (out==(1<=pos<=end)),
        end>=0 && !insert ==> (out==(pos==end || 1<=pos<=end+1 || (end==i64::MAX && pos==i64::MIN))),
))]
pub(crate) fn sequence_position(pos: i64, end: i64, insert: bool) -> bool {
    #[cfg(verus_keep_ghost)]
    proof! {
        casts(pos); casts(end);
    }
    let offset = (pos as u64).wrapping_sub(1);
    if insert {
        offset < end as u64
    } else {
        pos == end || offset <= end as u64
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    requires 0<=start<=end,
    ensures
        out[0]==if start<end { Some(start) } else { None },
        out[1]==if start+1<end { Some((end-1) as i64) } else { None },
))]
pub(crate) fn gap_edges(start: i64, end: i64) -> [Option<i64>; 2] {
    if start == end {
        [None, None]
    } else if start + 1 == end {
        [Some(start), None]
    } else {
        [Some(start), Some(end - 1)]
    }
}
