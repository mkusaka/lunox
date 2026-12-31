//! Kernels proved by verification/frame_lookup.rs.
#[cfg(verus_keep_ghost)]
use super::*;

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub enum TraceRow {
    Gap(usize),
    Host,
    Failed(usize),
    Live(usize),
}

// Lua's level zero denotes the most recent frame. The C host stores
// an index plus one so nested calls preserve existing frame tokens.
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    ensures
        out.is_some() == (0<=level<depth),
        match out {
            Some(i)=>i<depth && i+level+1==depth,
            None=>true,
        },
))]
pub(crate) fn frame_index(depth: usize, level: i64) -> Option<usize> {
    if level < 0 || level as u64 >= depth as u64 {
        None
    } else {
        Some(depth - 1 - level as usize)
    }
}

#[cfg(any(verus_keep_ghost, feature = "c-host"))]
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    ensures
        out.is_some() == (0<token<=depth),
        match out {
            Some(n)=>n<depth && token+n==depth,
            None=>true,
        },
))]
pub(crate) fn frame_level(depth: usize, token: usize) -> Option<usize> {
    if token == 0 || token > depth {
        None
    } else {
        Some(depth - token)
    }
}

// Exposed temporaries use positive ordinals. Relative indices and
// registry pseudo-indices have no meaning in lua_getlocal.
#[cfg(any(verus_keep_ghost, feature = "c-host"))]
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    ensures
        out.is_some() == (0<ordinal<=top),
        match out {
            Some(i)=>i<top && i+1==ordinal,
            None=>true,
        },
))]
pub(crate) fn exposed_local(top: usize, ordinal: i64) -> Option<usize> {
    if ordinal <= 0 || ordinal as u64 > top as u64 {
        None
    } else {
        Some(ordinal as usize - 1)
    }
}

// A gap consumes its own frame, then skips all intervening levels.
// Failed positions were recorded from the innermost frame outwards.
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    requires n<count, start+failed<=usize::MAX,
    ensures
        match out {
            TraceRow::Gap(skip)=> count>22 && n==10 && skip>0
                && n+1+skip==count-11,
            _=> !(count>22 && n==10) && denotes(out,count-1-n,host,start,failed),
        },
))]
pub(crate) fn trace_row(
    count: usize,
    n: usize,
    host: usize,
    start: usize,
    failed: usize,
) -> TraceRow {
    if count > 22 && n == 10 {
        return TraceRow::Gap(count - 22);
    }
    let index = count - 1 - n;
    if index < host {
        return TraceRow::Host;
    }
    let i = index - host;
    if i < start {
        TraceRow::Live(i)
    } else if i < start + failed {
        TraceRow::Failed(start + failed - i - 1)
    } else {
        TraceRow::Live(i - failed)
    }
}
