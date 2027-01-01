//! Kernels proved by verification/selection.rs.
#[cfg(verus_keep_ghost)]
use super::*;

// Offset into the available tail of a logical argument list. An index
// before that tail needs the full call, even when it is otherwise valid.
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    requires available <= len,
    ensures
        out.is_some() <==> index != 0 && requested(index,len as nat) <= available,
        out.is_some() ==> out.unwrap() + requested(index,len as nat) == available,
))]
pub(crate) fn select_offset(index: i64, len: usize, available: usize) -> Option<usize> {
    let count = match index {
        ..=-1 => usize::try_from(index.abs_diff(0)).ok()?,
        0 => return None,
        1.. => len.saturating_sub(usize::try_from(index - 1).unwrap_or(usize::MAX)),
    };
    available.checked_sub(count)
}

// select from the suffix a register window still holds. The pick is the one
// the whole list of len values would give, whatever precedes the suffix.
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    requires tail@.len() <= len,
    ensures
        out.is_some() <==> index != 0 && requested(index, len as nat) <= tail@.len(),
        out.is_some() ==> out.unwrap()@.len() == requested(index, len as nat),
        out.is_some() ==> forall |head: Seq<T>, k: int| head.len() + tail@.len() == len
            && 0 <= k < out.unwrap()@.len() ==> cloned::<T>(
                #[trigger] (head + tail@)[len - requested(index, len as nat) + k], out.unwrap()@[k]),
))]
pub(crate) fn pick_tail<T: Clone>(index: i64, len: usize, tail: &[T]) -> Option<Vec<T>> {
    let start = select_offset(index, len, tail.len())?;
    Some(tail[start..].to_vec())
}

// Both GETVARG paths receive an already-normalized key.
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    ensures
        out.is_some() <==> 1 <= key <= len,
        out.is_some() ==> out.unwrap() < len && out.unwrap() + 1 == key,
))]
pub(crate) fn extra_index(key: i64, len: usize) -> Option<usize> {
    let offset = usize::try_from(key).ok()?.checked_sub(1)?;
    (offset < len).then_some(offset)
}

#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    ensures out == (key@.len() == 1 && key@[0] == 110),
))]
pub(crate) fn extra_count_key(key: &[u8]) -> bool {
    key.len() == 1 && key[0] == b'n'
}

#[cfg_attr(verus_keep_ghost, verus_spec(fits =>
    ensures
        fits <==> used + count <= 1000000,
        !fits ==> used + count > 1000000,
))]
pub(crate) fn vararg_space(used: usize, count: usize) -> bool {
    used <= 1_000_000 && count <= 1_000_000 - used
}

// Lua 5.5 getnumargs validates the raw integer independently of wanted.
// Lua validates the raw n field before limiting the number of reads.
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    ensures
        out.is_some() <==> 0 <= n <= 1073741823,
        out.is_some() ==> out.unwrap() <= n,
        out.is_some() ==> out.unwrap() == match wanted {
            Some(limit) if limit < n => limit as int,
            _ => n as int,
        },
))]
pub(crate) fn vararg_count(n: i64, wanted: Option<usize>) -> Option<usize> {
    let count = usize::try_from(n).ok()?;
    if count > i32::MAX as usize / 2 {
        return None;
    }
    match wanted {
        Some(limit) if limit < count => Some(limit),
        _ => Some(count),
    }
}

// A full call includes the selector itself. The prefix survives the
// split and is visible below the results through a native return hook.
// select returns a suffix of all slots following the selector. The
// selector itself remains visible as the first native temporary.
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    ensures
        out.is_some() <==> argc > 0 && index != 0 && index > -(argc as int),
        out.is_some() ==> 1 <= out.unwrap() <= argc,
        out.is_some() ==> out.unwrap() + requested(index, (argc-1) as nat) == argc,
        out.is_some() ==> out.unwrap() == if index < 0 {argc+index}
            else if index < argc {index as int} else {argc as int},
))]
pub(crate) fn selector_prefix(index: i64, argc: usize) -> Option<usize> {
    let len = argc.checked_sub(1)?;
    let start = select_offset(index, len, len)?;
    Some(start + 1)
}
