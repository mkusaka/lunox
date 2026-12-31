//! Kernels proved by verification/open_results.rs.
#[cfg(verus_keep_ghost)]
use super::*;

// Reuse the incoming allocation only when it overwrites every live spill
// value. Otherwise the untouched suffix must remain observable to hooks.
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    ensures
        out.is_some()==eligible(start,count,registers,old),
        out.is_some() ==> start+out.unwrap()==registers
            && out.unwrap()<count && count-out.unwrap()>=old,
))]
pub(crate) fn adopt_prefix(
    start: usize,
    count: usize,
    registers: usize,
    old: usize,
) -> Option<usize> {
    let fixed = registers.checked_sub(start)?;
    let tail = count.checked_sub(fixed)?;
    (tail != 0 && tail >= old).then_some(fixed)
}

#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    ensures
        out.is_some()==(range.0+spill.0==registers && registers<range.1<=registers+spill.1),
        out.is_some() ==> range.0+out.unwrap()==range.1
            && spill.0<out.unwrap()<=spill.0+spill.1,
))]
pub(crate) fn return_len(
    range: (usize, usize),
    registers: usize,
    spill: (usize, usize),
) -> Option<usize> {
    let (begin, end) = range;
    let (prefix, tail) = spill;
    let aligned = registers.checked_sub(begin) == Some(prefix);
    if aligned && end > registers && end - registers <= tail {
        Some(end - begin)
    } else {
        None
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    ensures
        out.0<=holes, out.0+out.1==len,
        len<=holes ==> out.0==len && out.1==0,
        len>holes ==> out.0==holes && out.1==len-holes,
))]
pub(crate) fn split_holes(len: usize, holes: usize) -> (usize, usize) {
    (len.min(holes), len.saturating_sub(holes))
}
