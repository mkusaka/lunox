//! Kernels proved by verification/pattern_capture.rs.
#[cfg(verus_keep_ghost)]
use super::*;

#[derive(Clone, Copy)]
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) enum Capture {
    Open(usize),
    Position(usize),
    Span(usize, usize),
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) struct Hit {
    pub(crate) start: usize,
    pub(crate) end: usize,
    pub(crate) captures: Vec<Capture>,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) enum Backref {
    Invalid,
    Retry,
    Compare(usize, usize),
}

// Active match depth includes the current call. A failed optional
// branch has one alternative and returns to its parent; the other
// quantifiers try the suffix again at the same depth.
#[cfg_attr(verus_keep_ghost, verus_spec(next =>
    requires 2 <= depth <= 201,
    ensures next == if optional { depth-1 } else { depth as int },
))]
pub(crate) fn retry_level(depth: usize, optional: bool) -> usize {
    if optional { depth - 1 } else { depth }
}

#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    ensures out == reference(captures@, number as int),
))]
pub(crate) fn backreference(captures: &[Capture], number: usize) -> Backref {
    if number == 0 || number > captures.len() {
        return Backref::Invalid;
    }
    match captures[number - 1] {
        Capture::Open(_) => Backref::Invalid,
        Capture::Position(_) => Backref::Retry,
        Capture::Span(a, b) => Backref::Compare(a, b),
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    ensures out==selected(hit,index as int),
))]
pub(crate) fn capture_at(hit: &Hit, index: usize) -> Option<Capture> {
    if index == 0 || (index == 1 && hit.captures.is_empty()) {
        Some(Capture::Span(hit.start, hit.end))
    } else if index <= hit.captures.len() {
        Some(hit.captures[index - 1])
    } else {
        None
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(count =>
    ensures count==requested(len as int,find,first_only),
))]
pub(crate) fn capture_count(len: usize, find: bool, first_only: bool) -> usize {
    if first_only || (len == 0 && !find) {
        1
    } else {
        len
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(position =>
    requires at<i64::MAX,
    ensures position==at+1,
))]
pub(crate) fn pattern_position(at: usize) -> i64 {
    at as i64 + 1
}

#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    requires start<=end,
    ensures
        out.is_some()==(end-start<=remaining),
        out.is_some() ==> out.unwrap()==remaining-(end-start),
))]
pub(crate) fn capture_remaining(remaining: usize, start: usize, end: usize) -> Option<usize> {
    remaining.checked_sub(end - start)
}

#[cfg_attr(verus_keep_ghost, verus_spec(slot =>
    ensures slot.is_some() == discarded.is_some(),
        slot.is_some() ==> slot.unwrap() == 0,
))]
pub(crate) fn unchanged_subject_slot(discarded: Option<usize>) -> Option<usize> {
    if discarded.is_some() { Some(0) } else { None }
}
