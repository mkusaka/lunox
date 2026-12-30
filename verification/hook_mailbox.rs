//! Ownership model for c-host/debug.inc. Each exchange or store on a
//! lock-free atomic is a transition. One reader, one setter and one
//! interrupting setter may own slots. A setter owns its old slot between
//! exchange and release. Zero means no slot. This models sequentially
//! consistent publication, not C compilation, signal delivery or fairness.
use vstd::prelude::*;

verus! {

spec fn apart(a: int, b: int) -> bool {
    a == 0 || a != b
}

spec fn valid(p: int, r: int, w: int, s: int) -> bool {
    0 <= p <= 4 && 0 <= r <= 4 && 0 <= w <= 4 && 0 <= s <= 4
    && apart(p, r) && apart(p, w) && apart(p, s)
    && apart(r, w) && apart(r, s) && apart(w, s)
}

spec fn busy(q: int, p: int, r: int, w: int, s: int) -> bool {
    q != 0 && (q == p || q == r || q == w || q == s)
}

proof fn initial(q: int)
    ensures valid(0, 0, 0, 0), !busy(q, 0, 0, 0, 0),
{}

// Setters are symmetric. A snapshot always admits some free slot.
// This does not guarantee progress when the snapshot keeps changing.
proof fn available(p: int, r: int, s: int)
    requires valid(p, r, 0, s),
    ensures
        !busy(1, p, r, 0, s) || !busy(2, p, r, 0, s)
        || !busy(3, p, r, 0, s) || !busy(4, p, r, 0, s),
{}

proof fn reserve(p: int, r: int, s: int, i: int, q: int)
    requires valid(p, r, 0, s), 1 <= i <= 4, !busy(i, p, r, 0, s),
    ensures
        valid(p, r, i, s), valid(p, r, s, i),
        busy(q, p, r, i, s) == (q == i || busy(q, p, r, 0, s)),
        i != p && i != r && i != s,
{}

// A setter exchanging latest retains the displaced slot until release.
// Neither another publisher nor the reader can then acquire that slot.
proof fn publish(p: int, r: int, w: int, s: int, q: int)
    requires valid(p, r, w, s), w != 0,
    ensures
        valid(w, r, p, s), valid(w, r, s, p),
        busy(q, w, r, p, s) == busy(q, p, r, w, s),
        p != 0 ==> p != r && p != w && p != s,
{}

proof fn take(p: int, w: int, s: int, q: int)
    requires valid(p, 0, w, s),
    ensures
        valid(0, p, w, s),
        busy(q, 0, p, w, s) == busy(q, p, 0, w, s),
        p != 0 ==> p != w && p != s,
{}

// Handles either a consumed slot or a displaced slot, even if a
// different setter has published again in the meantime.
proof fn release(p: int, r: int, w: int, s: int, q: int)
    requires valid(p, r, w, s),
    ensures
        valid(p, 0, w, s), valid(p, r, 0, s), valid(p, r, w, 0),
        busy(q, p, 0, w, s) == (q != r && busy(q, p, r, w, s)),
        busy(q, p, r, 0, s) == (q != w && busy(q, p, r, w, s)),
        busy(q, p, r, w, 0) == (q != s && busy(q, p, r, w, s)),
{}

// Project the shared pending_hooks latch onto one coroutine. "drain"
// means a poll took the flag and has not yet visited this coroutine.
// "owe" records publication before notification by either setter.
spec fn covered(p: int, pending: bool, drain: bool, owe: bool, other: bool) -> bool {
    p == 0 || pending || drain || owe || other
}

proof fn notify(p: int, flag: bool, drain: bool, other: bool)
    ensures
        covered(0, false, false, false, false),
        covered(p, flag, drain, true, other),
        covered(p, true, drain, false, other),
        covered(p, flag, drain, other, true),
        covered(p, true, drain, other, false),
{}

proof fn poll_and_visit(p: int, flag: bool, a: bool, b: bool)
    requires covered(p, flag, false, a, b),
    ensures
        covered(p, false, flag, a, b),
        covered(0, flag, false, a, b),
        !a && !b && p != 0 ==> flag,
{}

}
