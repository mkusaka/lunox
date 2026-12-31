//! Kernels proved by verification/host_entries.rs.
#[cfg(verus_keep_ghost)]
use super::*;

#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    ensures ({
        let n=source.len();
        let (a,b,dots)=out;
        &&& a<=b<=n
        &&& b-a+(if dots {3int} else {0int})+(if a==0 {11int} else {0int})<=59
        &&& if n>0 && source@[0]==61 {
            a==1 && b==(if n<60 {n as int} else {60int}) && !dots
        } else if n>0 && source@[0]==64 {
            b==n && dots==(n>60) && a==(if dots {n-56} else {1int})
        } else {
            &&& a==0 && b<=45 && dots==(b<n || b==45)
            &&& b<n && b<45 ==> source@[b as int]==10
            &&& forall |j:int| 0<=j<b ==> #[trigger] source@[j]!=10
        }
    }),
))]
pub(crate) fn short_span(source: &[u8]) -> (usize, usize, bool) {
    let n = source.len();
    if !source.is_empty() && source[0] == b'=' {
        return (1, n.min(60), false);
    }
    if !source.is_empty() && source[0] == b'@' {
        if n > 60 {
            return (n - 56, n, true);
        }
        return (1, n, false);
    }
    let mut end = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n==source.len(),end<=n,end<=45,
            forall |j:int| 0<=j<end ==> #[trigger] source@[j]!=10,
        decreases n-end,
    ))]
    while end < n && end < 45 && source[end] != b'\n' {
        end += 1;
    }
    (0, end, end < n || end == 45)
}

// C's point2uint discards high bits before the remainder.
#[cfg_attr(verus_keep_ghost, verus_spec(i =>
    ensures i < 53, i == (address as int) % 53,
))]
pub(crate) fn label_row(address: u32) -> usize {
    (address as usize) % 53
}

// The adapter echoes the requested identity on success and zero
// on refusal. A different nonzero identity is a protocol error.
#[cfg(any(verus_keep_ghost, all(feature = "c-host", target_os = "linux")))]
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    ensures
        (out == Some(true)) == (ready && empty && accepted == wire && wire != 0),
        (out == Some(false)) == (ready && empty && accepted == 0),
        out.is_some() == (ready && empty && (accepted == 0 || accepted == wire)),
))]
pub(crate) fn object_reply(wire: i64, accepted: i64, ready: bool, empty: bool) -> Option<bool> {
    if !ready || !empty || (accepted != 0 && accepted != wire) {
        None
    } else {
        Some(accepted != 0)
    }
}

// An approved resize has exactly one outstanding positive identity.
// Echo it on commit and negate it on rollback.
#[cfg(any(verus_keep_ghost, all(feature = "c-host", target_os = "linux")))]
#[cfg_attr(verus_keep_ghost, verus_spec(value =>
    requires wire > 0,
    ensures
        value == wire || value == -wire,
        (value > 0) == committed,
        (value < 0) == !committed,
        value != i64::MIN,
))]
pub(crate) fn resize_token(wire: i64, committed: bool) -> i64 {
    if committed { wire } else { -wire }
}

// One private C entry per native, before any closure adds its own cells.
#[cfg(any(verus_keep_ghost, feature = "c-host"))]
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    ensures
        out.is_some() == (index < 256),
        out.is_some() ==> -256 <= out.unwrap() < 0,
        out.is_some() ==> -(out.unwrap() + 1) == index,
))]
pub(crate) fn native_handle(index: usize) -> Option<i64> {
    if index < 256 {
        Some(-(index as i64 + 1))
    } else {
        None
    }
}

#[cfg(any(verus_keep_ghost, all(feature = "c-host", target_os = "linux")))]
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    ensures
        out.is_some() == (thread <= i64::MAX),
        out.is_some() ==> 0 <= out.unwrap() == thread,
        out.is_some() ==> out.unwrap() as usize == thread,
))]
pub(crate) fn search_thread(thread: usize) -> Option<i64> {
    if thread as u64 > i64::MAX as u64 {
        None
    } else {
        Some(thread as i64)
    }
}
