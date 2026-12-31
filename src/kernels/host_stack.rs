//! Kernels proved by verification/host_stack.rs.
#[cfg(verus_keep_ghost)]
use super::*;
#[cfg(all(not(verus_keep_ghost), all(feature = "c-host", target_os = "linux")))]
use crate::vm::NATIVE_LIMIT;
#[cfg(all(not(verus_keep_ghost), feature = "c-host"))]
use crate::vm::host_api::MAX;

// This arithmetic guard does not establish the true frame cost or
// the validity of the stack interval supplied by pthreads.
// Reserve space for propagation, hooks and cleanup below the next callback.
// This is an admission check, not a bound on arbitrary user code.
#[cfg(any(verus_keep_ghost, all(feature = "c-host", target_os = "linux")))]
#[cfg_attr(verus_keep_ghost, verus_spec(ok =>
    ensures
        ok == (0 < low && low + 4_194_304 <= here < high),
        ok ==> low + 4_194_304 < high,
))]
pub(crate) fn worker_room(low: usize, high: usize, here: usize) -> bool {
    low != 0 && low <= here && here < high && here - low >= 4_194_304
}

// The extra logical slots are separate from the native call budget.
#[cfg(any(verus_keep_ghost, all(feature = "c-host", target_os = "linux")))]
#[cfg_attr(verus_keep_ghost, verus_spec(limit =>
    ensures
        MIXED_DEPTH <= limit <= 864,
        limit == 464 + 2 * (if libraries < 200 { libraries as int } else { 200int }),
))]
pub(crate) fn library_worker_limit(libraries: usize) -> usize {
    let live = libraries.min(NATIVE_LIMIT);
    NATIVE_LIMIT * 2 + 64 + live * 2
}

#[cfg(any(verus_keep_ghost, feature = "c-host"))]
#[cfg_attr(verus_keep_ghost, verus_spec(total =>
    requires children <= u64::MAX,
    ensures total == children * 216 + (children + 1) * ((40 + 5) * 16),
))]
pub(crate) fn thread_baseline(children: usize) -> u128 {
    #[cfg(verus_keep_ghost)]
    proof! {
        assert((40int + 5) * 16 == 720);
        assert(children * 216 + (children + 1) * 720 == 720 + children * 936) by(nonlinear_arith);
    }
    720 + children as u128 * 936
}

#[cfg(any(verus_keep_ghost, feature = "c-host"))]
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    requires
        720 <= total,
        total <= u128::MAX - u64::MAX,
        bytes <= u64::MAX,
    ensures out + 720 == total + bytes,
))]
pub(crate) fn replace_stack(total: u128, bytes: usize) -> u128 {
    total - 720 + bytes as u128
}

#[cfg(any(verus_keep_ghost, feature = "c-host"))]
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    requires
        720 <= total,
        total <= u128::MAX - 2 * u64::MAX,
        bytes <= u64::MAX,
        frames <= u64::MAX,
    ensures out + 720 == total + bytes + frames,
))]
pub(crate) fn replace_thread(total: u128, bytes: usize, frames: usize) -> u128 {
    replace_stack(total, bytes) + frames as u128
}

// Include the private function position. A request that exactly reaches
// stack_last triggers growth. Lua grows by half unless more is needed.
#[cfg(any(verus_keep_ghost, feature = "c-host"))]
#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    ensures
        result.is_some() == (top + n + 1 <= MAX && capacity <= MAX),
        result.is_some() ==> top + n + 1 <= result.unwrap() <= MAX,
        result.is_some() ==> capacity <= result.unwrap(),
        result.is_some() && top + n + 1 < capacity ==> result.unwrap() == capacity,
        result.is_some() && top + n + 1 >= capacity ==> result.unwrap()
            == if capacity + capacity / 2 > MAX {
                MAX as int
            } else if capacity + capacity / 2 >= top + n + 1 {
                capacity + capacity / 2
            } else {
                top + n + 1
            },
        result.is_some() ==> (result.unwrap() + 5) * 16 <= u32::MAX,
))]
pub(crate) fn stack_target(top: usize, n: usize, capacity: usize) -> Option<usize> {
    if top >= MAX || n >= MAX - top || capacity > MAX {
        return None;
    }
    let needed = top + 1 + n;
    if needed < capacity {
        Some(capacity)
    } else {
        Some((capacity + capacity / 2).min(MAX).max(needed))
    }
}

#[cfg(any(verus_keep_ghost, feature = "c-host"))]
#[cfg_attr(verus_keep_ghost, verus_spec(base =>
    requires
        nargs + 2 <= slots,
        prefix + slots <= MAX,
    ensures
        prefix < base < prefix + slots,
        base + nargs + 1 == prefix + slots,
))]
pub(crate) fn call_prefix(prefix: usize, slots: usize, nargs: usize) -> usize {
    let skip = slots.saturating_sub(nargs.saturating_add(1));
    prefix.saturating_add(skip)
}

#[cfg(any(verus_keep_ghost, feature = "c-host"))]
#[cfg_attr(verus_keep_ghost, verus_spec(start =>
    ensures
        start.is_some() == (count<=top),
        start.is_some() ==> start.unwrap()+count==top,
        start.is_some() && top<=MAX ==> 1<=start.unwrap()+1<=i32::MAX,
))]
pub(crate) fn transfer_prefix(top: usize, count: usize) -> Option<usize> {
    top.checked_sub(count)
}

// A callback can address any suspended caller. Its prefix is the
// newest outstanding call on that Lua thread, not the last call overall.
#[cfg(any(verus_keep_ghost, feature = "c-host"))]
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    ensures
        (forall |j:int| 0<=j<bases.len() ==> (#[trigger] bases@[j]).0 != id) ==> out==0,
        forall |j:int| 0<=j<bases.len() && (#[trigger] bases@[j]).0==id &&
            (forall |k:int| j<k<bases.len() ==> (#[trigger] bases@[k]).0!=id)
            ==> out==bases@[j].1,
))]
pub(crate) fn thread_prefix(bases: &[(usize, usize)], id: usize) -> usize {
    let mut i = bases.len();
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i<=bases.len(),
            forall |j:int| i<=j<bases.len() ==> (#[trigger] bases@[j]).0!=id,
        decreases i,
    ))]
    while i > 0 {
        i -= 1;
        if bases[i].0 == id {
            return bases[i].1;
        }
    }
    0
}

// Each direct same-thread call contributes one function position
// already visible among the active frames. Keep all caller data slots.
#[cfg(any(verus_keep_ghost, feature = "c-host"))]
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    ensures ({
        let calls=direct_calls(bases@,id,bases.len() as int);
        let shared=if calls<frames {calls} else {frames as int};
        &&& 0<=calls<=bases.len()
        &&& out<=prefix
        &&& out==if shared<=prefix {prefix-shared} else {0}
    }),
))]
pub(crate) fn caller_slots(
    bases: &[(usize, usize)],
    id: usize,
    prefix: usize,
    frames: usize,
) -> usize {
    let mut overlap = 0usize;
    let mut i = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i<=bases.len(),overlap<=i,overlap==direct_calls(bases@,id,i as int),
        decreases bases.len()-i,
    ))]
    while i < bases.len() {
        if bases[i].0 == id {
            overlap += 1;
        }
        i += 1;
    }
    prefix.saturating_sub(overlap.min(frames))
}

// The private base position precedes the visible prefix (which
// already includes the function). At exactly 20 free slots, Lua
// enters the growth path before installing a new CallInfo.
// The prefix includes the callback's own function slot. stack_target
// counts the private base slot. C entries need LUA_MINSTACK spare slots.
#[cfg(any(verus_keep_ghost, all(feature = "c-host", target_os = "linux")))]
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    ensures
        out.is_some() == (prefix+values+21<=MAX && capacity<=MAX),
        out.is_some() ==> prefix+values+21<=out.unwrap()<=MAX,
        out.is_some() ==> capacity<=out.unwrap(),
        out.is_some() && 21<=capacity<MAX ==>
            (out.unwrap()>capacity)==(prefix+values+21>=capacity),
        prefix==1 && values==0 && capacity==21 ==> out==Some(31usize),
        prefix+values==19 && capacity==40 ==> out==Some(60usize),
        prefix+values==18 && capacity==40 ==> out==Some(40usize),
))]
pub(crate) fn callback_target(prefix: usize, values: usize, capacity: usize) -> Option<usize> {
    stack_target(prefix.saturating_add(values), 20, capacity)
}

#[cfg(any(verus_keep_ghost, feature = "c-host"))]
#[cfg_attr(verus_keep_ghost, verus_spec(target =>
    ensures
        target.is_some() == (prefix + values + 1 + extra <= MAX && capacity <= MAX),
        target.is_some() ==> prefix + values + 1 + extra <= target.unwrap() <= MAX,
        target.is_some() ==> capacity <= target.unwrap(),
))]
pub(crate) fn frame_target(
    prefix: usize,
    values: usize,
    extra: usize,
    capacity: usize,
) -> Option<usize> {
    stack_target(prefix.saturating_add(values), extra, capacity)
}
