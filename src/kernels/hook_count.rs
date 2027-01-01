//! Kernels proved by verification/hook_count.rs.
#[cfg(verus_keep_ghost)]
use super::*;
#[cfg(not(verus_keep_ghost))]
use crate::vm::Value;
#[cfg(not(verus_keep_ghost))]
use crate::vm::Values;

// A zero budget rejects the step without changing the counter.
#[cfg_attr(verus_keep_ghost, verus_spec(allowed =>
    ensures
        allowed == (*old(budget) != Some(0u64)),
        *final(budget) == match *old(budget) {
            Some(n) if n > 0 => Some((n - 1) as u64),
            other => other,
        },
))]
#[inline]
pub(crate) fn charge_step(budget: &mut Option<u64>) -> bool {
    if let Some(n) = budget {
        let Some(remaining) = n.checked_sub(1) else {
            return false;
        };
        *n = remaining;
    }
    true
}

// Hook callbacks suppress recursive delivery, but their own instructions
// still advance the counter and reload it when a period elapses.
#[cfg_attr(verus_keep_ghost, verus_spec(fire =>
    ensures
        fire == (*old(remaining)==1 && !busy),
        *final(remaining) == (if *old(remaining)==0 { 0int }
            else if *old(remaining)==1 { period as int }
            else { *old(remaining)-1 }),
))]
pub(crate) fn count_event(remaining: &mut u32, period: u32, busy: bool) -> bool {
    if *remaining == 0 {
        return false;
    }
    *remaining -= 1;
    if *remaining != 0 {
        return false;
    }
    *remaining = period;
    !busy
}

#[cfg_attr(verus_keep_ghost, verus_spec(top =>
    ensures
        top >= live, top >= registers, fixed ==> top >= args,
        top == live || top == registers || (fixed && top == args),
))]
pub(crate) fn hook_top(live: usize, registers: usize, args: usize, fixed: bool) -> usize {
    let protected = if fixed && args > registers {
        args
    } else {
        registers
    };
    live.max(protected)
}

#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    ensures
        match *old(pending) {
            Some((owner,value)) if owner==depth =>
                out==Some(value) && final(pending).is_none(),
            _ => out.is_none() && *final(pending)==*old(pending),
        },
))]
pub(crate) fn take_named(pending: &mut Option<(usize, Value)>, depth: usize) -> Option<Value> {
    match pending.take() {
        Some((owner, value)) if owner == depth => Some(value),
        other => {
            *pending = other;
            None
        }
    }
}

// A debugger can write false into a successful status cell. Consult
// the original outcome before exposing the edited value to a hook.
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    ensures
        *old(status) == Value::Bool(false) ==> *final(status) == Value::Bool(false) && out == Some(success),
        *old(status) != Value::Bool(false) ==> *final(status) == success && out.is_none(),
))]
pub(crate) fn transfer_status(status: &mut Value, success: Value) -> Option<Value> {
    if matches!(status, Value::Bool(false)) {
        Some(success)
    } else {
        *status = success;
        None
    }
}

// A successful write returns only the label. A read returns the label
// and the existing value, including nil.
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    ensures
        match replacement {
            Some(v) => *final(slot)==v && out@==seq![name],
            None => *final(slot)==*old(slot) && out@==seq![name,*old(slot)],
        },
))]
pub(crate) fn edit_local(name: Value, slot: &mut Value, replacement: Option<Value>) -> Values {
    if let Some(v) = replacement {
        *slot = v;
        vec![name]
    } else {
        vec![name, slot.clone()]
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(cell =>
    ensures
        cell.is_some() == (level+depth==stack && live<=index),
        match cell {
            Some(i) => live+i==index,
            None => true,
        },
))]
pub(crate) fn hook_cell(
    stack: usize,
    level: usize,
    depth: usize,
    live: usize,
    index: usize,
) -> Option<usize> {
    if stack.checked_sub(level) == Some(depth) {
        index.checked_sub(live)
    } else {
        None
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(flags =>
    ensures
        flags <= 7,
        flags == has(mask@,0,b'c') as int + 2*(has(mask@,0,b'r') as int)
            + 4*(has(mask@,0,b'l') as int),
))]
pub(crate) fn hook_flags(mask: &[u8]) -> u8 {
    let mut call = false;
    let mut ret = false;
    let mut line = false;
    let mut i = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i<=mask.len(),
            (call || has(mask@,i as int,b'c'))==has(mask@,0,b'c'),
            (ret || has(mask@,i as int,b'r'))==has(mask@,0,b'r'),
            (line || has(mask@,i as int,b'l'))==has(mask@,0,b'l'),
        decreases mask.len()-i,
    ))]
    while i < mask.len() && mask[i] != 0 {
        match mask[i] {
            b'c' => call = true,
            b'r' => ret = true,
            b'l' => line = true,
            _ => {}
        }
        i += 1;
    }
    (call as u8) + 2 * (ret as u8) + 4 * (line as u8)
}

// A hook callback ends, by return or error. Delivery starts only when no hook
// is running, so this restores the state before it. A failed callback leaves
// no yield behind.
#[inline]
#[cfg_attr(verus_keep_ghost, verus_spec(
    ensures !*final(busy), !*final(yieldable), *final(yielding) == (*old(yielding) && !failed),
))]
pub(crate) fn end_hook(busy: &mut bool, yieldable: &mut bool, yielding: &mut bool, failed: bool) {
    *yieldable = false;
    if failed {
        *yielding = false;
    }
    *busy = false;
}
