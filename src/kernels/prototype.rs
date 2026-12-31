//! Kernels proved by verification/prototype.rs.
#[cfg(verus_keep_ghost)]
use super::*;
#[cfg(not(verus_keep_ghost))]
use crate::chunk::Upvalue;
#[cfg(not(verus_keep_ghost))]
use crate::compiler::Binding;
#[cfg(not(verus_keep_ghost))]
use crate::compiler::LocalKind;

#[cfg_attr(verus_keep_ghost, verus_spec)]
pub(crate) const TABLE_ARGS: u8 = 2;

#[cfg_attr(verus_keep_ghost, verus_spec)]
pub(crate) const HIDDEN_ARGS: u8 = 1;

// This is a necessary frame bound for a direct call. Nested expressions
// may require more temporary registers during lowering.
#[cfg_attr(verus_keep_ghost, verus_spec(ok =>
    ensures ok == (hidden + slots + locals <= limit),
))]
pub(crate) fn registers_fit(limit: usize, hidden: usize, slots: usize, locals: usize) -> bool {
    let Some(free) = limit.checked_sub(hidden) else {
        return false;
    };
    let Some(remaining) = free.checked_sub(slots) else {
        return false;
    };
    locals <= remaining
}

#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    ensures out == occupied(live@, live@.len()), out <= live.len(),
))]
pub(crate) fn live_registers(live: &[Binding]) -> usize {
    let mut used = 0usize;
    let mut i = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= live.len(),
            used <= i,
            used == occupied(live@, i as nat),
        decreases live.len()-i,
    ))]
    while i < live.len() {
        if matches!(
            &live[i],
            Binding::Local(
                _,
                LocalKind::Mutable | LocalKind::ReadOnly | LocalKind::Vararg
            )
        ) {
            used += 1;
        }
        i += 1;
    }
    used
}

#[cfg_attr(verus_keep_ghost, verus_spec(room =>
    ensures
        match room {
            Some(n) => base + hidden + occupied(live@, live@.len()) + n == 255,
            None => base + hidden + occupied(live@, live@.len()) > 255,
        },
))]
pub(crate) fn constructor_room(base: usize, hidden: usize, live: &[Binding]) -> Option<usize> {
    let free = 255usize.checked_sub(base)?;
    let available = free.checked_sub(hidden)?;
    available.checked_sub(live_registers(live))
}

// Lua 5.5 maxtostore chooses a SETLIST batch using the registers
// remaining after allocating the constructor itself.
#[cfg_attr(verus_keep_ghost, verus_spec(n =>
    ensures
        n > 0,
        free > 0 ==> n <= free,
        free < 80 ==> n == 1,
        80 <= free < 160 ==> n == 10,
        free >= 160 ==> n == free / 5,
))]
pub(crate) fn constructor_batch(free: usize) -> usize {
    if free >= 160 {
        free / 5
    } else if free >= 80 {
        10
    } else {
        1
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(next =>
    requires pending < batch, free > 0 ==> batch <= free,
    ensures
        next.is_none() == (free == 0),
        match next {
            Some(n) => n < batch && n < free
                && (n == 0) == (pending + 1 == batch)
                && (n > 0 ==> n == pending + 1),
            None => true,
        },
))]
pub(crate) fn list_field(free: usize, batch: usize, pending: usize) -> Option<usize> {
    if pending >= free {
        return None;
    }
    if pending + 1 == batch {
        Some(0)
    } else {
        Some(pending + 1)
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok =>
    ensures ok == (hidden + slots + occupied(live@, live@.len()) <= limit),
))]
pub(crate) fn binding_space(limit: usize, hidden: usize, slots: usize, live: &[Binding]) -> bool {
    #[cfg(verus_keep_ghost)]
    proof! {
        occupied_bound(live@, live@.len());
    }
    if registers_fit(limit, hidden, slots, live.len()) {
        return true;
    }
    registers_fit(limit, hidden, slots, live_registers(live))
}

// Each increment would check luaE_incCstack. An iterative batch must
// stop at the first threshold, even if it would cross both thresholds.
#[cfg_attr(verus_keep_ghost, verus_spec(next =>
    ensures
        match next {
            Some(n) => n == depth + extra && n < 220 && (depth < 200 ==> n < 200),
            None => depth + extra >= 220 || (depth < 200 && depth + extra >= 200),
        },
))]
pub(crate) fn parser_advance(depth: usize, extra: usize) -> Option<usize> {
    let limit = if depth < 200 { 200 } else { 220 };
    let next = depth.checked_add(extra)?;
    if next < limit { Some(next) } else { None }
}

#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    ensures out == if flags == 1 {params+1} else {0},
))]
pub(crate) fn vararg_adjustment(flags: u8, params: u8) -> usize {
    if flags == HIDDEN_ARGS {
        usize::from(params) + 1
    } else {
        0
    }
}

// VARARG carries a table bit. Hidden bulk reads ignore B. GETVARG
// has no such bit and must name the hidden parameter slot in B.
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    ensures out.is_ok() == access_ok(flags, params, b, table),
))]
pub(crate) fn vararg_register(
    flags: u8,
    params: u8,
    b: usize,
    table: Option<bool>,
) -> std::result::Result<(), &'static str> {
    if let Some(k) = table {
        if flags == 0 || k != (flags == TABLE_ARGS) {
            return Err("wrong vararg storage kind");
        }
        if k && b != usize::from(params) {
            return Err("wrong vararg table register");
        }
    } else if flags != HIDDEN_ARGS || b != usize::from(params) {
        return Err("invalid hidden vararg register");
    }
    Ok(())
}

#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    ensures out.is_ok()==descriptor(params,stack,flags,upvalues as nat,words as nat),
))]
pub(crate) fn valid_descriptor(
    params: u8,
    stack: u8,
    flags: u8,
    upvalues: usize,
    words: usize,
) -> std::result::Result<(), &'static str> {
    if words == 0 || stack < params || upvalues > 255 {
        return Err("invalid prototype descriptor");
    }
    if flags != 0 && (!matches!(flags, HIDDEN_ARGS | TABLE_ARGS) || stack <= params) {
        return Err("invalid variadic frame");
    }
    Ok(())
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok =>
    ensures ok==(forall |i:int| 0<=i<items.len() ==> fits(#[trigger] items@[i],registers,inherited)),
))]
pub(crate) fn valid_captures(items: &[Upvalue], registers: u8, inherited: usize) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i<=items.len(),
            forall |j:int| 0<=j<i ==> fits(#[trigger] items@[j],registers,inherited),
        decreases items.len()-i,
    ))]
    while i < items.len() {
        let up = &items[i];
        let limit = if up.in_stack {
            usize::from(registers)
        } else {
            inherited
        };
        if usize::from(up.index) >= limit {
            return false;
        }
        i += 1;
    }
    true
}
