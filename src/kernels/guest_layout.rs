//! Kernels proved by verification/guest_layout.rs.
#[cfg(verus_keep_ghost)]
use super::*;

#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    ensures out == if fresh { 40int } else { 0int },
))]
pub(crate) fn cell_cost(fresh: bool) -> u128 {
    if fresh { 40 } else { 0 }
}

// Lua 5.5.1 default 64-bit layout. A light C function is a value,
// while a C closure embeds TValue slots and a Lua closure stores pointers.
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    requires slots <= u64::MAX,
    ensures out == closure_cost(c_function,slots),
))]
pub(crate) fn closure_bytes(c_function: bool, slots: usize) -> u128 {
    if c_function && slots == 0 {
        return 0;
    }
    32 + slots as u128 * if c_function { 16 } else { 8 }
}

// Lua 5.5.1 LP64 luaF_protosize. The caller owns three vector payloads
// for fixed binary chunks. Debug locals and upvalue descriptors still
// belong to the VM, as do the child pointers and constants.
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    requires usize::MAX<=u64::MAX,
    ensures
        out==proto_bytes(counts,fixed),128<=out<=per_item_bound(),
        fixed ==> out==128+8*counts@[0]+16*(counts@[1]+counts@[2]+counts@[3]),
))]
pub(crate) fn prototype_bytes(counts: [usize; 7], fixed: bool) -> u128 {
    let children = counts[0];
    let constants = counts[1];
    let locals = counts[2];
    let upvalues = counts[3];
    let code = counts[4];
    let lines = counts[5];
    let absolute = counts[6];
    let base =
        128 + 8 * children as u128 + 16 * (constants as u128 + locals as u128 + upvalues as u128);
    if fixed {
        base
    } else {
        base + 4 * code as u128 + lines as u128 + 8 * absolute as u128
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    requires len <= u64::MAX,
    ensures out == if fresh { string_cost(len) } else { 0int },
))]
pub(crate) fn string_bytes(len: usize, fresh: bool) -> u128 {
    if !fresh {
        return 0;
    }
    let offset = if len <= 40 { 24 } else { 32 };
    offset + len as u128 + 1
}

#[cfg(any(verus_keep_ghost, any(feature = "c-host", kani, test)))]
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    ensures out==if owned { 48int } else { 32int },
))]
pub(crate) fn external_bytes(owned: bool) -> u128 {
    if owned { 48 } else { 32 }
}
