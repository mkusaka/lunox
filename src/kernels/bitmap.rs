//! Kernels proved by verification/bitmap.rs.
#[cfg(verus_keep_ghost)]
use super::*;
#[cfg(all(not(verus_keep_ghost), any(feature = "c-host", test)))]
use crate::kernels::host_budget::list_sweeps;

#[derive(Clone, Copy, Eq, PartialEq, Ord, PartialOrd)]
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) enum Object {
    Table(usize),
    Function(usize),
    Thread(usize),
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) enum Target {
    Skip,
    Ready(Object),
    Wait(Object, Object),
}

// Lua 5.5.1 LP64 luaH_size, concretesize and sizehash. The array
// contains separate values and tags with one unsigned length hint.
// A hash with eight or more nodes has a leading lastfree pointer.
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    requires array <= u64::MAX, nodes <= u64::MAX,
    ensures out == (if array == 0 { 0int } else { 8 * array + 4 + array })
        + 24 * nodes + (if nodes < 8 { 0int } else { 8int }),
))]
pub(crate) fn guest_storage(array: usize, nodes: usize) -> u128 {
    let values = array as u128 * 9 + if array > 0 { 4 } else { 0 };
    let hash = nodes as u128 * 24 + if nodes >= 8 { 8 } else { 0 };
    values + hash
}

// The dummy hash node counts as one even on an array-only table.
#[cfg(any(verus_keep_ghost, any(feature = "c-host", kani)))]
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    requires array<=usize::MAX/32, nodes<=usize::MAX/64,
    ensures
        out==1+array+if nodes==0 {2int} else {2*nodes},
        out>=3,
))]
pub(crate) fn traversal_charge(array: usize, nodes: usize) -> usize {
    1 + array + 2 * nodes.max(1)
}

#[cfg(any(verus_keep_ghost, feature = "c-host"))]
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    ensures out==(incremental && !credit && !sweeping && !planned),
))]
pub(crate) fn start_host_cycle(
    incremental: bool,
    credit: bool,
    sweeping: bool,
    planned: bool,
) -> bool {
    incremental && !credit && !sweeping && !planned
}

#[cfg(any(verus_keep_ghost, feature = "c-host"))]
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    requires 1+constants+upvalues+children+locals<=usize::MAX,
    ensures out==1+constants+upvalues+children+locals, out>0,
))]
pub(crate) fn prototype_charge(
    constants: usize,
    upvalues: usize,
    children: usize,
    locals: usize,
) -> usize {
    1 + constants + upvalues + children + locals
}

#[cfg(any(verus_keep_ghost, feature = "c-host"))]
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    ensures ({
        let parked=if prefix>=resume {prefix as int} else {resume as int};
        let total=parked+active+args+2;
        &&& out>=2
        &&& out==if total<=usize::MAX {total} else {usize::MAX as int}
    }),
))]
pub(crate) fn host_thread_charge(
    prefix: usize,
    resume: usize,
    active: usize,
    args: usize,
) -> usize {
    prefix
        .max(resume)
        .saturating_add(active)
        .saturating_add(args)
        .saturating_add(2)
}

#[cfg(any(verus_keep_ghost, feature = "c-host"))]
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    ensures
        cursor <= out.0,
        out.0 == cursor || out.0 <= costs.len(),
        out.0 > cursor <==> cursor < costs.len() && budget != 0,
        out.0 < costs.len() ==> out.1 == 0,
        out.1 <= budget,
        ({
            let spent = work_sum(costs@,cursor as int,out.0 as int);
            out.1 == if spent >= budget { 0int } else { budget-spent }
        }),
        forall |i:int| cursor <= i < out.0 ==>
            #[trigger] work_sum(costs@,cursor as int,i) < budget,
))]
pub(crate) fn advance_work(
    costs: &[usize],
    mut cursor: usize,
    mut budget: usize,
) -> (usize, usize) {
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost start = cursor;
        let ghost initial = budget;
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            start <= cursor,
            cursor == start || cursor <= costs.len(),
            budget <= initial,
            cursor == start ==> budget == initial,
            cursor > start ==> initial > 0 && start < costs.len(),
            ({
                let spent = work_sum(costs@,start as int,cursor as int);
                budget == if spent >= initial { 0int } else { initial-spent }
            }),
            forall |i:int| start <= i < cursor ==>
                #[trigger] work_sum(costs@,start as int,i) < initial,
        decreases costs.len()-cursor,
    ))]
    while cursor < costs.len() && budget != 0 {
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(work_sum(costs@,start as int,cursor+1)
                == work_sum(costs@,start as int,cursor as int) + costs@[cursor as int]);
        }
        budget = budget.saturating_sub(costs[cursor]);
        cursor += 1;
    }
    (cursor, budget)
}

// Between atomic marking and sweep explicit requests consume a
// byte credit. Nonpositive requests force progress, including
// size_t inputs that become negative in the signed Lua counter.
#[cfg(any(verus_keep_ghost, any(feature = "c-host", kani)))]
#[cfg_attr(verus_keep_ghost, verus_spec(left =>
    ensures
        left <= remaining,
        left == 0 <==> size <= 0 || remaining <= charged + size,
        left > 0 ==> left + charged + size == remaining,
))]
pub(crate) fn step_credit(remaining: u64, charged: u64, size: i64) -> u64 {
    if size <= 0 {
        return 0;
    }
    let credit = remaining.saturating_sub(charged);
    credit.saturating_sub(size as u64)
}

#[cfg(any(verus_keep_ghost, any(feature = "c-host", test)))]
#[cfg_attr(verus_keep_ghost, verus_spec(batches =>
    ensures
        batches==list_batches(ordinary_items(objects as int,separate,candidates))
            +list_batches(registered as int)+list_batches(pending as int)+4,
        batches>=7,
))]
pub(crate) fn all_sweeps(
    objects: usize,
    separate: usize,
    candidates: usize,
    registered: usize,
    pending: usize,
) -> usize {
    let ordinary = objects.saturating_sub(separate).saturating_add(candidates);
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(ordinary==ordinary_items(objects as int,separate,candidates));
    }
    let a = list_sweeps(ordinary);
    let b = list_sweeps(registered);
    let c = list_sweeps(pending);
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(a+b+c+4<=usize::MAX);
    }
    a + b + c + 4
}

// Default LP64 Lua build with 16-byte LUAI_MAXALIGN. User values
// are inline, even if our backing table has never stored a value.
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    requires payload <= u64::MAX, slots <= u64::MAX,
    ensures out == payload + 16 * (if slots == 0 { 2int } else { slots + 3 }),
))]
pub(crate) fn userdata_bytes(payload: usize, slots: usize) -> u128 {
    let prefix = if slots == 0 {
        32
    } else {
        48 + 16 * slots as u128
    };
    prefix + payload as u128
}

// Lua reads __mode as a C string, including when it contains embedded NULs.
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    ensures out == (appears(mode@,0,b'k'),appears(mode@,0,b'v')),
))]
pub(crate) fn weak_mode(mode: &[u8]) -> (bool, bool) {
    let mut keys = false;
    let mut values = false;
    let mut i = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= mode.len(),
            (keys || appears(mode@,i as int,b'k')) == appears(mode@,0,b'k'),
            (values || appears(mode@,i as int,b'v')) == appears(mode@,0,b'v'),
        decreases mode.len()-i,
    ))]
    while i < mode.len() && mode[i] != 0 {
        if mode[i] == b'k' {
            keys = true;
        }
        if mode[i] == b'v' {
            values = true;
        }
        i += 1;
    }
    (keys, values)
}

// A weak-key lookup is needed only for a present strong value. Relate
// the decision to the postcondition supplied by the marked-set lookup.
// Call the marked-set lookup only for a real weak key with a live value
// edge. Primitive keys cannot be collected and never delay a value.
#[inline]
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    requires match key {
        Some(k) => !weak_keys || weak_values || value.is_none() || marked.requires((k,)),
        None => true,
    },
    ensures
        out.0 == if weak_keys {None} else {key},
        match out.1 {
            Target::Skip => value.is_none() || weak_values,
            Target::Ready(v) => value==Some(v) && !weak_values &&
                match key { Some(k) => !weak_keys || marked.ensures((k,),true), None=>true },
            Target::Wait(k,v) => value==Some(v) && !weak_values &&
                key==Some(k) && weak_keys && marked.ensures((k,),false),
        },
))]
pub(crate) fn entry_edges(
    weak_keys: bool,
    weak_values: bool,
    key: Option<Object>,
    value: Option<Object>,
    marked: impl FnOnce(Object) -> bool,
) -> (Option<Object>, Target) {
    let strong_key = if weak_keys { None } else { key };
    let target = match value {
        None => Target::Skip,
        Some(_) if weak_values => Target::Skip,
        Some(v) => match key {
            Some(k) if weak_keys && !marked(k) => Target::Wait(k, v),
            _ => Target::Ready(v),
        },
    };
    (strong_key, target)
}

// A missing endpoint is an inline primitive and cannot be collected.
#[inline]
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    requires match object {
        Some(id) => marked.requires((id,)),
        None => true,
    },
    ensures match object {
        Some(id) => marked.ensures((id,),out),
        None => out,
    },
))]
pub(crate) fn endpoint_live(object: Option<Object>, marked: impl FnOnce(Object) -> bool) -> bool {
    match object {
        Some(id) => marked(id),
        None => true,
    }
}

#[inline]
#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    requires match obj {
        Object::Function(i) => tables + i <= usize::MAX,
        _ => true,
    },
    ensures result == encode(tables,obj),
))]
pub(crate) fn slot(tables: usize, obj: Object) -> Option<usize> {
    match obj {
        Object::Table(i) => Some(i),
        Object::Function(i) => Some(tables + i),
        Object::Thread(_) => None,
    }
}

#[inline]
#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    ensures result == decode(tables,slot),
))]
pub(crate) fn object(tables: usize, slot: usize) -> Object {
    if slot < tables {
        Object::Table(slot)
    } else {
        Object::Function(slot - tables)
    }
}
