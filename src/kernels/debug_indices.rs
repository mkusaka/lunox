//! Kernels proved by verification/debug_indices.rs.
#[cfg(verus_keep_ghost)]
use super::*;

// lua_setupvalue pops the topmost argument after checking that the
// third argument exists. Additional arguments are therefore observable.
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    ensures
        out.is_none()==(argc<3),
        out.is_some() ==> 2<=out.unwrap()<argc && out.unwrap()+1==argc,
))]
pub(crate) fn upvalue_replacement(argc: usize) -> Option<usize> {
    if argc < 3 { None } else { Some(argc - 1) }
}

// getlocal sees all arguments. setlocal truncates its stack to the
// optional thread, level, position and replacement before lookup.
#[cfg_attr(verus_keep_ghost, verus_spec(visible =>
    ensures
        visible ==> index<argc,
        !write ==> (visible==(index<argc)),
        write ==> (visible==(index<argc && index+1<=3+if thread {1int} else {0int})),
))]
pub(crate) fn temporary(index: usize, argc: usize, write: bool, thread: bool) -> bool {
    index < argc && (!write || index < if thread { 4 } else { 3 })
}

// Named locals remain visible above the temporary-slot cutoff.
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    ensures out == {
        let end = if named > limit { named } else { limit };
        if end < width { end } else { width }
    },
))]
pub(crate) fn visible_registers(named: usize, limit: usize, width: usize) -> usize {
    let end = if named > limit { named } else { limit };
    if end < width { end } else { width }
}

// ldebug.c:getfuncname declines attribution for a tail-call frame even
// when the caller has a name. The caller has already located the frame.
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    ensures out == (requested && !tail_call),
))]
pub(crate) fn call_name_requested(requested: bool, tail_call: bool) -> bool {
    requested && !tail_call
}

// finishget/finishset name the bytecode operand only if it is still
// the receiver at the type error, not after a metatable redirect.
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    ensures out == !(index_type_error && redirected),
))]
pub(crate) fn name_index_operand(index_type_error: bool, redirected: bool) -> bool {
    !index_type_error || !redirected
}

// VARARGPREP moves the function past its arguments. The old function
// and cleared parameters are distinct from the live copies. The extras
// still alias the callee's negative positions.
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    ensures
        out.is_none() == (index < live),
        (live <= index <= live + fixed) ==> out == Some((true, (index-live) as usize)),
        index > live + fixed ==> out == Some((false, (index-live-fixed-1) as usize)),
))]
pub(crate) fn hidden_offset(index: usize, live: usize, fixed: u8) -> Option<(bool, usize)> {
    let offset = index.checked_sub(live)?;
    if offset <= fixed as usize {
        Some((true, offset))
    } else {
        Some((false, offset - fixed as usize - 1))
    }
}
