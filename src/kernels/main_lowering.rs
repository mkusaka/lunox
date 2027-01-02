//! The implicit binding of a main prototype.
#[cfg(verus_keep_ghost)]
use super::*;
#[cfg(not(verus_keep_ghost))]
use crate::{
    chunk::{DebugInfo, Proto, Upvalue},
    codegen::{Generator, PF_VAHID},
};
use std::collections::HashSet;

#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    ensures out.0@.len()==1, out.0@[0]@=="_ENV"@,
        out.1@.len()==1, out.1@[0].in_stack, out.1@[0].index==0, out.1@[0].kind==0,
))]
pub(crate) fn main_environment() -> (Vec<String>, Vec<Upvalue>) {
    (
        vec!["_ENV".to_owned()],
        vec![Upvalue {
            in_stack: true,
            index: 0,
            kind: 0,
        }],
    )
}

#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    ensures main_seed(out.0@), out.1@.len()==1,
        out.1@[0].in_stack, out.1@[0].index==0, out.1@[0].kind==0,
))]
pub(crate) fn main_generator(
    lines: Option<&[u32]>,
    source: Option<Vec<u8>>,
) -> (Generator<'_>, Vec<Upvalue>) {
    let (captured, upvalues) = main_environment();
    let hint = match lines {
        Some(lines) => lines
            .len()
            .saturating_mul(5)
            .saturating_add(1)
            .clamp(2, 256),
        None => 0,
    };
    let g = Generator {
        children: Vec::new(),
        literals: None,
        debug_slots: Vec::new(),
        indexed_vararg: None,
        lines,
        line: if lines.is_some() { 1 } else { 0 },
        previous_line: 0,
        last_line: 0,
        last_label_pc: 0,
        proto: Proto {
            source,
            flags: PF_VAHID,
            max_stack: 2,
            upvalues: Vec::new(),
            num_params: 0,
            line_defined: 0,
            last_line_defined: 0,
            code: Vec::with_capacity(hint),
            constants: Vec::new(),
            protos: Vec::new(),
            debug: DebugInfo {
                line_deltas: Vec::with_capacity(hint),
                absolute_lines: Vec::new(),
                upvalue_names: Vec::new(),
                locals: Vec::new(),
            },
        },
        top: 0,
        locals: Vec::new(),
        exits: Vec::new(),
        #[cfg(verus_keep_ghost)]
        goto_sites: verus_exec_expr!(Ghost(Seq::empty())),
        inside_closing_scope: false,
        captured,
        outer: HashSet::new(),
    };
    #[cfg(verus_keep_ghost)]
    proof! { seeded_main(g@); }
    (g, upvalues)
}
