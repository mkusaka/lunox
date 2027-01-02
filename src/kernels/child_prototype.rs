//! Finish child code and bind its compiled references in the parent scope.
#[cfg(verus_keep_ghost)]
use super::*;
#[cfg(not(verus_keep_ghost))]
use crate::{
    chunk::{DebugInfo, Proto},
    codegen::{Generator, Lowered, Result, child_source, failure},
    compiler::{Block, FunctionLines},
    kernels::{
        emitter::byte, environment::child_environment, function_body::lower_child_words,
        function_parameters::parameter_layout, upvalues::descriptors,
        vararg_entry::child_vararg_entry, vararg_scan::select_child_vararg,
    },
};

#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    requires sane(child@), sane(old(parent)@),
        hash_set_inv(&old(parent).outer),
        forall |name:String| #[trigger] bytes.requires((name,)),
        forall |captures:Vec<String>| #[trigger] names.requires((captures,)),
    ensures final(parent).proto.protos@==old(parent).proto.protos@,
        out.is_ok() ==> prepared_child(old(parent)@,final(parent)@,child@,out.unwrap().proto,*body)
        && lowered_frame::framed(out.unwrap().proto) && lowered_frame::capture_fits(out.unwrap().proto,final(parent)@.stack),
    decreases body,4int,
))]
pub(crate) fn lower_and_bind_child(
    parent: &mut Generator<'_>,
    mut child: Generator<'_>,
    body: &Block,
    return_line: u32,
    bytes: impl Fn(String) -> Vec<u8>,
    names: impl FnOnce(Vec<String>) -> Vec<Option<Vec<u8>>>,
) -> Result<Lowered> {
    #[cfg(verus_keep_ghost)]
    proof_decl! { let ghost parent_before=parent@; let ghost entry=child@; }
    lower_child_words(&mut child, body, return_line)?;
    byte(child.captured.len())?;
    if parent
        .captured
        .len()
        .checked_add(child.captured.len())
        .is_none()
    {
        return failure("bytecode operand overflow");
    }
    child.proto.upvalues = match descriptors(
        &parent.locals,
        &mut parent.captured,
        &parent.outer,
        &child.captured,
    ) {
        Ok(upvalues) => upvalues,
        Err(err) => return failure(err),
    };
    #[cfg(verus_keep_ghost)]
    proof_decl! { let ghost finished=child@; let ghost raw=child.proto; }
    let out = child.finish_with_names(bytes, names);
    #[cfg(verus_keep_ghost)]
    proof! { child_publication(parent_before,parent@,entry,finished,raw,out.proto,*body,&parent.outer); }
    Ok(out)
}

#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    requires sane(old(parent)@), dest<old(parent)@.stack,
        forall |name:String| #[trigger] encode.0.requires((name,)),
        forall |captures:Vec<String>| #[trigger] encode.1.requires((captures,)),
    ensures out.is_ok() ==> appended_closure(old(parent)@,final(parent)@,dest as int)
        && closure_range(final(parent)@.code,old(parent)@.code.len() as int,final(parent)@.code.len() as int,
            old(parent).proto.protos.len() as int,final(parent).proto.protos.len() as int),
    decreases body,5int,
))]
pub(crate) fn emit_child(
    parent: &mut Generator<'_>,
    params: &[String],
    variadic: Option<&str>,
    body: &Block,
    info: &FunctionLines,
    dest: usize,
    encode: (
        impl Fn(String) -> Vec<u8>,
        impl FnOnce(Vec<String>) -> Vec<Option<Vec<u8>>>,
    ),
) -> Result<()> {
    #[cfg(verus_keep_ghost)]
    proof_decl! { let ghost before=parent@; }
    #[cfg(verus_keep_ghost)]
    proof! { reveal(sane); }
    let outer = child_environment(&parent.outer, &parent.captured, &parent.locals);
    let (indexed, flags) = select_child_vararg(variadic, body);
    let (num_params, locals) = parameter_layout(params)?;
    let mut child = Generator {
        children: Vec::new(),
        literals: None,
        debug_slots: Vec::new(),
        indexed_vararg: indexed.map(|name| name.to_owned()),
        lines: Some(&info.statements),
        line: info.first,
        previous_line: info.first,
        last_line: info.first,
        last_label_pc: 0,
        proto: Proto {
            source: child_source(parent, info),
            line_defined: info.first,
            last_line_defined: info.last,
            num_params,
            flags,
            max_stack: byte(params.len().max(2))?,
            code: Vec::new(),
            constants: Vec::new(),
            upvalues: Vec::new(),
            protos: Vec::new(),
            debug: DebugInfo {
                line_deltas: Vec::new(),
                absolute_lines: Vec::new(),
                locals: Vec::new(),
                upvalue_names: Vec::new(),
            },
        },
        top: params.len(),
        locals,
        exits: Vec::new(),
        #[cfg(verus_keep_ghost)]
        goto_sites: verus_exec_expr!(Ghost(Seq::empty())),
        inside_closing_scope: false,
        captured: Vec::with_capacity(info.captures.len().min(u8::MAX as usize)),
        outer,
    };
    #[cfg(not(verus_keep_ghost))]
    child.reserve_body();
    #[cfg(verus_keep_ghost)]
    proof! { child_seed_sane(child@,params@); }
    child_vararg_entry(&mut child, variadic)?;
    #[cfg(verus_keep_ghost)]
    proof_decl! { let ghost entry=child@; }
    let lowered = lower_and_bind_child(parent, child, body, info.return_line, encode.0, encode.1)?;
    #[cfg(verus_keep_ghost)]
    proof_decl! { let ghost prepared=parent@; let ghost child_proto=lowered.proto; }
    #[cfg(verus_keep_ghost)]
    proof! { reveal(prepared_child); reveal(grows); reveal(later); }
    parent.record_child(info, lowered.children);
    #[cfg(verus_keep_ghost)]
    let index = parent.proto.protos.len();
    #[cfg(verus_keep_ghost)]
    proof! { prepared_names(before,parent@,entry,child_proto,*body); }
    parent.install_child(lowered.proto, dest, info.last)?;
    #[cfg(verus_keep_ghost)]
    proof! { installed_prepared(before,prepared,parent@,entry,child_proto,*body,dest as int,index as int); }
    Ok(())
}
