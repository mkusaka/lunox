//! The common body/return pipeline for a main or child prototype.
#[cfg(verus_keep_ghost)]
use super::*;
#[cfg(not(verus_keep_ghost))]
use crate::{
    codegen::{Generator, Lowered, Result, failure},
    compiler::Block,
    kernels::{
        branch::thread_jumps, main_lowering::main_generator, return_shape::vararg_adjustment,
        sequence::specialize_code, statement::statements,
    },
};

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Generator<'_> {
    #[cfg_attr(verus_keep_ghost, verus_spec(n => ensures n==body_adjustment(self@)))]
    pub(crate) fn return_adjustment(&self) -> usize {
        vararg_adjustment(self.proto.flags, self.proto.num_params)
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    requires sane(old(g)@),
    ensures out.is_ok() ==> function_body_words(old(g)@,final(g)@,*body,adjustment as int,main)
        && (pool_consumers::literal_return_body(*body) ==> pool_consumers::literal_site(old(g)@.code.len() as int,final(g)@,body@[0]->Return_0@[0])),
    decreases body,2int,
))]
pub(crate) fn lower_function_body(
    g: &mut Generator<'_>,
    body: &Block,
    return_line: u32,
    adjustment: usize,
    main: bool,
) -> Result<()> {
    #[cfg(verus_keep_ghost)]
    proof_decl! { let ghost entry=g@; }
    #[cfg(verus_keep_ghost)]
    let mut layout = verus_exec_expr!(Ghost(empty_layout(g@.code.len() as int)));
    let mut labels = Vec::new();
    #[cfg(verus_keep_ghost)]
    proof! {
        super::goto_lowering::empty_label_stack(g@.code.len() as int);
        assert(labels@ =~= Seq::empty());
    }
    statements(
        g,
        &mut labels,
        body,
        false,
        #[cfg(verus_keep_ghost)]
        &mut layout,
    )?;
    if main && !g.exits.is_empty() {
        return failure("break outside loop");
    }
    g.line = return_line;
    #[cfg(verus_keep_ghost)]
    proof_decl! { let ghost emitted=g@; }
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(emitted.code.len()==g.proto.code.len());
        assert(layout_image(layout@,entry).constants==emitted.constants);
        entered_sane(entry,emitted);
    }
    // Keep the function scope live until RETURN itself handles the exit.
    g.emit_implicit_return(adjustment)?;
    #[cfg(verus_keep_ghost)]
    proof_decl! { let ghost raw=g@; }
    if !specialize_code(g.proto.flags, &g.proto.protos, &mut g.proto.code) {
        return failure("invalid opcode");
    }
    #[cfg(verus_keep_ghost)]
    proof_decl! { let ghost specialized=g@.code; }
    if let Err(err) = thread_jumps(&mut g.proto.code) {
        return failure(err);
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        reveal(body_layout);
        body_words(entry,emitted,raw,g@,*body,adjustment as int,main,specialized,layout@);
        if pool_consumers::literal_return_body(*body) {
            pool_consumers::finalize_literal_site(entry,g@,*body,adjustment as int,main,emitted,body@[0]->Return_0@[0]);
        }
    }
    Ok(())
}

#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    requires sane(old(g)@),
    ensures out.is_ok() ==> sane(final(g)@) && child_fallthrough(old(g)@,final(g)@,*body),
    decreases body,3int,
))]
pub(crate) fn lower_child_words(
    g: &mut Generator<'_>,
    body: &Block,
    return_line: u32,
) -> Result<()> {
    #[cfg(verus_keep_ghost)]
    proof_decl! { let ghost entry=g@; }
    let adjustment = g.return_adjustment();
    lower_function_body(g, body, return_line, adjustment, false)?;
    #[cfg(verus_keep_ghost)]
    proof! { body_frame(entry,g@,*body,adjustment as int,false); child_return_rule(entry,g@,*body,adjustment as int); }
    Ok(())
}

#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    requires main_seed(old(g)@),
    ensures out.is_ok() ==> sane(final(g)@) && main_words(old(g)@,final(g)@,*body)
        && (pool_consumers::literal_return_body(*body) ==> pool_consumers::literal_site(1,final(g)@,body@[0]->Return_0@[0])),
))]
pub(crate) fn lower_main_words(
    g: &mut Generator<'_>,
    body: &Block,
    return_line: u32,
) -> Result<()> {
    #[cfg(verus_keep_ghost)]
    proof_decl! { let ghost initial=g@; }
    #[cfg(verus_keep_ghost)]
    proof! { reveal(main_seed); }
    g.emit_vararg_prep()?;
    #[cfg(verus_keep_ghost)]
    proof_decl! { let ghost entry=g@; }
    #[cfg(verus_keep_ghost)]
    proof! { vararg_prep_grows(initial,entry); }
    lower_function_body(g, body, return_line, 1, true)?;
    #[cfg(verus_keep_ghost)]
    proof! { body_frame(entry,g@,*body,1,true); main_body_words(initial,entry,g@,*body); }
    Ok(())
}

#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    requires forall |name:String| #[trigger] bytes.requires((name,)),
        forall |captures:Vec<String>| #[trigger] names.requires((captures,)),
    ensures out.is_ok() ==> main_refines(out.unwrap().proto,*body)
        && (pool_consumers::literal_return_body(*body) ==> pool_consumers::published_literal(out.unwrap().proto,body@[0]->Return_0@[0])),
))]
pub(crate) fn lower_main_prototype(
    body: &Block,
    lines: Option<&[u32]>,
    return_line: u32,
    source: Option<Vec<u8>>,
    bytes: impl Fn(String) -> Vec<u8>,
    names: impl FnOnce(Vec<String>) -> Vec<Option<Vec<u8>>>,
) -> Result<Lowered> {
    let (mut g, upvalues) = main_generator(lines, source);
    #[cfg(verus_keep_ghost)]
    proof_decl! { let ghost initial=g@; }
    lower_main_words(&mut g, body, return_line)?;
    g.proto.upvalues = upvalues;
    #[cfg(verus_keep_ghost)]
    proof_decl! { let ghost finished=g@; let ghost proto=g.proto; }
    let out = g.finish_with_names(bytes, names);
    #[cfg(verus_keep_ghost)]
    proof! {
        publish_main(initial,finished,proto,out.proto,*body);
        if pool_consumers::literal_return_body(*body) {
            pool_consumers::publish_literal(proto,out.proto,finished,body@[0]->Return_0@[0]);
        }
        main_refinement(out.proto,*body);
    }
    Ok(out)
}
