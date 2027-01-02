//! A recursive declaration reserves its local before compiling its child.
#[cfg(verus_keep_ghost)]
use super::*;
#[cfg(not(verus_keep_ghost))]
use crate::{
    codegen::{Generator, Result, failure},
    compiler::Expr,
    kernels::expression::expression,
};

#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    requires sane(old(g)@), old(g).top<=255,
    ensures out.is_ok() ==> entered(old(g)@,final(g)@) && housed(old(g)@,final(g)@)
        && final(g)@.exits==old(g)@.exits && closure_extension(old(g)@,final(g)@)
        && final(g)@.goto_sites==old(g)@.goto_sites
        && lexical_step(Stmt::LocalFunction(*name,*rhs),old(g)@,final(g)@)
        && steps(old(g)@,final(g)@,one(Stmt::LocalFunction(*name,*rhs),old(g)@.scope)),
    decreases rhs,4int,
))]
#[allow(clippy::ptr_arg)] // The source rule records this exact binding name.
pub(crate) fn local_function(g: &mut Generator<'_>, name: &String, rhs: &Expr) -> Result<()> {
    if !matches!(rhs, Expr::Function(..)) {
        return failure("local function requires a function body");
    }
    let base = g.top;
    #[cfg(verus_keep_ghost)]
    proof_decl! { let ghost before=g@; }
    g.bind_child_slot(name.clone());
    #[cfg(verus_keep_ghost)]
    proof_decl! { let ghost bound=g@; }
    #[cfg(verus_keep_ghost)]
    proof! { child_slot_layout(before,bound,name@); }
    expression(g, rhs, base)?;
    g.begin_locals();
    #[cfg(verus_keep_ghost)]
    proof! {
        installed_local(before,bound,g@,*name,*rhs);
        super::super::super::closure_lowering::unchanged_closures(before,bound);
        super::super::super::closure_lowering::closure_extensions_join(before,bound,g@);
    }
    Ok(())
}
