//! Source meaning of the span-selected binary path.
use super::*;

verus! {

pub(crate) open spec fn without_binary_span(e:Expr) -> Expr {
    match e {
        Expr::Binary(op,left,right,_) => Expr::Binary(op,left,right,None),
        _ => e,
    }
}

// Erase only from source meaning. Compiling a None span would be a
// different selection rule and could, for example, choose ADDI.
pub(super) proof fn binary_span_erasure(a:Gen,b:Gen,e:Expr,dest:int)
    requires e is Binary, emits(a,b,e,dest,dest,false),
    ensures emits(a,b,without_binary_span(e),dest,dest,false),
        forall |x:Ctx,s:Store| #[trigger] eval(e,a.scope,x,s)
            == eval(without_binary_span(e),a.scope,x,s),
{
    assert forall |x:Ctx,s:Store| #[trigger] eval(e,a.scope,x,s)
        == eval(without_binary_span(e),a.scope,x,s) by {
        reveal(eval);
    }
    reveal(meaning);
    assert(meaning(e,a.scope) =~= meaning(without_binary_span(e),a.scope));
    reveal(emits);
}

} // verus!
