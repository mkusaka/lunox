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

// The compiler selected the spanned form. Publication preserves those
// words in any child; the ordinary evaluator can forget the span.
proof fn published_binary_value(a:Gen,b:Gen,e:Expr,dest:int,raw:Proto,p:Proto,path:Seq<int>,x:Ctx,c:Snapshot)
    requires e is Binary, expression_emitted(a,b,e,dest), a.top<=dest,
        same_executable(raw,p), prototype_at(raw,path).is_some(),
        starts(a.code.len() as int,b,x,prototype_at(raw,path).unwrap().code@,c),
        eval(e,a.scope,x,store(b,x,c)).is_some(),
    ensures prototype_at(p,path).is_some(),
        exists |d:Snapshot| #[trigger] lands(b,x,prototype_at(p,path).unwrap().code@,c,
            eval(without_binary_span(e),a.scope,x,store(b,x,c)).unwrap(),d,dest,dest,false)
        && eval(e,a.scope,x,store(b,x,c))==eval(without_binary_span(e),a.scope,x,store(b,x,c)),
{
    reveal(expression_emitted);
    binary_span_erasure(a,b,e,dest);
    executable_at(raw,p,path);
    published_header(prototype_at(raw,path).unwrap(),prototype_at(p,path).unwrap());
    reveal(emits);
    reveal(meaning);
    let d=run(a.code.len() as int,b,meaning(without_binary_span(e),a.scope),dest,dest,false,
        x,prototype_at(p,path).unwrap().code@,c);
    assert(lands(b,x,prototype_at(p,path).unwrap().code@,c,
        eval(without_binary_span(e),a.scope,x,store(b,x,c)).unwrap(),d,dest,dest,false));
}

} // verus!
