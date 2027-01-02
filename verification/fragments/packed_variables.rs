//! Variable forms after lexical and parser normalization.
use super::*;
use super::indices::{find_in_cap,public_outside,read_public_ref};
use crate::bindings::strings;

verus! {

#[verifier::spinoff_prover]
pub(super) proof fn binding_pair(v:Views,name:Seq<char>,g:Scope,q:Scope,s:Store,t:Store)
    requires aligned(v), related_scopes(v,g,q), related_stores(v,s,t),
    ensures binding(name,g.locals,v.hidden,s)==binding(name,q.locals,v.packed,t),
        binding(name,g.locals,v.hidden,s).is_some() ==> ({
            let r=binding(name,g.locals,v.hidden,s).unwrap();
            match r {
                Ref::Slot(i)=>0<=i<s.locals.len() && Some(i as usize)==slot(name,g),
                Ref::Outside(i)=>0<=i<s.outside.len(),
                _=>false,
            }
        }),
{
    public_outside(v,s,t);
    reveal(binding);
    reveal(slot);
    if let Some(i)=find(v.hidden.cap,name) {
        find_in_cap(v.hidden.cap,name);
        assert(v.hidden.l.up@[i]-v.hidden.l.regs.len()==v.packed.l.up@[i]-v.packed.l.regs.len());
    }
}

pub(super) proof fn read_public_cell(v:Views,r:Ref,s:Store,t:Store)
    requires related_stores(v,s,t), match r {
        Ref::Slot(i)=>0<=i<s.locals.len() && i!=v.slot,
        Ref::Outside(i)=>0<=i<s.outside.len(),
        _=>false,
    },
    ensures deref(r,s)==deref(r,t), deref(r,s)!=Value::Table(v.private),
        results(v,read_ref(v.hidden,r,s),read_ref(v.packed,r,t),|a:Value| a!=Value::Table(v.private)),
{
    public_outside(v,s,t);
    reveal(deref);
    reveal(read_ref);
    match r {
        Ref::Slot(i)=>{assert(s.locals.contains(s.locals[i]));},
        Ref::Outside(i)=>{assert(t.outside.contains(t.outside[i]));},
        _=>{},
    }
}

// The extra test describes the compiler's normalized variable nodes, not
// an assumption to add to a source refinement theorem.
pub(super) open spec fn normalized_variable(v:Views,name:Seq<char>,g:Scope) -> bool {
    &&& slot(name,g)!=Some(v.slot)
    &&& slot("_ENV"@,g)!=Some(v.slot) || slot(name,g).is_some() || find(v.hidden.cap,name).is_some()
}

#[verifier::spinoff_prover]
pub(super) proof fn variable_places(v:Views,e:Expr,g:Scope,q:Scope,s:Store,t:Store)
    requires e is Var, aligned(v), related_scopes(v,g,q), related_stores(v,s,t), normalized_variable(v,e->Var_0@,g),
    ensures results(v,place_of(e,g,v.hidden,s),place_of(e,q,v.packed,t),|r:Ref| public_place(v,r)),
        place_of(e,g,v.hidden,s).is_some() ==> match place_of(e,g,v.hidden,s).unwrap().0 {
            Ref::Slot(i)=>0<=i<s.locals.len(), Ref::Outside(i)=>0<=i<s.outside.len(),_=>true,
        },
{
    let name=e->Var_0@;
    let env="_ENV"@;
    binding_pair(v,name,g,q,s,t);
    reveal(slot);
    reveal(variable);
    reveal(place_of);
    if binding(name,g.locals,v.hidden,s).is_none() && slot(name,g).is_none() && find(v.hidden.cap,name).is_none() {
        assert(slot(env,g)!=Some(v.slot));
        binding_pair(v,env,g,q,s,t);
        if let Some(r)=binding(env,g.locals,v.hidden,s) {
            read_public_cell(v,r,s,t);
            let bytes=vstd::utf8::encode_utf8(name);
            assert(text(v.hidden.l,bytes)==text(v.packed.l,bytes) && text(v.hidden.l,bytes) is Text) by {
                reveal(text);
                strings::same_name(&v.hidden.l,&v.packed.l,bytes);
            }
            reveal(field);
        }
    }
}

#[verifier::spinoff_prover]
pub(super) proof fn variable_value(v:Views,e:Expr,g:Scope,q:Scope,s:Store,t:Store)
    requires e is Var, aligned(v), reachable_replies(v), related_scopes(v,g,q), related_stores(v,s,t), normalized_variable(v,e->Var_0@,g),
    ensures results(v,eval(e,g,v.hidden,s),eval(e,q,v.packed,t),|a:Value| a!=Value::Table(v.private)),
{
    hide(eval);
    variable_places(v,e,g,q,s,t);
    if let Some((r,b))=place_of(e,q,v.packed,t) {
        let (_,a)=place_of(e,g,v.hidden,s).unwrap();
        match r {
            Ref::Field(_) | Ref::Index(..)=>{
                assert(is_index(r)) by { reveal(is_index); }
                read_public_ref(v,r,a,b);
            },
            _=>{
                assert(a==s && b==t) by { reveal(place_of); }
                read_public_cell(v,r,a,b);
            },
        }
    }
    assert(eval(e,g,v.hidden,s)==match place_of(e,g,v.hidden,s) {
        Some((r,u))=>read_ref(v.hidden,r,u), None=>None,
    }) by {reveal(eval);}
    assert(eval(e,q,v.packed,t)==match place_of(e,q,v.packed,t) {
        Some((r,u))=>read_ref(v.packed,r,u), None=>None,
    }) by {reveal(eval);}
}

// This is the remaining binder obligation for applying the ordinary Var
// laws: the parser must have made a hidden _ENV receiver explicit.
pub(super) closed spec fn normalized_var_use(v:Views,e:Expr) -> bool {
    e is Var && forall |g:Scope,q:Scope| #[trigger] related_scopes(v,g,q) &&
        (!live_name(v,g) || confined_expr(v.name,e)) ==> normalized_variable(v,e->Var_0@,g)
}

#[verifier::spinoff_prover]
pub(super) proof fn variable_form(v:Views,e:Expr)
    requires aligned(v), reachable_replies(v), normalized_var_use(v,e),
    ensures expr_law(v,e),
{
    hide(eval);
    reveal(normalized_var_use);
    reveal(expr_law);
    reveal(eval_all);
    reveal(call_window);
    assert forall |g:Scope,q:Scope,s:Store,t:Store|
        #[trigger] related_scopes(v,g,q) && #[trigger] related_stores(v,s,t) implies ({
        &&& (!live_name(v,g) || confined_expr(v.name,e)) ==>
            results(v,eval(e,g,v.hidden,s),eval(e,q,v.packed,t),|a:Value| a!=Value::Table(v.private))
        &&& (!live_name(v,g) || confined_target(v.name,e)) ==>
            results(v,place_of(e,g,v.hidden,s),place_of(e,q,v.packed,t),|r:Ref| public_place(v,r))
    }) by {
        if !live_name(v,g) || confined_expr(v.name,e) {
            variable_value(v,e,g,q,s,t);
            variable_places(v,e,g,q,s,t);
        }
    }
}

} // verus!
