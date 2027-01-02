//! Checked global declarations under the shared vararg source context.
use super::*;
use super::calls::safe_list;
use super::indices::read_public_ref;
use super::statements::{given_pair,related_registrations};
use super::variables::{binding_pair,read_public_cell};
use super::writes::paired_put;
use super::super::super::global_declaration::{GlobalTarget,already_defined,checked_stores,globals,prepare};
use super::super::super::statement::{field_put_keeps_frame,given,given_locals,padded,put_ref};
use crate::bindings::strings;
use super::super::super::statement::packed_steps::{checked_global_step,vararg_plan_padding};

verus! {

spec fn global_env(v:Views,r:Ref,s:Store) -> bool {
    match r {Ref::Slot(i)=>0<=i<s.locals.len() && i!=v.slot, Ref::Outside(i)=>0<=i<s.outside.len(), _=>false}
}

spec fn public_target(v:Views,p:GlobalTarget) -> bool {
    p.key is Text && (p.saved.is_some() ==> p.saved.unwrap()!=Value::Table(v.private))
}

proof fn paired_definition_error(v:Views,target:GlobalTarget)
    requires aligned(v),
    ensures already_defined(v.hidden,target)==already_defined(v.packed,target)
        && already_defined(v.packed,target) is Text,
{
    let l=v.packed.l;
    assert(v.hidden.l.constants@==l.constants@);
    let fits=exists |i:int| 0<=i<131071 && i<l.constants@.len() && #[trigger] l.constants@[i]==target.key;
    let name=if fits {target.name} else {"?"@};
    let bytes=vstd::utf8::encode_utf8("global '"@)+vstd::utf8::encode_utf8(name)+vstd::utf8::encode_utf8("' already defined"@);
    strings::same_name(&v.hidden.l,&v.packed.l,bytes);
    reveal(text);
}

#[verifier::spinoff_prover]
proof fn paired_global_store(v:Views,env:Ref,ps:Seq<GlobalTarget>,values:Seq<Value>,s:Store,t:Store)
    requires aligned(v), reachable_replies(v), related_stores(v,s,t), global_env(v,env,s),
        ps.len()==values.len(), !values.contains(Value::Table(v.private)),
        forall |i:int| 0<=i<ps.len() ==> public_target(v,#[trigger] ps[i]),
    ensures runs(v,checked_stores(v.hidden,env,ps,values,s),checked_stores(v.packed,env,ps,values,t)),
    decreases ps.len(),
{
    hide(checked_stores);
    hide(read_ref);
    hide(write_index);
    if ps.len()>0 {
        let target=ps.last();
        assert(ps[ps.len()-1]==target);
        assert(public_target(v,target));
        read_public_cell(v,env,s,t);
        let recv=deref(env,t);
        let r=field(recv,target.key).unwrap();
        assert(field(recv,target.key).is_some() && is_index(r) && public_place(v,r)) by {reveal(field); reveal(is_index);}
        read_public_ref(v,r,s,t);
        if let Some((a,p))=read_ref(v.packed,r,t) {
            let (_,h)=read_ref(v.hidden,r,s).unwrap();
            read_effect(v.hidden,r,s);
            if a==Value::Nil {
                read_public_cell(v,env,h,p);
                let receiver=if let Some(value)=target.saved {value} else {deref(env,p)};
                let dest=field(receiver,target.key).unwrap();
                assert(field(receiver,target.key).is_some() && is_index(dest) && public_place(v,dest)) by {reveal(field); reveal(is_index);}
                assert(values.contains(values.last()));
                paired_put(v,dest,values.last(),h,p);
                if let Some(next)=put_ref(v.packed,p,dest,values.last()) {
                    let other=put_ref(v.hidden,h,dest,values.last()).unwrap();
                    field_put_keeps_frame(v.hidden,h,dest,values.last(),other);
                    reveal(expression_effect);
                    reveal(keeps_locals);
                    let rest=ps.drop_last();
                    let vs=values.drop_last();
                    assert(!vs.contains(Value::Table(v.private)));
                    assert forall |i:int| 0<=i<rest.len() implies public_target(v,#[trigger] rest[i]) by {assert(rest[i]==ps[i]);}
                    paired_global_store(v,env,rest,vs,other,next);
                }
            } else {
                paired_definition_error(v,target);
            }
        }
    }
    reveal(checked_stores);
}

#[verifier::spinoff_prover]
pub(super) proof fn global_steps(v:Views,st:Stmt,g:Scope,q:Scope,s:Store,t:Store,resolve:bool)
    requires st is Global, aligned(v), reachable_replies(v), related_scopes(v,g,q), related_stores(v,s,t),
        slot("_ENV"@,g)!=Some(v.slot), safe_list(v,g,st->Global_1@),
        forall |i:int| 0<=i<st->Global_1.len() ==> expr_law(v,#[trigger] st->Global_1@[i]),
    ensures steps(v,step_in(st,g,v.hidden,s,resolve),step_in(st,q,v.packed,t,resolve)),
{
    hide(globals);
    hide(checked_stores);
    hide(eval);
    hide(given);
    let names=st->Global_0@;
    let es=st->Global_1@;
    binding_pair(v,"_ENV"@,g,q,s,t);
    checked_global_step(st,g,v.hidden,s,resolve);
    checked_global_step(st,q,v.packed,t,resolve);
    if let Some(env)=binding("_ENV"@,g.locals,v.hidden,s) {
        read_public_cell(v,env,s,t);
        let a=Seq::new(names.len(),|i:int| prepare(v.hidden,env,s,names[i]@));
        let b=Seq::new(names.len(),|i:int| prepare(v.packed,env,t,names[i]@));
        assert(v.hidden.l.constants@==v.packed.l.constants@);
        assert forall |i:int| 0<=i<names.len() implies #[trigger] a[i]==b[i] && public_target(v,b[i]) by {
            assert(a[i]==prepare(v.hidden,env,s,names[i]@) && b[i]==prepare(v.packed,env,t,names[i]@));
            let bytes=vstd::utf8::encode_utf8(names[i]@);
            strings::same_name(&v.hidden.l,&v.packed.l,bytes);
            reveal(text);
        }
        assert(a =~= b);
        given_pair(v,es,names.len() as int,g,q,s,t);
        if let Some((vs,p))=given(es,names.len() as int,q,v.packed,t) {
            let (_,h)=given(es,names.len() as int,g,v.hidden,s).unwrap();
            given_locals(es,names.len() as int,g,v.hidden,s);
            reveal(expression_effect);
            reveal(keeps_locals);
            read_public_cell(v,env,h,p);
            vararg_plan_padding(vs,names.len() as int,v.private);
            paired_global_store(v,env,b,padded(vs,names.len() as int),h,p);
            if let Some((_,u))=checked_stores(v.packed,env,b,padded(vs,names.len() as int),p) {
                let (_,w)=checked_stores(v.hidden,env,a,padded(vs,names.len() as int),h).unwrap();
                related_registrations(v,s,t);
                related_registrations(v,w,u);
            }
        }
    }
    reveal(globals);
}

} // verus!
