//! Non-branching statement forms over the framed vararg stores.
use super::*;
use super::calls::{arg_list,call_answer,eval_list,paired_call_answer,public_values,safe_list,safe_prefix};
use super::values::{paired_closure,rest_values};
use super::super::super::reply_frame::public_close_slots;
use super::super::super::statement::{bound,called,fixed_values,given,opens,padded,tail_count};
use super::super::super::statement::packed_steps::*;

verus! {

pub(super) proof fn related_registrations(v:Views,s:Store,t:Store)
    requires related_stores(v,s,t),
    ensures registrations(s)==registrations(t),
{
    public_close_slots(v.private,store_heap(t));
    reveal(registrations);
    reveal(store_heap);
}

#[verifier::spinoff_prover]
proof fn called_pair(v:Views,e:Expr,g:Scope,q:Scope,s:Store,t:Store)
    requires aligned(v), reachable_replies(v),
        results(v,call_window(e,g,v.hidden,s),call_window(e,q,v.packed,t),public_values(v)),
    ensures match (called(e,g,v.hidden,s),called(e,q,v.packed,t)) {
        (_,None)=>true,
        (Some(a),Some(b))=>related_stores(v,a,b),
        _=>false,
    },
{
    vararg_plan_called(e,g,v.hidden,s);
    vararg_plan_called(e,q,v.packed,t);
    if let Some((args,sp))=call_window(e,q,v.packed,t) {
        let (_,sh)=call_window(e,g,v.hidden,s).unwrap();
        paired_call_answer(v,Request::Call(0),args,sh,sp);
    }
}

#[verifier::spinoff_prover]
proof fn call_stmt_step(v:Views,e:Expr,g:Scope,q:Scope,s:Store,t:Store,resolve:bool)
    requires aligned(v), reachable_replies(v), related_stores(v,s,t), related_scopes(v,g,q),
        results(v,call_window(e,g,v.hidden,s),call_window(e,q,v.packed,t),public_values(v)),
    ensures steps(v,step_in(Stmt::Call(e),g,v.hidden,s,resolve),step_in(Stmt::Call(e),q,v.packed,t,resolve)),
{
    called_pair(v,e,g,q,s,t);
    vararg_plan_call(e,g,v.hidden,s,resolve);
    vararg_plan_call(e,q,v.packed,t,resolve);
    related_registrations(v,s,t);
    if let Some(b)=called(e,q,v.packed,t) { related_registrations(v,called(e,g,v.hidden,s).unwrap(),b); }
}

#[verifier::spinoff_prover]
pub(super) proof fn call_stmt_form(v:Views,st:Stmt)
    requires st is Call, aligned(v), reachable_replies(v), expr_law(v,st->Call_0),
    ensures stmt_law(v,st),
{
    reveal(stmt_law);
    reveal(expr_law);
    let e=st->Call_0;
    assert(st==Stmt::Call(e));
    assert forall |g:Scope,q:Scope,s:Store,t:Store,resolve:bool|
        #[trigger] related_scopes(v,g,q) && #[trigger] related_stores(v,s,t)
        && (!live_name(v,g) || confined_stmt(v.name,st)) implies
        #[trigger] steps(v,step_in(st,g,v.hidden,s,resolve),step_in(st,q,v.packed,t,resolve)) by {
        if live_name(v,g) { super::super::super::vararg_scan::confined_call_stmt(v.name,e); }
        call_stmt_step(v,e,g,q,s,t,resolve);
    }
}

#[verifier::spinoff_prover]
proof fn return_steps(v:Views,es:Vec<Expr>,g:Scope,q:Scope,s:Store,t:Store,resolve:bool)
    requires related_scopes(v,g,q),
        results(v,argument_values(es@,g,v.hidden,s),argument_values(es@,q,v.packed,t),public_values(v)),
    ensures steps(v,step_in(Stmt::Return(es),g,v.hidden,s,resolve),step_in(Stmt::Return(es),q,v.packed,t,resolve)),
{
    vararg_plan_return(es,g,v.hidden,s,resolve);
    vararg_plan_return(es,q,v.packed,t,resolve);
}

#[verifier::spinoff_prover]
pub(super) proof fn return_form(v:Views,st:Stmt)
    requires st is Return, forall |i:int| 0<=i<st->Return_0.len() ==> expr_law(v,#[trigger] st->Return_0@[i]),
    ensures stmt_law(v,st),
{
    reveal(stmt_law);
    let es=st->Return_0;
    assert(st==Stmt::Return(es));
    assert forall |g:Scope,q:Scope,s:Store,t:Store,resolve:bool|
        #[trigger] related_scopes(v,g,q) && #[trigger] related_stores(v,s,t)
        && (!live_name(v,g) || confined_stmt(v.name,st)) implies
        #[trigger] steps(v,step_in(st,g,v.hidden,s,resolve),step_in(st,q,v.packed,t,resolve)) by {
        assert(safe_list(v,g,es@)) by {
            if live_name(v,g) {
                assert(confined_stmt(v.name,st));
                super::super::super::vararg_scan::confined_value_list(v.name,st,es);
            }
        }
        arg_list(v,es@,g,q,s,t);
        return_steps(v,es,g,q,s,t,resolve);
    }
}

#[verifier::spinoff_prover]
proof fn fixed_pair(v:Views,e:Expr,n:int,g:Scope,q:Scope,s:Store,t:Store)
    requires aligned(v), reachable_replies(v), related_scopes(v,g,q), related_stores(v,s,t), n>=0,
        !live_name(v,g) || confined_expr(v.name,e), expr_law(v,e),
    ensures results(v,fixed_values(e,n,g,v.hidden,s),fixed_values(e,n,q,v.packed,t),public_values(v)),
{
    vararg_plan_fixed(e,n,g,v.hidden,s);
    vararg_plan_fixed(e,n,q,v.packed,t);
    if e is Vararg {
        rest_values(v,g,q,s,t);
        vararg_plan_padding(v.hidden.l.args@,n,v.private);
    } else {
        reveal(expr_law);
        if let Some((args,b))=call_window(e,q,v.packed,t) {
            let (_,a)=call_window(e,g,v.hidden,s).unwrap();
            paired_call_answer(v,Request::Call(n),args,a,b);
            if let Some((vs,_))=call_answer(Request::Call(n),v.packed,args,b) {
                vararg_plan_padding(vs,n,v.private);
            }
        }
    }
}

#[verifier::spinoff_prover]
pub(super) proof fn given_pair(v:Views,es:Seq<Expr>,n:int,g:Scope,q:Scope,s:Store,t:Store)
    requires aligned(v), reachable_replies(v), related_scopes(v,g,q), related_stores(v,s,t), safe_list(v,g,es),
        forall |i:int| 0<=i<es.len() ==> expr_law(v,#[trigger] es[i]),
    ensures results(v,given(es,n,g,v.hidden,s),given(es,n,q,v.packed,t),public_values(v)),
{
    vararg_plan_given(es,n,g,v.hidden,s);
    vararg_plan_given(es,n,q,v.packed,t);
    if es.len()>0 && opens(es.last()) {
        let prefix=es.drop_last();
        let last=es.last();
        safe_prefix(v,g,es);
        assert(es[es.len()-1]==last);
        assert forall |i:int| 0<=i<prefix.len() implies expr_law(v,#[trigger] prefix[i]) by {assert(prefix[i]==es[i]);}
        eval_list(v,prefix,g,q,s,t);
        if let Some((head,b))=evals(prefix,q,v.packed,t) {
            let (_,a)=evals(prefix,g,v.hidden,s).unwrap();
            let count=tail_count(n,es.len()-1);
            fixed_pair(v,last,count,g,q,a,b);
            if let Some((tail,_))=fixed_values(last,count,q,v.packed,b) {
                assert(!(head+tail).contains(Value::Table(v.private)));
            }
        }
    } else { eval_list(v,es,g,q,s,t); }
}

pub(super) proof fn append_public_locals(v:Views,s:Store,t:Store,values:Seq<Value>)
    requires related_stores(v,s,t), !values.contains(Value::Table(v.private)),
    ensures related_stores(v,Store{locals:s.locals+values,..s},Store{locals:t.locals+values,..t}),
{
    let next=s.locals+values;
    let other=t.locals+values;
    assert(next =~= other.update(v.slot as int,Value::Nil));
    assert(!next.contains(Value::Table(v.private)));
    assert(next.take(s.locals.len() as int) =~= s.locals);
    assert(other.take(t.locals.len() as int) =~= t.locals);
    same_open_prefix(s,Store{locals:next,..s});
    same_open_prefix(t,Store{locals:other,..t});
}

#[verifier::spinoff_prover]
proof fn local_steps(v:Views,names:Vec<String>,es:Vec<Expr>,g:Scope,q:Scope,s:Store,t:Store,resolve:bool)
    requires related_scopes(v,g,q), related_stores(v,s,t),
        results(v,given(es@,names.len() as int,g,v.hidden,s),given(es@,names.len() as int,q,v.packed,t),public_values(v)),
    ensures steps(v,step_in(Stmt::Local(names,es),g,v.hidden,s,resolve),step_in(Stmt::Local(names,es),q,v.packed,t,resolve)),
{
    let n=names.len() as int;
    vararg_plan_local(names,es,g,v.hidden,s,resolve);
    vararg_plan_local(names,es,q,v.packed,t,resolve);
    related_registrations(v,s,t);
    vararg_plan_bound(g,q,names@,s.locals.len() as int);
    if let Some((vs,b))=given(es@,n,q,v.packed,t) {
        let (_,a)=given(es@,n,g,v.hidden,s).unwrap();
        related_registrations(v,a,b);
        vararg_plan_padding(vs,n,v.private);
        append_public_locals(v,a,b,padded(vs,n));
    }
}

#[verifier::spinoff_prover]
pub(super) proof fn local_form(v:Views,st:Stmt)
    requires st is Local, aligned(v), reachable_replies(v),
        forall |i:int| 0<=i<st->Local_1.len() ==> expr_law(v,#[trigger] st->Local_1@[i]),
    ensures stmt_law(v,st),
{
    reveal(stmt_law);
    let names=st->Local_0;
    let es=st->Local_1;
    assert(st==Stmt::Local(names,es));
    assert forall |g:Scope,q:Scope,s:Store,t:Store,resolve:bool|
        #[trigger] related_scopes(v,g,q) && #[trigger] related_stores(v,s,t)
        && (!live_name(v,g) || confined_stmt(v.name,st)) implies
        #[trigger] steps(v,step_in(st,g,v.hidden,s,resolve),step_in(st,q,v.packed,t,resolve)) by {
        if live_name(v,g) { super::super::super::vararg_scan::confined_value_list(v.name,st,es); }
        given_pair(v,es@,names.len() as int,g,q,s,t);
        local_steps(v,names,es,g,q,s,t,resolve);
    }
}

#[verifier::spinoff_prover]
proof fn local_function_steps(v:Views,name:String,rhs:Expr,g:Scope,q:Scope,s:Store,t:Store,resolve:bool)
    requires aligned(v), related_scopes(v,g,q), related_stores(v,s,t),
    ensures steps(v,step_in(Stmt::LocalFunction(name,rhs),g,v.hidden,s,resolve),
        step_in(Stmt::LocalFunction(name,rhs),q,v.packed,t,resolve)),
{
    vararg_plan_local_function(name,rhs,g,v.hidden,s,resolve);
    vararg_plan_local_function(name,rhs,q,v.packed,t,resolve);
    if rhs is Function {
        let base=s.locals.len() as int;
        let names=seq![name];
        let a=Store{locals:s.locals.push(Value::Nil),..s};
        let b=Store{locals:t.locals.push(Value::Nil),..t};
        let h=bound(g,names,base);
        let p=bound(q,names,base);
        vararg_plan_bound(g,q,names,base);
        assert(a.locals =~= s.locals+seq![Value::Nil]);
        assert(b.locals =~= t.locals+seq![Value::Nil]);
        append_public_locals(v,s,t,seq![Value::Nil]);
        paired_closure(v,a,b);
        if let Some((value,next))=eval(rhs,p,v.packed,b) {
            let (_,other)=eval(rhs,h,v.hidden,a).unwrap();
            related_slot_write(v,other,next,base,value);
        }
        reveal(eval);
    }
}

#[verifier::spinoff_prover]
pub(super) proof fn local_function_form(v:Views,st:Stmt)
    requires st is LocalFunction, aligned(v),
    ensures stmt_law(v,st),
{
    reveal(stmt_law);
    let name=st->LocalFunction_0;
    let rhs=st->LocalFunction_1;
    assert(st==Stmt::LocalFunction(name,rhs));
    assert forall |g:Scope,q:Scope,s:Store,t:Store,resolve:bool|
        #[trigger] related_scopes(v,g,q) && #[trigger] related_stores(v,s,t) implies
        #[trigger] steps(v,step_in(st,g,v.hidden,s,resolve),step_in(st,q,v.packed,t,resolve)) by {
        local_function_steps(v,name,rhs,g,q,s,t,resolve);
    }
}

pub(super) proof fn simple_transfer(v:Views,st:Stmt)
    requires st is Break || st is Label || st is Goto,
    ensures stmt_law(v,st),
{
    reveal(stmt_law);
    assert forall |g:Scope,q:Scope,s:Store,t:Store,resolve:bool|
        #[trigger] related_scopes(v,g,q) && #[trigger] related_stores(v,s,t) implies
        #[trigger] steps(v,step_in(st,g,v.hidden,s,resolve),step_in(st,q,v.packed,t,resolve)) by {
        vararg_plan_transfer(st,g,v.hidden,s,resolve);
        vararg_plan_transfer(st,q,v.packed,t,resolve);
    }
}
} // verus!
