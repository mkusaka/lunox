//! Ordinary statement equations used by the vararg form lemmas.
use super::*;

verus! {

pub(in crate::bindings::interleave::expression) proof fn vararg_plan_transfer(st:Stmt,g:Scope,x:Ctx,s:Store,resolve:bool)
    requires st is Break || st is Label || st is Goto,
    ensures step_in(st,g,x,s,resolve)==Some((g,match st {
        Stmt::Break => Outcome::Broke(s.locals),
        Stmt::Goto(name) => Outcome::Goto(name@,s),
        _ => Outcome::Normal,
    },s)),
{
    reveal_with_fuel(step_in,2);
    reveal(no_live_exit);
}

pub(in crate::bindings::interleave::expression) proof fn vararg_plan_given(es:Seq<Expr>,n:int,g:Scope,x:Ctx,s:Store)
    ensures given(es,n,g,x,s)==if es.len()>0 && opens(es.last()) {
        match evals(es.drop_last(),g,x,s) {
            Some((vs,t))=>match fixed_values(es.last(),tail_count(n,es.len()-1),g,x,t) {
                Some((rest,u))=>Some((vs+rest,u)),None=>None,
            },
            None=>None,
        }
    } else {evals(es,g,x,s)},
{ reveal(given); reveal(tail_open); }

pub(in crate::bindings::interleave::expression) proof fn vararg_plan_fixed(e:Expr,n:int,g:Scope,x:Ctx,s:Store)
    ensures fixed_values(e,n,g,x,s)==if e is Vararg {
        match extra_values(g,x.l,s) { Some(vs)=>Some((padded(vs,n),s)),None=>None }
    } else {
        match call_window(e,g,x,s) {
            Some((vs,t))=>match ask(Request::Call(n),vs,store_heap(t)) {
                Some((out,h))=>Some((padded(out,n),reply_store(t,h))),
                None=>None,
            },
            _=>None,
        }
    },
{ reveal(fixed_values); reveal(fixed_reply); reveal(window); }

pub(in crate::bindings::interleave::expression) proof fn vararg_plan_padding(vs:Seq<Value>,n:int,id:usize)
    requires n>=0, !vs.contains(Value::Table(id)),
    ensures padded(vs,n).len()==n, !padded(vs,n).contains(Value::Table(id)),
{
    reveal(padded);
    let out=padded(vs,n);
    if out.contains(Value::Table(id)) {
        let i=choose |i:int| 0<=i<out.len() && out[i]==Value::Table(id);
        if i<vs.len() { assert(vs.contains(vs[i])); }
    }
}

pub(in crate::bindings::interleave::expression) proof fn vararg_plan_bound(g:Scope,q:Scope,names:Seq<String>,base:int)
    requires g.locals==q.locals,
    ensures bound(g,names,base).locals==bound(q,names,base).locals,
        bound(g,names,base).fixed==g.fixed, bound(q,names,base).fixed==q.fixed,
        bound(g,names,base).flags==g.flags, bound(q,names,base).flags==q.flags,
        bound(g,names,base).vararg==g.vararg, bound(q,names,base).vararg==q.vararg,
{ reveal(bound); }

pub(in crate::bindings::interleave::expression) proof fn vararg_plan_local_function(name:String,rhs:Expr,g:Scope,x:Ctx,s:Store,resolve:bool)
    ensures step_in(Stmt::LocalFunction(name,rhs),g,x,s,resolve)==if rhs is Function {
        let base=s.locals.len() as int;
        let h=bound(g,seq![name],base);
        let reserved=Store{locals:s.locals.push(Value::Nil),..s};
        match eval(rhs,h,x,reserved) {
            Some((value,next))=>Some((h,Outcome::Normal,Store{locals:next.locals.update(base,value),..next})),
            None=>None,
        }
    } else {None},
{
    local_functions::vararg_plan_definition(name,rhs,g,x,s);
    if local_functions::local_definition(name,rhs,g,x,s).is_some() {
        local_functions::local_preserves_closing(name,rhs,g,x,s);
    }
    reveal_with_fuel(step_in,2);
}

pub(in crate::bindings::interleave::expression) proof fn vararg_plan_local(names:Vec<String>,es:Vec<Expr>,g:Scope,x:Ctx,s:Store,resolve:bool)
    ensures step_in(Stmt::Local(names,es),g,x,s,resolve)==match given(es@,names.len() as int,g,x,s) {
        Some((vs,t)) if registrations(s)==registrations(t)=>Some((bound(g,names@,s.locals.len() as int),
            Outcome::Normal,Store {locals:t.locals+padded(vs,names.len() as int),..t})),
        _=>None,
    },
{
    reveal(no_live_exit);
    reveal(registrations);
    reveal_with_fuel(step_in,2);
}

pub(in crate::bindings::interleave::expression) proof fn vararg_plan_return(es:Vec<Expr>,g:Scope,x:Ctx,s:Store,resolve:bool)
    ensures step_in(Stmt::Return(es),g,x,s,resolve)==match argument_values(es@,g,x,s) {
        Some((values,t))=>Some((g,Outcome::Returned(values,t.locals),t)),None=>None,
    },
{
    reveal_with_fuel(step_in,2);
}

pub(in crate::bindings::interleave::expression) proof fn vararg_plan_called(e:Expr,g:Scope,x:Ctx,s:Store)
    ensures called(e,g,x,s)==match call_window(e,g,x,s) {
        Some((vs,t))=>match ask(Request::Call(0),vs,store_heap(t)) {
            Some((_,h))=>Some(reply_store(t,h)),None=>None,
        },
        _=>None,
    },
{
    reveal(called);
    reveal(window);
    reveal(store_heap);
}

pub(in crate::bindings::interleave::expression) proof fn close_init_view(names:Seq<String>,es:Seq<Expr>,i:usize,g:Scope,x:Ctx,s:Store)
    ensures close_init(names,es,g,i)(x,s)==match given(es,names.len() as int,g,x,s) {
        Some((vs,t)) if i<names.len()=>{
            let u=Store{locals:t.locals+padded(vs,names.len() as int),..t};
            let slot=s.locals.len()+i;
            if slot<u.locals.len() { match admit_closer(slot as usize,u.locals,store_heap(u)) {
                Some((error,h))=>Some((bound(g,names,s.locals.len() as int),
                    if let Some(e)=error {Outcome::Raised(e)} else {Outcome::Normal},reply_store(u,h))),
                None=>None,
            }} else {None}
        },
        _=>None,
    },
{
    hide(given);
    hide(admit_closer);
    reveal(close_init);
    reveal(declaration);
}

pub(in crate::bindings::interleave::expression) proof fn close_local_step(st:Stmt,g:Scope,x:Ctx,s:Store,resolve:bool)
    requires st is CloseLocal,
    ensures step_in(st,g,x,s,resolve)==close_init(st->CloseLocal_0@,st->CloseLocal_1@,g,st->CloseLocal_2)(x,s),
{
    hide(close_init);
    reveal(checked_step);
    reveal(step_direct);
    reveal(step_in);
}

pub(in crate::bindings::interleave::expression) proof fn checked_global_step(st:Stmt,g:Scope,x:Ctx,s:Store,resolve:bool)
    requires st is Global,
    ensures step_in(st,g,x,s,resolve)==match super::super::global_declaration::globals(st->Global_0@,st->Global_1@,g,x,s) {
        Some((q,o,t)) if !(o is Normal) || registrations(s)==registrations(t)=>Some((q,o,t)),_=>None,
    },
{
    hide(super::super::global_declaration::globals);
    reveal(no_live_exit);
    reveal(checked_step);
    reveal(step_direct);
    reveal(step_in);
}

pub(in crate::bindings::interleave::expression) proof fn vararg_plan_call(e:Expr,g:Scope,x:Ctx,s:Store,resolve:bool)
    ensures step_in(Stmt::Call(e),g,x,s,resolve)==match called(e,g,x,s) {
        Some(t) if registrations(s)==registrations(t)=>Some((g,Outcome::Normal,t)),_=>None,
    },
{
    reveal(no_live_exit);
    reveal(kept);
    reveal(normal);
    reveal_with_fuel(step_in,2);
}

pub(in crate::bindings::interleave::expression) open spec fn admitted_step(g:Scope,start:Store,run:Run) -> Step {
    match run {
        Some((o,t)) if !(o is Normal) || registrations(start)==registrations(t)=>Some((g,o,t)),
        _=>None,
    }
}

pub(in crate::bindings::interleave::expression) proof fn vararg_plan_first_true(bs:Seq<(Expr,Block)>,g:Scope,x:Ctx,s:Store)
    ensures first_true(bs,g,x,s)==if bs.len()==0 {Some((0,s))} else {
        match eval(bs[0].0,g,x,s) {
            Some((v,t)) if live(v)=>Some((0,t)),
            Some((_,t))=>match first_true(bs.skip(1),g,x,t) {Some((i,u))=>Some((i+1,u)),None=>None},
            None=>None,
        }
    },
{
    reveal(first_true);
    reveal(meaning);
}

pub(in crate::bindings::interleave::expression) closed spec fn selected_run(bs:Seq<(Expr,Block)>,other:Block,g:Scope,x:Ctx,s:Store,resolve:bool) -> Run {
    match first_true(bs,g,x,s) {
        Some((i,t))=>{
            let b=if 0<=i<bs.len() {bs[i].1} else {other};
            if resolve {block_run(b,g,x,t)} else {linear_block_run(b,g,x,t)}
        },
        None=>None,
    }
}

pub(in crate::bindings::interleave::expression) proof fn vararg_plan_selection(bs:Seq<(Expr,Block)>,other:Block,g:Scope,x:Ctx,s:Store,resolve:bool)
    ensures selected_run(bs,other,g,x,s,resolve)==match first_true(bs,g,x,s) {
        Some((i,t))=>{
            let b=if 0<=i<bs.len() {bs[i].1} else {other};
            if resolve {block_run(b,g,x,t)} else {linear_block_run(b,g,x,t)}
        },
        None=>None,
    },
{ reveal(selected_run); }

#[verifier::spinoff_prover]
pub(in crate::bindings::interleave::expression) proof fn vararg_plan_if(bs:Vec<(Expr,Block)>,other:Block,g:Scope,x:Ctx,s:Store,resolve:bool)
    ensures step_in(Stmt::If(bs,other),g,x,s,resolve)==({
        let linear=admitted_step(g,s,selected_run(bs@,other,g,x,s,false));
        if !resolve || linear.is_some() {linear} else {admitted_step(g,s,selected_run(bs@,other,g,x,s,true))}
    }),
{
    reveal(block_run);
    reveal(linear_block_run);
    reveal(no_live_exit);
    reveal(kept);
    reveal(selected_run);
    reveal_with_fuel(step_in,2);
}

pub(in crate::bindings::interleave::expression) proof fn vararg_plan_do(b:Block,g:Scope,x:Ctx,s:Store,resolve:bool)
    ensures step_in(Stmt::Do(b),g,x,s,resolve)==({
        let linear=admitted_step(g,s,linear_block_run(b,g,x,s));
        if !resolve || linear.is_some() {linear} else {admitted_step(g,s,block_run(b,g,x,s))}
    }),
{
    reveal(block_run);
    reveal(linear_block_run);
    reveal(no_live_exit);
    reveal(kept);
    reveal_with_fuel(step_in,2);
}

pub(in crate::bindings::interleave::expression) proof fn clip_view(s:Store,n:int)
    requires 0<=n<=s.locals.len(),
    ensures clip(s,n)==(Store{locals:s.locals.take(n),..s}),
{ reveal(clip); }

pub(in crate::bindings::interleave::expression) proof fn leave_equation(level:usize,s:Store)
    requires level<=s.locals.len(),
    ensures leave_store(level,s)==match drain_scope(level,s.locals,store_heap(s),None) {
        None=>None,
        Some((err,h))=>Some((if let Some(v)=err {Outcome::Raised(v)} else {Outcome::Normal},
            clip(reply_store(s,h),level as int))),
    },
{
    reveal(leave_store);
    reveal(clip);
}

} // verus!
