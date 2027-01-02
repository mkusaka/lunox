//! Ordinary index places and reads, including hidden named reads.
use super::*;
use super::super::super::reply_frame::{empty_operands,framed_answer,public_operands};
use super::super::super::reply_frame::framed_public_index;
use super::super::super::statement::{block_run,opens,Outcome};

verus! {

pub(super) proof fn evaluated(v:Views,e:Expr,g:Scope,q:Scope,s:Store,t:Store)
    requires expr_law(v,e), related_scopes(v,g,q), related_stores(v,s,t),
        !live_name(v,g) || confined_expr(v.name,e),
    ensures results(v,eval(e,g,v.hidden,s),eval(e,q,v.packed,t),|a:Value| a!=Value::Table(v.private)),
{ reveal(expr_law); }

proof fn hidden_named_value(e:Expr,g:Scope,x:Ctx,s:Store)
    requires e is Index, hidden(*e->Index_0,g), hidden_args(g,x.l),
    ensures eval(e,g,x,s)==match eval(*e->Index_1,g,x,s) {
        Some((k,t))=>Some((variadic::indexed(&x.l,k),t)),None=>None,
    },
{ reveal(eval); }

proof fn packed_receiver(e:Expr,g:Scope,x:Ctx,s:Store,n:usize,id:usize)
    requires e is Var, slot(e->Var_0@,g)==Some(n), n<s.locals.len(), s.locals[n as int]==Value::Table(id),
    ensures eval(e,g,x,s)==Some((Value::Table(id),s)),
{
    assert(lookup(g.locals,e->Var_0@,g.locals.len())==Some(n)) by { reveal(slot); }
    assert(binding(e->Var_0@,g.locals,x,s)==Some(Ref::Slot(n as int))) by { reveal(binding); }
    assert(variable(e->Var_0@,g.locals,x,s)==Some(Ref::Slot(n as int))) by { reveal(variable); }
    assert(place_of(e,g,x,s)==Some((Ref::Slot(n as int),s)));
}

proof fn packed_key_none(e:Expr,g:Scope,x:Ctx,s:Store,table:Value)
    requires e is Index, !hidden(*e->Index_0,g), !pending(*e->Index_0,*e->Index_1,g,x),
        eval(*e->Index_0,g,x,s)==Some((table,s)), eval(*e->Index_1,g,x,s).is_none(),
    ensures eval(e,g,x,s).is_none(),
{
    reveal(eval);
    assert(place_of(e,g,x,s).is_none()) by { reveal(place_of); }
}

#[verifier::spinoff_prover]
proof fn indexed_pair_value(v:Views,k:Value)
    requires aligned(v),
    ensures variadic::indexed(&v.hidden.l,k)==variadic::indexed(&v.packed.l,k),
        variadic::indexed(&v.hidden.l,k)!=Value::Table(v.private),
{
    variadic::indexed_value_meaning(&v.hidden.l,k);
    variadic::indexed_value_meaning(&v.packed.l,k);
    bind::constructor::fresh_refs(&v.packed.l,v.seed.0,v.seed.1,v.private);
    if let Some(Value::Int(i))=bind::table_key(k) {
        if 1<=i<=v.packed.l.args.len() {
            assert(v.packed.l.args@.contains(v.packed.l.args@[i-1]));
        }
    }
}

proof fn named_index_scopes(v:Views,recv:Expr,key:Expr,g:Scope,q:Scope)
    requires aligned(v), related_scopes(v,g,q), live_name(v,g),
        recv is Var, recv->Var_0@==v.name,
    ensures hidden(recv,g), hidden_args(g,v.hidden.l), !hidden(recv,q), !pending(recv,key,q,v.packed),
        slot(v.name,q)==Some(v.slot), q.vararg.is_none(), q.fixed==v.slot,
{
    hid_arg_name(recv,g,v.name);
    reveal(hidden_args);
    reveal(hidden);
    reveal(hidden_name);
    reveal(pending);
    reveal(captured_receiver);
    reveal(slot);
}

#[verifier::spinoff_prover]
proof fn named_index_success(v:Views,e:Expr,g:Scope,q:Scope,s:Store,t:Store,k:Value,after:Store,other:Store)
    requires aligned(v), related_scopes(v,g,q), related_stores(v,s,t), live_name(v,g),
        e is Index, (*e->Index_0) is Var, (*e->Index_0)->Var_0@==v.name,
        eval(*e->Index_1,g,v.hidden,s)==Some((k,after)), eval(*e->Index_1,q,v.packed,t)==Some((k,other)),
        related_stores(v,after,other),
    ensures results(v,eval(e,g,v.hidden,s),eval(e,q,v.packed,t),|a:Value| a!=Value::Table(v.private)),
        eval(e,g,v.hidden,s)==Some((variadic::indexed(&v.hidden.l,k),after)),
        eval(e,q,v.packed,t)==Some((variadic::indexed(&v.hidden.l,k),other)),
{
    named_index_scopes(v,*e->Index_0,*e->Index_1,g,q);
    hidden_named_value(e,g,v.hidden,s);
    fresh_packed_index(e,q,v.packed,v.seed,t,other,v.private,k);
    indexed_pair_value(v,k);
}

// The named-table branch of Index, after recursively proving its key.
// Other receivers go through the ordinary place and public reply lemmas.
#[verifier::spinoff_prover]
pub(super) proof fn named_index_value(v:Views,e:Expr,g:Scope,q:Scope,s:Store,t:Store)
    requires aligned(v), related_scopes(v,g,q), related_stores(v,s,t), live_name(v,g),
        e is Index, (*e->Index_0) is Var, (*e->Index_0)->Var_0@==v.name,
        confined_expr(v.name,*e->Index_1), expr_law(v,*e->Index_1),
    ensures results(v,eval(e,g,v.hidden,s),eval(e,q,v.packed,t),|a:Value| a!=Value::Table(v.private)),
{
    let recv=*e->Index_0;
    let key=*e->Index_1;
    evaluated(v,key,g,q,s,t);
    if let Some((k,other))=eval(key,q,v.packed,t) {
        let (_,after)=eval(key,g,v.hidden,s).unwrap();
        named_index_success(v,e,g,q,s,t,k,after,other);
    } else {
        named_index_scopes(v,recv,key,g,q);
        packed_receiver(recv,q,v.packed,t,v.slot,v.private);
        packed_key_none(e,q,v.packed,t,Value::Table(v.private));
    }
}

#[verifier::spinoff_prover]
proof fn read_public_field(v:Views,at:Address,s:Store,t:Store)
    requires aligned(v), reachable_replies(v), related_stores(v,s,t), public_place(v,Ref::Field(at)),
    ensures results(v,read_ref(v.hidden,Ref::Field(at),s),read_ref(v.packed,Ref::Field(at),t),
        |a:Value| a!=Value::Table(v.private)),
{
    let h=store_heap(t);
    let args=seq![Value::Table(at.table),at.key];
    assert(!args.contains(Value::Table(v.private)));
    public_operands(v.private,args,h);
    assert(response(Request::Index,args,h)==response(Request::Index,args,h));
    framed_public_index(v.private,at,v.packed,v.hidden,t,s);
    let r=Ref::Field(at);
    if let Some((_,next))=read_ref(v.packed,r,t) {
        let (_,other)=read_ref(v.hidden,r,s).unwrap();
        if needs_field(Request::Index,at,h) { reply_keeps_clock(v,Request::Index,args,h); }
        read_effect(v.packed,r,t);
        protected_slot_closed(v,s,t);
        related_effect(v,s,t,other,next);
    }
}

pub(super) proof fn find_in_cap(cap:Seq<String>,name:Seq<char>)
    ensures find(cap,name).is_some() ==> 0<=find(cap,name).unwrap()<cap.len(),
    decreases cap.len(),
{
    reveal(find);
    if cap.len()>0 { find_in_cap(cap.drop_last(),name); }
}

proof fn paired_receiver(v:Views,recv:Expr,key:Expr,g:Scope,q:Scope)
    requires aligned(v), related_scopes(v,g,q),
    ensures captured_receiver(recv,g,v.hidden)==captured_receiver(recv,q,v.packed),
        pending(recv,key,g,v.hidden)==pending(recv,key,q,v.packed),
        captured_receiver(recv,g,v.hidden).is_some() ==> ({
            let i=captured_receiver(recv,g,v.hidden).unwrap();
            &&& 0<=i<v.hidden.l.up.len()
            &&& v.hidden.l.up@[i]-v.hidden.l.regs.len()==v.packed.l.up@[i]-v.packed.l.regs.len()
        }),
{
    reveal(slot);
    reveal(captured_receiver);
    reveal(pending);
    if recv is Var { find_in_cap(v.hidden.cap,recv->Var_0@); }
}

pub(super) proof fn public_outside(v:Views,s:Store,t:Store)
    requires related_stores(v,s,t),
    ensures s.outside==t.outside, !t.outside.contains(Value::Table(v.private)),
{
    super::super::super::reply_frame::public_outside(v.private,store_heap(t));
    reveal(store_heap);
}

proof fn ordinary_index(e:Expr,g:Scope,x:Ctx,s:Store)
    requires e is Index, !hidden(*e->Index_0,g),
    ensures eval(e,g,x,s)==match place_of(e,g,x,s) {
        Some((r,t))=>read_ref(x,r,t),None=>None,
    },
{ reveal(eval); }

proof fn ordinary_place_source(e:Expr,g:Scope,x:Ctx,s:Store)
    requires e is Index, !hidden(*e->Index_0,g),
    ensures place_of(e,g,x,s)==({let recv=*e->Index_0; let key=*e->Index_1;
        if let Some(i)=captured_receiver(recv,g,x) {
            if !(0<=i<x.l.up.len()) {None} else {
                let at=x.l.up@[i]-x.l.regs.len();
                match eval(key,g,x,s) {
                    Some((k,t)) if 0<=at<t.outside.len() => match field(t.outside[at],k) {
                        Some(r)=>Some((r,t)), None=>None,
                    }, _=>None,
                }
            }
        } else {
            match eval(recv,g,x,s) {
                Some((v,t))=>match eval(key,g,x,t) {
                    Some((k,u))=>match field(operand_read(recv,g,u,v),k) {
                        Some(r)=>Some((r,u)),None=>None,
                    }, None=>None,
                }, None=>None,
            }
        }
    }),
{ reveal(place_of); }

pub(super) proof fn evaluated_operand_pair(v:Views,e:Expr,g:Scope,q:Scope,s:Store,t:Store,a:Store,b:Store,c:Store,d:Store,value:Value)
    requires related_scopes(v,g,q), related_stores(v,s,t), related_stores(v,c,d),
        eval(e,g,v.hidden,s)==Some((value,a)), eval(e,q,v.packed,t)==Some((value,b)), value!=Value::Table(v.private),
    ensures operand_read(e,g,c,value)==operand_read(e,q,d,value),
        operand_read(e,g,c,value)!=Value::Table(v.private),
{
    operand_syntax_agrees(e,q,v.packed,t,value,b);
    assert(operand_slot(e,g)==operand_slot(e,q)) by { reveal(operand_slot); reveal(slot); }
    assert(operand_slot(e,q)!=Some(v.slot));
    reveal(operand_read);
    if let Some(i)=operand_slot(e,q) {
        if i<c.locals.len() {assert(c.locals.contains(c.locals[i as int]));}
    }
}

#[verifier::spinoff_prover]
proof fn ordinary_index_places(v:Views,e:Expr,g:Scope,q:Scope,s:Store,t:Store)
    requires e is Index, !hidden(*e->Index_0,g), !hidden(*e->Index_0,q),
        aligned(v), related_scopes(v,g,q), related_stores(v,s,t),
        expr_law(v,*e->Index_0), expr_law(v,*e->Index_1),
        !live_name(v,g) || confined_expr(v.name,*e->Index_0) && confined_expr(v.name,*e->Index_1),
    ensures results(v,place_of(e,g,v.hidden,s),place_of(e,q,v.packed,t),|r:Ref| public_place(v,r)),
        place_of(e,g,v.hidden,s).is_some() ==> is_index(place_of(e,g,v.hidden,s).unwrap().0),
{
    hide(eval);
    hide(place_of);
    let recv=*e->Index_0;
    let key=*e->Index_1;
    let h=v.hidden;
    let p=v.packed;
    paired_receiver(v,recv,key,g,q);
    ordinary_place_source(e,g,h,s);
    ordinary_place_source(e,q,p,t);
    reveal(field);
    reveal(is_index);
    if captured_receiver(recv,g,h).is_some() {
        let i=captured_receiver(recv,g,h).unwrap();
        let j=h.l.up@[i]-h.l.regs.len();
        assert(0<=i<h.l.up.len());
        evaluated(v,key,g,q,s,t);
        if let Some((k,b))=eval(key,q,p,t) {
            let (_,a)=eval(key,g,h,s).unwrap();
            public_outside(v,a,b);
            if 0<=j<b.outside.len() { assert(b.outside.contains(b.outside[j])); }
        }
    } else {
        evaluated(v,recv,g,q,s,t);
        if let Some((value,b))=eval(recv,q,p,t) {
            let (_,a)=eval(recv,g,h,s).unwrap();
            evaluated(v,key,g,q,a,b);
            if let Some((k,d))=eval(key,q,p,b) {
                let (_,c)=eval(key,g,h,a).unwrap();
                evaluated_operand_pair(v,recv,g,q,s,t,a,b,c,d,value);
            }
        }
    }
}

#[verifier::spinoff_prover]
proof fn ordinary_index_values(v:Views,e:Expr,g:Scope,q:Scope,s:Store,t:Store)
    requires e is Index, !hidden(*e->Index_0,g), !hidden(*e->Index_0,q),
        aligned(v), reachable_replies(v),
        results(v,place_of(e,g,v.hidden,s),place_of(e,q,v.packed,t),|r:Ref| public_place(v,r)),
        place_of(e,g,v.hidden,s).is_some() ==> is_index(place_of(e,g,v.hidden,s).unwrap().0),
    ensures results(v,eval(e,g,v.hidden,s),eval(e,q,v.packed,t),|a:Value| a!=Value::Table(v.private)),
{
    ordinary_index(e,g,v.hidden,s);
    ordinary_index(e,q,v.packed,t);
    if let Some((r,b))=place_of(e,q,v.packed,t) {
        let (_,a)=place_of(e,g,v.hidden,s).unwrap();
        read_public_ref(v,r,a,b);
    }
}

#[verifier::spinoff_prover]
pub(super) proof fn index_form(v:Views,e:Expr)
    requires e is Index, aligned(v), reachable_replies(v), expr_law(v,*e->Index_0), expr_law(v,*e->Index_1),
    ensures expr_law(v,e),
{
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
        let recv=*e->Index_0;
        let key=*e->Index_1;
        if live_name(v,g) && super::super::super::vararg_scan::named(v.name,recv) {
            if confined_expr(v.name,e) { named_index_value(v,e,g,q,s,t); }
            assert(!confined_target(v.name,e));
        } else {
            assert(!hidden(recv,g) && !hidden(recv,q)) by { reveal(hidden); reveal(hidden_name); reveal(slot); }
            if !live_name(v,g) || confined_expr(v.name,e) || confined_target(v.name,e) {
                ordinary_index_places(v,e,g,q,s,t);
                ordinary_index_values(v,e,g,q,s,t);
            }
        }
    }
}

#[verifier::spinoff_prover]
pub(super) proof fn paired_plain_request(v:Views,r:Request,args:Seq<Value>,s:Store,t:Store)
    requires !(r is Arithmetic), aligned(v), reachable_replies(v), related_stores(v,s,t),
        !args.contains(Value::Table(v.private)),
    ensures results(v,request_value(v.hidden,r,args,s),request_value(v.packed,r,args,t),|a:Value| a!=Value::Table(v.private)),
{
    let h=store_heap(t);
    public_operands(v.private,args,h);
    assert(response(r,args,h)==response(r,args,h));
    framed_answer(v.private,r,args,h);
    reply_keeps_clock(v,r,args,h);
    if let Some((vs,next))=ask(r,args,h) {
        let before=store_heap(s);
        let public=public_heap(v.private,next);
        assert(value_reply(v.packed.l,r,args,h)==Some((vs,next))) by {reveal(value_reply);}
        assert(value_reply(v.hidden.l,r,args,before)==Some((vs,public))) by {reveal(value_reply);}
        value_reply_shape(v.packed.l,r,args,h,next);
        value_reply_shape(v.hidden.l,r,args,before,public);
        empty_operands(v.private,vs,next);
        related_reply(v,s,t,next);
        assert(first_result(vs)!=Value::Table(v.private)) by {
            reveal(first_result);
            if vs.len()>0 { assert(vs.contains(vs[0])); }
        }
    }
    reveal(request_value);
    reveal(value_reply);
}

pub(super) proof fn read_public_ref(v:Views,r:Ref,s:Store,t:Store)
    requires aligned(v), reachable_replies(v), related_stores(v,s,t), is_index(r), public_place(v,r),
    ensures results(v,read_ref(v.hidden,r,s),read_ref(v.packed,r,t),|a:Value| a!=Value::Table(v.private)),
{
    reveal(is_index);
    match r {
        Ref::Field(at)=>read_public_field(v,at,s,t),
        Ref::Index(obj,k)=>{
            paired_plain_request(v,Request::Index,seq![obj,k],s,t);
            reveal(read_ref);
        },
        _=>{},
    }
}

fn nested_rest_block(Ghost(v):Ghost<Views>,Ghost(g):Ghost<Scope>,Ghost(q):Ghost<Scope>,
    Ghost(s):Ghost<Store>,Ghost(t):Ghost<Store>)
    requires aligned(v), related_scopes(v,g,q), related_stores(v,s,t), live_name(v,g), v.name=="args"@,
        v.hidden.l.args@==seq![Value::Int(2),Value::Int(7)],
        !close_pending(s.log,s.locals.len() as int), !close_pending(t.log,t.locals.len() as int),
{
    let inner=Expr::Index(Box::new(Expr::Var("args".to_string())),Box::new(Expr::Int(1)));
    let outer=Expr::Index(Box::new(Expr::Var("args".to_string())),Box::new(inner));
    let mut es=Vec::new();
    es.push(outer);
    let mut body=Vec::new();
    body.push(Stmt::Return(es));
    proof {
        reveal_strlit("args");
        nested_rest_result(v,g,q,s,t,body);
    }
}

#[verifier::spinoff_prover]
proof fn nested_rest_result(v:Views,g:Scope,q:Scope,s:Store,t:Store,b:Block)
    requires aligned(v), related_scopes(v,g,q), related_stores(v,s,t), live_name(v,g),
        v.hidden.l.args@==seq![Value::Int(2),Value::Int(7)],
        !close_pending(s.log,s.locals.len() as int), !close_pending(t.log,t.locals.len() as int),
        b.len()==1, b@[0] is Return, b@[0]->Return_0.len()==1,
        ({let e=b@[0]->Return_0@[0]; let inner=*e->Index_1;
          &&& e is Index && super::super::super::vararg_scan::named(v.name,*e->Index_0)
          &&& inner is Index && super::super::super::vararg_scan::named(v.name,*inner->Index_0)
          &&& *inner->Index_1==Expr::Int(1)}),
    ensures block_run(b,g,v.hidden,s)==Some((Outcome::Returned(seq![Value::Int(7)],s.locals),s)),
        block_run(b,q,v.packed,t)==Some((Outcome::Returned(seq![Value::Int(7)],t.locals),t)),
{
    let es=b@[0]->Return_0;
    assert(b@ =~= seq![Stmt::Return(es)]);
    let e=es@[0];
    let inner=*e->Index_1;
    assert(eval(Expr::Int(1),g,v.hidden,s)==Some((Value::Int(1),s))
        && eval(Expr::Int(1),q,v.packed,t)==Some((Value::Int(1),t))) by { reveal(eval); }
    named_index_success(v,inner,g,q,s,t,Value::Int(1),s,t);
    named_index_scopes(v,*inner->Index_0,*inner->Index_1,g,q);
    hidden_named_value(inner,g,v.hidden,s);
    variadic::indexed_value_meaning(&v.hidden.l,Value::Int(1));
    assert(eval(inner,g,v.hidden,s)==Some((Value::Int(2),s)));
    assert(eval(inner,q,v.packed,t)==Some((Value::Int(2),t)));
    named_index_success(v,e,g,q,s,t,Value::Int(2),s,t);
    named_index_scopes(v,*e->Index_0,inner,g,q);
    hidden_named_value(e,g,v.hidden,s);
    variadic::indexed_value_meaning(&v.hidden.l,Value::Int(2));
    assert(eval(e,g,v.hidden,s)==Some((Value::Int(7),s)));
    assert(eval(e,q,v.packed,t)==Some((Value::Int(7),t)));
    reveal(argument_values);
    reveal_with_fuel(evals,2);
    assert(!opens(e));
    super::super::super::statement::return_with_values(b,es,g,v.hidden,s,seq![Value::Int(7)],s);
    super::super::super::statement::return_with_values(b,es,q,v.packed,t,seq![Value::Int(7)],t);
}

} // verus!
