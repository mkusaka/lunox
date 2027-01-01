//! A call returning through the cell it writes, with an unrelated local.
use super::*;
use super::super::super::super::capture;

verus! {

spec fn caller() -> Store {
    Store { locals:seq![Value::Int(0),Value::Int(9),Value::Closure(0,0)],
        outside:Seq::empty(), log:seq![Entry::OpenCells(Ghost(Set::empty().insert(0int)))], id:1 }
}

spec fn incremented() -> Heap {
    Heap { open:Map::empty().insert(0int,Value::Int(1)), ..store_heap(caller()) }
}

spec fn before_close() -> Store {
    Store { locals:seq![Value::Int(0),Value::Int(11),Value::Table(0)], outside:Seq::empty(), id:1,
        log:seq![Entry::OpenCells(Ghost(Set::empty().insert(0int).insert(1int))),Entry::Closers(Ghost(seq![2usize]))] }
}

spec fn close_reply() -> Heap {
    Heap {open:Map::empty().insert(0int,Value::Int(13)),..detached_heap(1,store_heap(before_close()))}
}

#[verifier::spinoff_prover]
proof fn close_reply_view()
    requires world(Request::Close(1,seq![2usize],None),seq![Value::Table(0)],detached_heap(1,store_heap(before_close())))
        ==Some((Seq::<Value>::empty(),close_reply())),
    ensures ({
        let s=before_close();
        let h=store_heap(s);
        let out=leave_store(1,s).unwrap();
        &&& leave_store(1,s).is_some() && out.0 is Normal && out.1.locals==seq![Value::Int(13)]
        &&& detached_cells(1,h)==Map::empty().insert(1int,Value::Int(11))
        &&& !super::super::super::super::capture::open_slots(out.1.log).contains(1)
    }),
{
    reveal(drain_scope);
    let s=before_close();
    let h=store_heap(s);
    let keep=Set::empty().insert(0int);
    let slots=keep.insert(1int);
    let active=seq![2usize];
    let reg=Entry::Closers(Ghost(active));
    let stamp=Entry::OpenCells(Ghost(slots));
    assert(s.log =~= Seq::empty().push(stamp).push(reg));
    capture::open_after(Seq::empty(),stamp);
    capture::open_after(Seq::empty().push(stamp),reg);
    capture::published(slots,s.locals);
    bind::close_slots_after(Seq::empty().push(stamp),reg);
    detached_heap_view(1,h);
    let cut=detached_heap(1,h);
    assert(cut.open.dom() =~= keep);
    assert(detached_cells(1,h) =~= Map::empty().insert(1int,Value::Int(11)));
    assert(close_reply().open.dom() =~= keep);
    assert(ask(Request::Close(1,active,None),seq![Value::Table(0)],cut)==Some((Seq::<Value>::empty(),close_reply())));
    assert(!close_pending(cut.log,3) && close_pending(cut.log,1));
    assert(active.map_values(|i:usize| s.locals[i as int]) =~= seq![Value::Table(0)]);
    let vals=seq![Value::Table(0)];
    assert(closing::newest_first(vals) =~= vals);
    assert(closing::cut_at(active,1,0));
    let n=choose |n:int| #[trigger] closing::cut_at(active,1,n);
    closing::unique_cut(active,1,n,0);
    let answer=closing::closed_request(active,vals,1,0,vals,None);
    let end=Entry::Closers(Ghost(active.take(0)));
    capture::open_after(close_reply().log,end);
    let out=Heap {log:close_reply().log.push(end),..close_reply()};
    assert(drain_scope(1,s.locals,h,None)==Some((None,out)));
    reply_local(s,out,0);
    assert(reply_store(s,out).locals.take(1) =~= seq![Value::Int(13)]);
}

proof fn valid_increment()
    requires world(Request::Call(1),seq![Value::Closure(0,0)],store_heap(caller()))
        ==Some((seq![Value::Int(1)],incremented())),
    ensures ask(Request::Call(1),seq![Value::Closure(0,0)],store_heap(caller()))==Some((seq![Value::Int(1)],incremented())),
{
    let slots = Set::empty().insert(0int);
    let mark = Entry::OpenCells(Ghost(slots));
    assert(caller().log =~= Seq::empty().push(mark));
    capture::open_after(Seq::empty(),mark);
    capture::published(slots,caller().locals);
    assert(store_heap(caller()).open.dom() =~= slots);
    assert(incremented().open.dom() =~= slots);
}

#[verifier::spinoff_prover]
proof fn captured_word(x:Ctx,g:Gen)
    requires x.l.regs.len()==4, g.top==3, g.code.len()==1,
        ask(Request::Call(1),seq![Value::Closure(0,0)],store_heap(caller()))==Some((seq![Value::Int(1)],incremented())),
{
    let s = caller();
    let d: Snapshot = (s.locals.push(Value::Closure(0,0)),s.log,s.id,0int);
    let code = seq![0x020101c4u32,71u32];
    let after = answered(x.l,d,code);
    assert(tag(0x020101c4u32)==68 && a_of(0x020101c4u32)==3
        && b_of(0x020101c4u32)==1 && c_of(0x020101c4u32)==2) by (compute_only);
    assert(d.0.skip(4) =~= Seq::<Value>::empty());
    let slots = Set::empty().insert(0int);
    let mark = Entry::OpenCells(Ghost(slots));
    assert(s.log =~= Seq::empty().push(mark));
    capture::open_after(Seq::empty(),mark);
    assert(d.0.take(3) =~= s.locals);
    let args = seq![Value::Closure(0,0)];
    let vs = seq![Value::Int(1)];
    assert(d.0.subrange(3,4) =~= args);
    let h=incremented();
    fixed_answer_agrees(x.l,d,code,s,args,vs,h);
    assert(reflects(g,x,d,s));
    reflected_heap(g,x,d,s);
    assert(after==place_reply(x.l,d,3,1,4,vs,h));
    place_reply_current(g,x,d,s,3,1,4,vs,h);
    reply_local(s,h,0);
    assert(after.0[0]==Value::Int(1));
    assert(after.0[3]==Value::Int(1));
    assert(lands(g,x,code,d,(Value::Int(1),reply_store(s,h)),after,3,3,false));
}

#[verifier::spinoff_prover]
proof fn returned_sequence(b:Block,st:Stmt,es:Seq<Expr>,g:Scope,x:Ctx,s:Store,t:Store,vs:Seq<Value>)
    requires b@==seq![st], st is Return, st->Return_0@==es,
        argument_values(es,g,x,s)==Some((vs,t)), t.locals.len()==s.locals.len(), !close_pending(s.log,s.locals.len() as int),
    ensures block_run(b,g,x,s)==Some((Outcome::Returned(vs,t.locals),t)),
{
    let o = Outcome::Returned(vs,t.locals);
    assert(step_in(st,g,x,s,true)==Some((g,o,t)));
    singleton_source(b,st,g,x,s);
    assert(clip(t,s.locals.len() as int).locals =~= t.locals);
    ordinary_exit(b,g,x,s,g,o,t);
}

proof fn read_slot(e:Expr,g:Scope,x:Ctx,s:Store,i:int)
    requires e is Var, variable(e->Var_0@,g.locals,x,s)==Some(Ref::Slot(i)),
    ensures eval(e,g,x,s)==Some((s.locals[i],s)),
{
    assert(place_of(e,g,x,s)==Some((Ref::Slot(i),s)));
}

#[verifier::spinoff_prover]
proof fn read_call(e:Expr,g:Scope,x:Ctx,s:Store)
    requires e is Call, e->Call_1@.len()==0,
        eval(*e->Call_0,g,x,s)==Some((Value::Closure(0,0),s)), s==caller(),
        ask(Request::Call(1),seq![Value::Closure(0,0)],store_heap(s))==Some((seq![Value::Int(1)],incremented())),
    ensures eval(e,g,x,s)==Some((Value::Int(1),reply_store(s,incremented()))),
{
    hide(ask);
    assert(argument_values(e->Call_1@,g,x,s)==Some((Seq::<Value>::empty(),s)));
    assert(call_window(e,g,x,s)==Some((seq![Value::Closure(0,0)],s)));
}

#[verifier::spinoff_prover]
fn live_addition(Ghost(x):Ghost<Ctx>)
    requires world(Request::Call(1),seq![Value::Closure(0,0)],store_heap(caller()))
        ==Some((seq![Value::Int(1)],incremented())),
{
    let n="n".to_string();
    let saved="saved".to_string();
    let f="f".to_string();
    let local=Expr::Var("n".to_string());
    let ghost lhs=local;
    let callee=Expr::Var("f".to_string());
    let ghost fun=callee;
    let call=Expr::Call(Box::new(callee),Vec::new(),1);
    let ghost rhs=call;
    let sum=Expr::Binary("+",Box::new(local),Box::new(call),None);
    proof {
        let g=Scope {locals:seq![(n,0usize),(saved,1usize),(f,2usize)],vararg:None,
            fixed:0,flags:0,table_slot:None};
        let s=caller();
        let t=reply_store(s,incremented());
        valid_increment();
        assert(variable(lhs->Var_0@,g.locals,x,s)==Some(Ref::Slot(0))) by { reveal_with_fuel(lookup,4); };
        assert(variable(fun->Var_0@,g.locals,x,s)==Some(Ref::Slot(2)));
        read_slot(lhs,g,x,s,0);
        read_slot(fun,g,x,s,2);
        read_call(rhs,g,x,s);
        local_operand(lhs,g);
        reply_local(s,incremented(),0);
        assert(operand_read(lhs,g,t,Value::Int(0))==Value::Int(1));
        lowering::binary_integer(6,1,1);
        assert(binary_effect(x,"+"@,Value::Int(1),Value::Int(1),t)==Some((Value::Int(2),t)));
        assert(eval(sum,g,x,s)==combine_operand("+"@,lhs,Value::Int(0),rhs,g,x,s));
        assert(combine_operand("+"@,lhs,Value::Int(0),rhs,g,x,s)==Some((Value::Int(2),t)));
    }
}

proof fn evals_push(es:Seq<Expr>,e:Expr,g:Scope,x:Ctx,s:Store,t:Store,u:Store,vs:Seq<Value>,v:Value)
    requires evals(es,g,x,s)==Some((vs,t)), eval(e,g,x,t)==Some((v,u)),
    ensures evals(es.push(e),g,x,s)==Some((vs.push(v),u)),
{
    reveal_with_fuel(evals,2);
    let xs = es.push(e);
    assert(xs.len()>0);
    assert(xs.drop_last() =~= es);
    assert(xs.last()==e);
    assert(evals(xs.drop_last(),g,x,s)==Some((vs,t)));
    assert(eval(xs.last(),g,x,t)==Some((v,u)));
    assert(evals(xs,g,x,s)==match evals(xs.drop_last(),g,x,s) {
        Some((prior,next)) => match eval(xs.last(),g,x,next) {
            Some((value,after)) => Some((prior.push(value),after)), None => None,
        },
        None => None,
    });
}

proof fn three_values(e:Expr,r:Expr,p:Expr,g:Scope,x:Ctx,s:Store,t:Store)
    requires p is Var, eval(e,g,x,s)==Some((Value::Int(1),t)),
        eval(r,g,x,t)==Some((Value::Int(1),t)), eval(p,g,x,t)==Some((Value::Int(9),t)),
    ensures argument_values(seq![e,r,p],g,x,s)==Some((seq![Value::Int(1),Value::Int(1),Value::Int(9)],t)),
{
    hide(eval);
    let es=seq![e,r,p];
    let pre=seq![e,r];
    let first=seq![e];
    let nil = Seq::<Expr>::empty();
    let no_values = Seq::<Value>::empty();
    assert(evals(nil,g,x,s)==Some((no_values,s)));
    evals_push(nil,e,g,x,s,s,t,no_values,Value::Int(1));
    assert(nil.push(e) =~= first && no_values.push(Value::Int(1)) =~= seq![Value::Int(1)]);
    evals_push(first,r,g,x,s,t,t,seq![Value::Int(1)],Value::Int(1));
    assert(first.push(r) =~= pre && seq![Value::Int(1)].push(Value::Int(1)) =~= seq![Value::Int(1),Value::Int(1)]);
    evals_push(pre,p,g,x,s,t,t,seq![Value::Int(1),Value::Int(1)],Value::Int(9));
    assert(pre.push(p) =~= es && seq![Value::Int(1),Value::Int(1)].push(Value::Int(9)) =~= seq![Value::Int(1),Value::Int(1),Value::Int(9)]);
}

#[verifier::spinoff_prover]
fn captured_reply(Ghost(x):Ghost<Ctx>,Ghost(b):Ghost<Gen>)
    requires x.l.regs.len()==4, b.top==3, b.code.len()==1,
        world(Request::Call(1),seq![Value::Closure(0,0)],store_heap(caller()))==Some((seq![Value::Int(1)],incremented())),
{
    let n = "n".to_string();
    let saved = "saved".to_string();
    let f = "f".to_string();
    let callee = Expr::Var("f".to_string());
    let ghost fun = callee;
    let call = Expr::Call(Box::new(callee),Vec::new(),1);
    let ghost e = call;
    let local = Expr::Var("n".to_string());
    let ghost r = local;
    let other = Expr::Var("saved".to_string());
    let ghost p = other;
    let ret = Stmt::Return(vec![call,local,other]);
    let ghost st = ret;
    let body = vec![ret];
    proof {
        let g = Scope { locals:seq![(n,0usize),(saved,1usize),(f,2usize)], vararg:None,
            fixed:0, flags:0, table_slot:None };
        let s = caller();
        let h = incremented();
        let t = reply_store(s,h);
        valid_increment();
        reply_local(s,h,0);
        reply_local(s,h,1);
        reply_local(s,h,2);
        assert(t.locals =~= seq![Value::Int(1),Value::Int(9),Value::Closure(0,0)]);
        assert(variable("f"@,g.locals,x,s)==Some(Ref::Slot(2)));
        read_slot(fun,g,x,s,2);
        read_call(e,g,x,s);
        assert(variable("n"@,g.locals,x,t)==Some(Ref::Slot(0))) by { reveal_with_fuel(lookup,4); };
        read_slot(r,g,x,t,0);
        assert(variable("saved"@,g.locals,x,t)==Some(Ref::Slot(1))) by { reveal_with_fuel(lookup,3); };
        read_slot(p,g,x,t,1);
        let vs = seq![Value::Int(1),Value::Int(1),Value::Int(9)];
        three_values(e,r,p,g,x,s,t);
        assert(body@ =~= seq![st]);
        let stamp = Entry::OpenCells(Ghost(Set::empty().insert(0int)));
        super::super::super::super::close_slots_after(Seq::empty(),stamp);
        reveal(super::super::super::super::close_slots);
        assert(!close_pending(s.log,3));
        returned_sequence(body,st,seq![e,r,p],g,x,s,t,vs);
        assert(block_run(body,g,x,s)==Some((Outcome::Returned(vs,t.locals),t)));
        read_slot(r,g,x,s,0);
        reply_local(s,h,0);
        lowering::binary_integer(6,1,1);
        assert(binary_effect(x,"+"@,Value::Int(1),Value::Int(1),t)==Some((Value::Int(2),t)));
        assert(applied_at("+"@,meaning(r,g),meaning(e,g),0)(x,s)==Some((Value::Int(2),t)));
        captured_word(x,b);
    }
}

}
