//! Non-vacuity checks for ordinary labelled source blocks.
use super::*;

verus! {
fn goto_terminal_label(Ghost(x):Ghost<Ctx>) {
    let body=vec![Stmt::Goto("done".to_string()),Stmt::Local(vec!["skipped".to_string()],vec![Expr::Int(1)]),Stmt::Label("done".to_string())];
    let ghost g=Scope {locals:Seq::empty(),vararg:None,fixed:0,flags:0};
    let ghost s=Store {locals:Seq::empty(),outside:Seq::empty(),log:Seq::empty(),id:0};
    proof {
        reveal_strlit("done");
        assert(!close_pending(s.log,0)) by { reveal(close_pending); reveal(bind::close_slots); }
        assert(label_index(body@,"done"@)==Some(2));
        source_goto(body,g,0,false,0,g,x,s,1,"done"@,2);
        assert(label_frontier(body@,2,false)==0);
        goto_lowering::no_declared_slots(body@);
        leave_jump_view(0,s);
        walk_end(body,g,0,false,g,x,s,0);
        assert(label_walk(body,g,0,false,0,g,x,s,1)==Some((g,Outcome::Normal,s)));
        completed_walk(body,g,x,s,false,1);
        ordinary_exit(body,g,x,s,g,Outcome::Normal,s);
        assert(no_live_exit(s,s)) by { reveal(no_live_exit); }
        quiet_leave(s,s);
        assert(block_run(body,g,x,s)==Some((Outcome::Normal,s)));
    }
}
#[verifier::spinoff_prover]
proof fn goto_terminal_after(body:Block,g:Scope,x:Ctx,s:Store,t:Store,name:Seq<char>)
    requires body.len()==2, body@[1] is Label && body@[1]->Label_0@==name,
        step_in(body@[0],g,x,s,true)==Some((g,Outcome::Goto(name,t),t)),
        s.locals.len()==t.locals.len()<=usize::MAX, !close_pending(s.log,s.locals.len() as int), no_live_exit(s,t),
    ensures block_run(body,g,x,s)==Some((Outcome::Normal,t)),
{
    hide(step_in);
    let base=s.locals.len() as int;
    assert(label_index(body@,name)==Some(1));
    goto_lowering::no_declared_slots(body@);
    leave_jump_view(base as usize,t);
    walk_end(body,g,base,false,g,x,t,0);
    walk_jump(body,g,base,false,0,g,x,s,1,g,name,t,t,1);
    completed_walk(body,g,x,s,false,1);
    ordinary_exit(body,g,x,s,g,Outcome::Normal,t);
    quiet_leave(s,t);
}

fn single_escaped_goto(Ghost(x):Ghost<Ctx>) {
    let body=vec![Stmt::Do(vec![Stmt::Goto("done".to_string())]),Stmt::Label("done".to_string())];
    let ghost g=Scope {locals:Seq::empty(),vararg:None,fixed:0,flags:0};
    let ghost s=Store {locals:Seq::empty(),outside:Seq::empty(),log:Seq::empty(),id:0};
    proof {
        reveal_strlit("done");
        assert(!close_pending(s.log,0)) by { reveal(close_pending); reveal(bind::close_slots); }
        single_do_goto(body@[0],g,x,s,"done"@);
        assert(no_live_exit(s,s)) by { reveal(no_live_exit); }
        goto_terminal_after(body,g,x,s,s,"done"@);
    }
}

#[verifier::spinoff_prover]
fn repeat_escapes_before_test(Ghost(x):Ghost<Ctx>) {
    hide(step_in);
    let body=vec![Stmt::Repeat(vec![Stmt::Goto("done".to_string())],Expr::Bool(false)),
        Stmt::Label("done".to_string())];
    let ghost g=Scope {locals:Seq::empty(),vararg:None,fixed:0,flags:0};
    let ghost s=Store {locals:Seq::empty(),outside:Seq::empty(),log:Seq::empty(),id:0};
    proof {
        reveal_strlit("done");
        assert(!close_pending(s.log,0)) by { reveal(close_pending); reveal(bind::close_slots); }
        let child=body@[0]->Repeat_0;
        label_index_view(child@,"done"@);
        walk_outer_goto(child,g,0,true,0,g,x,s,1,"done"@);
        completed_walk(child,g,x,s,true,1);
        assert(clip(s,0)==s) by { assert(s.locals.take(0) =~= s.locals); }
        repeat_goto_view(body@[0],g,x,s,g,"done"@,s,s);
        assert(no_live_exit(s,s)) by { reveal(no_live_exit); }
        goto_terminal_after(body,g,x,s,s,"done"@);
    }
}

proof fn assign_false(st:Stmt,g:Scope,x:Ctx,s:Store) -> (t:Store)
    requires st is Assign, st->Assign_0@.len()==1, st->Assign_0@[0] is Var,
        st->Assign_1@==seq![Expr::Bool(false)],
        variable(st->Assign_0@[0]->Var_0@,g.locals,x,s)==Some(Ref::Slot(0)),
        g.vararg is None, s.locals.len()==1,
    ensures step_in(st,g,x,s,true)==Some((g,Outcome::Normal,t)),
        t==(Store {locals:seq![Value::Bool(false)],..s}),
{
    let dst=st->Assign_0@;
    let values=st->Assign_1@;
    let refs=seq![Ref::Slot(0)];
    assert(place_of(dst[0],g,x,s)==Some((refs[0],s)));
    assert(dst.drop_last() =~= Seq::<Expr>::empty());
    assert(places_of(dst.drop_last(),g,x,s)==Some((Seq::<Ref>::empty(),s)));
    assert(places_of(dst,g,x,s)==Some((refs,s)));
    let vs=seq![Value::Bool(false)];
    assert(values.drop_last() =~= Seq::<Expr>::empty());
    assert(evals(values.drop_last(),g,x,s)==Some((Seq::<Value>::empty(),s)));
    assert(eval(values[0],g,x,s)==Some((vs[0],s)));
    assert(given(values,1,g,x,s)==Some((vs,s)));
    assert(keeps_receivers(x,refs,s,s)) by {
        assert forall |j:int| 0<=j<refs.len() implies keeps_receiver(x,#[trigger] refs[j],s.outside,s.outside) by {
            assert(j==0 && refs[j] is Slot);
        }
    }
    padded_len(vs,1);
    assert(padded(vs,1) =~= vs);
    puts_one(x,s,refs,vs);
    let t=Store {locals:vs,..s};
    assert(s.locals.update(0,vs[0]) =~= vs);
    assert(put_ref(x,s,refs[0],vs[0])==Some(t));
    assert(no_live_exit(s,t)) by { reveal(no_live_exit); }
    assert(stmt_step(st,g,x,s)==Some((g,Outcome::Normal,t))) by { reveal(stmt_step); reveal(step_in); }
    linear_step_agrees(st,g,x,s);
    t
}

#[verifier::spinoff_prover]
proof fn backward_body(back:Block,g:Scope,x:Ctx,s:Store,t:Store,name:Seq<char>)
    requires back.len()==2, !(back@[0] is Label), back@[1] is Goto, back@[1]->Goto_0@==name,
        step_in(back@[0],g,x,s,true)==Some((g,Outcome::Normal,t)),
        s.locals.len()==1, t.locals.len()==1, !close_pending(s.log,1),
    ensures block_run(back,g,x,s)==Some((Outcome::Goto(name,t),t)),
        block_steps(back,g,x,s,false)==Some((g,Outcome::Goto(name,t),t)),
{
    assert(label_index(back@,name)==None) by {
        reveal_with_fuel(label_index,3);
        assert(back@.drop_last() =~= seq![back@[0]]);
        assert(back@.drop_last().drop_last() =~= Seq::<Stmt>::empty());
    }
    let jump=Outcome::Goto(name,t);
    walk_outer_goto(back,g,1,false,1,g,x,t,1,name);
    walk_next(back,g,1,false,0,g,x,s,2,g,t);
    assert(label_walk(back,g,1,false,0,g,x,s,2)==Some((g,jump,t)));
    completed_walk(back,g,x,s,false,2);
    ordinary_exit(back,g,x,s,g,jump,t);
    assert(clip(t,1)==t) by {
        reveal(clip);
        assert(t.locals.take(1) =~= t.locals);
    }
}

// The selected child's entry cannot be recovered from its jumping store.
#[verifier::spinoff_prover]
proof fn assignment_exit_head(st:Stmt,g:Scope,x:Ctx,s:Store,name:Seq<char>,live:Store)
    requires st is Do, st->Do_0.len()==2, st->Do_0@[0] is Assign, st->Do_0@[1] is Goto,
        block_run(st->Do_0,g,x,s)==Some((Outcome::Goto(name,live),live)), s!=live,
    ensures step_in(st,g,x,s,true)==Some((g,Outcome::Goto(name,live),live)),
{
    hide(step_in);
    do_goto_view(st,g,x,s,name,live,live);
    let (_,_,i,entry,u)=do_escaping_head(st,g,x,s,name,live,live);
    if i==0 { assignment_does_not_escape(st->Do_0@[i],entry,x,u); assert(false); }
    direct_goto(st->Do_0@[i],entry,x,u);
    assert(i==1 && u==live && u!=s);
}

#[verifier::spinoff_prover]
fn escaping_goto_after_assignment(Ghost(x):Ghost<Ctx>) {
    hide(step_in);
    let flag="flag".to_string();
    let child=vec![Stmt::Assign(vec![Expr::Var("flag".to_string())],vec![Expr::Bool(false)]),Stmt::Goto("done".to_string())];
    let body=vec![Stmt::Do(child),Stmt::Label("done".to_string())];
    proof {
        reveal_strlit("flag");
        reveal_strlit("done");
        let b=body@[0]->Do_0;
        let g=Scope {locals:seq![(flag,0usize)],vararg:None,fixed:0,flags:0};
        let s=Store {locals:seq![Value::Bool(true)],outside:Seq::empty(),log:Seq::empty(),id:0};
        let dst=b@[0]->Assign_0@[0];
        assert(dst is Var && dst->Var_0@=="flag"@ && b@[0]->Assign_1@ =~= seq![Expr::Bool(false)]);
        assert(variable("flag"@,g.locals,x,s)==Some(Ref::Slot(0)));
        let live=assign_false(b@[0],g,x,s);
        assert(!close_pending(s.log,1)) by { reveal(close_pending); reveal(bind::close_slots); }
        backward_body(b,g,x,s,live,"done"@);
        assert(live.locals[0]==Value::Bool(false) && s.locals[0]==Value::Bool(true));
        assert(live!=s);
        assignment_exit_head(body@[0],g,x,s,"done"@,live);
        assert(no_live_exit(s,live)) by { reveal(no_live_exit); }
        goto_terminal_after(body,g,x,s,live,"done"@);
    }
}

#[verifier::spinoff_prover]
proof fn finish_backward(body:Block,g:Scope,x:Ctx,s:Store,t:Store,name:Seq<char>)
    requires body.len()==2, body@[0] is Label, body@[0]->Label_0@==name, !(body@[1] is Label),
        step_in(body@[1],g,x,s,true)==Some((g,Outcome::Goto(name,t),t)),
        step_in(body@[1],g,x,t,true)==Some((g,Outcome::Normal,t)),
        s.locals.len()==1, t.locals.len()==1, no_live_exit(s,t), !close_pending(s.log,1),
    ensures block_run(body,g,x,s)==Some((Outcome::Normal,t)),
{
    assert(label_index(body@,name)==Some(0)) by {
        reveal_with_fuel(label_index,2);
        assert(body@.drop_last() =~= seq![body@[0]]);
    }
    goto_lowering::no_declared_slots(body@);
    assert(label_frontier(body@,0,false)==0);
    walk_end(body,g,1,false,g,x,t,0);
    walk_next(body,g,1,false,1,g,x,t,1,g,t);
    leave_jump_view(1,t);
    walk_jump(body,g,1,false,1,g,x,s,2,g,name,t,t,0);
    source_label(body,g,1,false,0,g,x,s,3);
    assert(label_walk(body,g,1,false,0,g,x,s,3)==Some((g,Outcome::Normal,t)));
    completed_walk(body,g,x,s,false,3);
    ordinary_exit(body,g,x,s,g,Outcome::Normal,t);
    quiet_leave(s,t);
}

proof fn read_flag(test:Expr,g:Scope,x:Ctx,s:Store,v:bool)
    requires test is Var, g.vararg is None, g.locals.len()==1, g.locals[0].0@==test->Var_0@,
        g.locals[0].1==0, s.locals.len()==1, s.locals[0]==Value::Bool(v),
    ensures eval(test,g,x,s)==Some((Value::Bool(v),s)),
{
    let name=test->Var_0@;
    assert(lookup(g.locals,name,1)==Some(0usize));
    assert(variable(name,g.locals,x,s)==Some(Ref::Slot(0)));
    assert(place_of(test,g,x,s)==Some((Ref::Slot(0),s)));
}

#[verifier::spinoff_prover]
proof fn selected_backedge(st:Stmt,g:Scope,x:Ctx,s:Store,t:Store,name:Seq<char>)
    requires st is If, st->If_0@.len()==1, st->If_1@.len()==0,
        eval(st->If_0@[0].0,g,x,s)==Some((Value::Bool(true),s)),
        eval(st->If_0@[0].0,g,x,t)==Some((Value::Bool(false),t)),
        block_run(st->If_0@[0].1,g,x,s)==Some((Outcome::Goto(name,t),t)), no_live_exit(t,t),
    ensures step_in(st,g,x,s,true)==Some((g,Outcome::Goto(name,t),t)),
        step_in(st,g,x,t,true)==Some((g,Outcome::Normal,t)),
{
    let bs=st->If_0@;
    assert(first_true(bs,g,x,s)==Some((0,s)));
    assert(first_true(bs,g,x,t)==Some((1,t))) by {
        reveal_with_fuel(first_true,2);
        assert(bs.skip(1) =~= Seq::<(Expr,Block)>::empty());
    }
    assert(run_block(bs[0].1,g,x,s,true)==block_run(bs[0].1,g,x,s));
    assert(run_block(st->If_1,g,x,t,true)==Some((Outcome::Normal,t)));
    if linear_block_run(bs[0].1,g,x,s).is_some() { linear_agrees(bs[0].1,g,x,s); }
    assert(run_block(bs[0].1,g,x,s,false)==linear_block_run(bs[0].1,g,x,s));
    assert(run_block(st->If_1,g,x,t,false)==Some((Outcome::Normal,t)));
    reveal_with_fuel(step_in,2);
}

#[verifier::spinoff_prover]
fn goto_repeats_once(Ghost(x):Ghost<Ctx>) {
    hide(step_in);
    hide(run_block);
    hide(block_run);
    let flag="flag".to_string();
    let back=vec![Stmt::Assign(vec![Expr::Var("flag".to_string())],vec![Expr::Bool(false)]),Stmt::Goto("again".to_string())];
    let rest=vec![(Expr::Var("flag".to_string()),back)];
    let body=vec![Stmt::Label("again".to_string()),Stmt::If(rest,Vec::new())];
    proof {
        let g=Scope {locals:seq![(flag,0usize)],vararg:None,fixed:0,flags:0};
        let s=Store {locals:seq![Value::Bool(true)],outside:Seq::empty(),log:Seq::empty(),id:0};
        let branches=body@[1]->If_0@;
        let test=branches[0].0;
        let back=branches[0].1;
        reveal_strlit("again");
        reveal_strlit("flag");
        let st=back@[0];
        let dst=st->Assign_0@[0];
        assert(st is Assign && dst is Var && dst->Var_0@=="flag"@);
        assert(st->Assign_1@ =~= seq![Expr::Bool(false)]);
        assert(lookup(g.locals,"flag"@,1)==Some(0usize));
        assert(variable("flag"@,g.locals,x,s)==Some(Ref::Slot(0)));
        let t=assign_false(st,g,x,s);
        assert(no_live_exit(s,s) && no_live_exit(t,t) && no_live_exit(s,t)) by { reveal(no_live_exit); }
        read_flag(test,g,x,s,true);
        read_flag(test,g,x,t,false);
        assert(!close_pending(s.log,1)) by { reveal(close_pending); reveal(bind::close_slots); }
        backward_body(back,g,x,s,t,"again"@);
        selected_backedge(body@[1],g,x,s,t,"again"@);
        finish_backward(body,g,x,s,t,"again"@);
        assert(block_run(body,g,x,s)==Some((Outcome::Normal,t)));
    }
}
proof fn settles_once(test:Expr,g:Scope,x:Ctx,s:Store,t:Store,r:spec_fn(Store)->Run)
    requires meaning(test,g)(x,s)==Some((Value::Bool(true),s)), meaning(test,g)(x,t)==Some((Value::Bool(false),t)),
        r(s)==Some((Outcome::Normal,t)), s.locals.len()==t.locals.len()<=usize::MAX,
        !close_pending(s.log,s.locals.len() as int), no_live_exit(s,t),
    ensures settle(test,g,r,x,s)==Some((Outcome::Normal,t)),
{
    reveal_with_fuel(whirl,2);
    assert(whirl(test,g,r,2,x,s)==Some((Outcome::Normal,t)));
    let n=choose |n:nat| #[trigger] whirl(test,g,r,n,x,s).is_some();
    assert(n>1);
    assert(whirl(test,g,r,n,x,s)==Some((Outcome::Normal,t)));
    quiet_leave(s,t);
}

#[verifier::spinoff_prover]
proof fn continue_once(st:Stmt,g:Scope,x:Ctx,s:Store,t:Store)
    requires st is While, eval(st->While_0,g,x,s)==Some((Value::Bool(true),s)),
        eval(st->While_0,g,x,t)==Some((Value::Bool(false),t)),
        block_run(st->While_1,g,x,s)==Some((Outcome::Normal,t)),
        s.locals.len()==t.locals.len()<=usize::MAX, !close_pending(s.log,s.locals.len() as int), no_live_exit(s,t),
    ensures step_in(st,g,x,s,true)==Some((g,Outcome::Normal,t)),
{
    let test=st->While_0;
    let r=rounds_in(st->While_1,g,x,true);
    assert(r(s)==block_run(st->While_1,g,x,s));
    assert(meaning(test,g)(x,s)==Some((Value::Bool(true),s)));
    assert(meaning(test,g)(x,t)==Some((Value::Bool(false),t)));
    settles_once(test,g,x,s,t,r);
    let old=rounds_in(st->While_1,g,x,false);
    assert(old(s)==linear_block_run(st->While_1,g,x,s));
    if old(s).is_some() {
        linear_agrees(st->While_1,g,x,s);
        settles_once(test,g,x,s,t,old);
    } else {
        assert forall |n:nat| (#[trigger] whirl(test,g,old,n,x,s)).is_none() by { reveal_with_fuel(whirl,1); }
        assert(settle(test,g,old,x,s).is_none());
    }
    reveal_with_fuel(step_in,2);
}

#[verifier::spinoff_prover]
fn while_goto_continues(Ghost(x):Ghost<Ctx>) {
    let flag="flag".to_string();
    let body=vec![Stmt::Assign(vec![Expr::Var("flag".to_string())],vec![Expr::Bool(false)]),
        Stmt::Goto("continue".to_string()),Stmt::Label("continue".to_string())];
    let program=vec![Stmt::While(Expr::Var("flag".to_string()),body)];
    proof {
        reveal_strlit("flag");
        reveal_strlit("continue");
        let g=Scope {locals:seq![(flag,0usize)],vararg:None,fixed:0,flags:0};
        let s=Store {locals:seq![Value::Bool(true)],outside:Seq::empty(),log:Seq::empty(),id:0};
        let st=program@[0];
        let b=st->While_1;
        let test=st->While_0;
        let target=b@[0]->Assign_0@[0];
        assert(variable(target->Var_0@,g.locals,x,s)==Some(Ref::Slot(0)));
        assert(b@[0]->Assign_1@ =~= seq![Expr::Bool(false)]);
        let t=assign_false(b@[0],g,x,s);
        assert(!close_pending(s.log,1)) by { reveal(close_pending); reveal(bind::close_slots); }
        assert(no_live_exit(s,t) && no_live_exit(t,t)) by { reveal(no_live_exit); }
        read_flag(test,g,x,s,true);
        read_flag(test,g,x,t,false);
        assert(label_index(b@,"continue"@)==Some(2));
        assert(label_frontier(b@,2,false)==0);
        goto_lowering::no_declared_slots(b@);
        leave_jump_view(1,t);
        walk_end(b,g,1,false,g,x,t,0);
        source_goto(b,g,1,false,1,g,x,t,1,"continue"@,2);
        walk_next(b,g,1,false,0,g,x,s,2,g,t);
        assert(label_walk(b,g,1,false,0,g,x,s,2)==Some((g,Outcome::Normal,t)));
        completed_walk(b,g,x,s,false,2);
        ordinary_exit(b,g,x,s,g,Outcome::Normal,t);
        quiet_leave(s,t);
        continue_once(st,g,x,s,t);
        assert(program@ =~= seq![st]);
        singleton_source(program,st,g,x,s);
        ordinary_exit(program,g,x,s,g,Outcome::Normal,t);
        assert(block_run(program,g,x,s)==Some((Outcome::Normal,t)));
    }
}
} // verus!
