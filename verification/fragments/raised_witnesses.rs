//! Non-vacuity checks for raised CALL and the former successful-list gap.
use super::*;

verus! {
#[verifier::spinoff_prover]
proof fn emitted_return_stops(a:Gen,b:Gen,st:Stmt,x:Ctx,code:Seq<u32>,c:Snapshot,err:Value,t:Store,exit:Value,u:Store)
    -> (f:Snapshot)
    requires st is Return, statement_faults(a,b,st), starts(a.code.len() as int,b,x,code,c),
        raised_step(st,a.scope,x,store(b,x,c))==Some((a.scope,Outcome::Raised(err),t)),
        unwind_raised(t,err)==Some((Outcome::Raised(exit),u)),
    ensures f.3 == -1 && heap(x.l,f)==store_heap(u), f.1.last()==Entry::CloseError(exit),
        forall |n:nat| n>0 ==> #[trigger] world_trace(x.l,f,code,n).is_none(),
{
    fault_unwinds(a,b,x,code,c,err,t,a.top,exit,u)
}

spec fn caller() -> Store {
    Store {locals:seq![Value::Int(0),Value::Table(0),Value::Closure(1,0),Value::Closure(2,1)],
        outside:seq![Value::Int(0)], id:3,
        log:seq![Entry::OpenCells(Ghost(Set::empty().insert(0int))),Entry::Closers(Ghost(seq![1usize]))]}
}

spec fn written() -> Heap {
    Heap {open:Map::empty().insert(0int,Value::Int(17)),..store_heap(caller())}
}

spec fn later(t:Store) -> Heap { Heap {outside:seq![Value::Int(-1i64)],..store_heap(t)} }

proof fn fixture_reply(err:Value)
    requires ask(Request::Call(1),seq![Value::Closure(1,0)],store_heap(caller())).is_none(),
        world_raises(Request::Call(1),seq![Value::Closure(1,0)],store_heap(caller()))==Some((err,written())),
    ensures raising_reply(Request::Call(1),seq![Value::Closure(1,0)],store_heap(caller()))==Some((err,written())),
        reply_store(caller(),written()).locals==caller().locals.update(0,Value::Int(17)),
        capture::open_slots(caller().log)==Set::empty().insert(0int), bind::close_slots(caller().log)==seq![1usize],
        store_heap(reply_store(caller(),written()))==written(),
{
    let s=caller();
    let a=Entry::OpenCells(Ghost(Set::empty().insert(0int)));
    let b=Entry::Closers(Ghost(seq![1usize]));
    assert(s.log =~= Seq::empty().push(a).push(b));
    capture::open_after(Seq::empty(),a);
    capture::open_after(Seq::empty().push(a),b);
    bind::close_slots_after(Seq::empty().push(a),b);
    capture::published(capture::open_slots(s.log),s.locals);
    assert(reply_shape(store_heap(s),written()));
    capture::refresh_length(s.locals,written().open);
    assert(reply_store(s,written()).locals.len()==s.locals.len());
    assert forall |i:int| 0<=i<s.locals.len() implies reply_store(s,written()).locals[i]==#[trigger] s.locals.update(0,Value::Int(17))[i] by {
        reply_local(s,written(),i);
    }
    assert(reply_store(s,written()).locals =~= s.locals.update(0,Value::Int(17)));
    republish_reply(s,written());
}

spec fn close_input() -> Heap { detached_heap(0,written()) }
spec fn observed() -> Heap { Heap {outside:seq![Value::Int(17)],..close_input()} }

#[verifier::spinoff_prover]
proof fn fixture_unwind(err:Value,exit:Value)
    requires ask(Request::Call(1),seq![Value::Closure(1,0)],store_heap(caller())).is_none(),
        world_raises(Request::Call(1),seq![Value::Closure(1,0)],store_heap(caller()))==Some((err,written())),
        world(Request::Close(0,seq![1usize],Some(err)),seq![Value::Table(0)],close_input())==Some((seq![exit],observed())),
    ensures unwind_raised(reply_store(caller(),written()),err).is_some(),
        unwind_raised(reply_store(caller(),written()),err).unwrap().0==Outcome::Raised(exit),
        unwind_raised(reply_store(caller(),written()),err).unwrap().1.outside==seq![Value::Int(17)],
        close_input().log[caller().log.len() as int]==Entry::DetachedCells(Ghost(Map::empty().insert(0int,Value::Int(17)))),
{
    fixture_reply(err);
    let t=reply_store(caller(),written());
    let slots=seq![1usize];
    let vals=seq![Value::Table(0)];
    assert(slots.map_values(|i:usize| t.locals[i as int]) =~= vals);
    assert(closing::newest_first(vals) =~= vals);
    detached_heap_view(0,written());
    assert(detached_cells(0,written()) =~= Map::empty().insert(0int,Value::Int(17)));
    assert(bind::close_slots(close_input().log)==slots && close_pending(close_input().log,0));
    assert(ask(Request::Close(0,slots,Some(err)),vals,close_input())==Some((seq![exit],observed())));
    assert(closing::cut_at(slots,0,0));
    assert(slots.skip(0) =~= slots && vals.skip(0) =~= vals);
    let answer=closing::closed_request(slots,vals,0,0,vals,Some(exit));
    assert(answer==(closing::CloseAnswer {slots:closing::newest_first(slots.skip(0)),
        targets:closing::newest_first(vals.skip(0)),error:Some(exit)}));
    let drained=Heap {log:observed().log.push(Entry::Closers(Ghost(slots.take(0)))).push(Entry::CloseError(exit)),..observed()};
    reveal(drain_scope);
    assert(drain_scope(0,t.locals,written(),Some(err))==Some((Some(exit),drained)));
}

#[verifier::spinoff_prover]
proof fn variable_value(e:Expr,g:Scope,x:Ctx,s:Store,i:int)
    requires e is Var, variable(e->Var_0@,g.locals,x,s)==Some(Ref::Slot(i)),
    ensures eval(e,g,x,s)==Some((s.locals[i],s)),
{
    assert(place_of(e,g,x,s)==Some((Ref::Slot(i),s)));
}

proof fn index_receiver_stops(e:Expr,g:Scope,x:Ctx,s:Store,err:Value,t:Store,k:Value,u:Store)
    requires e is Index, !hidden(*e->Index_0,g), captured_receiver(*e->Index_0,g,x).is_none(),
        eval(*e->Index_0,g,x,s).is_none(), raised(*e->Index_0,g,x,s)==Some((err,t)),
        eval(*e->Index_1,g,x,t)==Some((k,u)), u!=t,
    ensures raised(e,g,x,s)==Some((err,t)),
{
    assert(place_of(e,g,x,s).is_none());
    assert(raised_target(e,g,x,s)==Some((err,t)));
}

proof fn method_lookup_stops(e:Expr,g:Scope,x:Ctx,s:Store,v:Value,t:Store,r:Ref,err:Value,u:Store)
    requires e is Method, eval(*e->Method_0,g,x,s)==Some((v,t)),
        field(v,text(x.l,vstd::utf8::encode_utf8(e->Method_1@)))==Some(r),
        raised_read(r,t)==Some((err,u)),
    ensures raised(e,g,x,s)==Some((err,u)), raised_count(e,g,x,s,0)==Some((err,u)),
{
    if r is Field { assert(needs_field(Request::Index,r->Field_0,store_heap(t))); }
    assert(read_ref(x,r,t).is_none()) by { reveal(raised_read); reveal(raised_request); reveal(request_value); }
    assert(call_window(e,g,x,s).is_none());
    assert(raised_window(e,g,x,s)==Some((err,u)));
}

proof fn lookup_stops_before_argument(e:Expr,g:Scope,x:Ctx,s:Store,v:Value,t:Store,r:Ref,err:Value,u:Store,w:Store)
    requires e is Method, eval(*e->Method_0,g,x,s)==Some((v,t)),
        field(v,text(x.l,vstd::utf8::encode_utf8(e->Method_1@)))==Some(r),
        read_ref(x,r,t).is_none(), raised_read(r,t)==Some((err,u)),
        argument_values(e->Method_2@,g,x,u).is_some(), argument_values(e->Method_2@,g,x,u).unwrap().1==w, w!=u,
    ensures raised_window(e,g,x,s)==Some((err,u)),
{}

proof fn method_receiver_stops(e:Expr,g:Scope,x:Ctx,s:Store,err:Value,t:Store)
    requires e is Method, eval(*e->Method_0,g,x,s).is_none(), raised(*e->Method_0,g,x,s)==Some((err,t)),
    ensures raised(e,g,x,s)==Some((err,t)), raised_count(e,g,x,s,0)==Some((err,t)),
{
    assert(call_window(e,g,x,s).is_none());
    assert(raised_window(e,g,x,s)==Some((err,t)));
}

proof fn stop_after_raised_prefix(es:Seq<Expr>,g:Scope,x:Ctx,s:Store,err:Value,t:Store)
    requires es.len()>1, evals(es.drop_last(),g,x,s).is_none(),
        raised_list(es.drop_last(),g,x,s,false)==Some((err,t)),
    ensures raised_list(es,g,x,s,true)==Some((err,t)),
{}

#[verifier::spinoff_prover]
fn pcall_body_stops(Ghost(x):Ghost<Ctx>,Ghost(err):Ghost<Value>,Ghost(exit):Ghost<Value>)
    requires ask(Request::Call(1),seq![Value::Closure(1,0)],store_heap(caller())).is_none(),
        world_raises(Request::Call(1),seq![Value::Closure(1,0)],store_heap(caller()))==Some((err,written())),
        world(Request::Close(0,seq![1usize],Some(err)),seq![Value::Table(0)],close_input())==Some((seq![exit],observed())),
        ask(Request::Call(1),seq![Value::Closure(2,1)],written())
            ==Some((seq![Value::Int(99)],later(reply_store(caller(),written())))),
{
    let f="fail".to_string();
    let l="later".to_string();
    let callee=Expr::Var("fail".to_string());
    let next=Expr::Var("later".to_string());
    let ghost (a,b)=(callee,next);
    let no_f=Vec::<Expr>::new();
    let no_l=Vec::<Expr>::new();
    let ghost (empty_f,empty_l)=(no_f@,no_l@);
    let first=Expr::Call(Box::new(callee),no_f,1);
    let second=Expr::Call(Box::new(next),no_l,1);
    let ghost (fail,after)=(first,second);
    let es=vec![Expr::Paren(Box::new(first)),Expr::Paren(Box::new(second))];
    let ghost vals=es@;
    let st=Stmt::Return(es);
    proof {
        reveal_strlit("fail"); reveal_strlit("later");
        let s=caller();
        let t=reply_store(s,written());
        let g=Scope {locals:seq![(f,2usize),(l,3usize)],vararg:None,fixed:0,flags:0};
        fixture_reply(err);
        fixture_unwind(err,exit);
        assert(slot("fail"@,g)==Some(2usize) && slot("later"@,g)==Some(3usize)) by { reveal_with_fuel(lookup,3); }
        variable_value(a,g,x,s,2);
        variable_value(b,g,x,t,3);
        assert(empty_f =~= Seq::<Expr>::empty() && empty_l =~= Seq::<Expr>::empty());
        assert(argument_values(empty_f,g,x,s)==Some((Seq::<Value>::empty(),s)));
        assert(argument_values(empty_l,g,x,t)==Some((Seq::<Value>::empty(),t)));
        assert(call_window(fail,g,x,s)==Some((seq![Value::Closure(1,0)],s)));
        assert(raised(fail,g,x,s)==Some((err,t)));
        raised_conservative(fail,g,x,s);
        assert(call_window(after,g,x,t)==Some((seq![Value::Closure(2,1)],t)));
        assert(eval(after,g,x,t)==Some((Value::Int(99),reply_store(t,later(t)))));
        assert(vals.drop_last() =~= seq![vals[0]] && vals.last()==vals[1]);
        reveal_with_fuel(evals,3);
        reveal_with_fuel(raised_count,3);
        reveal_with_fuel(raised_list,3);
        assert(evals(vals.drop_last(),g,x,s).is_none());
        assert(raised_list(vals.drop_last(),g,x,s,false)==Some((err,t)));
        stop_after_raised_prefix(vals,g,x,s,err,t);
        assert(raised_step(st,g,x,s)==Some((g,Outcome::Raised(err),t)));
        assert(unwind_raised(t,err).unwrap().1.outside==seq![Value::Int(17)]);
    }
}

proof fn never_returns(e:Expr,g:Scope,x:Ctx,s:Store)
    requires e is Call, *e->Call_0==Expr::Int(7), e->Call_1@.len()==0,
        ask(Request::Call(1),seq![Value::Int(7)],store_heap(s)).is_none(),
    ensures call_window(e,g,x,s)==Some((seq![Value::Int(7)],s)), eval(e,g,x,s).is_none(),
{
    let args=e->Call_1@;
    assert(args =~= Seq::<Expr>::empty());
    assert(argument_values(args,g,x,s)==Some((Seq::<Value>::empty(),s)));
    assert(eval(*e->Call_0,g,x,s)==Some((Value::Int(7),s)));
    assert(call_window(e,g,x,s)==Some((seq![Value::Int(7)],s)));
    assert(requested(seq![Value::Int(7)],x,s).is_none());
}

#[verifier::spinoff_prover]
proof fn only_return_certificates(a:Gen,vals:Seq<Expr>,call:Expr)
    requires sane(a), a.top==4, 6<=a.stack, vals.len()==2, vals[0]==Expr::Paren(Box::new(call)), vals[1]==Expr::Int(99),
        call is Call, *call->Call_0==Expr::Int(7), call->Call_1@.len()==0,
        forall |h:Heap| #[trigger] ask(Request::Call(1),seq![Value::Int(7)],h).is_none(),
    ensures ({let b=Gen {code:a.code.push(0x00038246u32),..a};
        returned(a,b,vals,true) && returned_values(a,b,vals,true)}),
{
    let w=0x00038246u32;
    let b=Gen {code:a.code.push(w),..a};
    assert(word(0x00038246u32,70,4,3,0,true)) by (compute_only);
    super::super::closure_lowering::appended_plain_closures(a,b,w);
    reveal(sane);
    assert(lowered_frame::fixed_end(0x00038246u32)==6) by (compute_only);
    assert(lowered_frame::frame_covers(b.code,b.stack)) by {
        assert forall |i:int| 0<=i<b.code.len() implies lowered_frame::fixed_end(#[trigger] b.code[i])<=b.stack by {
            if i==a.code.len() { assert(b.code[i]==w); } else { assert(b.code[i]==a.code[i]); }
        }
    }
    super::super::super::kept(a,b);
    same(a);
    assert(appended_word(a,b,70,a.top,3,0,true));
    assert(vals.drop_last() =~= seq![vals[0]] && vals.last()==Expr::Int(99));
    let g=a.scope;
    assert forall |y:Ctx,t:Store| #[trigger] evals(vals,g,y,t).is_none() by {
        never_returns(call,g,y,t);
        reveal_with_fuel(evals,3);
        assert(evals(vals.drop_last(),g,y,t).is_none());
    }
    assert(computed(a,a,vals,a.top));
    assert(valued_list(a,a,vals,a.top,3));
    assert(returned(a,b,vals,true));
    assert(returned_values(a,b,vals,true)) by {
        reveal(returned_values);
        assert forall |y:Ctx,code:Seq<u32>,c:Snapshot| #[trigger] starts(a.code.len() as int,b,y,code,c)
            implies argument_values(vals,g,y,store(b,y,c)).is_none() by {
            assert(!opens(vals.last()));
            assert(evals(vals,g,y,store(b,y,c)).is_none());
        }
    }
}

#[verifier::spinoff_prover]
proof fn only_return_starts(a:Gen,x:Ctx,c:Snapshot)
    requires a.top==4, a.stack==6, a.code.len()==0, a.constants.len()==0, a.captured.len()==0, a.children.len()==0,
        a.scope.flags==0, !x.l.hidden, x.cap.len()==0, x.l.up.len()==0, x.l.regs@==seq![0usize,1,2,3,4,5],
        c.3==0, c.0.len()>=6, capture::open_below(c.1,4),
    ensures starts(0,Gen {code:seq![0x00038246u32],..a},x,seq![0x00038246u32,71u32],c),
{
    let code=seq![0x00038246u32,71u32];
    reveal(starts); reveal(wired); reveal(serves); reveal(descriptor_layout);
    reveal(allocation_schedule); reveal(allocation_word);
    assert forall |d:Snapshot| #[trigger] reaches(x.l,code,c,d) && x.l.regs.len()<=d.0.len()
        && 0<=d.3<code.len() implies allocation_word(x,code,d) by {
        assert(tag(71u32)==71 && tag(0x00038246u32)==70) by (compute_only);
    }
}

// This is a countermodel to reusing the successful return/list certificate,
// not a claim that the production emitter emits this invalid substitution.
#[verifier::spinoff_prover]
fn return_certificate_without_call(Ghost(err):Ghost<Value>)
    requires forall |h:Heap| #[trigger] ask(Request::Call(1),seq![Value::Int(7)],h).is_none(),
        world_raises(Request::Call(1),seq![Value::Int(7)],store_heap(caller()))==Some((err,written())),
{
    let f=Expr::Call(Box::new(Expr::Int(7)),Vec::new(),1);
    let ghost call=f;
    let es=vec![Expr::Paren(Box::new(f)), Expr::Int(99)];
    let l=Layout {strings:Vec::new(),descriptors:Vec::new(),bodies:Vec::new(),arity:Vec::new(),budget:Vec::new(),
        hidden:false,fixed:0,args:Vec::new(),n_token:0,regs:vec![0usize,1,2,3,4,5],up:Vec::new(),constants:Vec::new()};
    proof {
        let vals=es@;
        let g=Scope {locals:Seq::empty(),vararg:None,fixed:0,flags:0};
        let a=Gen {code:Seq::empty(),constants:Seq::empty(),captured:Seq::empty(),children:Seq::empty(),
            outer:Set::empty(),index:None,hashed:true,scope:g,top:4,stack:6,exits:Seq::empty(),goto_sites:Seq::empty()};
        let x=Ctx {l,cap:Seq::empty(),child_at:Map::empty(),table_widths:Map::empty()};
        assert(sane(a));
        let s=caller();
        let w=0x00038246u32;
        let b=Gen {code:a.code.push(w),..a};
        only_return_certificates(a,vals,call);
        assert(vals.drop_last() =~= seq![vals[0]]);
        never_returns(call,g,x,s);
        let stamp=Entry::OpenCells(Ghost(Set::empty().insert(0int)));
        assert(s.log =~= Seq::empty().push(stamp).push(Entry::Closers(Ghost(seq![1usize]))));
        capture::open_after(Seq::empty(),stamp);
        capture::open_after(Seq::empty().push(stamp),Entry::Closers(Ghost(seq![1usize])));
        capture::published(capture::open_slots(s.log),s.locals);
        assert(raised(call,g,x,s)==Some((err,reply_store(s,written()))));
        assert(raised(vals[0],g,x,s)==Some((err,reply_store(s,written()))));
        assert(evals(vals.drop_last(),g,x,s).is_none()) by { reveal_with_fuel(evals,2); }
        assert(raised_list(vals.drop_last(),g,x,s,false)==Some((err,reply_store(s,written()))));
        stop_after_raised_prefix(vals,g,x,s,err,reply_store(s,written()));
        assert(raised_list(vals,g,x,s,true).is_some());
        let c:Snapshot=(s.locals+seq![Value::Nil,Value::Nil]+s.outside,s.log,s.id,0);
        let code=seq![w,71u32];
        assert(l.regs@ =~= seq![0usize,1,2,3,4,5]);
        only_return_starts(a,x,c);
        assert(b.code =~= seq![w]);
        assert(starts(a.code.len() as int,b,x,code,c));
        assert(store(a,x,c)==s) by {
            assert(c.0.take(4) =~= s.locals && c.0.skip(6) =~= s.outside);
        }
        assert forall |pc:int| a.code.len()<=pc<b.code.len() implies (tag(#[trigger] b.code[pc])!=68 && tag(b.code[pc])!=69) by {
            assert(pc==a.code.len() && b.code[pc]==w);
        }
        assert(!list_faults(a,b,vals,4,true)) by {
            if list_faults(a,b,vals,4,true) {
                let out=raised_list(vals,g,x,s,true).unwrap();
                assert(faulted(a,b,x,code,c,out,4,0,false));
                let (first,d,top,n,req,args,h)=choose |first:Snapshot,d:Snapshot,top:Option<OpenTop>,n:nat,req:Request,args:Seq<Value>,h:Heap|
                    #![trigger open_run(x.l,first,code,None,n), fault_word(x,code,d,top,b.code.len() as int,req,args,(out.0,h))]
                    reaches(x.l,code,c,first) && open_run(x.l,first,code,None,n)==Some((d,top))
                    && a.code.len()<=d.3<b.code.len() && fault_word(x,code,d,top,b.code.len() as int,req,args,(out.0,h))
                    && reflects(b,x,fault_bank(x.l,d,h),out.1) && heap(x.l,fault_bank(x.l,d,h))==h
                    && frame(x,c,fault_bank(x.l,d,h),4,0,false);
                assert(d.3==0 && code[d.3]==w);
                reveal(math_fault_packet);
                assert(false);
            }
        }
    }
}

} // verus!
