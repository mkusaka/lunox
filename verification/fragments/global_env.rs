//! An answered read of a free name uses the lexical environment as receiver.
use super::*;

verus! {
proof fn free_env_binding(name:String,g:Scope,x:Ctx,s:Store,env:Ref)
    requires lookup(g.locals,name@,g.locals.len()).is_none(),find(x.cap,name@).is_none(),
        binding("_ENV"@,g.locals,x,s)==Some(env),
    ensures variable(name@,g.locals,x,s)==field(deref(env,s),text(x.l,vstd::utf8::encode_utf8(name@))),
{
    reveal(variable);
    reveal(binding);
    reveal(field);
    assert(binding(name@,g.locals,x,s).is_none());
}

proof fn source_global(name:String,g:Scope,x:Ctx,s:Store,env:Ref)
    requires lookup(g.locals,name@,g.locals.len()).is_none(),find(x.cap,name@).is_none(),
        binding("_ENV"@,g.locals,x,s)==Some(env),
    ensures ({
        let r=field(deref(env,s),text(x.l,vstd::utf8::encode_utf8(name@))).unwrap();
        &&& place_of(Expr::Var(name),g,x,s)==Some((r,s))
        &&& eval(Expr::Var(name),g,x,s)==read_ref(x,r,s)
    }),
{
    reveal_with_fuel(eval,3);
    reveal_with_fuel(place_of,3);
    reveal(field);
    free_env_binding(name,g,x,s,env);
    let r=field(deref(env,s),text(x.l,vstd::utf8::encode_utf8(name@))).unwrap();
    assert(place_of(Expr::Var(name),g,x,s)==Some((r,s)));
}

proof fn word_global(a:Gen,b:Gen,name:String,dest:int,x:Ctx,code:Seq<u32>,c:Snapshot)
    requires expression_emitted(a,b,Expr::Var(name),dest), a.top<=dest,
        starts(a.code.len() as int,b,x,code,c), eval(Expr::Var(name),a.scope,x,store(b,x,c)).is_some(),
    ensures exists |d:Snapshot| #[trigger] lands(b,x,code,c,
        eval(Expr::Var(name),a.scope,x,store(b,x,c)).unwrap(),d,dest,dest,false),
{
    let e=Expr::Var(name);
    reveal(expression_emitted);
    reveal(emits);
    reveal(meaning);
    let d=run(a.code.len() as int,b,meaning(e,a.scope),dest,dest,false,x,code,c);
    assert(lands(b,x,code,c,eval(e,a.scope,x,store(b,x,c)).unwrap(),d,dest,dest,false));
}

proof fn global_env_read(a:Gen,b:Gen,name:String,dest:int,x:Ctx,code:Seq<u32>,c:Snapshot,env:Ref,out:(Value,Store))
    requires expression_emitted(a,b,Expr::Var(name),dest), a.top<=dest,
        starts(a.code.len() as int,b,x,code,c), lookup(a.scope.locals,name@,a.scope.locals.len()).is_none(),
        find(x.cap,name@).is_none(), binding("_ENV"@,a.scope.locals,x,store(b,x,c))==Some(env),
        read_ref(x,field(deref(env,store(b,x,c)),text(x.l,vstd::utf8::encode_utf8(name@))).unwrap(),store(b,x,c))==Some(out),
    ensures eval(Expr::Var(name),a.scope,x,store(b,x,c))==Some(out),
        exists |d:Snapshot| #[trigger] lands(b,x,code,c,out,d,dest,dest,false),
{
    source_global(name,a.scope,x,store(b,x,c),env);
    word_global(a,b,name,dest,x,code,c);
}

// The lexical receiver is taken before the reply. Its result is adjusted
// to one value after refreshing every open current-frame cell.
proof fn global_env_current_frame(a:Gen,b:Gen,name:String,dest:int,x:Ctx,code:Seq<u32>,c:Snapshot,env:Ref,
    values:Seq<Value>,h:Heap)
    requires expression_emitted(a,b,Expr::Var(name),dest), a.top<=dest,
        starts(a.code.len() as int,b,x,code,c), lookup(a.scope.locals,name@,a.scope.locals.len()).is_none(),
        find(x.cap,name@).is_none(), binding("_ENV"@,a.scope.locals,x,store(b,x,c))==Some(env),
        ({let s=store(b,x,c); let t=deref(env,s); let k=text(x.l,vstd::utf8::encode_utf8(name@));
            &&& (t is Table ==> needs_field(Request::Index,Address {table:t->Table_0,key:k},store_heap(s)))
            &&& ask(Request::Index,seq![t,k],store_heap(s))==Some((values,h))
        }),
    ensures ({let s=store(b,x,c); let out=(first_result(values),reply_store(s,h));
        &&& eval(Expr::Var(name),a.scope,x,s)==Some(out)
        &&& exists |d:Snapshot| #[trigger] lands(b,x,code,c,out,d,dest,dest,false)
            && d.0.take(b.top)==out.1.locals && d.0.skip(x.l.regs.len() as int)==h.outside
            && d.1==h.log && d.2==h.id
            && forall |i:int| 0<=i<b.top && h.open.dom().contains(i) ==> #[trigger] d.0[i]==h.open[i]
    }),
{
    let s=store(b,x,c);
    let out=(first_result(values),reply_store(s,h));
    reveal(field); reveal(read_ref); reveal(request_value); reveal(value_reply);
    global_env_read(a,b,name,dest,x,code,c,env,out);
    let d=choose |d:Snapshot| #[trigger] lands(b,x,code,c,out,d,dest,dest,false);
    reveal(lands); reveal(reflects); reveal(store);
    assert forall |i:int| 0<=i<b.top && h.open.dom().contains(i) implies #[trigger] d.0[i]==h.open[i] by {
        assert(d.0.take(b.top)[i]==d.0[i]);
        reply_local(s,h,i);
    }
}

// A rejecting handler has the same lexical receiver and publishes the
// same captured-cell writes as an answered handler, before unwinding.
proof fn global_env_raises(a:Gen,b:Gen,name:String,dest:int,x:Ctx,code:Seq<u32>,c:Snapshot,env:Ref,err:Value,h:Heap)
    requires statement::raised::faults(a,b,Expr::Var(name),dest,dest,false), a.top<=dest,
        starts(a.code.len() as int,b,x,code,c), lookup(a.scope.locals,name@,a.scope.locals.len()).is_none(),
        find(x.cap,name@).is_none(), binding("_ENV"@,a.scope.locals,x,store(b,x,c))==Some(env),
        ({let s=store(b,x,c); let t=deref(env,s); let k=text(x.l,vstd::utf8::encode_utf8(name@));
            &&& (t is Table ==> needs_field(Request::Index,Address {table:t->Table_0,key:k},store_heap(s)))
            &&& statement::raised::raising_reply(Request::Index,seq![t,k],store_heap(s))==Some((err,h))
        }),
    ensures ({let out=(err,reply_store(store(b,x,c),h));
        &&& statement::raised::raised(Expr::Var(name),a.scope,x,store(b,x,c))==Some(out)
        &&& statement::raised::faulted(a,b,x,code,c,out,dest,0,false)
    }),
{
    let s=store(b,x,c);
    let t=deref(env,s);
    let k=text(x.l,vstd::utf8::encode_utf8(name@));
    let r=field(t,k).unwrap();
    source_global(name,a.scope,x,s,env);
    reveal(field); reveal(receiver); reveal(ref_key);
    assert(receiver(r)==t && ref_key(r)==k);
    statement::raised::variable_reply_raises(Expr::Var(name),a.scope,x,s,r,err,h);
    statement::raised::reached_expression_fault(a,b,Expr::Var(name),dest,dest,x,code,c,(err,reply_store(s,h)));
}

// A handler may write an open current-frame slot before returning the lookup value.
proof fn global_env_attached(a:Gen,b:Gen,name:String,dest:int,x:Ctx,code:Seq<u32>,c:Snapshot,env:Ref,
    slot:int,value:Value,edited:Value,h:Heap)
    requires expression_emitted(a,b,Expr::Var(name),dest), a.top<=dest,
        starts(a.code.len() as int,b,x,code,c), lookup(a.scope.locals,name@,a.scope.locals.len()).is_none(),
        find(x.cap,name@).is_none(), binding("_ENV"@,a.scope.locals,x,store(b,x,c))==Some(env),
        ({let s=store(b,x,c); let t=deref(env,s); let k=text(x.l,vstd::utf8::encode_utf8(name@));
            &&& (t is Table ==> needs_field(Request::Index,Address {table:t->Table_0,key:k},store_heap(s)))
            &&& ask(Request::Index,seq![t,k],store_heap(s))==Some((seq![value],h))
            &&& 0<=slot<s.locals.len() && store_heap(s).open.dom().contains(slot)
        }), h.open.dom().contains(slot), h.open[slot]==edited,
    ensures exists |d:Snapshot| #[trigger] lands(b,x,code,c,
        (value,reply_store(store(b,x,c),h)),d,dest,dest,false) && d.0[slot]==edited,
{
    let s=store(b,x,c);
    let out=(value,reply_store(s,h));
    let t=deref(env,s);
    let k=text(x.l,vstd::utf8::encode_utf8(name@));
    reveal(read_ref); reveal(request_value); reveal(value_reply); reveal(field); reveal(first_result);
    global_env_read(a,b,name,dest,x,code,c,env,out);
    let d=choose |d:Snapshot| #[trigger] lands(b,x,code,c,out,d,dest,dest,false);
    reply_local(s,h,slot);
    reveal(lands); reveal(reflects); reveal(store);
    assert(d.0[slot]==out.1.locals[slot]);
}

proof fn userdata_environment(name:String,g:Scope,x:Ctx,s:Store,env:Ref,id:usize,out:(Value,Store))
    requires lookup(g.locals,name@,g.locals.len()).is_none(),find(x.cap,name@).is_none(),
        binding("_ENV"@,g.locals,x,s)==Some(env), deref(env,s)==Value::Userdata(id),
        request_value(x,Request::Index,seq![Value::Userdata(id),text(x.l,vstd::utf8::encode_utf8(name@))],s)==Some(out),
    ensures eval(Expr::Var(name),g,x,s)==Some(out),
{
    source_global(name,g,x,s,env);
    reveal(field);
    reveal(read_ref);
}

proof fn proxy_environment(name:String,g:Scope,x:Ctx,s:Store,env:Ref,id:usize,out:(Value,Store))
    requires lookup(g.locals,name@,g.locals.len()).is_none(),find(x.cap,name@).is_none(),
        binding("_ENV"@,g.locals,x,s)==Some(env), deref(env,s)==Value::Table(id),
        needs_field(Request::Index,Address {table:id,key:text(x.l,vstd::utf8::encode_utf8(name@))},store_heap(s)),
        request_value(x,Request::Index,seq![Value::Table(id),text(x.l,vstd::utf8::encode_utf8(name@))],s)==Some(out),
    ensures eval(Expr::Var(name),g,x,s)==Some(out),
{
    source_global(name,g,x,s,env);
    reveal(field);
    reveal(read_ref);
}
}
