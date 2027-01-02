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
    ensures eval(Expr::Var(name),g,x,s)==read_ref(x,
        field(deref(env,s),text(x.l,vstd::utf8::encode_utf8(name@))).unwrap(),s),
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
