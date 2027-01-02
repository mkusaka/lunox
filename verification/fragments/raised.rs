//! Failure certificates are built at the same splits as the normal lowering proofs.
use super::*;
use super::super::super::super::capture;

#[path = "raised_witnesses.rs"]
mod witnesses;

verus! {

pub(crate) uninterp spec fn world_raises(req:Request,args:Seq<Value>,h:Heap) -> Option<(Value,Heap)>;

pub(crate) closed spec fn raising_reply(req:Request,args:Seq<Value>,h:Heap) -> Option<(Value,Heap)> {
    if ask(req,args,h).is_some() { None }
    else if let Some((err,next))=world_raises(req,args,h) {
        if reply_shape(h,next) { Some((err,next)) } else { None }
    } else { None }
}

closed spec fn raised_request(req:Request,args:Seq<Value>,s:Store) -> Option<(Value,Store)> {
    match raising_reply(req,args,store_heap(s)) {
        Some((err,next))=>Some((err,reply_store(s,next))), None=>None,
    }
}

spec fn call_request(count:int) -> Request {
    if count==0 { Request::CallAll } else { Request::Call(count-1) }
}

// This first group covers a call once its callee and operands are prepared,
// as well as a call in any earlier callee/argument expression.
pub(crate) closed spec fn raised_count(e:Expr,g:Scope,x:Ctx,s:Store,count:int) -> Option<(Value,Store)>
    decreases e, 2int,
{
    match e {
        Expr::Call(..) | Expr::Method(..) => if let Some((args,ready))=call_window(e,g,x,s) {
            raised_request(call_request(count),args,ready)
        } else { raised_window(e,g,x,s) },
        Expr::Paren(inner) => raised_count(*inner,g,x,s,2),
        _=>None,
    }
}

pub(crate) closed spec fn raised_window(e:Expr,g:Scope,x:Ctx,s:Store) -> Option<(Value,Store)>
    decreases e, 1int,
{
    match e {
        Expr::Call(fun,args,_) => match eval(*fun,g,x,s) {
            Some((_,t))=>raised_list(args@,g,x,t,true),
            None=>raised_count(*fun,g,x,s,2),
        },
        Expr::Method(obj,name,args,_) => match eval(*obj,g,x,s) {
            Some((recv,t)) => match field(recv,text(x.l,vstd::utf8::encode_utf8(name@))) {
                Some(r) => match read_ref(x,r,t) {
                    Some((_,u))=>raised_list(args@,g,x,u,true), None=>None,
                },
                None=>None,
            },
            None=>raised_count(*obj,g,x,s,2),
        },
        _=>None,
    }
}

pub(crate) closed spec fn raised_list(es:Seq<Expr>,g:Scope,x:Ctx,s:Store,tail:bool) -> Option<(Value,Store)>
    decreases es, 3int,
{
    if es.len()==0 { None }
    else if let Some((_,t))=evals(es.drop_last(),g,x,s) {
        raised_count(es.last(),g,x,t,if tail && opens(es.last()) {0} else {2})
    } else { raised_list(es.drop_last(),g,x,s,false) }
}

pub(crate) open spec fn raised(e:Expr,g:Scope,x:Ctx,s:Store) -> Option<(Value,Store)> {
    raised_count(e,g,x,s,2)
}

pub(super) proof fn raised_conservative(e:Expr,g:Scope,x:Ctx,s:Store)
    ensures eval(e,g,x,s).is_some() ==> raised(e,g,x,s).is_none(),
        raised(e,g,x,s).is_some() ==> eval(e,g,x,s).is_none(),
    decreases e,
{
    if let Expr::Paren(inner)=e { raised_conservative(*inner,g,x,s); }
}

pub(crate) closed spec fn call_fault_word(x:Ctx,code:Seq<u32>,d:Snapshot,top:Option<OpenTop>,req:Request,args:Seq<Value>,r:(Value,Heap)) -> bool {
    &&& 0<=d.3<code.len() && (tag(code[d.3])==68 || tag(code[d.3])==69)
    &&& req==if tag(code[d.3])==69 {Request::CallAll} else {call_request(c_of(code[d.3]))}
    &&& call_args(x.l,d,code,top)==Some(args)
    &&& raising_reply(req,args,heap(x.l,d))==Some(r)
}

pub(crate) closed spec fn fault_bank(l:Layout,d:Snapshot,h:Heap) -> Snapshot {
    (reply_regs(l,d,h)+h.outside,h.log,h.id,d.3)
}

// Open windows carry the spill from the same prefix, not a guessed top.
pub(crate) closed spec fn faulted(a:Gen,b:Gen,x:Ctx,code:Seq<u32>,c:Snapshot,out:(Value,Store),lo:int,r:int,direct:bool) -> bool {
    exists |first:Snapshot,d:Snapshot,top:Option<OpenTop>,n:nat,req:Request,args:Seq<Value>,h:Heap|
        #![trigger open_run(x.l,first,code,None,n), call_fault_word(x,code,d,top,req,args,(out.0,h))]
        reaches(x.l,code,c,first) && open_run(x.l,first,code,None,n)==Some((d,top))
        && a.code.len()<=d.3<b.code.len() && call_fault_word(x,code,d,top,req,args,(out.0,h))
        && reflects(b,x,fault_bank(x.l,d,h),out.1) && heap(x.l,fault_bank(x.l,d,h))==h
        && frame(x,c,fault_bank(x.l,d,h),lo,r,direct)
}

pub(crate) closed spec fn faulting(a:Gen,b:Gen,m:M,r:int,lo:int,direct:bool) -> bool {
    forall |x:Ctx,code:Seq<u32>,c:Snapshot| #[trigger] starts(a.code.len() as int,b,x,code,c)
        && m(x,store(b,x,c)).is_some() ==> faulted(a,b,x,code,c,m(x,store(b,x,c)).unwrap(),lo,if direct {r} else {0},direct)
}

pub(crate) open spec fn fault_meaning(e:Expr,g:Scope,count:int) -> M {
    |x:Ctx,s:Store| raised_count(e,g,x,s,count)
}

pub(crate) open spec fn faults(a:Gen,b:Gen,e:Expr,r:int,lo:int,direct:bool) -> bool {
    faulting(a,b,fault_meaning(e,a.scope,2),r,lo,direct)
}

pub(crate) open spec fn call_faults(a:Gen,b:Gen,e:Expr,base:int,count:int) -> bool {
    faulting(a,b,fault_meaning(e,a.scope,count),base,base,false)
}

pub(crate) open spec fn window_faults(a:Gen,b:Gen,e:Expr,base:int) -> bool {
    faulting(a,b,|x:Ctx,s:Store| raised_window(e,a.scope,x,s),base,base,false)
}

pub(crate) open spec fn list_faults(a:Gen,b:Gen,es:Seq<Expr>,base:int,tail:bool) -> bool {
    faulting(a,b,|x:Ctx,s:Store| raised_list(es,a.scope,x,s,tail),base,base,false)
}

pub(crate) proof fn no_expression_fault(a:Gen,b:Gen,e:Expr,r:int,lo:int,direct:bool)
    requires !(e is Call || e is Method || e is Paren),
    ensures faults(a,b,e,r,lo,direct),
{}

pub(crate) proof fn no_multiple_fault(a:Gen,b:Gen,e:Expr,base:int,count:int)
    requires e is Vararg,
    ensures call_faults(a,b,e,base,count),
{}

pub(crate) proof fn bare_fault(e:Expr,g:Scope,x:Ctx,s:Store)
    ensures raised(e,g,x,s)==raised(bare(e),g,x,s),
    decreases e,
{
    if let Expr::Paren(inner)=e { bare_fault(*inner,g,x,s); }
}

pub(crate) proof fn no_retained_fault(a:Gen,b:Gen,e:Expr,r:int,lo:int)
    requires !(bare(e) is Call || bare(e) is Method),
    ensures faults(a,b,e,r,lo,false),
{
    assert forall |x:Ctx,code:Seq<u32>,c:Snapshot| #[trigger] starts(a.code.len() as int,b,x,code,c)
        implies raised(e,a.scope,x,store(b,x,c)).is_none() by {
        bare_fault(e,a.scope,x,store(b,x,c));
        not_paren_bare(e);
    }
}

pub(crate) proof fn equivalent_fault(a:Gen,b:Gen,target:Expr,e:Expr,dest:int)
    requires faults(a,b,target,dest,dest,false), !(bare(e) is Call || bare(e) is Method) || target==bare(e),
    ensures faults(a,b,e,dest,dest,false),
{
    assert forall |x:Ctx,code:Seq<u32>,c:Snapshot| #[trigger] starts(a.code.len() as int,b,x,code,c)
        && raised(e,a.scope,x,store(b,x,c)).is_some()
        implies faulted(a,b,x,code,c,raised(e,a.scope,x,store(b,x,c)).unwrap(),dest,0,false) by {
        let s=store(b,x,c);
        bare_fault(e,a.scope,x,s);
        not_paren_bare(e);
        assert(bare(e) is Call || bare(e) is Method);
        assert(raised(e,a.scope,x,s)==fault_meaning(target,a.scope,2)(x,s));
    }
}

pub(crate) proof fn no_list_fault(a:Gen,b:Gen,es:Seq<Expr>,base:int,tail:bool)
    requires es.len()==0,
    ensures list_faults(a,b,es,base,tail),
{}

// Keep the same issuing PC, as distinct from transferring a normal result.
proof fn widen_fault(a:Gen,m:Gen,b:Gen,x:Ctx,code:Seq<u32>,c:Snapshot,out:(Value,Store),lo:int,r:int,direct:bool)
    requires faulted(a,m,x,code,c,out,lo,r,direct), m.code.len()<=b.code.len(), m.top==b.top,
    ensures faulted(a,b,x,code,c,out,lo,r,direct),
{}

proof fn prepend_fault(a:Gen,m:Gen,b:Gen,x:Ctx,code:Seq<u32>,c:Snapshot,d:Snapshot,out:(Value,Store),lo:int,hi:int)
    requires a.code.len()<=m.code.len(), reaches(x.l,code,c,d), frame(x,c,d,lo,0,false), lo<=hi,
        faulted(m,b,x,code,d,out,hi,0,false),
    ensures faulted(a,b,x,code,c,out,lo,0,false),
{
    let (first,f,top,n,req,args,h)=choose |first:Snapshot,f:Snapshot,top:Option<OpenTop>,n:nat,req:Request,args:Seq<Value>,h:Heap|
        #![trigger open_run(x.l,first,code,None,n), call_fault_word(x,code,f,top,req,args,(out.0,h))]
        reaches(x.l,code,d,first) && open_run(x.l,first,code,None,n)==Some((f,top))
        && m.code.len()<=f.3<b.code.len() && call_fault_word(x,code,f,top,req,args,(out.0,h))
        && reflects(b,x,fault_bank(x.l,f,h),out.1) && heap(x.l,fault_bank(x.l,f,h))==h
        && frame(x,d,fault_bank(x.l,f,h),hi,0,false);
    join(x.l,code,c,d,first);
    compose_frame(x,c,d,fault_bank(x.l,f,h),lo,hi,lo);
}

// The shared sequential proof is parameterized by the normal prefix and
// by the actual split supplied by the emitter.
#[verifier::spinoff_prover]
proof fn sequence_fault(a:Gen,m:Gen,b:Gen,normal:ValuesMeaning,base:int,hi:int,first:M,second:M,out:M)
    requires grows(a,m), grows(m,b), a.top<=base<=hi,
        closed_values(a.code.len() as int,m,normal,base), faulting(a,m,first,0,base,false), faulting(m,b,second,0,hi,false),
        forall |x:Ctx,s:Store| #[trigger] out(x,s)==match normal(x,s) {
            Some((_,t))=>second(x,t), None=>first(x,s),
        },
    ensures faulting(a,b,out,0,base,false),
{
    let start=a.code.len() as int;
    assert forall |x:Ctx,code:Seq<u32>,c:Snapshot| #[trigger] starts(start,b,x,code,c)
        && out(x,store(b,x,c)).is_some() implies faulted(a,b,x,code,c,out(x,store(b,x,c)).unwrap(),base,0,false) by {
        earlier(start,m,b,x,code,c);
        let s=store(b,x,c);
        if let Some((vs,t))=normal(x,s) {
            let d=choose |d:Snapshot| #[trigger] holds(x,code,c,d,vs,base,m.code.len() as int) && reflects(m,x,d,t);
            onward(start,m,b,x,code,c,d,base);
            assert(store(b,x,d)==t);
            prepend_fault(a,m,b,x,code,c,d,out(x,s).unwrap(),base,hi);
        } else { widen_fault(a,m,b,x,code,c,out(x,s).unwrap(),base,0,false); }
    }
}

proof fn computed_as_values(a:Gen,b:Gen,left:Seq<Expr>,base:int)
    requires computed(a,b,left,base),
    ensures closed_values(a.code.len() as int,b,|x:Ctx,s:Store| evals(left,a.scope,x,s),base),
{}

pub(crate) proof fn list_fault_next(a:Gen,m:Gen,b:Gen,es:Seq<Expr>,i:int,base:int,count:int,tail:bool)
    requires 0<=i<es.len(), grows(a,m), grows(m,b), a.top<=base,
        computed(a,m,es.take(i),base), list_faults(a,m,es.take(i),base,false),
        call_faults(m,b,es[i],base+i,count), count==if tail && opens(es[i]) {0int} else {2int},
    ensures list_faults(a,b,es.take(i+1),base,tail),
{
    let prefix=es.take(i);
    let all=es.take(i+1);
    assert(all.drop_last() =~= prefix && all.last()==es[i]);
    computed_as_values(a,m,prefix,base);
    sequence_fault(a,m,b,|x:Ctx,s:Store| evals(prefix,a.scope,x,s),base,base+i,
        |x:Ctx,s:Store| raised_list(prefix,a.scope,x,s,false),
        |x:Ctx,s:Store| raised_count(es[i],m.scope,x,s,count),
        |x:Ctx,s:Store| raised_list(all,a.scope,x,s,tail));
}

pub(crate) proof fn rebase_fault(a:Gen,m:Gen,b:Gen,f:M,r:int,lo:int,direct:bool)
    requires grows(a,m), a.code==m.code, grows(m,b), faulting(m,b,f,r,lo,direct),
    ensures faulting(a,b,f,r,lo,direct),
{}

pub(crate) proof fn paren_fault(a:Gen,m:Gen,b:Gen,e:Expr,dest:int)
    requires e is Paren, grows(a,m), a.code==m.code, grows(m,b), faults(m,b,*e->Paren_0,dest,dest,false),
    ensures faults(a,b,e,dest,dest,false),
{
    rebase_fault(a,m,b,fault_meaning(*e->Paren_0,m.scope,2),dest,dest,false);
}

pub(crate) proof fn call_window_fault(a:Gen,m:Gen,b:Gen,e:Expr,base:int)
    requires grows(a,m), grows(m,b), a.top<=base,
        if e is Call {
            computed(a,m,seq![*e->Call_0],base) && faults(a,m,*e->Call_0,base,base,false)
                && list_faults(m,b,e->Call_1@,base+1,true)
        } else { e is Method && looked_up(a,m,*e->Method_0,e->Method_1@,base)
            && faults(a,m,*e->Method_0,base,base,false) && list_faults(m,b,e->Method_2@,base+2,true) },
    ensures window_faults(a,b,e,base),
{
    if e is Call {
        let fun=*e->Call_0;
        let args=e->Call_1@;
        let first=|x:Ctx,s:Store| raised(fun,a.scope,x,s);
        let second=|x:Ctx,s:Store| raised_list(args,m.scope,x,s,true);
        let out=|x:Ctx,s:Store| raised_window(e,a.scope,x,s);
        assert forall |x:Ctx,s:Store| #[trigger] out(x,s)==match evals(seq![fun],a.scope,x,s) {
            Some((_,t))=>second(x,t), None=>first(x,s),
        } by {
            assert(seq![fun].drop_last() =~= Seq::<Expr>::empty());
            reveal_with_fuel(evals,2);
        }
        computed_as_values(a,m,seq![fun],base);
        sequence_fault(a,m,b,|x:Ctx,s:Store| evals(seq![fun],a.scope,x,s),base,base+1,first,second,out);
    } else {
        let obj=*e->Method_0;
        let name=e->Method_1@;
        let args=e->Method_2@;
        let normal=|x:Ctx,s:Store| method_values(obj,name,Seq::empty(),a.scope,x,s);
        let first=fault_meaning(obj,a.scope,2);
        let second=|x:Ctx,s:Store| raised_list(args,m.scope,x,s,true);
        let out=|x:Ctx,s:Store| raised_window(e,a.scope,x,s);
        assert(closed_values(a.code.len() as int,m,normal,base));
        assert forall |x:Ctx,s:Store| #[trigger] out(x,s)==match normal(x,s) {
            Some((_,t))=>second(x,t), None=>first(x,s),
        } by {
            reveal_with_fuel(evals,1);
            if eval(obj,a.scope,x,s).is_some() { raised_conservative(obj,a.scope,x,s); }
        }
        sequence_fault(a,m,b,normal,base,base+2,first,second,out);
    }
}

pub(crate) proof fn method_receiver_fault(a:Gen,m:Gen,b:Gen,obj:Expr,r:int,base:int)
    requires grows(a,m), grows(m,b), faults(a,m,obj,r,base,false),
    ensures faults(a,b,obj,base,base,false),
{
    let start=a.code.len() as int;
    assert forall |x:Ctx,code:Seq<u32>,c:Snapshot| #[trigger] starts(start,b,x,code,c)
        && raised(obj,a.scope,x,store(b,x,c)).is_some()
        implies faulted(a,b,x,code,c,raised(obj,a.scope,x,store(b,x,c)).unwrap(),base,0,false) by {
        earlier(start,m,b,x,code,c);
        widen_fault(a,m,b,x,code,c,raised(obj,a.scope,x,store(b,x,c)).unwrap(),base,0,false);
    }
}

#[verifier::spinoff_prover]
proof fn publish_fault(g:Gen,x:Ctx,d:Snapshot,s:Store,h:Heap)
    requires reflects(g,x,d,s), reply_shape(store_heap(s),h),
    ensures reflects(g,x,fault_bank(x.l,d,h),reply_store(s,h)), heap(x.l,fault_bank(x.l,d,h))==h,
        frame(x,d,fault_bank(x.l,d,h),x.l.regs.len() as int,0,false),
{
    let n=x.l.regs.len() as int;
    let regs=reply_regs(x.l,d,h);
    capture::refresh_length(d.0.take(n),h.open);
    let p=place_reply(x.l,d,n,0,n,Seq::empty(),h);
    assert(p.0 =~= regs+h.outside);
    place_reply_current(g,x,d,s,n,0,n,Seq::empty(),h);
    assert(fault_bank(x.l,d,h)==(p.0,p.1,p.2,d.3));
}

#[verifier::spinoff_prover]
proof fn call_leaf_fault(a:Gen,m:Gen,b:Gen,e:Expr,base:int,argc:int,count:int,tail:bool,x:Ctx,code:Seq<u32>,c:Snapshot,
    t:Store,args:Seq<Value>,err:Value,h:Heap)
    requires grows(a,m), operands(a,m,e,base,argc), a.top<=base,
        appended_word(m,b,if tail {69} else {68},base,argc,count,tail),
        starts(a.code.len() as int,b,x,code,c), call_window(e,a.scope,x,store(b,x,c))==Some((args,t)),
        raising_reply(call_request(if tail {0} else {count}),args,store_heap(t))==Some((err,h)),
    ensures faulted(a,b,x,code,c,(err,reply_store(t,h)),base,0,false),
{
    earlier(a.code.len() as int,m,b,x,code,c);
    let (first,d,top,n)=prepare_input(a,m,e,base,argc,x,code,c);
    assert(a.code.len()<=d.3<b.code.len()) by { reveal(appended_word); reveal(emitted); reveal(pushed); }
    assert(code[d.3]==b.code.last() && call_args(x.l,d,code,top)==Some(args));
    reflected_heap(m,x,d,t);
    assert(call_fault_word(x,code,d,top,call_request(if tail {0} else {count}),args,(err,h)));
    assert(reflects(b,x,d,t));
    publish_fault(b,x,d,t,h);
    compose_frame(x,c,d,fault_bank(x.l,d,h),base,x.l.regs.len() as int,base);
    let req=call_request(if tail {0} else {count});
    let out=(err,reply_store(t,h));
    assert(call_fault_word(x,code,d,top,req,args,(out.0,h)));
    assert(reaches(x.l,code,c,first) && open_run(x.l,first,code,None,n)==Some((d,top)));
    assert(reflects(b,x,fault_bank(x.l,d,h),out.1) && heap(x.l,fault_bank(x.l,d,h))==h);
    assert(frame(x,c,fault_bank(x.l,d,h),base,0,false));
    assert(faulted(a,b,x,code,c,out,base,0,false));
}

#[verifier::spinoff_prover]
pub(crate) proof fn emitted_call_fault(a:Gen,m:Gen,b:Gen,e:Expr,base:int,argc:int,count:int,tail:bool)
    requires grows(a,m), operands(a,m,e,base,argc), a.top<=base,
        appended_word(m,b,if tail {69} else {68},base,argc,count,tail), window_faults(a,m,e,base),
    ensures call_faults(a,b,e,base,if tail {0} else {count}),
{
    let start=a.code.len() as int;
    let mode=if tail {0} else {count};
    assert forall |x:Ctx,code:Seq<u32>,c:Snapshot| #[trigger] starts(start,b,x,code,c)
        && raised_count(e,a.scope,x,store(b,x,c),mode).is_some()
        implies faulted(a,b,x,code,c,raised_count(e,a.scope,x,store(b,x,c),mode).unwrap(),base,base,false) by {
        earlier(start,m,b,x,code,c);
        let s=store(b,x,c);
        let out=raised_count(e,a.scope,x,s,mode).unwrap();
        if let Some((args,t))=call_window(e,a.scope,x,s) {
            assert(e is Call || e is Method);
            let (err,h)=raising_reply(call_request(mode),args,store_heap(t)).unwrap();
            call_leaf_fault(a,m,b,e,base,argc,count,tail,x,code,c,t,args,err,h);
        } else { widen_fault(a,m,b,x,code,c,out,base,0,false); }
        assert(faulted(a,b,x,code,c,out,base,0,false));
    }
}

pub(crate) proof fn list_fault_suffix(a:Gen,m:Gen,b:Gen,es:Seq<Expr>,base:int,tail:bool)
    requires grows(a,m), grows(m,b), list_faults(a,m,es,base,tail),
    ensures list_faults(a,b,es,base,tail),
{
    let start=a.code.len() as int;
    assert forall |x:Ctx,code:Seq<u32>,c:Snapshot| #[trigger] starts(start,b,x,code,c)
        && raised_list(es,a.scope,x,store(b,x,c),tail).is_some()
        implies faulted(a,b,x,code,c,raised_list(es,a.scope,x,store(b,x,c),tail).unwrap(),base,0,false) by {
        earlier(start,m,b,x,code,c);
        widen_fault(a,m,b,x,code,c,raised_list(es,a.scope,x,store(b,x,c),tail).unwrap(),base,0,false);
    }
}

pub(crate) proof fn tail_return_fault(a:Gen,m:Gen,b:Gen,es:Seq<Expr>)
    requires es.len()==1, opens(es[0]), grows(a,m), grows(m,b), call_faults(a,m,es[0],a.top,0),
    ensures list_faults(a,b,es,a.top,true),
{
    let start=a.code.len() as int;
    assert(es.drop_last() =~= Seq::<Expr>::empty() && es.last()==es[0]);
    assert forall |x:Ctx,code:Seq<u32>,c:Snapshot| #[trigger] starts(start,b,x,code,c)
        && raised_list(es,a.scope,x,store(b,x,c),true).is_some()
        implies faulted(a,b,x,code,c,raised_list(es,a.scope,x,store(b,x,c),true).unwrap(),a.top,0,false) by {
        earlier(start,m,b,x,code,c);
        widen_fault(a,m,b,x,code,c,raised_list(es,a.scope,x,store(b,x,c),true).unwrap(),a.top,0,false);
    }
}

pub(crate) proof fn local_return_no_fault(a:Gen,b:Gen,es:Seq<Expr>)
    requires es.len()==1, bare(es[0]) is Var,
    ensures list_faults(a,b,es,a.top,true),
{
    assert(es.drop_last() =~= Seq::<Expr>::empty() && es.last()==es[0]);
    assert(!opens(es[0])) by { reveal_with_fuel(bare,1); }
    assert forall |x:Ctx,code:Seq<u32>,c:Snapshot| #[trigger] starts(a.code.len() as int,b,x,code,c) implies
        raised_list(es,a.scope,x,store(b,x,c),true).is_none() by {
        bare_fault(es[0],a.scope,x,store(b,x,c));
    }
}

pub(crate) proof fn close_list_fault(a:Gen,b:Gen,es:Seq<Expr>,base:int)
    requires !tail_open(es), list_faults(a,b,es,base,false),
    ensures list_faults(a,b,es,base,true),
{}

pub(crate) open spec fn statement_faults(a:Gen,b:Gen,st:Stmt) -> bool {
    match st {
        Stmt::Return(es)=>list_faults(a,b,es@,a.top,true),
        Stmt::Call(e)=>call_faults(a,b,e,a.top,1),
        _=>true,
    }
}

pub(crate) closed spec fn raised_step(st:Stmt,g:Scope,x:Ctx,s:Store) -> Step {
    let out=match st {
        Stmt::Return(es)=>raised_list(es@,g,x,s,true),
        Stmt::Call(e)=>raised_count(e,g,x,s,1),
        _=>None,
    };
    match out { Some((err,t))=>Some((g,Outcome::Raised(err),t)), None=>None }
}

// New expression faults still have live registrations. The Raised in the
// existing closer path has already drained them and must not do this again.
pub(crate) closed spec fn unwind_raised(s:Store,err:Value) -> Run {
    match drain_scope(0,s.locals,store_heap(s),Some(err)) {
        Some((Some(final_err),h))=>Some((Outcome::Raised(final_err),clip(reply_store(s,h),0))),
        _=>None,
    }
}

spec fn unwind_word(x:Ctx,p:Snapshot,err:Value) -> Option<Snapshot> {
    match drain_scope(0,p.0.take(x.l.regs.len() as int),heap(x.l,p),Some(err)) {
        Some((Some(_),h))=>Some((reply_regs(x.l,p,h)+h.outside,h.log,h.id,-1int)),
        _=>None,
    }
}

proof fn unwind_raised_agrees(g:Gen,x:Ctx,p:Snapshot,t:Store,err:Value,exit:Value,u:Store)
    requires reflects(g,x,p,t), unwind_raised(t,err)==Some((Outcome::Raised(exit),u)),
    ensures unwind_word(x,p,err).is_some(), unwind_word(x,p,err).unwrap().3 == -1,
        heap(x.l,unwind_word(x,p,err).unwrap())==store_heap(u),
        u.log.len()>0 && u.log.last()==Entry::CloseError(exit),
{
    let n=x.l.regs.len() as int;
    let regs=p.0.take(n);
    let h=store_heap(t);
    let (_,left)=drain_scope(0,t.locals,h,Some(err)).unwrap();
    reflected_heap(g,x,p,t);
    assert(regs.take(t.locals.len() as int) =~= t.locals);
    capture::published(capture::open_slots(t.log),t.locals);
    drain_prefix(0,regs,t.locals,h,Some(err),(Some(exit),left));
    assert(capture::open_slots(left.log) =~= Set::empty());
    let f=unwind_word(x,p,err).unwrap();
    capture::refresh_length(regs,left.open);
    assert(f.0.skip(n) =~= left.outside);
    capture::published(Set::empty(),f.0);
    capture::published(Set::empty(),u.locals);
    assert(heap(x.l,f).open =~= left.open);
    assert(store_heap(u).open =~= left.open);
}

#[verifier::spinoff_prover]
proof fn fault_unwinds(a:Gen,b:Gen,x:Ctx,code:Seq<u32>,c:Snapshot,err:Value,t:Store,lo:int,exit:Value,u:Store)
    -> (f:Snapshot)
    requires faulted(a,b,x,code,c,(err,t),lo,0,false), unwind_raised(t,err)==Some((Outcome::Raised(exit),u)),
    ensures f.3 == -1 && heap(x.l,f)==store_heap(u), f.1.last()==Entry::CloseError(exit),
        forall |n:nat| n>0 ==> #[trigger] world_trace(x.l,f,code,n).is_none(),
{
    let (d,h)=choose |d:Snapshot,h:Heap| reflects(b,x,fault_bank(x.l,d,h),t)
        && heap(x.l,fault_bank(x.l,d,h))==h;
    let p=fault_bank(x.l,d,h);
    unwind_raised_agrees(b,x,p,t,err,exit,u);
    let f=unwind_word(x,p,err).unwrap();
    assert forall |n:nat| n>0 implies #[trigger] world_trace(x.l,f,code,n).is_none() by {
        if world_trace(x.l,f,code,n).is_some() { world_threading::trace_entry_size(x.l,code,f,n); }
    }
    f
}

} // verus!
