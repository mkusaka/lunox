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

pub(crate) open spec fn vararg_count_message(l:Layout) -> Value {
    text(l,vstd::utf8::encode_utf8("vararg table has no proper 'n'"@))
}

closed spec fn invalid_packed_count(l:Layout,log:Seq<Entry>,table:Value) -> bool {
    table is Table && super::super::super::variadic::packed(&l,log,table).is_none()
}

// A malformed raw n is an intrinsic validation fault, not a reply.
// A non-table receiver and an open window's resource limit are distinct.
closed spec fn raised_vararg(g:Scope,l:Layout,s:Store) -> Option<(Value,Store)> {
    if g.flags==2 && !l.hidden && 0<=g.fixed==l.fixed<l.regs.len() && g.fixed<s.locals.len()
        && invalid_packed_count(l,s.log,s.locals[g.fixed]) { Some((vararg_count_message(l),s)) }
    else { None }
}

// Include faults in an earlier callee/argument expression, not just the
// call after its operands are prepared.
pub(crate) closed spec fn raised_count(e:Expr,g:Scope,x:Ctx,s:Store,count:int) -> Option<(Value,Store)>
    decreases e, 2int,
{
    match e {
        Expr::Call(..) | Expr::Method(..) => if let Some((args,ready))=call_window(e,g,x,s) {
            raised_request(call_request(count),args,ready)
        } else { raised_window(e,g,x,s) },
        Expr::Paren(inner) => raised_count(*inner,g,x,s,2),
        Expr::Vararg => raised_vararg(g,x.l,s),
        Expr::Var(..) => load_reply_fault(e,g,x,s),
        Expr::Index(table,key) if hidden(*table,g) => if hidden_args(g,x.l) { raised_count(*key,g,x,s,2) } else { None },
        Expr::Index(..) => if place_of(e,g,x,s).is_some() { load_reply_fault(e,g,x,s) } else { raised_target(e,g,x,s) },
        _=>None,
    }
}

pub(crate) closed spec fn raised_target(e:Expr,g:Scope,x:Ctx,s:Store) -> Option<(Value,Store)>
    decreases e, 1int,
{
    match e {
        Expr::Index(table,key) if !hidden(*table,g) => if let Some(id)=captured_receiver(*table,g,x) {
            if 0<=id<x.l.up.len() { raised_count(*key,g,x,s,2) } else { None }
        } else {
            match eval(*table,g,x,s) {
                Some((_,t))=>raised_count(*key,g,x,t,2), None=>raised_count(*table,g,x,s,2),
            }
        },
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
                    Some((_,u))=>raised_list(args@,g,x,u,true), None=>raised_read(r,t),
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
    if e is Vararg {
        reveal(extra_values); reveal(hidden_args); reveal_with_fuel(eval,1);
    }
    if let Expr::Index(table,key)=e {
        if hidden(*table,g) { raised_conservative(*key,g,x,s); }
    }
    if (e is Var || e is Index && !hidden(*e->Index_0,g)) && load_reply_fault(e,g,x,s).is_some() {
        raised_read_conservative(x,place_of(e,g,x,s).unwrap().0,place_of(e,g,x,s).unwrap().1);
    }
}

pub(crate) closed spec fn raised_read(r:Ref,s:Store) -> Option<(Value,Store)> {
    if r is Index || (r is Field && needs_field(Request::Index,r->Field_0,store_heap(s))) {
        raised_request(Request::Index,seq![receiver(r),ref_key(r)],s)
    } else { None }
}

pub(crate) closed spec fn load_reply_fault(e:Expr,g:Scope,x:Ctx,s:Store) -> Option<(Value,Store)> {
    match place_of(e,g,x,s) { Some((r,t))=>raised_read(r,t), None=>None }
}

pub(crate) proof fn variable_reply_raises(e:Expr,g:Scope,x:Ctx,s:Store,r:Ref,err:Value,h:Heap)
    requires e is Var, place_of(e,g,x,s)==Some((r,s)),
        r is Index || (r is Field && needs_field(Request::Index,r->Field_0,store_heap(s))),
        raising_reply(Request::Index,seq![receiver(r),ref_key(r)],store_heap(s))==Some((err,h)),
    ensures raised(e,g,x,s)==Some((err,reply_store(s,h))),
{}

proof fn local_var_no_fault(e:Expr,g:Scope,x:Ctx,s:Store)
    requires e is Var, slot(e->Var_0@,g).is_some(),
    ensures load_reply_fault(e,g,x,s).is_none(),
{}

proof fn raised_read_conservative(x:Ctx,r:Ref,s:Store)
    ensures raised_read(r,s).is_some() ==> read_ref(x,r,s).is_none(),
{
    reveal(request_value);
}

pub(crate) closed spec fn index_fault_word(x:Ctx,code:Seq<u32>,d:Snapshot,req:Request,args:Seq<Value>,r:(Value,Heap)) -> bool {
    &&& 0<=d.3<code.len() && x.l.regs.len()<=d.0.len()
    &&& req==Request::Index
    &&& ({
        let w=code[d.3];
        &&& (11<=tag(w)<=14 || tag(w)==20)
        &&& needs_index_reply(x.l,d,w)
        &&& match bind::decode_spec(w) {
            bind::Action::Load(a,base,key,copy)=> lindex_within(x.l,a as int)
                && (!copy || lindex_within(x.l,a as int+1))
                && bind::readable(&x.l,d.0,base) && bind::readable(&x.l,d.0,key)
                && args==seq![bind::read(&x.l,d.0,base),bind::read(&x.l,d.0,key)],
            _=>false,
        }
    })
    &&& raising_reply(req,args,heap(x.l,d))==Some(r)
}

pub(crate) closed spec fn vararg_count_fault_word(x:Ctx,code:Seq<u32>,d:Snapshot,r:(Value,Heap)) -> bool {
    let l=x.l;
    let w=code[d.3];
    &&& 0<d.3<code.len() && tag(code[0])==83 && tag(w)==80 && w&32768u32!=0
    &&& !l.hidden && 0<=b_of(w)==l.fixed<l.regs.len()<=d.0.len()
    &&& a_of(w)<l.regs.len() && (c_of(w)>0 ==> a_of(w)+c_of(w)-1<=l.regs.len())
    &&& invalid_packed_count(l,d.1,d.0[b_of(w)])
    &&& r==(vararg_count_message(l),heap(l,d))
}

pub(crate) closed spec fn fault_word(x:Ctx,code:Seq<u32>,d:Snapshot,top:Option<OpenTop>,req:Request,args:Seq<Value>,r:(Value,Heap)) -> bool {
    call_fault_word(x,code,d,top,req,args,r) || (top.is_none() && (index_fault_word(x,code,d,req,args,r)
        || (req is VarargCount && args.len()==0 && vararg_count_fault_word(x,code,d,r))))
}

pub(in crate::bindings::interleave::expression) proof fn invalid_named_count_raises(g:Scope,x:Ctx,s:Store,count:int)
    requires g.flags==2, !x.l.hidden, 0<=g.fixed==x.l.fixed<x.l.regs.len(), g.fixed<s.locals.len(),
        s.locals[g.fixed] is Table, extra_values(g,x.l,s).is_none(),
    ensures raised_count(Expr::Vararg,g,x,s,count)==Some((vararg_count_message(x.l),s)),
{ reveal(extra_values); reveal(hidden_args); }

pub(in crate::bindings::interleave::expression) proof fn fetched_named_count_fault(x:Ctx,code:Seq<u32>,d:Snapshot)
    requires 0<d.3<code.len() && tag(code[0])==83 && tag(code[d.3])==80 && code[d.3]&32768u32!=0,
        !x.l.hidden && 0<=b_of(code[d.3])==x.l.fixed<x.l.regs.len()<=d.0.len(),
        a_of(code[d.3])<x.l.regs.len(), c_of(code[d.3])>0 ==> a_of(code[d.3])+c_of(code[d.3])-1<=x.l.regs.len(),
        d.0[x.l.fixed as int] is Table, super::super::super::variadic::packed(&x.l,d.1,d.0[x.l.fixed as int]).is_none(),
    ensures fault_word(x,code,d,None,Request::VarargCount,Seq::empty(),(vararg_count_message(x.l),heap(x.l,d))),
{}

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
        #![trigger open_run(x.l,first,code,None,n), fault_word(x,code,d,top,req,args,(out.0,h))]
        reaches(x.l,code,c,first) && open_run(x.l,first,code,None,n)==Some((d,top))
        && a.code.len()<=d.3<b.code.len() && fault_word(x,code,d,top,req,args,(out.0,h))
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

pub(crate) proof fn reached_expression_fault(a:Gen,b:Gen,e:Expr,r:int,lo:int,x:Ctx,code:Seq<u32>,c:Snapshot,out:(Value,Store))
    requires faults(a,b,e,r,lo,false), starts(a.code.len() as int,b,x,code,c),
        raised(e,a.scope,x,store(b,x,c))==Some(out),
    ensures faulted(a,b,x,code,c,out,lo,0,false),
{}

pub(crate) proof fn no_expression_fault(a:Gen,b:Gen,e:Expr,r:int,lo:int,direct:bool)
    requires !(e is Call || e is Method || e is Paren || e is Var || e is Index || e is Vararg),
    ensures faults(a,b,e,r,lo,direct),
{}

#[verifier::spinoff_prover]
pub(in crate::bindings::interleave::expression) proof fn vararg_emitted_fault(a:Gen,m:Gen,b:Gen,dest:int,count:int)
    requires grows(a,m), a.code==m.code, a.top<=dest<m.stack,
        count>1 ==> dest+count-1<=m.stack,
        emitted(m,b,80,dest,m.scope.fixed,count,m.scope.flags==2),
    ensures call_faults(a,b,Expr::Vararg,dest,count),
{
    grown(a,m,b);
    let start=a.code.len() as int;
    let f=fault_meaning(Expr::Vararg,a.scope,count);
    assert forall |x:Ctx,code:Seq<u32>,c:Snapshot| #[trigger] starts(start,b,x,code,c)
        && f(x,store(b,x,c)).is_some() implies faulted(a,b,x,code,c,f(x,store(b,x,c)).unwrap(),dest,0,false) by {
        let s=store(b,x,c);
        reveal(starts); reveal(wired); reveal(grows); reveal(later); reveal(serves); reveal(store);
        reveal(reflects); reveal(emitted); reveal(pushed);
        assert(c.3==start && code[c.3]==b.code.last());
        assert(s.locals[a.scope.fixed]==c.0[a.scope.fixed]);
        assert(reflects(b,x,c,s));
        let h=heap(x.l,c);
        reflected_heap(b,x,c,s);
        let out=(vararg_count_message(x.l),s);
        assert(vararg_count_fault_word(x,code,c,(out.0,h)));
        assert(reply_shape(h,h));
        publish_fault(b,x,c,s,h);
        capture::refresh_published(capture::open_slots(s.log),s.locals);
        assert(reply_store(s,h)==s) by { reveal(reply_store); reveal(store_heap); }
        assert(frame(x,c,fault_bank(x.l,c,h),dest,0,false)) by { reveal(frame); }
        assert(fault_word(x,code,c,None,Request::VarargCount,Seq::empty(),(out.0,h)));
        assert(open_run(x.l,c,code,None,0)==Some((c,None)));
        assert(world_trace(x.l,c,code,0)==Some(c));
        assert(reaches(x.l,code,c,c));
        assert(faulted(a,b,x,code,c,out,dest,0,false));
    }
}

pub(crate) proof fn bare_fault(e:Expr,g:Scope,x:Ctx,s:Store)
    ensures raised(e,g,x,s)==raised(bare(e),g,x,s),
    decreases e,
{
    if let Expr::Paren(inner)=e { bare_fault(*inner,g,x,s); }
}

pub(crate) proof fn no_retained_fault(a:Gen,b:Gen,e:Expr,r:int,lo:int)
    requires !(bare(e) is Call || bare(e) is Method || bare(e) is Index || bare(e) is Vararg),
        bare(e) is Var ==> slot(bare(e)->Var_0@,a.scope).is_some(),
    ensures faults(a,b,e,r,lo,false),
{
    assert forall |x:Ctx,code:Seq<u32>,c:Snapshot| #[trigger] starts(a.code.len() as int,b,x,code,c)
        implies raised(e,a.scope,x,store(b,x,c)).is_none() by {
        bare_fault(e,a.scope,x,store(b,x,c));
        not_paren_bare(e);
        if bare(e) is Var { local_var_no_fault(bare(e),a.scope,x,store(b,x,c)); }
    }
}

pub(crate) proof fn equivalent_fault(a:Gen,b:Gen,target:Expr,e:Expr,r:int,lo:int)
    requires faults(a,b,target,r,lo,false), !(bare(e) is Call || bare(e) is Method || bare(e) is Var || bare(e) is Index || bare(e) is Vararg)
        || target==bare(e),
    ensures faults(a,b,e,r,lo,false),
{
    assert forall |x:Ctx,code:Seq<u32>,c:Snapshot| #[trigger] starts(a.code.len() as int,b,x,code,c)
        && raised(e,a.scope,x,store(b,x,c)).is_some()
        implies faulted(a,b,x,code,c,raised(e,a.scope,x,store(b,x,c)).unwrap(),lo,0,false) by {
        let s=store(b,x,c);
        bare_fault(e,a.scope,x,s);
        not_paren_bare(e);
        assert(bare(e) is Call || bare(e) is Method || bare(e) is Var || bare(e) is Index || bare(e) is Vararg);
        assert(raised(e,a.scope,x,s)==fault_meaning(target,a.scope,2)(x,s));
    }
}

pub(crate) proof fn no_folded_fault(a:Gen,b:Gen,e:Expr,r:int,lo:int,direct:bool)
    requires folding::unfolded_number(e).is_some(),
    ensures faults(a,b,e,r,lo,direct),
{
    assert forall |x:Ctx,code:Seq<u32>,c:Snapshot| #[trigger] starts(a.code.len() as int,b,x,code,c)
        implies raised(e,a.scope,x,store(b,x,c)).is_none() by {
        folded_cannot_raise(e,a.scope,x,store(b,x,c));
    }
}

proof fn folded_cannot_raise(e:Expr,g:Scope,x:Ctx,s:Store)
    requires folding::unfolded_number(e).is_some(),
    ensures raised(e,g,x,s).is_none(),
{
    folding::unfolded_not_lookup(e);
    bare_fault(e,g,x,s);
    not_paren_bare(e);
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
        #![trigger open_run(x.l,first,code,None,n), fault_word(x,code,f,top,req,args,(out.0,h))]
        reaches(x.l,code,d,first) && open_run(x.l,first,code,None,n)==Some((f,top))
        && m.code.len()<=f.3<b.code.len() && fault_word(x,code,f,top,req,args,(out.0,h))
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

pub(crate) closed spec fn method_head_fault(obj:Expr,name:Seq<char>,g:Scope) -> M {
    |x:Ctx,s:Store| match eval(obj,g,x,s) {
        Some((v,t))=> match field(v,text(x.l,vstd::utf8::encode_utf8(name))) {
            Some(r)=>raised_read(r,t), None=>None,
        },
        None=>raised(obj,g,x,s),
    }
}

pub(crate) proof fn call_window_fault(a:Gen,m:Gen,b:Gen,e:Expr,base:int)
    requires grows(a,m), grows(m,b), a.top<=base,
        if e is Call {
            computed(a,m,seq![*e->Call_0],base) && faults(a,m,*e->Call_0,base,base,false)
                && list_faults(m,b,e->Call_1@,base+1,true)
        } else { e is Method && looked_up(a,m,*e->Method_0,e->Method_1@,base)
            && faulting(a,m,method_head_fault(*e->Method_0,e->Method_1@,a.scope),0,base,false)
            && list_faults(m,b,e->Method_2@,base+2,true) },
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
        let first=method_head_fault(obj,name,a.scope);
        let second=|x:Ctx,s:Store| raised_list(args,m.scope,x,s,true);
        let out=|x:Ctx,s:Store| raised_window(e,a.scope,x,s);
        assert(closed_values(a.code.len() as int,m,normal,base));
        assert forall |x:Ctx,s:Store| #[trigger] out(x,s)==match normal(x,s) {
            Some((_,t))=>second(x,t), None=>first(x,s),
        } by { reveal_with_fuel(evals,1); }
        sequence_fault(a,m,b,normal,base,base+2,first,second,out);
    }
}

pub(crate) open spec fn target_faults(a:Gen,b:Gen,e:Expr,lo:int) -> bool {
    faulting(a,b,|x:Ctx,s:Store| raised_target(e,a.scope,x,s),0,lo,false)
}

pub(crate) proof fn no_target_fault(a:Gen,b:Gen,e:Expr,lo:int)
    requires !(e is Index),
    ensures target_faults(a,b,e,lo),
{}

proof fn constant_key_cannot_raise(source:Expr,key:Expr,g:Scope,x:Ctx,s:Store)
    requires key==bare(source) || bare(source) is Binary || bare(source) is Chain,
        key is Bytes || folding::unfolded_number(key).is_some(),
    ensures raised(source,g,x,s).is_none(),
{
    bare_fault(source,g,x,s);
    if key==bare(source) && !(key is Bytes) { folded_cannot_raise(key,g,x,s); }
}

#[verifier::spinoff_prover]
pub(crate) proof fn constant_target_fault(a:Gen,begin:Gen,read:Gen,b:Gen,e:Expr,key:Expr,r:int,lo:int,id:Option<int>)
    requires extended(a,begin), grows(begin,read), grows(read,b), e is Index,
        key==bare(*e->Index_1) || bare(*e->Index_1) is Binary || bare(*e->Index_1) is Chain,
        key is Bytes || folding::unfolded_number(key).is_some(),
        match id {
            Some(i)=> *e->Index_0 is Var && slot((*e->Index_0)->Var_0@,a.scope).is_none()
                && captures(begin,(*e->Index_0)->Var_0@,i),
            None=>faults(begin,read,*e->Index_0,r,lo,false),
        },
    ensures target_faults(a,b,e,lo),
{
    grown(a,begin,read);
    grown(begin,read,b);
    grown(a,read,b);
    if let Some(i)=id { captures_later(begin,b,(*e->Index_0)->Var_0@,i); }
    let start=a.code.len() as int;
    let f=|x:Ctx,s:Store| raised_target(e,a.scope,x,s);
    assert forall |x:Ctx,code:Seq<u32>,c:Snapshot| #[trigger] starts(start,b,x,code,c)
        && f(x,store(b,x,c)).is_some() implies faulted(a,b,x,code,c,f(x,store(b,x,c)).unwrap(),lo,0,false) by {
        let s=store(b,x,c);
        let k=*e->Index_1;
        let obj=*e->Index_0;
        constant_key_cannot_raise(k,key,a.scope,x,s);
        if let Some(i)=id { super::super::served(x,b,obj->Var_0@,i); }
        else {
            assert(captured_receiver(obj,a.scope,x).is_none());
            if let Some((_,t))=eval(obj,a.scope,x,s) {
                constant_key_cannot_raise(k,key,a.scope,x,t);
            }
            earlier(start,read,b,x,code,c);
            assert(f(x,s)==raised(obj,a.scope,x,s));
            widen_fault(a,read,b,x,code,c,f(x,s).unwrap(),lo,0,false);
        }
    }
}

#[verifier::spinoff_prover]
pub(crate) proof fn paired_target_fault(a:Gen,begin:Gen,m:Gen,b:Gen,e:Expr,r:int,k:int,lo:int,hi:int)
    requires e is Index, extended(a,begin), grows(begin,m), grows(m,b), a.top<=lo<=hi,
        placed(begin,m,*e->Index_0,r,lo,hi), faults(begin,m,*e->Index_0,r,lo,false), faults(m,b,*e->Index_1,k,hi,false),
        *e->Index_0 is Var && slot((*e->Index_0)->Var_0@,a.scope).is_none() ==> !visible(b.outer,(*e->Index_0)->Var_0@),
    ensures target_faults(a,b,e,lo),
{
    grown(a,begin,m);
    grown(a,m,b);
    let start=a.code.len() as int;
    let f=|x:Ctx,s:Store| raised_target(e,a.scope,x,s);
    assert forall |x:Ctx,code:Seq<u32>,c:Snapshot| #[trigger] starts(start,b,x,code,c)
        && f(x,store(b,x,c)).is_some() implies faulted(a,b,x,code,c,f(x,store(b,x,c)).unwrap(),lo,0,false) by {
        earlier(start,m,b,x,code,c);
        let s=store(b,x,c);
        let obj=*e->Index_0;
        if obj is Var && slot(obj->Var_0@,a.scope).is_none() { unserved(x,b,obj->Var_0@); }
        assert(captured_receiver(obj,a.scope,x).is_none());
        if let Some((v,t))=eval(obj,a.scope,x,s) {
            let upper=if hi==lo {255int} else {lo};
            let d=run(start,m,meaning(obj,a.scope),r,upper,false,x,code,c);
            moved_down(x,code,c,d,m.code.len() as int,upper,lo);
            carried_on(start,m,b,x,code,c,d,t,lo);
            prepend_fault(a,m,b,x,code,c,d,f(x,s).unwrap(),lo,hi);
        } else { widen_fault(a,m,b,x,code,c,f(x,s).unwrap(),lo,0,false); }
    }
}

pub(crate) proof fn captured_target_fault(a:Gen,begin:Gen,m:Gen,b:Gen,e:Expr,id:int,r:int,lo:int,hi:int)
    requires e is Index, *e->Index_0 is Var, slot((*e->Index_0)->Var_0@,a.scope).is_none(),
        extended(a,begin), grows(begin,m), grows(m,b), lo<=hi, captures(begin,(*e->Index_0)->Var_0@,id),
        faults(begin,m,*e->Index_1,r,hi,false),
    ensures target_faults(a,b,e,lo),
{
    grown(a,begin,m);
    grown(begin,m,b);
    grown(a,m,b);
    captures_later(begin,b,(*e->Index_0)->Var_0@,id);
    let start=a.code.len() as int;
    let f=|x:Ctx,s:Store| raised_target(e,a.scope,x,s);
    assert forall |x:Ctx,code:Seq<u32>,c:Snapshot| #[trigger] starts(start,b,x,code,c)
        && f(x,store(b,x,c)).is_some() implies faulted(a,b,x,code,c,f(x,store(b,x,c)).unwrap(),lo,0,false) by {
        super::super::served(x,b,(*e->Index_0)->Var_0@,id);
        earlier(start,m,b,x,code,c);
        let out=f(x,store(b,x,c)).unwrap();
        widen_fault(a,m,b,x,code,c,out,hi,0,false);
        lower_fault_frame(a,b,x,code,c,out,hi,lo);
    }
}

pub(crate) proof fn captured_pure_target(a:Gen,b:Gen,e:Expr,id:int,lo:int)
    requires e is Index, *e->Index_0 is Var, slot((*e->Index_0)->Var_0@,a.scope).is_none(),
        captures(b,(*e->Index_0)->Var_0@,id),
        !(bare(*e->Index_1) is Call || bare(*e->Index_1) is Method || bare(*e->Index_1) is Var || bare(*e->Index_1) is Index
            || bare(*e->Index_1) is Vararg),
    ensures target_faults(a,b,e,lo),
{
    assert forall |x:Ctx,code:Seq<u32>,c:Snapshot| #[trigger] starts(a.code.len() as int,b,x,code,c)
        implies raised_target(e,a.scope,x,store(b,x,c)).is_none() by {
        super::super::served(x,b,(*e->Index_0)->Var_0@,id);
        bare_fault(*e->Index_1,a.scope,x,store(b,x,c));
        not_paren_bare(*e->Index_1);
    }
}

pub(crate) proof fn index_read_fault(a:Gen,begin:Gen,m:Gen,b:Gen,e:Expr,p:Place,lo:int)
    requires e is Var || e is Index && !hidden(*e->Index_0,a.scope), grows(a,begin), a.code==begin.code,
        grows(begin,m), a.top<=lo<b.stack,
        locates(begin.code.len() as int,m,target(e,a.scope),p,lo), target_faults(begin,m,e,lo),
        pushed(m,b,b.code.last()), loads(b.code.last(),p,lo),
    ensures faults(a,b,e,lo,lo,false),
{
    grown(a,begin,m);
    grown(a,m,b);
    located_read_fault(a,m,b,e,p,lo);
    if e is Index {
        let start=a.code.len() as int;
        let f=fault_meaning(e,a.scope,2);
        assert forall |x:Ctx,code:Seq<u32>,c:Snapshot| #[trigger] starts(start,b,x,code,c)
            && f(x,store(b,x,c)).is_some() implies faulted(a,b,x,code,c,f(x,store(b,x,c)).unwrap(),lo,0,false) by {
            if place_of(e,a.scope,x,store(b,x,c)).is_none() {
                earlier(start,m,b,x,code,c);
                widen_fault(a,m,b,x,code,c,f(x,store(b,x,c)).unwrap(),lo,0,false);
            }
        }
    }
}

proof fn lower_fault_frame(a:Gen,b:Gen,x:Ctx,code:Seq<u32>,c:Snapshot,out:(Value,Store),hi:int,lo:int)
    requires faulted(a,b,x,code,c,out,hi,0,false), lo<=hi,
    ensures faulted(a,b,x,code,c,out,lo,0,false),
{}

pub(crate) proof fn hidden_index_fault(a:Gen,m:Gen,b:Gen,e:Expr,dest:int)
    requires e is Index, hidden(*e->Index_0,a.scope), grows(a,m), grows(m,b), faults(a,m,*e->Index_1,dest,dest,false),
    ensures faults(a,b,e,dest,dest,false),
{
    let start=a.code.len() as int;
    let f=fault_meaning(e,a.scope,2);
    assert forall |x:Ctx,code:Seq<u32>,c:Snapshot| #[trigger] starts(start,b,x,code,c)
        && f(x,store(b,x,c)).is_some() implies faulted(a,b,x,code,c,f(x,store(b,x,c)).unwrap(),dest,0,false) by {
        earlier(start,m,b,x,code,c);
        widen_fault(a,m,b,x,code,c,f(x,store(b,x,c)).unwrap(),dest,0,false);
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
proof fn index_leaf_fault(a:Gen,b:Gen,x:Ctx,code:Seq<u32>,c:Snapshot,d:Snapshot,r:Ref,s:Store,lo:int)
    requires a.code.len()<=d.3<b.code.len()<=code.len(),
        reaches(x.l,code,c,d), frame(x,c,d,lo,0,false), reflects(b,x,d,s), lo<=x.l.regs.len(),
        raised_read(r,s).is_some(),
        11<=tag(code[d.3])<=14 || tag(code[d.3])==20,
        match bind::decode_spec(code[d.3]) {
            bind::Action::Load(dest,base,key,copy)=> lindex_within(x.l,dest as int)
                && (!copy || lindex_within(x.l,dest as int+1))
                && bind::readable(&x.l,d.0,base) && bind::readable(&x.l,d.0,key)
                && field(bind::read(&x.l,d.0,base),bind::read(&x.l,d.0,key))==Some(r),
            _=>false,
        },
    ensures faulted(a,b,x,code,c,raised_read(r,s).unwrap(),lo,0,false),
{
    let args=seq![receiver(r),ref_key(r)];
    let req=Request::Index;
    let (err,h)=raising_reply(req,args,store_heap(s)).unwrap();
    let out=(err,reply_store(s,h));
    reflected_heap(b,x,d,s);
    assert(index_fault_word(x,code,d,req,args,(err,h))) by { reveal(field); }
    publish_fault(b,x,d,s,h);
    compose_frame(x,c,d,fault_bank(x.l,d,h),lo,x.l.regs.len() as int,lo);
    assert(fault_word(x,code,d,None,req,args,(out.0,h)));
    assert(open_run(x.l,d,code,None,0)==Some((d,None)));
    assert(faulted(a,b,x,code,c,out,lo,0,false));
}

#[verifier::spinoff_prover]
pub(crate) proof fn retarget_fault(a:Gen,read:Gen,ready:Gen,edit:Gen,b:Gen,f:M,from:int,to:int,at:int)
    requires grows(a,read), grows(read,ready), read.code==ready.code, grows(edit,b),
        a.code.len()<=at, result_suffix(read,from,at), retargeted(ready,edit,a.code.len() as int,from,to),
        sane(edit), a.top<=from<to<b.stack,
        faulting(a,read,f,from,from,false),
    ensures faulting(a,b,f,from,from,false),
{
    let start=a.code.len() as int;
    let cut=read.code.len()-1;
    grown(a,read,ready);
    moved_result(a,ready,edit,from,to);
    grown(a,edit,b);
    assert forall |x:Ctx,code:Seq<u32>,c:Snapshot| #[trigger] starts(start,b,x,code,c)
        && f(x,store(b,x,c)).is_some() implies faulted(a,b,x,code,c,f(x,store(b,x,c)).unwrap(),from,0,false) by {
        let original=retarget::fault_probe_entry(a,read,ready,edit,b,from,to,at,x,code,c);
        let probe=retarget::tail_probe(original,cut);
        let out=f(x,store(b,x,c)).unwrap();
        assert(faulted(a,read,x,probe,c,out,from,0,false));
        let (first,d,top,n,req,args,h)=choose |first:Snapshot,d:Snapshot,top:Option<OpenTop>,n:nat,req:Request,args:Seq<Value>,h:Heap|
            #![trigger open_run(x.l,first,probe,None,n), fault_word(x,probe,d,top,req,args,(out.0,h))]
            reaches(x.l,probe,c,first) && open_run(x.l,first,probe,None,n)==Some((d,top))
            && a.code.len()<=d.3<read.code.len() && fault_word(x,probe,d,top,req,args,(out.0,h))
            && reflects(read,x,fault_bank(x.l,d,h),out.1) && heap(x.l,fault_bank(x.l,d,h))==h
            && frame(x,c,fault_bank(x.l,d,h),from,0,false);
        assert(d.3<=at);
        retarget::probe_fault_open(x.l,original,code,first,d,None,top,at,cut,n);
        let fuel=choose |fuel:nat| #[trigger] world_trace(x.l,c,probe,fuel)==Some(first);
        retarget::probe_fault_trace(x.l,original,code,c,first,at,cut,fuel);
        if req is VarargCount {
            assert(vararg_count_fault_word(x,probe,d,(out.0,h)));
            assert(0<d.3<=at && probe[0]==code[0]);
            if d.3==at {
                assert(c_of(probe[at])==2) by { reveal(result_suffix); }
                assert(lindex_within(x.l,to));
            } else { assert(probe[d.3]==code[d.3]); }
            assert(vararg_count_fault_word(x,code,d,(out.0,h)));
        } else if d.3==at {
            assert(!call_fault_word(x,probe,d,top,req,args,(out.0,h)));
            assert(index_fault_word(x,probe,d,req,args,(out.0,h)));
            assert(11<=tag(probe[at])<=14);
            assert(lindex_within(x.l,to));
            let old=bind::decode_spec(probe[at]);
            assert(bind::decode_spec(code[at])==bind::Action::Load(to as usize,old->Load_1,old->Load_2,false));
            assert(index_fault_word(x,code,d,req,args,(out.0,h)));
        } else { assert(probe[d.3]==code[d.3]); }
        assert(fault_word(x,code,d,top,req,args,(out.0,h)));
        assert(faulted(a,b,x,code,c,out,from,0,false));
    }
}

#[verifier::spinoff_prover]
pub(crate) proof fn located_read_fault(a:Gen,m:Gen,b:Gen,e:Expr,p:Place,lo:int)
    requires grows(a,m), a.top<=lo<b.stack,
        locates(a.code.len() as int,m,target(e,a.scope),p,lo),
        pushed(m,b,b.code.last()), loads(b.code.last(),p,lo),
    ensures faulting(a,b,|x:Ctx,s:Store| load_reply_fault(e,a.scope,x,s),0,lo,false),
        e is Var ==> faults(a,b,e,lo,lo,false),
{
    let start=a.code.len() as int;
    let f=|x:Ctx,s:Store| load_reply_fault(e,a.scope,x,s);
    grown(a,m,b);
    assert forall |x:Ctx,code:Seq<u32>,c:Snapshot| #[trigger] starts(start,b,x,code,c)
        && f(x,store(b,x,c)).is_some() implies faulted(a,b,x,code,c,f(x,store(b,x,c)).unwrap(),lo,0,false) by {
        earlier(start,m,b,x,code,c);
        let (r,u)=target(e,a.scope)(x,store(b,x,c)).unwrap();
        let d=choose |d:Snapshot| #[trigger] moved(x,code,c,d,m.code.len() as int,lo) && denotes(x,d.0,p,r) && reflects(m,x,d,u);
        assert(code[d.3]==b.code.last());
        assert(!(p is Local || p is Upvalue));
        let w=code[d.3];
        assert(((w>>7)&255u32) as usize==lo && ((w>>16)&255u32) as usize==b_of(w)
            && ((w>>24)&255u32) as usize==c_of(w));
        match p {
            Place::Index(t,k)=>{assert(x.l.regs@[t as int]==t && x.l.regs@[k as int]==k);},
            Place::Integer(t,_) | Place::Field(t,_)=>{assert(x.l.regs@[t as int]==t);},
            _=>{},
        }
        index_leaf_fault(a,b,x,code,c,d,r,u,lo);
    }
}

#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
pub(crate) proof fn method_lookup_fault(a:Gen,m:Gen,named:Gen,b:Gen,e:Expr,r:int,base:int,next:int,k:int,
    direct:bool,sized:Gen,loaded:Gen,copied:Gen)
    requires e is Method, a.top<=base, grows(a,m), grows(m,b), grows(a,b), extended(m,named),
        placed(a,m,*e->Method_0,r,base,next), faults(a,m,*e->Method_0,r,base,false),
        0<=k<named.constants.len(), named.constants[k] is Bytes,
        named.constants[k]->Bytes_0@==vstd::utf8::encode_utf8(e->Method_1@),
        0<=base, base+1<named.stack,
        direct ==> emitted(named,b,20,base,r,k,false),
        !direct ==> extended(named,sized) && base+2<sized.stack && index_load(sized,loaded,base+2,k)
            && emitted(loaded,copied,0,base+1,r,0,false) && emitted(copied,b,12,base,r,base+2,false),
    ensures faulting(a,b,method_head_fault(*e->Method_0,e->Method_1@,a.scope),0,base,false),
{
    let obj=*e->Method_0;
    let name=e->Method_1@;
    let f=method_head_fault(obj,name,a.scope);
    let start=a.code.len() as int;
    if !direct { grown(loaded,copied,b); grown(sized,loaded,b); grown(named,sized,b); }
    assert forall |x:Ctx,code:Seq<u32>,c:Snapshot| #[trigger] starts(start,b,x,code,c)
        && f(x,store(b,x,c)).is_some() implies faulted(a,b,x,code,c,f(x,store(b,x,c)).unwrap(),base,0,false) by {
        earlier(start,m,b,x,code,c);
        let s=store(b,x,c);
        if let Some((rec,u))=eval(obj,a.scope,x,s) {
            let key=text(x.l,vstd::utf8::encode_utf8(name));
            let rf=field(rec,key).unwrap();
            let d=run(start,m,meaning(obj,a.scope),r,if next==base {255int} else {base},false,x,code,c);
            let n=x.l.regs.len() as int;
            assert(base+1<n && 0<=r<=base && d.0[r]==rec);
            assert(frame(x,c,d,base,0,false));
            assert(x.l.regs@[base]==base && x.l.regs@[r]==r);
            let at=if direct {
                assert(word(code[d.3],20,base,r,k,false));
                pool_consumers::read_pool(b,x,code,d.3,pool_consumers::PoolUse::Key,k,named.constants[k]);
                d
            } else {
                served(x,loaded,b);
                assert forall |i:int| sized.code.len()<=i<loaded.code.len() implies #[trigger] code[i]==loaded.code[i] by {
                    assert(b.code[i]==copied.code[i] && copied.code[i]==loaded.code[i]);
                }
                assert(starts(sized.code.len() as int,loaded,x,code,d));
                load_step(sized,loaded,x,code,d,base+2,k);
                let h:Snapshot=(d.0.update(base+2,key),d.1,d.2,loaded.code.len() as int);
                assert(word(code[h.3],0,base+1,r,0,false));
                write_value(x,code,h,base+1,rec,h.3+1);
                let p:Snapshot=(h.0.update(base+1,rec),h.1,h.2,h.3+1);
                assert(p.0.take(b.top) =~= u.locals && p.0.skip(n) =~= u.outside);
                join(x.l,code,d,h,p);
                assert(frame(x,d,p,base,0,false));
                join(x.l,code,c,d,p);
                compose_frame(x,c,d,p,base,base,base);
                assert(word(code[p.3],12,base,r,base+2,false));
                assert(x.l.regs@[base+2]==base+2);
                p
            };
            let w=code[at.3];
            assert(((w>>7)&255u32) as usize==base && ((w>>16)&255u32) as usize==r
                && ((w>>24)&255u32) as usize==if direct {k} else {base+2});
            assert(x.l.regs@[base+1]==base+1);
            index_leaf_fault(a,b,x,code,c,at,rf,u,base);
        } else { widen_fault(a,m,b,x,code,c,f(x,s).unwrap(),base,0,false); }
    }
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
    assert(fault_word(x,code,d,top,req,args,(out.0,h)));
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
    requires es.len()==1, bare(es[0]) is Var, slot(bare(es[0])->Var_0@,a.scope).is_some(),
    ensures list_faults(a,b,es,a.top,true),
{
    assert(es.drop_last() =~= Seq::<Expr>::empty() && es.last()==es[0]);
    assert(!opens(es[0])) by { reveal_with_fuel(bare,1); }
    assert forall |x:Ctx,code:Seq<u32>,c:Snapshot| #[trigger] starts(a.code.len() as int,b,x,code,c) implies
        raised_list(es,a.scope,x,store(b,x,c),true).is_none() by {
        bare_fault(es[0],a.scope,x,store(b,x,c));
        local_var_no_fault(bare(es[0]),a.scope,x,store(b,x,c));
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
