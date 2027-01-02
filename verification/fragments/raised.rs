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
        Expr::Var(..) => load_reply_fault(e,g,x,s),
        Expr::Index(table,key) if hidden(*table,g) => if hidden_args(g,x.l) { raised_count(*key,g,x,s,2) } else { None },
        Expr::Index(..) => if place_of(e,g,x,s).is_some() { load_reply_fault(e,g,x,s) } else { raised_target(e,g,x,s) },
        Expr::Unary(op,v) => if op@=="not"@ {raised_count(*v,g,x,s,2)} else {unary_failure(e,g,x,s)},
        Expr::Binary(op,..) => if logical(op@) {logical_failure(e,g,x,s)}
            else if known(op@) {comparison_failure(e,g,x,s)} else {raised_arithmetic_expr(e,g,x,s)},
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

#[verifier::opaque]
closed spec fn logical_failure(e:Expr,g:Scope,x:Ctx,s:Store) -> Option<(Value,Store)>
    decreases e, 1int,
{
    match e {
        Expr::Binary(op,left,right,_) if logical(op@) => match eval(*left,g,x,s) {
            Some((v,t)) if live(v)!=(op@=="or"@)=>raised_count(*right,g,x,t,2),
            Some(_)=>None,
            None=>raised_count(*left,g,x,s,2),
        },
        _=>None,
    }
}

proof fn logical_failure_stops_left(e:Expr,g:Scope,x:Ctx,s:Store,err:Value,t:Store,v:Value,u:Store)
    requires e is Binary, logical(e->Binary_0@), eval(*e->Binary_1,g,x,s).is_none(),
        raised(*e->Binary_1,g,x,s)==Some((err,t)), eval(*e->Binary_2,g,x,t)==Some((v,u)), u!=t,
    ensures logical_failure(e,g,x,s)==Some((err,t)),
{ reveal(logical_failure); }

pub(crate) open spec fn raised(e:Expr,g:Scope,x:Ctx,s:Store) -> Option<(Value,Store)> {
    raised_count(e,g,x,s,2)
}

proof fn raised_ops(e:Expr,g:Scope,x:Ctx,s:Store)
    ensures e is Unary && e->Unary_0@!="not"@ ==> raised(e,g,x,s)==unary_failure(e,g,x,s),
        e is Unary && e->Unary_0@=="not"@ ==> raised(e,g,x,s)==raised(*e->Unary_1,g,x,s),
        e is Binary && !logical(e->Binary_0@) && !known(e->Binary_0@) ==> raised(e,g,x,s)==raised_arithmetic_expr(e,g,x,s),
        e is Binary && known(e->Binary_0@) ==> raised(e,g,x,s)==comparison_failure(e,g,x,s),
        e is Binary && logical(e->Binary_0@) ==> raised(e,g,x,s)==logical_failure(e,g,x,s),
{
    reveal_with_fuel(raised_count,2);
    reveal(unary_failure);
    reveal(raised_arithmetic_expr);
    reveal(comparison_failure);
    reveal(logical_failure);
}

proof fn logical_normal_fault_side(e:Expr,g:Scope,x:Ctx,s:Store) -> (t:Store)
    requires e is Binary, logical(e->Binary_0@), eval(e,g,x,s).is_some(), raised(e,g,x,s).is_some(),
    ensures eval(*e->Binary_2,g,x,t).is_some(), raised(*e->Binary_2,g,x,t).is_some(),
{
    raised_ops(e,g,x,s);
    reveal(logical_failure);
    let (v,t)=eval(*e->Binary_1,g,x,s).unwrap();
    assert(eval(e,g,x,s)==combine_operand(e->Binary_0@,*e->Binary_1,v,*e->Binary_2,g,x,t));
    assert(live(v)!=(e->Binary_0@=="or"@));
    t
}

#[verifier::spinoff_prover]
pub(super) proof fn raised_conservative(e:Expr,g:Scope,x:Ctx,s:Store)
    ensures eval(e,g,x,s).is_some() ==> raised(e,g,x,s).is_none(),
        raised(e,g,x,s).is_some() ==> eval(e,g,x,s).is_none(),
    decreases e,
{
    if let Expr::Paren(inner)=e { raised_conservative(*inner,g,x,s); }
    if e is Binary || e is Unary {
        raised_ops(e,g,x,s);
        if e is Binary {
            if known(e->Binary_0@) { comparison_expr_excludes_normal(e,g,x,s); }
            else if logical(e->Binary_0@) {
                if eval(e,g,x,s).is_some() && raised(e,g,x,s).is_some() {
                    let t=logical_normal_fault_side(e,g,x,s);
                    raised_conservative(*e->Binary_2,g,x,t);
                }
            } else { arithmetic_expr_excludes_normal(e,g,x,s); }
        } else if e->Unary_0@=="not"@ { raised_conservative(*e->Unary_1,g,x,s); }
        else { unary_failure_excludes_normal(e,g,x,s); }
        return;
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

pub(crate) closed spec fn fault_word(x:Ctx,code:Seq<u32>,d:Snapshot,top:Option<OpenTop>,end:int,
    req:Request,args:Seq<Value>,r:(Value,Heap)) -> bool {
    call_fault_word(x,code,d,top,req,args,r) || (top.is_none() && (index_fault_word(x,code,d,req,args,r)
        || operation_fault_word(x,code,d,end,req,args,r)))
}

closed spec fn operation_fault_word(x:Ctx,code:Seq<u32>,d:Snapshot,end:int,req:Request,args:Seq<Value>,r:(Value,Heap)) -> bool {
    match math_fault_packet(x.l,d,code) {
        Some((pc,q,vs))=>d.3<=pc<end && q==req && vs==args && raising_reply(req,args,heap(x.l,d))==Some(r),
        None=>false,
    }
}

// The helper issues the fallback request; an integer zero divisor fails
// in the primary word, without running that helper.
closed spec fn zero_divisor_packet(l:Layout,d:Snapshot,code:Seq<u32>) -> Option<(Request,Seq<Value>)> {
    let w=code[d.3];
    let op=tag(w);
    let n=l.regs.len();
    if 0<=d.3 && d.3+1<code.len() && a_of(w)<n<=d.0.len() && b_of(w)<n {
        let right=if op==25 || op==28 {
            if c_of(w)<l.constants.len() && tag(code[d.3+1])==48 {Some(l.constants@[c_of(w)])} else {None}
        } else if (op==37 || op==40) && c_of(w)<n && tag(code[d.3+1])==46 { Some(d.0[c_of(w)]) }
        else {None};
        let left=d.0[b_of(w)];
        if left is Int && right==Some(Value::Int(0)) {
            Some((Request::Arithmetic(if op==25 || op==37 {3} else {6}),seq![left,Value::Int(0)]))
        } else {None}
    } else {None}
}

closed spec fn zero_divisor(e:usize,a:Value,b:Value) -> bool {
    (e==9 || e==12) && a is Int && b==Value::Int(0)
}

closed spec fn raised_arithmetic(x:Ctx,op:Seq<char>,a:Value,b:Value,s:Store) -> Option<(Value,Store)> {
    if let Some(e)=event(op) {
        if (zero_divisor(e,a,b) || !folding::arithmetic_inputs(e,a,b)) && binary_effect(x,op,a,b,s).is_none() {
            raised_request(Request::Arithmetic((e-6) as usize),seq![a,b],s)
        } else {None}
    } else {None}
}

#[verifier::opaque]
pub(crate) closed spec fn raised_arithmetic_expr(e:Expr,g:Scope,x:Ctx,s:Store) -> Option<(Value,Store)>
    decreases e, 1int,
{
    match e {
        Expr::Binary(op,left,right,_) if event(op@).is_some() => match eval(*left,g,x,s) {
            Some((v,t))=>match eval(*right,g,x,t) {
                Some((w,u))=>raised_arithmetic(x,op@,operand_read(*left,g,u,v),w,u),
                None=>raised_count(*right,g,x,t,2),
            },
            None=>raised_count(*left,g,x,s,2),
        },
        _=>None,
    }
}

proof fn arithmetic_action_excludes_normal(x:Ctx,op:Seq<char>,a:Value,b:Value,s:Store,k:Option<Value>)
    requires raised_arithmetic(x,op,a,b,s).is_some(),
    ensures source_binary_effect(x,op,a,b,s,source_arithmetic::subtraction_literal(op,k)).is_none(),
{
    let e=event(op).unwrap();
    assert(op=="-"@ ==> e==7);
    assert(source_arithmetic::subtraction_literal(op,k).is_some() ==> op=="-"@);
}

proof fn arithmetic_expr_excludes_normal(e:Expr,g:Scope,x:Ctx,s:Store)
    ensures raised_arithmetic_expr(e,g,x,s).is_some() ==> eval(e,g,x,s).is_none(),
{
    reveal(raised_arithmetic_expr);
    if raised_arithmetic_expr(e,g,x,s).is_none() { return; }
    let op=e->Binary_0@;
    let left=*e->Binary_1;
    let right=*e->Binary_2;
    assert(!logical(op) && op!=".."@);
    if let Some((v,t))=eval(left,g,x,s) {
        assert(eval(e,g,x,s)==combine_operand(op,left,v,right,g,x,t));
        if let Some((w,u))=eval(right,g,x,t) {
            let a=operand_read(left,g,u,v);
            arithmetic_action_excludes_normal(x,op,a,w,u,folding::unfolded_number(right));
        }
    }
}

proof fn arithmetic_expr_stops_left(e:Expr,g:Scope,x:Ctx,s:Store,err:Value,t:Store,v:Value,u:Store)
    requires e is Binary, event(e->Binary_0@).is_some(), eval(*e->Binary_1,g,x,s).is_none(),
        raised(*e->Binary_1,g,x,s)==Some((err,t)), eval(*e->Binary_2,g,x,t)==Some((v,u)), u!=t,
    ensures raised_arithmetic_expr(e,g,x,s)==Some((err,t)),
{ reveal(raised_arithmetic_expr); }

closed spec fn arithmetic_fault_packet(l:Layout,d:Snapshot,code:Seq<u32>) -> Option<(int,Request,Seq<Value>)> {
    if let Some((req,args))=zero_divisor_packet(l,d,code) { Some((d.3,req,args)) }
    else if math_answer(l,d,code).is_none() {
        match arithmetic_packet(l,d,code) {Some((req,args))=>Some((d.3+1,req,args)), None=>None}
    } else {None}
}

#[verifier::opaque]
closed spec fn math_fault_packet(l:Layout,d:Snapshot,code:Seq<u32>) -> Option<(int,Request,Seq<Value>)> {
    if 0<=d.3<code.len() && unary_tag(code[d.3]) {
        match unary_packet(l,d,code) {
            Some((req,args)) if math_answer(l,d,code).is_none()
                && unary(if req==Request::Unary(49) {"-"@} else if req==Request::Unary(50) {"~"@} else {"#"@},args[0]).is_none()
                && !(req==Request::Unary(52) && args[0] is Table && !length_handler(args[0]->Table_0,heap(l,d)))
                    =>Some((d.3,req,args)),
            _=>None,
        }
    } else if 0<=d.3<code.len() && 57<=tag(code[d.3])<=65 {
        // The test raises before inspecting or executing the jump.
        if compare_vote(l,d,code[d.3]).is_none() {
            match compare_packet(l,d,code[d.3]) {Some((req,args))=>Some((d.3,req,args)),None=>None}
        } else { None }
    } else if 0<=d.3 && d.3+1<code.len() && 21<=tag(code[d.3])<=45 {
        arithmetic_fault_packet(l,d,code)
    } else {None}
}

#[verifier::spinoff_prover]
proof fn retained_math_packet(l:Layout,d:Snapshot,from:Seq<u32>,to:Seq<u32>,pc:int,req:Request,args:Seq<Value>)
    requires math_fault_packet(l,d,from)==Some((pc,req,args)), 0<=d.3<from.len() && d.3<to.len(),
        ({let a=from[d.3]; let b=to[d.3];
            &&& tag(a)==tag(b) && b_of(a)==b_of(b) && c_of(a)==c_of(b)
            &&& unary_tag(a) || 21<=tag(a)<=45 ==> a_of(a)<l.regs.len() && a_of(b)<l.regs.len()
            &&& 21<=tag(a)<=45 ==> d.3+1<from.len() && d.3+1<to.len() && from[d.3+1]==to[d.3+1]
            &&& 57<=tag(a)<=65 ==> a==b
        }),
    ensures math_fault_packet(l,d,to)==Some((pc,req,args)),
{
    reveal(math_fault_packet);
    let a=from[d.3];
    if 21<=tag(a)<=45 {
        assert(zero_divisor_packet(l,d,from)==zero_divisor_packet(l,d,to));
        assert(arithmetic_packet(l,d,from)==arithmetic_packet(l,d,to));
        assert(numeric_answer(l,d,from)==numeric_answer(l,d,to));
        assert(math_answer(l,d,from)==math_answer(l,d,to));
    } else if unary_tag(a) {
        assert(unary_packet(l,d,from)==unary_packet(l,d,to));
        assert(numeric_answer(l,d,from)==numeric_answer(l,d,to));
        assert(math_answer(l,d,from)==math_answer(l,d,to));
    }
}

proof fn integer_modulo_fault_word(l:Layout,d:Snapshot,code:Seq<u32>,left:int)
    requires 0<=d.3 && d.3+1<code.len(), i64::MIN<=left<=i64::MAX,
        word(code[d.3],37,0,1,2,false), tag(code[d.3+1])==46, 3<=l.regs.len()<=d.0.len(),
        d.0[1]==Value::Int(left as i64), d.0[2]==Value::Int(0),
    ensures math_fault_packet(l,d,code)==Some((d.3,Request::Arithmetic(3),seq![Value::Int(left as i64),Value::Int(0)])),
{ reveal(math_fault_packet); }

#[verifier::spinoff_prover]
proof fn register_arithmetic_fault(x:Ctx,d:Snapshot,code:Seq<u32>,s:Store,op:Seq<char>,e:usize,dest:u8,l:u8,r:u8)
    requires event(op)==Some(e), 6<=e<=17, 0<=d.3 && d.3+1<code.len(),
        x.l.regs.len()<=d.0.len(), dest<x.l.regs.len(), l<x.l.regs.len(), r<x.l.regs.len(), heap(x.l,d)==store_heap(s),
        code[d.3]==lowering::packed((e+28) as u32,dest,l,r),
        code[d.3+1]==lowering::packed(46,l,r,e as u8),
        raised_arithmetic(x,op,d.0[l as int],d.0[r as int],s).is_some(),
    ensures math_fault_packet(x.l,d,code)==Some((
        if zero_divisor(e,d.0[l as int],d.0[r as int]) {d.3} else {d.3+1},
        Request::Arithmetic((e-6) as usize),seq![d.0[l as int],d.0[r as int]])),
{
    reveal(math_fault_packet);
    register_request(x.l,d,code,e,dest,l,r);
    lowering::fields((e+28) as u32,dest,l,r);
    lowering::fields(46,l,r,e as u8);
    let a=d.0[l as int];
    let b=d.0[r as int];
    let req=Request::Arithmetic((e-6) as usize);
    let args=seq![a,b];
    if zero_divisor(e,a,b) { assert(zero_divisor_packet(x.l,d,code)==Some((req,args))); }
    else {
        assert(zero_divisor_packet(x.l,d,code).is_none());
        assert(numeric_answer(x.l,d,code).is_none());
        assert(binary_reply(x.l,(e-6) as usize,args,store_heap(s)).is_none());
        assert(math_answer(x.l,d,code).is_none());
        assert(!world_enabled(x.l,d,code));
    }
}

closed spec fn raised_unary(x:Ctx,op:Seq<char>,v:Value,s:Store) -> Option<(Value,Store)> {
    if (op=="-"@ || op=="~"@ || op=="#"@) && unary_action(op)(x,v,s).is_none()
        && !(op=="#"@ && v is Table && !length_handler(v->Table_0,store_heap(s))) {
        raised_request(Request::Unary(unary_code(op)),seq![v,v],s)
    } else {None}
}

#[verifier::spinoff_prover]
proof fn unary_fault_decoded(x:Ctx,d:Snapshot,code:Seq<u32>,s:Store,op:Seq<char>,r:int,dest:int)
    requires 0<=d.3<code.len(), 0<=r<x.l.regs.len()<=d.0.len(), 0<=dest<x.l.regs.len(),
        word(code[d.3],unary_code(op),dest,r,0,false), heap(x.l,d)==store_heap(s),
        raised_unary(x,op,d.0[r],s).is_some(),
    ensures math_fault_packet(x.l,d,code)==Some((d.3,Request::Unary(unary_code(op)),seq![d.0[r],d.0[r]])),
{
    reveal(math_fault_packet);
    let w=code[d.3];
    let v=d.0[r];
    assert(unary_tag(w));
    assert(unary(op,v).is_none());
    assert(numeric_answer(x.l,d,code).is_none());
    assert(math_answer(x.l,d,code).is_none());
    assert(!valid(&x.l,d.0,d.1,d.2,d.3,code));
    assert(!world_enabled(x.l,d,code));
}

closed spec fn raised_comparison(x:Ctx,op:Seq<char>,a:Value,b:Value,s:Store) -> Option<(Value,Store)> {
    if let Some(e)=comparison_event(op) {
        let (l,r)=if op==">"@ || op==">="@ {(b,a)} else {(a,b)};
        if comparison_pair(e,l,r) && binary_effect(x,op,a,b,s).is_none() {
            raised_request(Request::Compare(e),seq![l,r],s)
        } else {None}
    } else {None}
}

#[verifier::opaque]
pub(crate) closed spec fn comparison_failure(e:Expr,g:Scope,x:Ctx,s:Store) -> Option<(Value,Store)>
    decreases e, 1int,
{
    match e {
        Expr::Binary(op,left,right,_) if known(op@) => match eval(*left,g,x,s) {
            Some((v,t))=>match eval(*right,g,x,t) {
                Some((w,u))=>raised_comparison(x,op@,operand_read(*left,g,u,v),w,u),
                None=>raised_count(*right,g,x,t,2),
            },
            None=>raised_count(*left,g,x,s,2),
        },
        _=>None,
    }
}

proof fn comparison_expr_excludes_normal(e:Expr,g:Scope,x:Ctx,s:Store)
    ensures comparison_failure(e,g,x,s).is_some() ==> eval(e,g,x,s).is_none(),
{
    reveal(comparison_failure);
    if comparison_failure(e,g,x,s).is_none() { return; }
    let op=e->Binary_0@;
    let left=*e->Binary_1;
    let right=*e->Binary_2;
    assert(!logical(op) && op!=".."@ && op!="-"@);
    if let Some((v,t))=eval(left,g,x,s) {
        assert(eval(e,g,x,s)==combine_operand(op,left,v,right,g,x,t));
    }
}

pub(crate) open spec fn comparison_faults(a:Gen,b:Gen,e:Expr,dest:int) -> bool {
    faulting(a,b,|x:Ctx,s:Store| comparison_failure(e,a.scope,x,s),dest,dest,false)
}

pub(crate) open spec fn quiet_literal(e:Expr) -> bool {
    bare(e) is Nil || bare(e) is Bool || bare(e) is Bytes || folding::unfolded_number(e).is_some()
}

proof fn quiet_literal_no_fault(e:Expr,g:Scope,x:Ctx,s:Store)
    requires quiet_literal(e),
    ensures raised(e,g,x,s).is_none(),
{
    if folding::unfolded_number(e).is_some() { folded_cannot_raise(e,g,x,s); }
    else { bare_fault(e,g,x,s); no_form_raises(bare(e),g,x,s); }
}

pub(crate) proof fn finish_comparison_fault(a:Gen,m:Gen,b:Gen,e:Expr,dest:int)
    requires e is Binary, known(e->Binary_0@), grows(a,m), grows(m,b), comparison_faults(a,m,e,dest),
    ensures faults(a,b,e,dest,dest,false),
{
    let start=a.code.len() as int;
    assert forall |x:Ctx,code:Seq<u32>,c:Snapshot| #[trigger] starts(start,b,x,code,c)
        && raised(e,a.scope,x,store(b,x,c)).is_some()
        implies faulted(a,b,x,code,c,raised(e,a.scope,x,store(b,x,c)).unwrap(),dest,0,false) by {
        earlier(start,m,b,x,code,c);
        let s=store(b,x,c);
        raised_ops(e,a.scope,x,s);
        widen_fault(a,m,b,x,code,c,raised(e,a.scope,x,s).unwrap(),dest,0,false);
    }
}

pub(crate) proof fn rebase_comparison_fault(a:Gen,m:Gen,b:Gen,e:Expr,dest:int)
    requires e is Binary, known(e->Binary_0@), extended(a,m), grows(m,b), comparison_faults(m,b,e,dest),
    ensures comparison_faults(a,b,e,dest),
{
    rebase_fault(a,m,b,|x:Ctx,s:Store| comparison_failure(e,m.scope,x,s),dest,dest,false);
}

proof fn literal_compare_order(source:Seq<char>,op:Seq<char>,swap:bool,v:Value,k:Value,x:Ctx,s:Store)
    requires reorders(source,op,swap), !(k is Table || k is Userdata),
    ensures raised_comparison(x,op,v,k,s)==if swap {raised_comparison(x,source,k,v,s)} else {raised_comparison(x,source,v,k,s)},
{
    words();
    reorder_literal_comparison(source,op,swap,v,k,x,s);
    assert(branch::holds(op,0,0)==branch::holds(source,0,0));
    assert(branch::holds(op,0,1)==if swap {branch::holds(source,1,0)} else {branch::holds(source,0,1)});
    assert(branch::holds(op,1,0)==if swap {branch::holds(source,0,1)} else {branch::holds(source,1,0)});
}

#[verifier::spinoff_prover]
proof fn literal_comparison_failure(e:Expr,op:Seq<char>,var:Expr,lit:Expr,k:Constant,swap:bool,g:Scope,x:Ctx,s:Store)
    requires swapped(e,var,lit,swap), reorders(e->Binary_0@,op,swap), stands_constant(lit,k),
        operand_slot(lit,g).is_none(), quiet_literal(lit), comparison_failure(e,g,x,s).is_some(),
    ensures comparison_failure(e,g,x,s)==match eval(var,g,x,s) {
        Some((v,t))=>raised_comparison(x,op,v,constant_value(k,x.l),t), None=>raised(var,g,x,s),
    },
{
    reveal(comparison_failure);
    let (left,right)=(*e->Binary_1,*e->Binary_2);
    if swap { quiet_literal_no_fault(left,g,x,s); }
    if let Some((v,t))=eval(left,g,x,s) {
        if !swap { quiet_literal_no_fault(right,g,x,t); }
        if let Some((w,u))=eval(right,g,x,t) {
            if !swap { operand_syntax_agrees(left,g,x,s,v,t); }
            literal_compare_order(e->Binary_0@,op,swap,if swap {w} else {v},constant_value(k,x.l),x,u);
        }
    }
}

#[verifier::spinoff_prover]
proof fn comparison_fault_decoded(x:Ctx,d:Snapshot,code:Seq<u32>,s:Store,op:Seq<char>,a:Value,b:Value)
    requires 0<=d.3<code.len(), 57<=tag(code[d.3])<=65,
        x.l.regs.len()<=d.0.len(), heap(x.l,d)==store_heap(s),
        comparison_operands(x.l,d,code[d.3])==Some((comparison_event(op).unwrap(),
            if op==">"@ || op==">="@ {b} else {a}, if op==">"@ || op==">="@ {a} else {b})),
        raised_comparison(x,op,a,b,s).is_some(),
    ensures math_fault_packet(x.l,d,code)==Some((d.3,Request::Compare(comparison_event(op).unwrap()),
        if op==">"@ || op==">="@ {seq![b,a]} else {seq![a,b]})),
{
    reveal(math_fault_packet);
    let (_,l,r)=comparison_operands(x.l,d,code[d.3]).unwrap();
    let bank=d.0.take(x.l.regs.len() as int);
    assert(!ready(code[d.3],bank,x.l.constants@));
    assert(!valid(&x.l,d.0,d.1,d.2,d.3,code));
    assert(compare_vote(x.l,d,code[d.3]).is_none());
    assert(!world_enabled(x.l,d,code));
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
        #![trigger open_run(x.l,first,code,None,n), fault_word(x,code,d,top,b.code.len() as int,req,args,(out.0,h))]
        reaches(x.l,code,c,first) && open_run(x.l,first,code,None,n)==Some((d,top))
        && a.code.len()<=d.3<b.code.len() && fault_word(x,code,d,top,b.code.len() as int,req,args,(out.0,h))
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

pub(crate) open spec fn fault_form(e:Expr) -> bool {
    e is Call || e is Method || e is Paren || e is Var || e is Index
        || (e is Binary && (event(e->Binary_0@).is_some() || known(e->Binary_0@) || logical(e->Binary_0@)))
        || (e is Unary && (e->Unary_0@=="-"@ || e->Unary_0@=="~"@ || e->Unary_0@=="#"@ || e->Unary_0@=="not"@))
}

proof fn no_form_raises(e:Expr,g:Scope,x:Ctx,s:Store)
    requires !fault_form(e),
    ensures raised(e,g,x,s).is_none(),
{
    raised_ops(e,g,x,s);
    reveal(unary_failure); reveal(raised_arithmetic_expr);
}

pub(crate) proof fn no_expression_fault(a:Gen,b:Gen,e:Expr,r:int,lo:int,direct:bool)
    requires !fault_form(e),
    ensures faults(a,b,e,r,lo,direct),
{
    assert forall |x:Ctx,code:Seq<u32>,c:Snapshot| #[trigger] starts(a.code.len() as int,b,x,code,c)
        implies raised(e,a.scope,x,store(b,x,c)).is_none() by { no_form_raises(e,a.scope,x,store(b,x,c)); }
}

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
    requires operand_slot(e,a.scope).is_some(),
    ensures faults(a,b,e,r,lo,false),
{
    assert forall |x:Ctx,code:Seq<u32>,c:Snapshot| #[trigger] starts(a.code.len() as int,b,x,code,c)
        implies raised(e,a.scope,x,store(b,x,c)).is_none() by { no_reused_fault(e,a.scope,x,store(b,x,c)); }
}

pub(crate) closed spec fn fault_refines(e:Expr,target:Expr) -> bool {
    forall |g:Scope,x:Ctx,s:Store| #[trigger] raised(e,g,x,s).is_some() ==> raised(e,g,x,s)==raised(target,g,x,s)
}

pub(crate) proof fn bare_fault_refines(e:Expr)
    ensures fault_refines(e,bare(e)),
{
    assert forall |g:Scope,x:Ctx,s:Store| #[trigger] raised(e,g,x,s).is_some() implies raised(e,g,x,s)==raised(bare(e),g,x,s) by {
        bare_fault(e,g,x,s);
    }
}

pub(crate) proof fn chain_fault_refines(e:Expr,target:Expr)
    requires bare(e) is Chain,
    ensures fault_refines(e,target),
{
    assert forall |g:Scope,x:Ctx,s:Store| #[trigger] raised(e,g,x,s).is_some() implies raised(e,g,x,s)==raised(target,g,x,s) by {
        bare_fault(e,g,x,s);
        no_form_raises(bare(e),g,x,s);
    }
}

pub(crate) proof fn right_fault_refines(e:Expr,target:Expr)
    requires bare(e) is Binary, logical(bare(e)->Binary_0@),
        operand_syntax(*bare(e)->Binary_1).truth==Some(bare(e)->Binary_0@=="and"@),
        fault_refines(*bare(e)->Binary_2,target),
    ensures fault_refines(e,target),
{
    let right=*bare(e)->Binary_2;
    assert forall |g:Scope,x:Ctx,s:Store| #[trigger] raised(e,g,x,s).is_some() implies raised(e,g,x,s)==raised(target,g,x,s) by {
        right_fault_state(e,g,x,s);
        assert(raised(right,g,x,s).is_some());
    }
}

#[verifier::spinoff_prover]
proof fn right_fault_state(e:Expr,g:Scope,x:Ctx,s:Store)
    requires bare(e) is Binary, logical(bare(e)->Binary_0@),
        operand_syntax(*bare(e)->Binary_1).truth==Some(bare(e)->Binary_0@=="and"@), raised(e,g,x,s).is_some(),
    ensures raised(e,g,x,s)==raised(*bare(e)->Binary_2,g,x,s),
{
    hide(eval);
    let b=bare(e);
    let left=*b->Binary_1;
    bare_fault(e,g,x,s);
    raised_ops(b,g,x,s);
    operand_truth_no_fault(left,g,x,s);
    reveal(logical_failure);
    let (v,t)=eval(left,g,x,s).unwrap();
    operand_syntax_agrees(left,g,x,s,v,t);
}

pub(crate) proof fn equivalent_fault(a:Gen,b:Gen,target:Expr,e:Expr,r:int,lo:int)
    requires faults(a,b,target,r,lo,false), fault_refines(e,target),
    ensures faults(a,b,e,r,lo,false),
{
    assert forall |x:Ctx,code:Seq<u32>,c:Snapshot| #[trigger] starts(a.code.len() as int,b,x,code,c)
        && raised(e,a.scope,x,store(b,x,c)).is_some()
        implies faulted(a,b,x,code,c,raised(e,a.scope,x,store(b,x,c)).unwrap(),lo,0,false) by {
        let s=store(b,x,c);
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

proof fn folded_unary_no_leaf(e:Expr,g:Scope,x:Ctx,s:Store,v:Value,t:Store)
    requires e is Unary, folding::unfolded_number(e).is_some(), eval(*e->Unary_1,g,x,s)==Some((v,t)),
    ensures unary_failure(e,g,x,s).is_none(),
{
    reveal(unary_failure);
    folding::unfolded_children(e);
    folding::unfolded_agrees(*e->Unary_1,g,x,s,folding::unfolded_number(*e->Unary_1).unwrap());
}

proof fn folded_binary_no_leaf(e:Expr,g:Scope,x:Ctx,s:Store,v:Value,t:Store,w:Value,u:Store)
    requires e is Binary, folding::unfolded_number(e).is_some(),
        eval(*e->Binary_1,g,x,s)==Some((v,t)), eval(*e->Binary_2,g,x,t)==Some((w,u)),
    ensures raised_arithmetic_expr(e,g,x,s).is_none(),
{
    reveal(raised_arithmetic_expr);
    folding::unfolded_children(e);
    let left=*e->Binary_1;
    let right=*e->Binary_2;
    folding::unfolded_agrees(left,g,x,s,folding::unfolded_number(left).unwrap());
    folding::unfolded_agrees(right,g,x,t,folding::unfolded_number(right).unwrap());
    folding::numeral_operand(left,g);
}

#[verifier::spinoff_prover]
proof fn folded_cannot_raise(e:Expr,g:Scope,x:Ctx,s:Store)
    requires folding::unfolded_number(e).is_some(),
    ensures raised(e,g,x,s).is_none(),
    decreases e,
{
    hide(eval);
    folding::unfolded_not_lookup(e);
    folding::unfolded_children(e);
    match e {
        Expr::Paren(inner)=> {
            folded_cannot_raise(*inner,g,x,s);
            assert(raised(e,g,x,s)==raised(*inner,g,x,s));
        },
        Expr::Unary(op,inner)=> {
            assert(op@!="not"@);
            raised_ops(e,g,x,s);
            if let Some((v,t))=eval(*inner,g,x,s) { folded_unary_no_leaf(e,g,x,s,v,t); }
            else {
                folded_cannot_raise(*inner,g,x,s);
                assert(unary_failure(e,g,x,s).is_none()) by { reveal(unary_failure); }
            }
        },
        Expr::Binary(op,left,right,_)=> {
            assert(!known(op@) && !logical(op@));
            raised_ops(e,g,x,s);
            if let Some((v,t))=eval(*left,g,x,s) {
                if let Some((w,u))=eval(*right,g,x,t) { folded_binary_no_leaf(e,g,x,s,v,t,w,u); }
                else {
                    folded_cannot_raise(*right,g,x,t);
                    assert(raised_arithmetic_expr(e,g,x,s).is_none()) by { reveal(raised_arithmetic_expr); }
                }
            } else {
                folded_cannot_raise(*left,g,x,s);
                assert(raised_arithmetic_expr(e,g,x,s).is_none()) by { reveal(raised_arithmetic_expr); }
            }
        },
        _=>{ no_form_raises(e,g,x,s); },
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
{
    let (first,d,top,n,req,args,h)=choose |first:Snapshot,d:Snapshot,top:Option<OpenTop>,n:nat,req:Request,args:Seq<Value>,h:Heap|
        #![trigger open_run(x.l,first,code,None,n), fault_word(x,code,d,top,m.code.len() as int,req,args,(out.0,h))]
        reaches(x.l,code,c,first) && open_run(x.l,first,code,None,n)==Some((d,top))
        && a.code.len()<=d.3<m.code.len() && fault_word(x,code,d,top,m.code.len() as int,req,args,(out.0,h))
        && reflects(m,x,fault_bank(x.l,d,h),out.1) && heap(x.l,fault_bank(x.l,d,h))==h
        && frame(x,c,fault_bank(x.l,d,h),lo,r,direct);
    assert(fault_word(x,code,d,top,b.code.len() as int,req,args,(out.0,h)));
}

proof fn prepend_fault(a:Gen,m:Gen,b:Gen,x:Ctx,code:Seq<u32>,c:Snapshot,d:Snapshot,out:(Value,Store),lo:int,hi:int)
    requires a.code.len()<=m.code.len(), reaches(x.l,code,c,d), frame(x,c,d,lo,0,false), lo<=hi,
        faulted(m,b,x,code,d,out,hi,0,false),
    ensures faulted(a,b,x,code,c,out,lo,0,false),
{
    let (first,f,top,n,req,args,h)=choose |first:Snapshot,f:Snapshot,top:Option<OpenTop>,n:nat,req:Request,args:Seq<Value>,h:Heap|
        #![trigger open_run(x.l,first,code,None,n), fault_word(x,code,f,top,b.code.len() as int,req,args,(out.0,h))]
        reaches(x.l,code,d,first) && open_run(x.l,first,code,None,n)==Some((f,top))
        && m.code.len()<=f.3<b.code.len() && fault_word(x,code,f,top,b.code.len() as int,req,args,(out.0,h))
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
    requires fault_refines(source,key), key is Bytes || folding::unfolded_number(key).is_some(),
    ensures raised(source,g,x,s).is_none(),
{
    if !(key is Bytes) { folded_cannot_raise(key,g,x,s); }
    else { no_form_raises(key,g,x,s); }
}

#[verifier::spinoff_prover]
pub(crate) proof fn constant_target_fault(a:Gen,begin:Gen,read:Gen,b:Gen,e:Expr,key:Expr,r:int,lo:int,id:Option<int>)
    requires extended(a,begin), grows(begin,read), grows(read,b), e is Index,
        fault_refines(*e->Index_1,key),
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

proof fn quiet_key_no_exception(source:Expr,key:Expr,g:Scope,x:Ctx,s:Store)
    requires fault_refines(source,key),
        !fault_form(key) || folding::unfolded_number(key).is_some() || operand_syntax(key).truth.is_some(),
    ensures raised(source,g,x,s).is_none(),
{
    if !fault_form(key) { no_form_raises(key,g,x,s); }
    else if folding::unfolded_number(key).is_some() { folded_cannot_raise(key,g,x,s); }
    else { operand_truth_no_fault(key,g,x,s); }
}

#[verifier::spinoff_prover]
pub(crate) proof fn captured_pure_target(a:Gen,b:Gen,e:Expr,key:Expr,id:int,lo:int)
    requires e is Index, *e->Index_0 is Var, slot((*e->Index_0)->Var_0@,a.scope).is_none(),
        captures(b,(*e->Index_0)->Var_0@,id),
        fault_refines(*e->Index_1,key), !fault_form(key) || folding::unfolded_number(key).is_some() || operand_syntax(key).truth.is_some(),
    ensures target_faults(a,b,e,lo),
{
    assert forall |x:Ctx,code:Seq<u32>,c:Snapshot| #[trigger] starts(a.code.len() as int,b,x,code,c)
        implies raised_target(e,a.scope,x,store(b,x,c)).is_none() by {
        super::super::served(x,b,(*e->Index_0)->Var_0@,id);
        quiet_key_no_exception(*e->Index_1,key,a.scope,x,store(b,x,c));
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
proof fn skip_faults(a:Gen,m:Gen,t:Gen,n:Gen,b:Gen,normal:M,left:M,right:M,out:M,keep:bool,src:int,lo:int,dest:int)
    requires grows(a,m), tested(m,t,src,dest,keep), grows(t,n), patched(n,b,m.code.len() as int+1),
        a.top<=dest<=lo, dest<m.stack, yields(a.code.len() as int,m,normal,src,lo,false),
        faulting(a,m,left,0,dest,false), faulting(t,n,right,0,dest,false),
        forall |x:Ctx,s:Store| #[trigger] out(x,s).is_some() ==> out(x,s)==match normal(x,s) {
            Some((v,u)) if live(v)!=keep=>right(x,u), Some(_)=>None, None=>left(x,s),
        },
    ensures faulting(a,b,out,0,dest,false),
{
    patch_grows(a,m,t,n,b);
    grown(m,t,n);
    closure_lowering::kept_closures(m,n,b);
    let start=a.code.len() as int;
    let pc=m.code.len() as int;
    assert forall |x:Ctx,code:Seq<u32>,c:Snapshot| #[trigger] starts(start,b,x,code,c)
        && out(x,store(b,x,c)).is_some() implies faulted(a,b,x,code,c,out(x,store(b,x,c)).unwrap(),dest,0,false) by {
        earlier(start,m,b,x,code,c);
        let s=store(b,x,c);
        if let Some((v,u))=normal(x,s) {
            let d=run(start,m,normal,src,lo,false,x,code,c);
            let k=x.l.regs.len() as int;
            let regs=d.0.take(k);
            assert(live(v)!=keep);
            assert(regs[src]==v);
            assert(code[pc]==t.code[pc] && code[pc+1]==b.code[pc+1]);
            assert((1u32<<15)==32768u32) by(bit_vector);
            assert(!crate::taken(code[pc],regs));
            scalar_step(x.l,code,d,regs,pc+2);
            assert(regs+d.0.skip(k) =~= d.0);
            let entry=(d.0,d.1,d.2,pc+2);
            join(x.l,code,c,d,entry);
            allocation_schedule_reached(x,code,c,entry);
            assert(starts(t.code.len() as int,n,x,code,entry));
            assert(store(n,x,entry)==u);
            widen_fault(t,n,b,x,code,entry,out(x,s).unwrap(),dest,0,false);
            prepend_fault(a,t,b,x,code,c,entry,out(x,s).unwrap(),dest,dest);
        } else { widen_fault(a,m,b,x,code,c,out(x,s).unwrap(),dest,0,false); }
    }
}

#[verifier::spinoff_prover]
pub(crate) proof fn logical_emitted_fault(a:Gen,m:Gen,t:Gen,n:Gen,b:Gen,e:Expr,src:int,dest:int,next:int)
    requires e is Binary, logical(e->Binary_0@), grows(a,m), placed(a,m,*e->Binary_1,src,dest,next),
        tested(m,t,src,dest,e->Binary_0@=="or"@), grows(t,n), patched(n,b,m.code.len() as int+1),
        a.top<=dest<a.stack, faults(a,m,*e->Binary_1,src,dest,false), faults(t,n,*e->Binary_2,dest,dest,false),
    ensures faults(a,b,e,dest,dest,false),
{
    let normal=meaning(*e->Binary_1,a.scope);
    let left=fault_meaning(*e->Binary_1,a.scope,2);
    let right=fault_meaning(*e->Binary_2,a.scope,2);
    let out=fault_meaning(e,a.scope,2);
    let keep=e->Binary_0@=="or"@;
    assert forall |x:Ctx,s:Store| #[trigger] out(x,s).is_some() implies out(x,s)==match normal(x,s) {
        Some((v,u)) if live(v)!=keep=>right(x,u), Some(_)=>None, None=>left(x,s),
    } by { raised_ops(e,a.scope,x,s); reveal(logical_failure); }
    skip_faults(a,m,t,n,b,normal,left,right,out,keep,src,if next==dest {255int} else {dest},dest);
}

#[verifier::spinoff_prover]
pub(crate) proof fn demorgan_fault(a:Gen,m:Gen,t:Gen,n:Gen,b:Gen,e:Expr,l:Expr,r:Expr,op:Seq<char>,dest:int)
    requires bare(e) is Binary, bare(e)->Binary_0@==op, *bare(e)->Binary_1==l, *bare(e)->Binary_2==r, logical(op),
        grows(a,m), yields(a.code.len() as int,m,negation(meaning(l,a.scope)),dest,dest,false),
        tested(m,t,dest,dest,op=="and"@), grows(t,n), patched(n,b,m.code.len() as int+1),
        a.top<=dest<a.stack, faults(a,m,l,dest,dest,false), faults(t,n,r,dest,dest,false),
    ensures faults(a,b,e,dest,dest,false),
{
    let normal=negation(meaning(l,a.scope));
    let left=fault_meaning(l,a.scope,2);
    let right=fault_meaning(r,a.scope,2);
    let out=fault_meaning(e,a.scope,2);
    let keep=op=="and"@;
    assert forall |x:Ctx,s:Store| #[trigger] out(x,s).is_some() implies out(x,s)==match normal(x,s) {
        Some((v,u)) if live(v)!=keep=>right(x,u), Some(_)=>None, None=>left(x,s),
    } by { bare_fault(e,a.scope,x,s); raised_ops(bare(e),a.scope,x,s); reveal(logical_failure); }
    skip_faults(a,m,t,n,b,normal,left,right,out,keep,dest,dest,dest);
}

pub(crate) open spec fn negation_faults(a:Gen,b:Gen,e:Expr,dest:int) -> bool {
    faults(a,b,e,dest,if dest<a.top {255int} else {dest},dest<a.top)
}

proof fn truth_cannot_raise(e:Expr,g:Scope,x:Ctx,s:Store)
    requires truth(e).is_some(),
    ensures raised(e,g,x,s).is_none(),
    decreases e,
{
    match e {
        Expr::Paren(v)=>truth_cannot_raise(*v,g,x,s),
        Expr::Unary(op,v) if op@=="not"@=> { raised_ops(e,g,x,s); truth_cannot_raise(*v,g,x,s); },
        _=>no_form_raises(e,g,x,s),
    }
}

pub(crate) proof fn negated_literal_no_fault(a:Gen,b:Gen,e:Expr,dest:int)
    requires truth(e).is_some(),
    ensures negation_faults(a,b,e,dest),
{
    assert forall |x:Ctx,code:Seq<u32>,c:Snapshot| #[trigger] starts(a.code.len() as int,b,x,code,c)
        implies raised(e,a.scope,x,store(b,x,c)).is_none() by { truth_cannot_raise(e,a.scope,x,store(b,x,c)); }
}

pub(crate) proof fn negated_operand_fault(a:Gen,m:Gen,b:Gen,e:Expr,r:int,dest:int)
    requires sane(a), grows(a,m), grows(m,b), faults(a,m,e,r,dest,false), dest<a.top ==> operand_slot(e,a.scope).is_some(),
    ensures negation_faults(a,b,e,dest),
{
    same(a);
    extend_operand_fault(a,a,m,b,e,r,dest);
    if dest<a.top {
        assert forall |x:Ctx,code:Seq<u32>,c:Snapshot| #[trigger] starts(a.code.len() as int,b,x,code,c)
            implies raised(e,a.scope,x,store(b,x,c)).is_none() by { no_reused_fault(e,a.scope,x,store(b,x,c)); }
    }
}

pub(crate) proof fn double_negation_fault(a:Gen,b:Gen,e:Expr,inner:Expr,dest:int)
    requires bare(e) is Unary, bare(e)->Unary_0@=="not"@, *bare(e)->Unary_1==inner,
        a.top<=dest, faults(a,b,inner,dest,dest,false),
    ensures negation_faults(a,b,e,dest),
{
    assert forall |x:Ctx,code:Seq<u32>,c:Snapshot| #[trigger] starts(a.code.len() as int,b,x,code,c)
        implies raised(e,a.scope,x,store(b,x,c))==raised(inner,a.scope,x,store(b,x,c)) by {
        bare_fault(e,a.scope,x,store(b,x,c));
        raised_ops(bare(e),a.scope,x,store(b,x,c));
    }
}

pub(crate) proof fn not_expression_fault(a:Gen,m:Gen,b:Gen,e:Expr,dest:int)
    requires e is Unary, e->Unary_0@=="not"@, extended(a,m), grows(m,b), negation_faults(m,b,*e->Unary_1,dest),
    ensures faults(a,b,e,dest,if dest<a.top {255int} else {dest},dest<a.top),
{
    let lo=if dest<a.top {255int} else {dest};
    rebase_fault(a,m,b,fault_meaning(*e->Unary_1,m.scope,2),dest,lo,dest<a.top);
    assert forall |x:Ctx,code:Seq<u32>,c:Snapshot| #[trigger] starts(a.code.len() as int,b,x,code,c)
        implies raised(e,a.scope,x,store(b,x,c))==raised(*e->Unary_1,a.scope,x,store(b,x,c)) by {
        raised_ops(e,a.scope,x,store(b,x,c));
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
proof fn publish_operation_fault(a:Gen,b:Gen,x:Ctx,code:Seq<u32>,c:Snapshot,d:Snapshot,pc:int,lo:int,
    s:Store,req:Request,args:Seq<Value>,err:Value,h:Heap)
    requires a.code.len()<=d.3<=pc<b.code.len(), reaches(x.l,code,c,d), frame(x,c,d,lo,0,false), reflects(b,x,d,s),
        math_fault_packet(x.l,d,code)==Some((pc,req,args)), raising_reply(req,args,store_heap(s))==Some((err,h)),
    ensures faulted(a,b,x,code,c,(err,reply_store(s,h)),lo,0,false),
{
    reflected_heap(b,x,d,s);
    publish_fault(b,x,d,s,h);
    let f=fault_bank(x.l,d,h);
    assert(frame(x,d,f,lo,0,false));
    compose_frame(x,c,d,f,lo,lo,lo);
    let out=(err,reply_store(s,h));
    assert(fault_word(x,code,d,None,b.code.len() as int,req,args,(out.0,h)));
    assert(open_run(x.l,d,code,None,0nat)==Some((d,None)));
    assert(a.code.len()<=d.3<b.code.len());
    assert(reaches(x.l,code,c,d) && reflects(b,x,f,out.1) && heap(x.l,f)==h && frame(x,c,f,lo,0,false));
    assert(faulted(a,b,x,code,c,out,lo,0,false));
}

pub(crate) type ActionFault = spec_fn(Ctx,Value,Store) -> Option<(Value,Store)>;

pub(crate) closed spec fn action_faults(a:Gen,b:Gen,f:ActionFault,r:int) -> bool {
    forall |x:Ctx,code:Seq<u32>,d:Snapshot| #[trigger] starts(a.code.len() as int,b,x,code,d)
        && 0<=r<x.l.regs.len() && f(x,d.0[r],store(b,x,d)).is_some()
        ==> faulted(a,b,x,code,d,f(x,d.0[r],store(b,x,d)).unwrap(),x.l.regs.len() as int,0,false)
}

pub(crate) closed spec fn against_fault(op:Seq<char>,flip:bool,k:Constant) -> ActionFault {
    |x:Ctx,v:Value,s:Store| if flip { raised_arithmetic(x,op,constant_value(k,x.l),v,s) }
        else { raised_arithmetic(x,op,v,constant_value(k,x.l),s) }
}

#[verifier::opaque]
pub(crate) closed spec fn unary_failure(e:Expr,g:Scope,x:Ctx,s:Store) -> Option<(Value,Store)>
    decreases e, 1int,
{
    match e {
        Expr::Unary(op,v) if op@=="-"@ || op@=="~"@ || op@=="#"@ => match eval(*v,g,x,s) {
            Some((value,t))=>raised_unary(x,op@,value,t), None=>raised_count(*v,g,x,s,2),
        },
        _=>None,
    }
}

proof fn unary_failure_excludes_normal(e:Expr,g:Scope,x:Ctx,s:Store)
    requires e is Unary,
    ensures unary_failure(e,g,x,s).is_some() ==> eval(e,g,x,s).is_none(),
{ reveal(unary_failure); }

#[verifier::spinoff_prover]
proof fn operand_truth_no_fault(e:Expr,g:Scope,x:Ctx,s:Store)
    requires operand_syntax(e).truth.is_some(),
    ensures raised(e,g,x,s).is_none(),
    decreases e,
{
    reveal_with_fuel(operand_syntax,2);
    reveal_with_fuel(operand_leaf_syntax,2);
    if folding::unfolded_number(e).is_some() { folded_cannot_raise(e,g,x,s); return; }
    match e {
        Expr::Paren(v)=>operand_truth_no_fault(*v,g,x,s),
        Expr::Unary(op,v) if op@=="not"@ => {
            raised_ops(e,g,x,s);
            operand_truth_no_fault(*v,g,x,s);
        },
        Expr::Binary(op,left,right,_) if logical(op@)=> {
            raised_ops(e,g,x,s);
            reveal(logical_failure);
            assert(operand_syntax(*left).truth==Some(op@=="and"@));
            operand_truth_no_fault(*left,g,x,s);
            if let Some((v,t))=eval(*left,g,x,s) { operand_truth_no_fault(*right,g,x,t); }
        },
        _=>no_form_raises(e,g,x,s),
    }
}

#[verifier::spinoff_prover]
proof fn no_reused_fault(e:Expr,g:Scope,x:Ctx,s:Store)
    requires operand_slot(e,g).is_some(),
    ensures raised(e,g,x,s).is_none(),
    decreases e,
{
    reveal(operand_slot);
    reveal_with_fuel(operand_syntax,2);
    reveal_with_fuel(operand_leaf_syntax,2);
    match e {
        Expr::Paren(v)=>no_reused_fault(*v,g,x,s),
        Expr::Var(..)=>local_var_no_fault(e,g,x,s),
        Expr::Binary(op,left,right,_) if logical(op@)=> {
            raised_ops(e,g,x,s);
            reveal(logical_failure);
            assert(operand_syntax(*left).truth==Some(op@=="and"@));
            operand_truth_no_fault(*left,g,x,s);
            if let Some((v,t))=eval(*left,g,x,s) { no_reused_fault(*right,g,x,t); }
        },
        _=>no_form_raises(e,g,x,s),
    }
}

#[verifier::spinoff_prover]
proof fn operand_action_fault(a:Gen,begin:Gen,m:Gen,b:Gen,child:Expr,act:ActionFault,f:M,r:int,dest:int,next:int)
    requires extended(a,begin), grows(begin,m), grows(m,b), placed(begin,m,child,r,dest,next),
        faults(begin,m,child,r,dest,false), 0<=dest<b.stack, action_faults(m,b,act,r),
        forall |x:Ctx,s:Store| #[trigger] f(x,s).is_some() ==> f(x,s)==match eval(child,a.scope,x,s) {
            Some((v,t))=>act(x,v,t), None=>raised(child,a.scope,x,s),
        },
    ensures faulting(a,b,f,dest,dest,false), next==dest ==> faulting(a,b,f,dest,255,true),
{
    grown(a,begin,m); grown(a,m,b);
    let start=a.code.len() as int;
    let low=if next==dest {255int} else {dest};
    assert forall |x:Ctx,code:Seq<u32>,c:Snapshot| #[trigger] starts(start,b,x,code,c)
        && f(x,store(b,x,c)).is_some() implies {
            let out=f(x,store(b,x,c)).unwrap();
            &&& faulted(a,b,x,code,c,out,dest,0,false)
            &&& next==dest ==> faulted(a,b,x,code,c,out,255,dest,true)
        } by {
        earlier(start,m,b,x,code,c);
        let s=store(b,x,c);
        let out=f(x,s).unwrap();
        if let Some((v,t))=eval(child,a.scope,x,s) {
            let d=run(start,m,meaning(child,a.scope),r,low,false,x,code,c);
            landed_moved(m,x,code,c,(v,t),d,r,low);
            carried_on(start,m,b,x,code,c,d,t,low);
            assert(faulted(m,b,x,code,d,out,x.l.regs.len() as int,0,false));
            fault_full_frame(m,b,x,code,d,out,low);
            prepend_fault(a,m,b,x,code,c,d,out,low,low);
            lower_fault_frame(a,b,x,code,c,out,low,dest);
            if next==dest { allow_direct_fault(a,b,x,code,c,out,255,dest); }
        } else {
            if next==dest { no_reused_fault(child,a.scope,x,s); }
            widen_fault(a,m,b,x,code,c,out,dest,0,false);
        }
    }
}

proof fn fault_full_frame(a:Gen,b:Gen,x:Ctx,code:Seq<u32>,c:Snapshot,out:(Value,Store),lo:int)
    requires faulted(a,b,x,code,c,out,x.l.regs.len() as int,0,false),
    ensures faulted(a,b,x,code,c,out,lo,0,false),
{}

#[verifier::spinoff_prover]
pub(crate) proof fn unary_faults_emitted(a:Gen,begin:Gen,m:Gen,b:Gen,e:Expr,r:int,dest:int,next:int)
    requires e is Unary, e->Unary_0@=="-"@ || e->Unary_0@=="~"@ || e->Unary_0@=="#"@,
        extended(a,begin), grows(begin,m), placed(begin,m,*e->Unary_1,r,dest,next),
        faults(begin,m,*e->Unary_1,r,dest,false), 0<=dest<b.stack,
        emitted(m,b,unary_code(e->Unary_0@),dest,r,0,false),
    ensures faulting(a,b,|x:Ctx,s:Store| unary_failure(e,a.scope,x,s),dest,dest,false),
        next==dest ==> faulting(a,b,|x:Ctx,s:Store| unary_failure(e,a.scope,x,s),dest,255,true),
{
    reveal(emitted); reveal(pushed);
    let op=e->Unary_0@;
    let f=|x:Ctx,v:Value,s:Store| raised_unary(x,op,v,s);
    assert forall |x:Ctx,code:Seq<u32>,d:Snapshot| #[trigger] starts(m.code.len() as int,b,x,code,d)
        && 0<=r<x.l.regs.len() && f(x,d.0[r],store(b,x,d)).is_some()
        implies faulted(m,b,x,code,d,f(x,d.0[r],store(b,x,d)).unwrap(),x.l.regs.len() as int,0,false) by {
        let t=store(b,x,d);
        let req=Request::Unary(unary_code(op));
        let args=seq![d.0[r],d.0[r]];
        let (err,h)=raising_reply(req,args,store_heap(t)).unwrap();
        reflected_heap(b,x,d,t);
        unary_fault_decoded(x,d,code,t,op,r,dest);
        stay(x.l,code,d);
        publish_operation_fault(m,b,x,code,d,d,d.3,x.l.regs.len() as int,t,req,args,err,h);
    }
    reveal(unary_failure);
    operand_action_fault(a,begin,m,b,*e->Unary_1,f,|x:Ctx,s:Store| unary_failure(e,a.scope,x,s),r,dest,next);
}

proof fn allow_direct_fault(a:Gen,b:Gen,x:Ctx,code:Seq<u32>,c:Snapshot,out:(Value,Store),lo:int,r:int)
    requires faulted(a,b,x,code,c,out,lo,0,false),
    ensures faulted(a,b,x,code,c,out,lo,r,true),
{}

#[verifier::spinoff_prover]
pub(crate) proof fn immediate_faults_emitted(a:Gen,b:Gen,op:Seq<char>,e:usize,flip:bool,k:i64,w:lowering::Immediate,r:int,dest:int)
    requires event(op)==Some(e), lowering::encodable(e,flip,k), lowering::correct(w,e,flip,k), grows(a,b),
        0<=dest<=255, 0<=r<=255, dest<b.stack, b.code==lowering::emitted(a.code,w,dest as u8,r as u8),
    ensures action_faults(a,b,against_fault(op,flip,Constant::Int(k)),r),
{
    reveal(math_fault_packet);
    lowering::emitted_words(a.code,w,dest as u8,r as u8);
    lowering::immediate_fields(w,e,flip,k,dest as u8,r as u8);
    let f=against_fault(op,flip,Constant::Int(k));
    assert forall |x:Ctx,code:Seq<u32>,d:Snapshot| #[trigger] starts(a.code.len() as int,b,x,code,d)
        && 0<=r<x.l.regs.len() && f(x,d.0[r],store(b,x,d)).is_some()
        implies faulted(a,b,x,code,d,f(x,d.0[r],store(b,x,d)).unwrap(),x.l.regs.len() as int,0,false) by {
        let t=store(b,x,d);
        let (left,right)=if flip {(Value::Int(k),d.0[r])} else {(d.0[r],Value::Int(k))};
        let req=Request::Arithmetic((e-6) as usize);
        let args=seq![left,right];
        let (err,h)=raising_reply(req,args,store_heap(t)).unwrap();
        reflected_heap(b,x,d,t);
        immediate_request(x.l,d,code,e,flip,k,w,dest as u8,r as u8);
        assert(binary_reply(x.l,(e-6) as usize,args,store_heap(t)).is_none());
        assert(math_fault_packet(x.l,d,code)==Some((d.3+1,req,args)));
        stay(x.l,code,d);
        publish_operation_fault(a,b,x,code,d,d,d.3+1,x.l.regs.len() as int,t,req,args,err,h);
    }
}

#[verifier::spinoff_prover]
pub(crate) proof fn indexed_faults_emitted(a:Gen,b:Gen,op:Seq<char>,e:usize,flip:bool,k:Constant,i:int,r:int,dest:int,w:u32,h:u32)
    requires event(op)==Some(e), lowering::allowed(e,flip,k is Int), grows(a,b),
        0<=dest<b.stack, 0<=r<=255, 0<=i<=255, i<a.constants.len(), same_constant(a.constants[i],k),
        b.code==a.code.push(w).push(h), tag(w)==e+16, a_of(w)==dest, b_of(w)==r,c_of(w)==i,
        tag(h)==48, a_of(h)==r,b_of(h)==i,c_of(h)==e,(h&(1u32<<15)!=0)==flip,
    ensures action_faults(a,b,against_fault(op,flip,k),r),
{
    reveal(math_fault_packet);
    let f=against_fault(op,flip,k);
    assert forall |x:Ctx,code:Seq<u32>,d:Snapshot| #[trigger] starts(a.code.len() as int,b,x,code,d)
        && 0<=r<x.l.regs.len() && f(x,d.0[r],store(b,x,d)).is_some()
        implies faulted(a,b,x,code,d,f(x,d.0[r],store(b,x,d)).unwrap(),x.l.regs.len() as int,0,false) by {
        let t=store(b,x,d);
        let v=constant_value(k,x.l);
        let (left,right)=if flip {(v,d.0[r])} else {(d.0[r],v)};
        let req=Request::Arithmetic((e-6) as usize);
        let args=seq![left,right];
        let (err,heap)=raising_reply(req,args,store_heap(t)).unwrap();
        reflected_heap(b,x,d,t);
        assert(b.constants[i]==a.constants[i]);
        pool_consumers::read_pool(b,x,code,d.3,pool_consumers::PoolUse::Arithmetic,i,k);
        let site=if zero_divisor(e,left,right) {
            assert(!flip);
            assert(zero_divisor_packet(x.l,d,code)==Some((req,args)));
            d.3
        } else {
            indexed_request(x.l,d,code,e,flip,dest,r,i);
            assert(binary_reply(x.l,(e-6) as usize,args,store_heap(t)).is_none());
            d.3+1
        };
        assert(math_fault_packet(x.l,d,code)==Some((site,req,args)));
        stay(x.l,code,d);
        publish_operation_fault(a,b,x,code,d,d,site,x.l.regs.len() as int,t,req,args,err,heap);
    }
}

pub(crate) open spec fn arithmetic_faults(a:Gen,b:Gen,e:Expr,dest:int) -> bool {
    faulting(a,b,|x:Ctx,s:Store| raised_arithmetic_expr(e,a.scope,x,s),dest,if dest<a.top {255int} else {dest},dest<a.top)
}

pub(crate) proof fn finish_arithmetic_fault(a:Gen,b:Gen,e:Expr,dest:int)
    requires e is Binary, !known(e->Binary_0@), !logical(e->Binary_0@), arithmetic_faults(a,b,e,dest),
    ensures faults(a,b,e,dest,if dest<a.top {255int} else {dest},dest<a.top),
{
    assert forall |x:Ctx,code:Seq<u32>,c:Snapshot| #[trigger] starts(a.code.len() as int,b,x,code,c)
        implies raised(e,a.scope,x,store(b,x,c))==raised_arithmetic_expr(e,a.scope,x,store(b,x,c)) by {
        raised_ops(e,a.scope,x,store(b,x,c));
    }
}

pub(crate) proof fn finish_unary_fault(a:Gen,b:Gen,e:Expr,dest:int,next:int)
    requires e is Unary, e->Unary_0@!="not"@, dest<a.top ==> next==dest,
        faulting(a,b,|x:Ctx,s:Store| unary_failure(e,a.scope,x,s),dest,dest,false),
        next==dest ==> faulting(a,b,|x:Ctx,s:Store| unary_failure(e,a.scope,x,s),dest,255,true),
    ensures faults(a,b,e,dest,if dest<a.top {255int} else {dest},dest<a.top),
{
    assert forall |x:Ctx,code:Seq<u32>,c:Snapshot| #[trigger] starts(a.code.len() as int,b,x,code,c)
        implies raised(e,a.scope,x,store(b,x,c))==unary_failure(e,a.scope,x,store(b,x,c)) by {
        raised_ops(e,a.scope,x,store(b,x,c));
    }
}

pub(crate) proof fn rebase_arithmetic_fault(a:Gen,m:Gen,b:Gen,e:Expr,dest:int)
    requires extended(a,m), grows(m,b), arithmetic_faults(m,b,e,dest),
    ensures arithmetic_faults(a,b,e,dest),
{
    rebase_fault(a,m,b,|x:Ctx,s:Store| raised_arithmetic_expr(e,m.scope,x,s),dest,
        if dest<a.top {255int} else {dest},dest<a.top);
}

#[verifier::spinoff_prover]
pub(crate) proof fn literal_arithmetic_fault(a:Gen,begin:Gen,m:Gen,b:Gen,e:Expr,flip:bool,k:Constant,r:int,dest:int,next:int)
    requires e is Binary, event(e->Binary_0@).is_some(), k is Int || k is Float,
        folding::unfolded_number(if flip {*e->Binary_1} else {*e->Binary_2})==Some(folding::number_constant(k)),
        extended(a,begin), grows(begin,m), grows(m,b), 0<=dest<b.stack,
        placed(begin,m,if flip {*e->Binary_2} else {*e->Binary_1},r,dest,next),
        faults(begin,m,if flip {*e->Binary_2} else {*e->Binary_1},r,dest,false), action_faults(m,b,against_fault(e->Binary_0@,flip,k),r),
    ensures arithmetic_faults(a,b,e,dest),
{
    reveal(raised_arithmetic_expr);
    let left=*e->Binary_1;
    let right=*e->Binary_2;
    let child=if flip {right} else {left};
    let op=e->Binary_0@;
    let f=|x:Ctx,s:Store| raised_arithmetic_expr(e,a.scope,x,s);
    let act=against_fault(op,flip,k);
    let g=a.scope;
    let number=folding::number_constant(k);
    assert forall |x:Ctx,s:Store| #[trigger] f(x,s).is_some() implies f(x,s)==match eval(child,g,x,s) {
        Some((v,t))=>act(x,v,t), None=>raised(child,g,x,s),
    } by {
        assert(constant_value(k,x.l)==number);
        if flip {
            folded_cannot_raise(left,g,x,s);
            folding::unfolded_agrees(left,g,x,s,number);
            folding::numeral_operand(left,g);
        } else if let Some((v,t))=eval(left,g,x,s) {
            folded_cannot_raise(right,g,x,t);
            folding::unfolded_agrees(right,g,x,t,number);
            operand_syntax_agrees(left,g,x,s,v,t);
        }
    }
    operand_action_fault(a,begin,m,b,child,act,f,r,dest,next);
}

pub(crate) closed spec fn register_faults(a:Gen,b:Gen,op:Seq<char>,l:int,r:int) -> bool {
    forall |x:Ctx,code:Seq<u32>,d:Snapshot| #[trigger] starts(a.code.len() as int,b,x,code,d)
        && 0<=l<x.l.regs.len() && 0<=r<x.l.regs.len()
        && raised_arithmetic(x,op,d.0[l],d.0[r],store(b,x,d)).is_some()
        ==> faulted(a,b,x,code,d,raised_arithmetic(x,op,d.0[l],d.0[r],store(b,x,d)).unwrap(),x.l.regs.len() as int,0,false)
}

pub(crate) closed spec fn relation_faults(a:Gen,b:Gen,op:Seq<char>,l:int,r:int) -> bool {
    forall |x:Ctx,code:Seq<u32>,d:Snapshot| #[trigger] starts(a.code.len() as int,b,x,code,d)
        && 0<=l<x.l.regs.len() && 0<=r<x.l.regs.len()
        && raised_comparison(x,op,d.0[l],d.0[r],store(b,x,d)).is_some()
        ==> faulted(a,b,x,code,d,raised_comparison(x,op,d.0[l],d.0[r],store(b,x,d)).unwrap(),x.l.regs.len() as int,0,false)
}

#[verifier::spinoff_prover]
proof fn comparison_word_fault(a:Gen,b:Gen,x:Ctx,code:Seq<u32>,c:Snapshot,d:Snapshot,op:Seq<char>,v:Value,w:Value,s:Store,lo:int)
    requires a.code.len()<=d.3<b.code.len()<=code.len(), 57<=tag(code[d.3])<=65,
        reaches(x.l,code,c,d), frame(x,c,d,lo,0,false), reflects(b,x,d,s),
        comparison_operands(x.l,d,code[d.3])==Some((comparison_event(op).unwrap(),
            if op==">"@ || op==">="@ {w} else {v}, if op==">"@ || op==">="@ {v} else {w})),
        raised_comparison(x,op,v,w,s).is_some(),
    ensures faulted(a,b,x,code,c,raised_comparison(x,op,v,w,s).unwrap(),lo,0,false),
{
    let req=Request::Compare(comparison_event(op).unwrap());
    let args=if op==">"@ || op==">="@ {seq![w,v]} else {seq![v,w]};
    let (err,h)=raising_reply(req,args,store_heap(s)).unwrap();
    reflected_heap(b,x,d,s);
    comparison_fault_decoded(x,d,code,s,op,v,w);
    publish_operation_fault(a,b,x,code,c,d,d.3,lo,s,req,args,err,h);
}

pub(crate) proof fn extend_operand_fault(a:Gen,m:Gen,n:Gen,b:Gen,e:Expr,r:int,lo:int)
    requires extended(a,m), grows(m,n), grows(n,b), faults(m,n,e,r,lo,false),
    ensures faults(a,b,e,r,lo,false),
{
    let start=a.code.len() as int;
    assert forall |x:Ctx,code:Seq<u32>,c:Snapshot| #[trigger] starts(start,b,x,code,c)
        && raised(e,a.scope,x,store(b,x,c)).is_some()
        implies faulted(a,b,x,code,c,raised(e,a.scope,x,store(b,x,c)).unwrap(),lo,0,false) by {
        earlier(start,n,b,x,code,c);
        widen_fault(a,n,b,x,code,c,raised(e,a.scope,x,store(b,x,c)).unwrap(),lo,0,false);
    }
}

pub(crate) proof fn bound_operand_no_fault(a:Gen,b:Gen,e:Expr,r:int,lo:int,up:Option<int>)
    requires grows(a,b), e is Var, match up {
        Some(i)=>captures(b,e->Var_0@,i) && slot(e->Var_0@,a.scope).is_none(),
        None=>slot(e->Var_0@,a.scope).is_some(),
    },
    ensures faults(a,b,e,r,lo,false),
{
    assert forall |x:Ctx,code:Seq<u32>,c:Snapshot| #[trigger] starts(a.code.len() as int,b,x,code,c)
        implies raised(e,a.scope,x,store(b,x,c)).is_none() by {
        if let Some(i)=up { super::super::served(x,b,e->Var_0@,i); }
    }
}

proof fn literal_compare_word(a:Gen,m:Gen,b:Gen,x:Ctx,code:Seq<u32>,c:Snapshot,d:Snapshot,op:Seq<char>,k:Constant,r:int,lo:int,jump:bool,s:Store)
    requires grows(a,m), pushed(m,b,b.code.last()), starts(a.code.len() as int,b,x,code,c),
        moved(x,code,c,d,m.code.len() as int,lo), reflects(m,x,d,s), known(op),
        0<=r<x.l.regs.len(), against_encoded(b.code.last(),m,op,r,k,jump),
        raised_comparison(x,op,d.0[r],constant_value(k,x.l),s).is_some(),
    ensures faulted(a,b,x,code,c,raised_comparison(x,op,d.0[r],constant_value(k,x.l),s).unwrap(),lo,0,false),
{
    reveal(pushed);
    let w=code[d.3];
    if tag(w)==60 { pool_consumers::read_pool(m,x,seq![w],0,pool_consumers::PoolUse::Compare,b_of(w),k); }
    else { branch::small_tags(op); }
    comparison_word_fault(a,b,x,code,c,d,op,d.0[r],constant_value(k,x.l),s,lo);
}

#[verifier::spinoff_prover]
pub(in crate::bindings::interleave::expression) proof fn literal_compare_fault(a:Gen,m:Gen,b:Gen,e:Expr,op:Seq<char>,var:Expr,lit:Expr,swap:bool,k:Constant,r:int,lo:int,jump:bool)
    requires swapped(e,var,lit,swap), reorders(e->Binary_0@,op,swap), stands_constant(lit,k),
        operand_slot(lit,a.scope).is_none(), quiet_literal(lit), grows(a,m), pushed(m,b,b.code.last()),
        against_encoded(b.code.last(),m,op,r,k,jump), faults(a,m,var,r,lo,false),
        yields(a.code.len() as int,m,meaning(var,a.scope),r,lo,false)
            || yields(a.code.len() as int,m,meaning(var,a.scope),r,255,false),
    ensures comparison_faults(a,b,e,lo),
{
    grown(a,m,b);
    let start=a.code.len() as int;
    let mm=meaning(var,a.scope);
    let low=if yields(start,m,mm,r,lo,false) {lo} else {255int};
    let f=|x:Ctx,s:Store| comparison_failure(e,a.scope,x,s);
    assert forall |x:Ctx,code:Seq<u32>,c:Snapshot| #[trigger] starts(start,b,x,code,c)
        && f(x,store(b,x,c)).is_some() implies faulted(a,b,x,code,c,f(x,store(b,x,c)).unwrap(),lo,0,false) by {
        earlier(start,m,b,x,code,c);
        let s=store(b,x,c);
        literal_comparison_failure(e,op,var,lit,k,swap,a.scope,x,s);
        let out=f(x,s).unwrap();
        if let Some((v,t))=eval(var,a.scope,x,s) {
            let d=run(start,m,mm,r,low,false,x,code,c);
            landed_moved(m,x,code,c,(v,t),d,r,low);
            moved_down(x,code,c,d,m.code.len() as int,low,lo);
            literal_compare_word(a,m,b,x,code,c,d,op,k,r,lo,jump,t);
        } else { widen_fault(a,m,b,x,code,c,out,lo,0,false); }
    }
}

pub(crate) proof fn late_equality_fault(a:Gen,m:Gen,b:Gen,e:Expr,k:Constant,swap:bool,r:int,lo:int)
    requires e is Binary, e->Binary_0@=="=="@ || e->Binary_0@=="~="@,
        reorders(e->Binary_0@,e->Binary_0@,swap), grows(a,m), grows(m,b),
        quiet_literal(if swap {*e->Binary_1} else {*e->Binary_2}),
        stands_constant(if swap {*e->Binary_1} else {*e->Binary_2},k),
        operand_slot(if swap {*e->Binary_1} else {*e->Binary_2},a.scope).is_none(),
        faults(a,m,if swap {*e->Binary_2} else {*e->Binary_1},r,lo,false),
    ensures comparison_faults(a,b,e,lo),
{
    let start=a.code.len() as int;
    let f=|x:Ctx,s:Store| comparison_failure(e,a.scope,x,s);
    let var=if swap {*e->Binary_2} else {*e->Binary_1};
    let lit=if swap {*e->Binary_1} else {*e->Binary_2};
    let op=e->Binary_0@;
    assert forall |x:Ctx,code:Seq<u32>,c:Snapshot| #[trigger] starts(start,b,x,code,c)
        && f(x,store(b,x,c)).is_some() implies faulted(a,b,x,code,c,f(x,store(b,x,c)).unwrap(),lo,0,false) by {
        let s=store(b,x,c);
        literal_comparison_failure(e,op,var,lit,k,swap,a.scope,x,s);
        assert(eval(var,a.scope,x,s).is_none());
        earlier(start,m,b,x,code,c);
        widen_fault(a,m,b,x,code,c,f(x,s).unwrap(),lo,0,false);
    }
}

#[verifier::spinoff_prover]
pub(crate) proof fn register_literal_compare_fault(a:Gen,m:Gen,b:Gen,e:Expr,op:Seq<char>,var:Expr,lit:Expr,swap:bool,k:Constant,r:int,lo:int)
    requires swapped(e,var,lit,swap), reorders(e->Binary_0@,op,swap), stands_constant(lit,k), quiet_literal(lit),
        operand_slot(lit,a.scope).is_none(), operand_slot(var,a.scope)==Some(r as usize), 0<=r<a.top<=lo,
        grows(a,m), grows(m,b), lo<b.stack,
        paired(a.code.len() as int,m,meaning(var,a.scope),meaning(lit,a.scope),r,lo,lo), relation_faults(m,b,op,r,lo),
    ensures comparison_faults(a,b,e,lo),
{
    grown(a,m,b);
    let start=a.code.len() as int;
    let f=|x:Ctx,s:Store| comparison_failure(e,a.scope,x,s);
    assert forall |x:Ctx,code:Seq<u32>,c:Snapshot| #[trigger] starts(start,b,x,code,c)
        && f(x,store(b,x,c)).is_some() implies faulted(a,b,x,code,c,f(x,store(b,x,c)).unwrap(),lo,0,false) by {
        earlier(start,m,b,x,code,c);
        let s=store(b,x,c);
        literal_comparison_failure(e,op,var,lit,k,swap,a.scope,x,s);
        no_reused_fault(var,a.scope,x,s);
        let (v,t)=eval(var,a.scope,x,s).unwrap();
        assert(eval(lit,a.scope,x,t).is_some()) by {
            reveal(comparison_failure);
            quiet_literal_no_fault(lit,a.scope,x,s);
            quiet_literal_no_fault(lit,a.scope,x,t);
            operand_syntax_agrees(var,a.scope,x,s,v,t);
        }
        let (w,u)=eval(lit,a.scope,x,t).unwrap();
        let d=choose |d:Snapshot| #[trigger] lands(m,x,code,c,(w,u),d,lo,lo,false)
            && 0<=r<x.l.regs.len() && d.0[r]==operand_value(u,r,v);
        operand_syntax_agrees(var,a.scope,x,s,v,t);
        landed_moved(m,x,code,c,(w,u),d,lo,lo);
        carried_on(start,m,b,x,code,c,d,u,lo);
        prepend_fault(a,m,b,x,code,c,d,f(x,s).unwrap(),lo,x.l.regs.len() as int);
    }
}

#[verifier::spinoff_prover]
pub(crate) proof fn relation_faults_emitted(a:Gen,t:Gen,b:Gen,op:Seq<char>,jump:bool,l:int,r:int,w:u32)
    requires known(op), 0<=l<=255, 0<=r<=255, w==branch::relation_word(op,l as u8,r as u8,jump),
        pushed(a,t,w), grows(t,b),
    ensures relation_faults(a,b,op,l,r),
{
    reveal(pushed);
    grown(a,t,b);
    branch::relation_word_fields(op,l as u8,r as u8,jump);
    assert forall |x:Ctx,code:Seq<u32>,d:Snapshot| #[trigger] starts(a.code.len() as int,b,x,code,d)
        && 0<=l<x.l.regs.len() && 0<=r<x.l.regs.len()
        && raised_comparison(x,op,d.0[l],d.0[r],store(b,x,d)).is_some()
        implies faulted(a,b,x,code,d,raised_comparison(x,op,d.0[l],d.0[r],store(b,x,d)).unwrap(),x.l.regs.len() as int,0,false) by {
        stay(x.l,code,d);
        comparison_word_fault(a,b,x,code,d,d,op,d.0[l],d.0[r],store(b,x,d),x.l.regs.len() as int);
    }
}

#[verifier::spinoff_prover]
pub(crate) proof fn register_faults_emitted(a:Gen,b:Gen,op:Seq<char>,e:usize,dest:int,l:int,r:int)
    requires event(op)==Some(e), 6<=e<=17, grows(a,b), 0<=dest<b.stack, dest<=255, 0<=l<=255, 0<=r<=255,
        b.code==a.code.push(lowering::packed((e+28) as u32,dest as u8,l as u8,r as u8))
            .push(lowering::packed(46,l as u8,r as u8,e as u8)),
    ensures register_faults(a,b,op,l,r),
{
    let start=a.code.len() as int;
    assert forall |x:Ctx,code:Seq<u32>,d:Snapshot| #[trigger] starts(start,b,x,code,d)
        && 0<=l<x.l.regs.len() && 0<=r<x.l.regs.len()
        && raised_arithmetic(x,op,d.0[l],d.0[r],store(b,x,d)).is_some()
        implies faulted(a,b,x,code,d,raised_arithmetic(x,op,d.0[l],d.0[r],store(b,x,d)).unwrap(),x.l.regs.len() as int,0,false) by {
        let s=store(b,x,d);
        let req=Request::Arithmetic((e-6) as usize);
        let args=seq![d.0[l],d.0[r]];
        let (err,h)=raising_reply(req,args,store_heap(s)).unwrap();
        reflected_heap(b,x,d,s);
        register_arithmetic_fault(x,d,code,s,op,e,dest as u8,l as u8,r as u8);
        let pc=if zero_divisor(e,d.0[l],d.0[r]) {d.3} else {d.3+1};
        stay(x.l,code,d);
        publish_operation_fault(a,b,x,code,d,d,pc,x.l.regs.len() as int,s,req,args,err,h);
    }
}

#[verifier::spinoff_prover]
pub(crate) proof fn local_arithmetic_fault(a:Gen,b:Gen,e:Expr,l:int,r:int,dest:int)
    requires grows(a,b), e is Binary, event(e->Binary_0@).is_some(), 0<=dest<b.stack,
        operand_slot(*e->Binary_1,a.scope)==Some(l as usize), 0<=l<a.top,
        operand_slot(*e->Binary_2,a.scope)==Some(r as usize), 0<=r<a.top, register_faults(a,b,e->Binary_0@,l,r),
    ensures arithmetic_faults(a,b,e,dest),
{
    reveal(raised_arithmetic_expr);
    let start=a.code.len() as int;
    let f=|x:Ctx,s:Store| raised_arithmetic_expr(e,a.scope,x,s);
    let low=if dest<a.top {255int} else {dest};
    assert forall |x:Ctx,code:Seq<u32>,c:Snapshot| #[trigger] starts(start,b,x,code,c)
        && f(x,store(b,x,c)).is_some() implies faulted(a,b,x,code,c,f(x,store(b,x,c)).unwrap(),low,
            if dest<a.top {dest} else {0},dest<a.top) by {
        let s=store(b,x,c);
        let left=*e->Binary_1;
        let right=*e->Binary_2;
        no_reused_fault(left,a.scope,x,s);
        let (v,t)=eval(left,a.scope,x,s).unwrap();
        operand_syntax_agrees(left,a.scope,x,s,v,t);
        no_reused_fault(right,a.scope,x,t);
        let (w,u)=eval(right,a.scope,x,t).unwrap();
        operand_syntax_agrees(right,a.scope,x,t,w,u);
        assert(v==c.0[l] && w==c.0[r]);
        let out=f(x,s).unwrap();
        fault_full_frame(a,b,x,code,c,out,low);
        if dest<a.top { allow_direct_fault(a,b,x,code,c,out,low,dest); }
    }
}

#[verifier::spinoff_prover]
pub(crate) proof fn late_arithmetic_fault(a:Gen,begin:Gen,m:Gen,n:Gen,b:Gen,e:Expr,k:Constant,l:int,r:int,dest:int)
    requires e is Binary, event(e->Binary_0@).is_some(), a.top<=dest<b.stack, dest<=l,
        extended(a,begin), grows(begin,m), grows(m,n), grows(n,b),
        k is Int || k is Float, folding::unfolded_number(*e->Binary_1)==Some(folding::number_constant(k)),
        operand_slot(*e->Binary_1,a.scope).is_none(), faults(begin,m,*e->Binary_2,r,dest,false),
        paired(a.code.len() as int,n,constant(k),meaning(*e->Binary_2,a.scope),l,r,dest),
        register_faults(n,b,e->Binary_0@,l,r),
    ensures arithmetic_faults(a,b,e,dest),
{
    reveal(raised_arithmetic_expr);
    let start=a.code.len() as int;
    let left=*e->Binary_1;
    let right=*e->Binary_2;
    let f=|x:Ctx,s:Store| raised_arithmetic_expr(e,a.scope,x,s);
    grown(a,begin,m); grown(a,m,n); grown(a,n,b); grown(m,n,b);
    assert forall |x:Ctx,code:Seq<u32>,c:Snapshot| #[trigger] starts(start,b,x,code,c)
        && f(x,store(b,x,c)).is_some() implies faulted(a,b,x,code,c,f(x,store(b,x,c)).unwrap(),dest,0,false) by {
        let s=store(b,x,c);
        let out=f(x,s).unwrap();
        folded_cannot_raise(left,a.scope,x,s);
        assert(eval(left,a.scope,x,s).is_some());
        folding::unfolded_agrees(left,a.scope,x,s,folding::number_constant(k));
        if let Some((w,t))=eval(right,a.scope,x,s) {
            earlier(start,n,b,x,code,c);
            let v=constant_value(k,x.l);
            assert(constant(k)(x,s)==Some((v,s)));
            let d=choose |d:Snapshot| #[trigger] lands(n,x,code,c,(w,t),d,r,dest,false)
                && 0<=l<x.l.regs.len() && d.0[l]==operand_value(t,l,v);
            landed_moved(n,x,code,c,(w,t),d,r,dest);
            carried_on(start,n,b,x,code,c,d,t,dest);
            assert(a.top<=dest<=l);
            assert(d.0[l]==v);
            prepend_fault(a,n,b,x,code,c,d,out,dest,x.l.regs.len() as int);
        } else {
            earlier(start,m,b,x,code,c);
            assert(faulted(a,m,x,code,c,out,dest,0,false));
            widen_fault(a,m,b,x,code,c,out,dest,0,false);
        }
    }
}

#[verifier::spinoff_prover]
pub(crate) proof fn canonical_binary_fault(a:Gen,begin:Gen,m:Gen,n:Gen,b:Gen,e:Expr,l:int,r:int,dest:int,hi:int,next:int)
    requires e is Binary, event(e->Binary_0@).is_some() || known(e->Binary_0@), a.top<=dest<=hi, dest<b.stack,
        extended(a,begin), grows(begin,m), grows(m,n), grows(n,b),
        placed(begin,m,*e->Binary_1,l,dest,hi), placed(m,n,*e->Binary_2,r,hi,next),
        faults(begin,m,*e->Binary_1,l,dest,false), faults(m,n,*e->Binary_2,r,hi,false),
        event(e->Binary_0@).is_some() ==> register_faults(n,b,e->Binary_0@,l,r),
        known(e->Binary_0@) ==> relation_faults(n,b,e->Binary_0@,l,r),
    ensures event(e->Binary_0@).is_some() ==> arithmetic_faults(a,b,e,dest),
        event(e->Binary_0@).is_none() ==> comparison_faults(a,b,e,dest),
{
    reveal(raised_arithmetic_expr); reveal(comparison_failure);
    let start=a.code.len() as int;
    let left=*e->Binary_1;
    let right=*e->Binary_2;
    let low1=if hi==dest {255int} else {dest};
    let low2=if next==hi {255int} else {hi};
    grown(a,begin,m); grown(a,m,n); grown(a,n,b); grown(m,n,b);
    pair(start,m,n,meaning(left,a.scope),meaning(right,a.scope),l,r,low1,low2,dest);
    let f=if event(e->Binary_0@).is_some() {
        |x:Ctx,s:Store| raised_arithmetic_expr(e,a.scope,x,s)
    } else { |x:Ctx,s:Store| comparison_failure(e,a.scope,x,s) };
    assert forall |x:Ctx,code:Seq<u32>,c:Snapshot| #[trigger] starts(start,b,x,code,c)
        && f(x,store(b,x,c)).is_some() implies faulted(a,b,x,code,c,f(x,store(b,x,c)).unwrap(),dest,0,false) by {
        let s=store(b,x,c);
        let out=f(x,s).unwrap();
        if let Some((v,t))=eval(left,a.scope,x,s) {
            if let Some((w,u))=eval(right,a.scope,x,t) {
                earlier(start,n,b,x,code,c);
                let d=choose |d:Snapshot| #[trigger] lands(n,x,code,c,(w,u),d,r,dest,false)
                    && 0<=l<x.l.regs.len() && d.0[l]==operand_value(u,l,v);
                landed_moved(n,x,code,c,(w,u),d,r,dest);
                carried_on(start,n,b,x,code,c,d,u,dest);
                assert(operand_read(left,a.scope,u,v)==d.0[l]);
                prepend_fault(a,n,b,x,code,c,d,out,dest,x.l.regs.len() as int);
            } else {
                earlier(start,m,b,x,code,c);
                let d=run(start,m,meaning(left,a.scope),l,low1,false,x,code,c);
                landed_moved(m,x,code,c,(v,t),d,l,low1);
                moved_down(x,code,c,d,m.code.len() as int,low1,dest);
                carried_on(start,m,b,x,code,c,d,t,dest);
                earlier(m.code.len() as int,n,b,x,code,d);
                assert(out==raised(right,a.scope,x,t).unwrap());
                widen_fault(m,n,b,x,code,d,out,hi,0,false);
                prepend_fault(a,m,b,x,code,c,d,out,dest,hi);
            }
        } else {
            earlier(start,m,b,x,code,c);
            assert(faulted(a,m,x,code,c,out,dest,0,false));
            widen_fault(a,m,b,x,code,c,out,dest,0,false);
        }
    }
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
    assert(fault_word(x,code,d,None,b.code.len() as int,req,args,(out.0,h)));
    assert(open_run(x.l,d,code,None,0)==Some((d,None)));
    assert(faulted(a,b,x,code,c,out,lo,0,false));
}

#[verifier::spinoff_prover]
pub(crate) proof fn retarget_fault(a:Gen,read:Gen,ready:Gen,edit:Gen,b:Gen,f:M,from:int,to:int,at:int)
    requires grows(a,read), grows(read,ready), read.code==ready.code, grows(edit,b), sane(edit),
        a.code.len()<=at, result_suffix(read,from,at), retargeted(ready,edit,a.code.len() as int,from,to),
        a.top<=from<to<b.stack,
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
            #![trigger open_run(x.l,first,probe,None,n), fault_word(x,probe,d,top,read.code.len() as int,req,args,(out.0,h))]
            reaches(x.l,probe,c,first) && open_run(x.l,first,probe,None,n)==Some((d,top))
            && a.code.len()<=d.3<read.code.len() && fault_word(x,probe,d,top,read.code.len() as int,req,args,(out.0,h))
            && reflects(read,x,fault_bank(x.l,d,h),out.1) && heap(x.l,fault_bank(x.l,d,h))==h
            && frame(x,c,fault_bank(x.l,d,h),from,0,false);
        reveal(math_fault_packet);
        assert(d.3<=at);
        retarget::probe_fault_open(x.l,original,code,first,d,None,top,at,cut,n);
        let fuel=choose |fuel:nat| #[trigger] world_trace(x.l,c,probe,fuel)==Some(first);
        retarget::probe_fault_trace(x.l,original,code,c,first,at,cut,fuel);
        if operation_fault_word(x,probe,d,read.code.len() as int,req,args,(out.0,h)) {
            let (pc,_,_)=math_fault_packet(x.l,d,probe).unwrap();
            let w=probe[d.3];
            if d.3!=at { assert(w==code[d.3]); }
            else { assert(a_of(code[at])<x.l.regs.len()); }
            if 21<=tag(w)<=45 {
                assert(d.3+1<read.code.len());
                assert(d.3+1!=at);
                assert(probe[d.3+1]==code[d.3+1]);
            }
            retained_math_packet(x.l,d,probe,code,pc,req,args);
        } else if d.3==at {
            assert(!call_fault_word(x,probe,d,top,req,args,(out.0,h)));
            assert(index_fault_word(x,probe,d,req,args,(out.0,h)));
            assert(11<=tag(probe[at])<=14);
            assert(lindex_within(x.l,to));
            let old=bind::decode_spec(probe[at]);
            assert(bind::decode_spec(code[at])==bind::Action::Load(to as usize,old->Load_1,old->Load_2,false));
            assert(index_fault_word(x,code,d,req,args,(out.0,h)));
        } else { assert(probe[d.3]==code[d.3]); }
        assert(fault_word(x,code,d,top,b.code.len() as int,req,args,(out.0,h)));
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
proof fn method_lookup_after_receiver(a:Gen,m:Gen,named:Gen,b:Gen,r:int,base:int,k:int,
    direct:bool,sized:Gen,loaded:Gen,copied:Gen,x:Ctx,code:Seq<u32>,c:Snapshot,d:Snapshot,u:Store,rf:Ref)
    requires a.top<=base, grows(a,m), grows(m,b), grows(a,b), extended(m,named),
        0<=k<named.constants.len(), named.constants[k] is Bytes, 0<=r<=base, 0<=base, base+1<named.stack,
        direct ==> emitted(named,b,20,base,r,k,false),
        !direct ==> extended(named,sized) && base+2<sized.stack && index_load(sized,loaded,base+2,k)
            && emitted(loaded,copied,0,base+1,r,0,false) && emitted(copied,b,12,base,r,base+2,false),
        starts(a.code.len() as int,b,x,code,c), moved(x,code,c,d,m.code.len() as int,base),
        reflects(m,x,d,u), allocation_schedule(x,code,d),
        field(d.0[r],constant_value(named.constants[k],x.l))==Some(rf), raised_read(rf,u).is_some(),
    ensures faulted(a,b,x,code,c,raised_read(rf,u).unwrap(),base,0,false),
{
    if !direct { grown(loaded,copied,b); grown(sized,loaded,b); grown(named,sized,b); }
    let n=x.l.regs.len() as int;
    let rec=d.0[r];
    let key=constant_value(named.constants[k],x.l);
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
}

#[verifier::spinoff_prover]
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
    assert forall |x:Ctx,code:Seq<u32>,c:Snapshot| #[trigger] starts(start,b,x,code,c)
        && f(x,store(b,x,c)).is_some() implies faulted(a,b,x,code,c,f(x,store(b,x,c)).unwrap(),base,0,false) by {
        earlier(start,m,b,x,code,c);
        let s=store(b,x,c);
        if let Some((rec,u))=eval(obj,a.scope,x,s) {
            let key=text(x.l,vstd::utf8::encode_utf8(name));
            let rf=field(rec,key).unwrap();
            let low=if next==base {255int} else {base};
            let d=run(start,m,meaning(obj,a.scope),r,low,false,x,code,c);
            landed_moved(m,x,code,c,(rec,u),d,r,low);
            moved_down(x,code,c,d,m.code.len() as int,low,base);
            method_lookup_after_receiver(a,m,named,b,r,base,k,direct,sized,loaded,copied,x,code,c,d,u,rf);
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
    assert(fault_word(x,code,d,top,b.code.len() as int,req,args,(out.0,h)));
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
