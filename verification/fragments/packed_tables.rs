//! Source constructor batches in the single emitted image's layout.
use super::*;
use super::calls::public_values;
use super::indices::{evaluated,evaluated_operand_pair};
use super::writes::paired_put;
use super::super::super::reply_frame::{public_clock,public_log_entry,public_outside};
use table_lowering::{Progress,constructor_out,eval_table,expanded_result,field_progress,open_field,record_value,source_constructor,source_prefix};
use table_lowering::{array_progress_view,expanded_result_view,open_fields_nonempty,record_progress_view,record_view,table_progress_view,table_queue_view};

verus! {

#[verifier::spinoff_prover]
proof fn paired_publish(v:Views,id:usize,base:int,vs:Seq<Value>,n:nat,s:Store,t:Store)
    requires related_stores(v,s,t), id!=v.private, n<=vs.len(), !vs.contains(Value::Table(v.private)),
    ensures related_stores(v,Store{log:bind::constructor::publish_values(s.log,id,base,vs,n),..s},
        Store{log:bind::constructor::publish_values(t.log,id,base,vs,n),..t}),
    decreases n,
{
    use bind::constructor::{publish_empty,publish_next,publish_values};
    if n==0 { publish_empty(s.log,id,base,vs); publish_empty(t.log,id,base,vs); }
    else {
        let k=(n-1) as nat;
        let a=Store{log:publish_values(s.log,id,base,vs,k),..s};
        let b=Store{log:publish_values(t.log,id,base,vs,k),..t};
        paired_publish(v,id,base,vs,k,s,t);
        let e=Entry::Write {at:Address {table:id,key:Value::Int((base+n) as i64)},value:vs[n-1]};
        assert(vs.contains(vs[n-1]));
        public_log_entry(v.private,store_heap(b),e);
        public_outside(v.private,store_heap(b));
        public_clock(v.private,store_heap(b),b.id);
        publish_next(s.log,id,base,vs,k);
        publish_next(t.log,id,base,vs,k);
        crate::bindings::capture::open_after(a.log,e);
        crate::bindings::capture::open_after(b.log,e);
        let aa=Store{log:a.log.push(e),..a};
        let bb=Store{log:b.log.push(e),..b};
        assert(store_heap(aa)==(Heap{log:aa.log,..store_heap(a)})) by {reveal(store_heap);}
        assert(store_heap(bb)==(Heap{log:bb.log,..store_heap(b)})) by {reveal(store_heap);}
        assert(related_stores(v,aa,bb));
    }
}

spec fn paired_progress(v:Views,h:Option<Progress>,p:Option<Progress>) -> bool {
    if let Some(b)=p {
        &&& h.is_some()
        &&& h.unwrap().stored==b.stored && h.unwrap().queued==b.queued
        &&& !b.queued.contains(Value::Table(v.private))
        &&& related_stores(v,h.unwrap().mem,b.mem)
    } else {true}
}

#[verifier::opaque]
spec fn field_law(v:Views,f:(Option<Expr>,Expr),g:Scope) -> bool {
    &&& expr_law(v,f.1) && (!live_name(v,g) || confined_expr(v.name,f.1))
    &&& (f.0.is_some() ==> expr_law(v,f.0.unwrap()) && (!live_name(v,g) || confined_expr(v.name,f.0.unwrap())))
}

#[verifier::spinoff_prover]
proof fn paired_record(v:Views,g:Scope,q:Scope,f:(Option<Expr>,Expr),id:usize,s:Store,t:Store)
    requires aligned(v), reachable_replies(v), related_scopes(v,g,q), related_stores(v,s,t),
        id!=v.private, f.0.is_some(), field_law(v,f,g),
    ensures record_value(q,v.packed,id,f,t).is_some() ==> record_value(g,v.hidden,id,f,s).is_some()
        && related_stores(v,record_value(g,v.hidden,id,f,s).unwrap(),record_value(q,v.packed,id,f,t).unwrap()),
{
    hide(eval);
    hide(record_value);
    hide(super::super::super::statement::put_ref);
    record_view(g,v.hidden,id,f,s);
    record_view(q,v.packed,id,f,t);
    reveal(field_law);
    let key=f.0.unwrap();
    evaluated(v,key,g,q,s,t);
    if let Some((k,b))=eval(key,q,v.packed,t) {
        let (_,a)=eval(key,g,v.hidden,s).unwrap();
        evaluated(v,f.1,g,q,a,b);
        if let Some((value,p))=eval(f.1,q,v.packed,b) {
            let (_,h)=eval(f.1,g,v.hidden,a).unwrap();
            evaluated_operand_pair(v,key,g,q,s,t,a,b,h,p,k);
            reveal(field);
            paired_put(v,Ref::Field(Address{table:id,key:operand_read(key,q,p,k)}),value,h,p);
        }
    }
}

#[verifier::spinoff_prover]
proof fn paired_field(v:Views,g:Scope,q:Scope,f:(Option<Expr>,Expr),width:int,id:usize,a:Progress,b:Progress)
    requires aligned(v), reachable_replies(v), related_scopes(v,g,q), id!=v.private,
        paired_progress(v,Some(a),Some(b)), field_law(v,f,g),
    ensures paired_progress(v,field_progress(id,width,g,v.hidden,a,f),field_progress(id,width,q,v.packed,b,f)),
{
    hide(eval);
    hide(field_progress);
    hide(record_value);
    reveal(field_law);
    if f.0.is_some() {
        record_progress_view(id,width,g,v.hidden,a,f);
        record_progress_view(id,width,q,v.packed,b,f);
        paired_record(v,g,q,f,id,a.mem,b.mem);
    } else {
        array_progress_view(id,width,g,v.hidden,a,f.1);
        array_progress_view(id,width,q,v.packed,b,f.1);
        evaluated(v,f.1,g,q,a.mem,b.mem);
        if let Some((value,t))=eval(f.1,q,v.packed,b.mem) {
            let (_,s)=eval(f.1,g,v.hidden,a.mem).unwrap();
            let vs=b.queued.push(value);
            table_queue_view(id,width,a,value,s);
            table_queue_view(id,width,b,value,t);
            assert(!vs.contains(Value::Table(v.private)));
            if vs.len()==width && t.log.len()+vs.len()<=usize::MAX {
                related_log_length(v,s,t);
                paired_publish(v,id,b.stored,vs,vs.len(),s,t);
            }
        }
    }
}

#[verifier::spinoff_prover]
proof fn paired_prefix(v:Views,g:Scope,q:Scope,fs:Seq<(Option<Expr>,Expr)>,n:nat,width:int,s:Store,t:Store)
    requires aligned(v), reachable_replies(v), related_scopes(v,g,q), related_stores(v,s,t),
        t.id<usize::MAX, n<=fs.len(), forall |i:int| 0<=i<fs.len() ==> field_law(v,#[trigger] fs[i],g),
    ensures paired_progress(v,source_prefix(fs,n,width,g,v.hidden,s),source_prefix(fs,n,width,q,v.packed,t)),
    decreases n,
{
    hide(eval);
    related_clock(v,s,t);
    table_progress_view(fs,n,width,g,v.hidden,s);
    table_progress_view(fs,n,width,q,v.packed,t);
    if n==0 {
        public_clock(v.private,store_heap(t),(t.id+1) as usize);
        reveal(store_heap);
    } else {
        let k=(n-1) as nat;
        paired_prefix(v,g,q,fs,k,width,s,t);
        if let Some(b)=source_prefix(fs,k,width,q,v.packed,t) {
            let a=source_prefix(fs,k,width,g,v.hidden,s).unwrap();
            paired_field(v,g,q,fs[k as int],width,t.id,a,b);
        }
    }
}

#[verifier::spinoff_prover]
proof fn paired_fixed_table(v:Views,g:Scope,q:Scope,fs:Seq<(Option<Expr>,Expr)>,width:int,s:Store,t:Store)
    requires aligned(v), reachable_replies(v), related_scopes(v,g,q), related_stores(v,s,t), t.id<usize::MAX,
        forall |i:int| 0<=i<fs.len() ==> field_law(v,#[trigger] fs[i],g),
    ensures results(v,source_constructor(fs,width,g,v.hidden,s),source_constructor(fs,width,q,v.packed,t),
        |val:Value| val!=Value::Table(v.private)),
{
    hide(eval);
    related_clock(v,s,t);
    paired_prefix(v,g,q,fs,fs.len(),width,s,t);
    if let Some(b)=source_prefix(fs,fs.len(),width,q,v.packed,t) {
        let a=source_prefix(fs,fs.len(),width,g,v.hidden,s).unwrap();
        related_log_length(v,a.mem,b.mem);
        paired_publish(v,t.id,b.stored,b.queued,b.queued.len(),a.mem,b.mem);
    }
}

#[verifier::spinoff_prover]
proof fn paired_open_table(v:Views,g:Scope,q:Scope,fs:Seq<(Option<Expr>,Expr)>,width:int,s:Store,t:Store)
    requires aligned(v), reachable_replies(v), related_scopes(v,g,q), related_stores(v,s,t), t.id<usize::MAX,
        open_field(fs), forall |i:int| 0<=i<fs.len() ==> field_law(v,#[trigger] fs[i],g),
    ensures expanded_result(q,fs,width,v.packed,t).is_some() ==> expanded_result(g,fs,width,v.hidden,s).is_some()
        && related_stores(v,expanded_result(g,fs,width,v.hidden,s).unwrap(),expanded_result(q,fs,width,v.packed,t).unwrap()),
{
    hide(eval);
    hide(eval_all);
    hide(expanded_result);
    related_clock(v,s,t);
    open_fields_nonempty(fs);
    expanded_result_view(g,fs,width,v.hidden,s);
    expanded_result_view(q,fs,width,v.packed,t);
    let n=(fs.len()-1) as nat;
    let last=fs.last().1;
    assert(fs.last()==fs[n as int]);
    paired_prefix(v,g,q,fs,n,width,s,t);
    if let Some(b)=source_prefix(fs,n,width,q,v.packed,t) {
        let a=source_prefix(fs,n,width,g,v.hidden,s).unwrap();
        let value=fs[n as int];
        assert(field_law(v,value,g));
        assert(results(v,eval_all(last,g,v.hidden,a.mem),eval_all(last,q,v.packed,b.mem),public_values(v))) by {
            reveal(field_law);
            reveal(expr_law);
        }
        if let Some((vs,p))=eval_all(last,q,v.packed,b.mem) {
            let (_,h)=eval_all(last,g,v.hidden,a.mem).unwrap();
            related_log_length(v,h,p);
            assert(!(b.queued+vs).contains(Value::Table(v.private)));
            paired_publish(v,t.id,b.stored,b.queued+vs,b.queued.len()+vs.len(),h,p);
        }
    }
}

#[verifier::spinoff_prover]
proof fn paired_table(v:Views,e:Expr,g:Scope,q:Scope,s:Store,t:Store)
    requires e is Table, aligned(v), reachable_replies(v), related_scopes(v,g,q), related_stores(v,s,t),
        forall |i:int| 0<=i<e->Table_0.len() ==> field_law(v,#[trigger] e->Table_0@[i],g),
    ensures results(v,eval(e,g,v.hidden,s),eval(e,q,v.packed,t),|val:Value| val!=Value::Table(v.private)),
{
    hide(eval);
    related_clock(v,s,t);
    let fs=e->Table_0@;
    let w=constructor_width(v.packed,t.id);
    assert(constructor_width(v.hidden,s.id)==w) by { reveal(constructor_width); }
    assert(eval(e,g,v.hidden,s)==eval_table(fs,w,g,v.hidden,s)) by {reveal(eval);}
    assert(eval(e,q,v.packed,t)==eval_table(fs,w,q,v.packed,t)) by {reveal(eval);}
    if t.id<usize::MAX {
        if open_field(fs) { paired_open_table(v,g,q,fs,w,s,t); }
        else { paired_fixed_table(v,g,q,fs,w,s,t); }
    }
    assert(results(v,eval_table(fs,w,g,v.hidden,s),eval_table(fs,w,q,v.packed,t),|value:Value| value!=Value::Table(v.private))) by {
        reveal(eval_table);
        reveal(constructor_out);
    }
}

proof fn table_noncall(e:Expr,g:Scope,x:Ctx,s:Store)
    requires e is Table,
    ensures eval_all(e,g,x,s).is_none(), call_window(e,g,x,s).is_none(), place_of(e,g,x,s).is_none(),
{
    reveal(eval_all);
    reveal(call_window);
    reveal(place_of);
}

#[verifier::opaque]
pub(super) closed spec fn table_children(v:Views,e:Expr) -> bool {
    forall |i:int| 0<=i<e->Table_0.len() ==> ({let f=#[trigger] e->Table_0@[i];
        &&& expr_law(v,f.1)
        &&& (f.0.is_some() ==> expr_law(v,f.0.unwrap()))
    })
}

#[verifier::spinoff_prover]
proof fn table_value(v:Views,e:Expr,g:Scope,q:Scope,s:Store,t:Store)
    requires e is Table, aligned(v), reachable_replies(v), table_children(v,e),
        related_scopes(v,g,q), related_stores(v,s,t), !live_name(v,g) || confined_expr(v.name,e),
    ensures results(v,eval(e,g,v.hidden,s),eval(e,q,v.packed,t),|a:Value| a!=Value::Table(v.private)),
{
    hide(eval);
    hide(confined_expr);
    hide(expr_law);
    hide(results);
    reveal(table_children);
    if live_name(v,g) {super::super::super::vararg_scan::confined_table_fields(v.name,e);}
    assert forall |i:int| 0<=i<e->Table_0.len() implies field_law(v,#[trigger] e->Table_0@[i],g) by {
        let f=e->Table_0@[i];
        assert(expr_law(v,f.1));
        if live_name(v,g) { assert(confined_expr(v.name,f.1)); }
        if let Some(k)=f.0 {
            assert(expr_law(v,k));
            if live_name(v,g) { assert(confined_expr(v.name,k)); }
        }
        reveal(field_law);
    };
    paired_table(v,e,g,q,s,t);
}

#[verifier::spinoff_prover]
pub(super) proof fn table_form(v:Views,e:Expr)
    requires e is Table, aligned(v), reachable_replies(v), table_children(v,e),
    ensures expr_law(v,e),
{
    hide(eval);
    hide(confined_expr);
    reveal(expr_law);
    assert forall |g:Scope,q:Scope,s:Store,t:Store|
        #[trigger] related_scopes(v,g,q) && #[trigger] related_stores(v,s,t) implies ({
        &&& (!live_name(v,g) || confined_expr(v.name,e)) ==>
            results(v,eval(e,g,v.hidden,s),eval(e,q,v.packed,t),|a:Value| a!=Value::Table(v.private))
        &&& eval_all(e,q,v.packed,t).is_none() && call_window(e,q,v.packed,t).is_none() && place_of(e,q,v.packed,t).is_none()
    }) by {
        table_noncall(e,q,v.packed,t);
        if !live_name(v,g) || confined_expr(v.name,e) { table_value(v,e,g,q,s,t); }
    }
}

#[verifier::spinoff_prover]
proof fn singleton_list_result(v:Views,g:Scope,q:Scope,s:Store,t:Store,b:Block,es:Vec<Expr>)
    requires aligned(v), related_stores(v,s,t), related_scopes(v,g,q), b@==seq![Stmt::Return(es)],
        es.len()==1, es@[0] is Table, es@[0]->Table_0@==seq![(None,Expr::Int(1))],
        t.id<usize::MAX, s.log.len()==0, t.log.len()==2,
        !close_pending(s.log,s.locals.len() as int), !close_pending(t.log,t.locals.len() as int),
    ensures block_run(b,g,v.hidden,s).is_some() && block_run(b,q,v.packed,t).is_some(),
        block_run(b,q,v.packed,t).unwrap().0 is Returned,
        block_run(b,q,v.packed,t).unwrap().0->Returned_0==seq![Value::Table(t.id)],
{
    use super::super::super::statement::{return_with_values,table_before_return,opens};
    related_clock(v,s,t);
    let fs=es@[0]->Table_0@;
    let values=seq![Value::Table(t.id)];
    table_lowering::singleton_table_value(fs,g,v.hidden,s,1);
    table_lowering::singleton_table_value(fs,q,v.packed,t,1);
    assert(eval(es@[0],g,v.hidden,s)==Some((Value::Table(t.id),table_before_return(s)))
        && eval(es@[0],q,v.packed,t)==Some((Value::Table(t.id),table_before_return(t)))) by { reveal(eval); }
    assert(!opens(es@[0]));
    reveal(argument_values);
    reveal_with_fuel(evals,2);
    return_with_values(b,es,g,v.hidden,s,values,table_before_return(s));
    return_with_values(b,es,q,v.packed,t,values,table_before_return(t));
}

} // verus!
