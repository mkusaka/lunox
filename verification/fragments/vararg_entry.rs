//! Argument tails and the two visible forms of a variadic entry.
use super::*;
use super::closure_lowering::{binds_child_slot, emits_vararg_prep, vararg_prep_grows};
use super::super as vm;
use super::super::variadic;
use super::reply_frame::{fresh_entry_heap,framed_ask,framed_replies,inaccessible,private_log,private_lookup,private_write,public_heap};
use super::vararg_scan::{child_vararg_choice,confined_block};
use super::function_parameters::{padded_arg,kernels::{install_fixed_iter,install_fixed_prefix}};
use vstd::std_specs::iter::IteratorSpec;

#[path = "../../src/kernels/arguments.rs"]
mod arguments;
use arguments::{argument_gap, hole_prefix};
#[path = "../../src/kernels/vararg_entry.rs"]
pub(super) mod kernels;
#[path = "packed_equivalence.rs"]
mod packed_equivalence;

verus! {

pub(crate) open spec fn extras(args:Seq<Value>,fixed:int,variadic:bool) -> Seq<Value> {
    if variadic && fixed<args.len() { args.skip(fixed) } else { Seq::empty() }
}

// The fresh table created by table.pack: one write per position,
// followed by the count. The mutation path subsequently uses its
// current raw fields, not this initial argument list.
closed spec fn positional_fields(log:Seq<Entry>,id:usize,values:Seq<Value>) -> Seq<Entry>
    decreases values.len(),
{
    if values.len()==0 { log } else {
        positional_fields(log,id,values.drop_last()).push(Entry::Write {
            at:Address { table:id,key:Value::Int(values.len() as i64) }, value:values.last(),
        })
    }
}

pub(super) closed spec fn packed_fields(l:&Layout,log:Seq<Entry>,id:usize,values:Seq<Value>) -> Seq<Entry> {
    positional_fields(log,id,values).push(Entry::Write {
        at:Address {table:id,key:Value::Text(l.n_token,1)}, value:Value::Int(values.len() as i64),
    }).push(Entry::Metatable {table:id,meta:None})
}

proof fn pack_is_private(l:&Layout,h:Heap,id:usize,operands:Seq<Value>,values:Seq<Value>)
    requires inaccessible(id,operands,h), values.len()<=i64::MAX,
    ensures ({ let packed=Heap {log:packed_fields(l,h.log,id,values),..h};
        inaccessible(id,operands,packed) && public_heap(id,packed)==public_heap(id,h)
        && super::super::super::capture::open_slots(packed.log)==super::super::super::capture::open_slots(h.log) }),
{
    reveal(packed_fields);
    positional_is_private(h,id,operands,values);
    let positions=Heap {log:positional_fields(h.log,id,values),..h};
    let count=Entry::Write {
        at:Address {table:id,key:Value::Text(l.n_token,1)},value:Value::Int(values.len() as i64),
    };
    private_write(id,operands,positions,count);
    private_write(id,operands,Heap {log:positions.log.push(count),..positions},Entry::Metatable {table:id,meta:None});
}

proof fn positional_is_private(h:Heap,id:usize,operands:Seq<Value>,values:Seq<Value>)
    requires inaccessible(id,operands,h), values.len()<=i64::MAX,
    ensures ({ let packed=Heap {log:positional_fields(h.log,id,values),..h};
        inaccessible(id,operands,packed) && public_heap(id,packed)==public_heap(id,h)
        && super::super::super::capture::open_slots(packed.log)==super::super::super::capture::open_slots(h.log) }),
    decreases values.len(),
{
    reveal(positional_fields);
    if values.len()>0 {
        positional_is_private(h,id,operands,values.drop_last());
        let prior=Heap {log:positional_fields(h.log,id,values.drop_last()),..h};
        private_write(id,operands,prior,Entry::Write {
            at:Address {table:id,key:Value::Int(values.len() as i64)},value:values.last(),
        });
    }
}

proof fn positional_preserves_open(log:Seq<Entry>,id:usize,vs:Seq<Value>)
    ensures super::super::super::capture::open_slots(positional_fields(log,id,vs))
        ==super::super::super::capture::open_slots(log),
    decreases vs.len(),
{
    reveal(positional_fields);
    if vs.len()>0 {
        positional_preserves_open(log,id,vs.drop_last());
        super::super::super::capture::open_after(positional_fields(log,id,vs.drop_last()),Entry::Write {
            at:Address{table:id,key:Value::Int(vs.len() as i64)},value:vs.last(),
        });
    }
}

// Model of the setter: append the writes emitted by the real pack
// cursor, followed by publishing the count. The allocator supplies id.
fn pack_into_fields(l:&Layout,mut log:Vec<Entry>,id:usize,args:Vec<Value>) -> (out:Vec<Entry>)
    requires args.len()<=i64::MAX, args.len()<usize::MAX,
    ensures out@==packed_fields(l,log@,id,args@),
{
    let ghost initial=log@;
    let ghost values=args@;
    let count=args.len();
    let mut fields=kernels::PackedFields::new(args);
    let mut i=0;
    while i<count
        invariant i<=count==values.len(), values==args@,
            fields.index()==i, fields.remaining()==values.skip(i as int), fields.ready(),
            log@==positional_fields(initial,id,values.take(i as int)),
        decreases count-i,
    {
        let (index,value)=fields.next_field().unwrap();
        let item=Entry::Write {at:Address {table:id,key:Value::Int(index)},value};
        log.push(item);
        assert(values.take((i+1) as int).drop_last() =~= values.take(i as int));
        assert(values.take((i+1) as int).last()==values[i as int]);
        assert(log@==positional_fields(initial,id,values.take((i+1) as int))) by { reveal(positional_fields); }
        i+=1;
    }
    assert(values.take(count as int) =~= values);
    log.push(Entry::Write {at:Address {table:id,key:Value::Text(l.n_token,1)},value:Value::Int(count as i64)});
    log.push(Entry::Metatable {table:id,meta:None});
    log
}

proof fn positional_lookup(log:Seq<Entry>,id:usize,values:Seq<Value>,key:Value)
    requires values.len()<=i64::MAX, raw(log,Address {table:id,key})==Value::Nil,
    ensures raw(positional_fields(log,id,values),Address {table:id,key})==
        match bind::table_key(key) { Some(Value::Int(k)) if 1<=k<=values.len() => values[k as int-1], _=>Value::Nil },
    decreases values.len(),
{
    reveal(positional_fields);
    if values.len()>0 {
        let at=Address {table:id,key:Value::Int(values.len() as i64)};
        let entry=Entry::Write {at,value:values.last()};
        let before=positional_fields(log,id,values.drop_last());
        crate::bindings::last_write(before,entry,Address {table:id,key});
        if bind::table_key(key)!=Some(at.key) {
            positional_lookup(log,id,values.drop_last(),key);
            if let Some(Value::Int(k))=bind::table_key(key) {
                if 1<=k<values.len() { assert(values.drop_last()[k as int-1]==values[k as int-1]); }
            }
        }
    }
}

proof fn indexed_pack_lookup(l:&Layout,log:Seq<Entry>,id:usize,key:Value)
    requires l.args.len()<=i64::MAX, raw(log,Address {table:id,key})==Value::Nil,
    ensures raw(packed_fields(l,log,id,l.args@),Address {table:id,key})==variadic::indexed(l,key),
{
    reveal(packed_fields);
    variadic::indexed_value_meaning(l,key);
    let n=Value::Text(l.n_token,1);
    let entry=Entry::Write {at:Address {table:id,key:n},value:Value::Int(l.args.len() as i64)};
    let before=positional_fields(log,id,l.args@);
    let at=Address {table:id,key};
    crate::bindings::last_write(before,entry,at);
    crate::bindings::last_write(before.push(entry),Entry::Metatable {table:id,meta:None},at);
    positional_lookup(log,id,l.args@,key);
}

proof fn private_packed_value(l:&Layout,initial:Seq<Entry>,log:Seq<Entry>,id:usize,key:Value)
    requires l.args.len()<=i64::MAX, raw(initial,Address {table:id,key})==Value::Nil,
        private_log(id,log)==private_log(id,packed_fields(l,initial,id,l.args@)),
    ensures raw(log,Address {table:id,key})==variadic::indexed(l,key), bind::no_metatable(log,id),
{
    let at=Address {table:id,key};
    let packed=packed_fields(l,initial,id,l.args@);
    indexed_pack_lookup(l,initial,id,key);
    private_lookup(log,at);
    private_lookup(packed,at);
    bind::no_metatable_after(packed.drop_last(),Entry::Metatable {table:id,meta:None},id);
    assert(packed.drop_last().push(packed.last()) =~= packed);
    reveal(packed_fields);
}

// A key evaluation may mutate public tables. Only the private projection
// needs to match the original packed fields at the next request.
proof fn indexed_after_reply(l:&Layout,id:usize,initial:Seq<Entry>,h:Heap,req:Request,operands:Seq<Value>)
    requires l.args.len()<=i64::MAX, !l.args@.contains(Value::Table(id)),
        private_log(id,h.log)==private_log(id,packed_fields(l,initial,id,l.args@)),
        forall |key:Value| #[trigger] raw(initial,Address {table:id,key})==Value::Nil,
        ask(req,operands,h).is_some(),
        framed_replies(id,operands,h,response(req,operands,h),response(req,operands,public_heap(id,h))),
    ensures ({
        let (vs,next)=ask(req,operands,h).unwrap();
        let key=first_result(vs);
        &&& ask(req,operands,public_heap(id,h))==Some((vs,public_heap(id,next)))
        &&& private_log(id,next.log)==private_log(id,packed_fields(l,initial,id,l.args@))
        &&& raw(next.log,Address {table:id,key})==variadic::indexed(l,key)
        &&& bind::no_metatable(next.log,id)
        &&& variadic::indexed(l,key)!=Value::Table(id)
        &&& inaccessible(id,vs,next)
    }),
{
    let key=first_result(ask(req,operands,h).unwrap().0);
    private_packed_value(l,initial,h.log,id,key);
    framed_ask(id,req,operands,h,Address {table:id,key});
    variadic::indexed_value_meaning(l,key);
}

// The packed side executes ordinary indexing, including a miss. Its
// raw behavior follows from the fresh pack's preserved metadata, not
// from assuming that the abstract handler lookup happens to return false.
#[verifier::spinoff_prover]
proof fn fresh_packed_index(e:Expr,g:Scope,x:Ctx,initial:Snapshot,s:Store,t:Store,id:usize,k:Value)
    requires e is Index, (*e->Index_0) is Var, g.vararg.is_none(),
        0<=g.fixed<s.locals.len(), g.fixed<=usize::MAX, slot((*e->Index_0)->Var_0@,g)==Some(g.fixed as usize),
        s.locals[g.fixed]==Value::Table(id), t.locals[g.fixed]==Value::Table(id),
        eval(*e->Index_1,g,x,s)==Some((k,t)),
        bind::constructor::fresh(&x.l,initial.0,initial.1,id), x.l.args.len()<=i64::MAX,
        private_log(id,t.log)==private_log(id,packed_fields(&x.l,initial.1,id,x.l.args@)),
    ensures eval(e,g,x,s)==Some((variadic::indexed(&x.l,k),t)),
{
    let recv=*e->Index_0;
    let key=*e->Index_1;
    let at=Address {table:id,key:k};
    bind::constructor::fresh_fields(&x.l,initial.0,initial.1,id);
    private_packed_value(&x.l,initial.1,t.log,id,k);
    assert(recv is Var);
    assert(lookup(g.locals,recv->Var_0@,g.locals.len())==Some(g.fixed as usize)) by { reveal(slot); }
    assert(binding(recv->Var_0@,g.locals,x,s)==Some(Ref::Slot(g.fixed))) by { reveal(binding); }
    assert(variable(recv->Var_0@,g.locals,x,s)==Some(Ref::Slot(g.fixed))) by { reveal(variable); }
    assert(place_of(recv,g,x,s)==Some((Ref::Slot(g.fixed),s)));
    assert(eval(recv,g,x,s)==Some((Value::Table(id),s)));
    local_operand(recv,g);
    eval_locals(key,g,x,s);
    assert(!hidden(recv,g) && !pending(recv,key,g,x));
    assert(place_of(e,g,x,s)==Some((Ref::Field(at),t))) by { reveal(place_of); }
    assert(!needs_field(Request::Index,at,store_heap(t)));
    assert(read_ref(x,Ref::Field(at),t)==Some((variadic::indexed(&x.l,k),t)));
}

fn packed_missing_key(Ghost(x):Ghost<Ctx>,Ghost(initial):Ghost<Snapshot>)
    requires bind::constructor::fresh(&x.l,initial.0,initial.1,initial.2), x.l.args.len()<=i64::MAX,
{
    let name="args".to_string();
    let recv=Expr::Var("args".to_string());
    let e=Expr::Index(Box::new(recv),Box::new(Expr::Int(0)));
    proof {
        reveal_strlit("args");
        let g=Scope {locals:seq![(name,0usize)],vararg:None,fixed:0,flags:2};
        let s=Store {locals:seq![Value::Table(initial.2)],outside:Seq::empty(),
            log:packed_fields(&x.l,initial.1,initial.2,x.l.args@),id:(initial.2+1) as usize};
        assert(slot("args"@,g)==Some(0usize));
        assert(eval(Expr::Int(0),g,x,s)==Some((Value::Int(0),s)));
        fresh_packed_index(e,g,x,initial,s,s,initial.2,Value::Int(0));
        variadic::indexed_value_meaning(&x.l,Value::Int(0));
        assert(eval(e,g,x,s)==Some((Value::Nil,s)));
    }
}

closed spec fn paired_index_frames(name:Seq<char>,hg:Scope,hx:Ctx,pg:Scope,px:Ctx,ps:Store,initial:Snapshot,id:usize) -> bool {
    &&& hg.vararg==Some(name) && hidden_args(hg,hx.l) && 0<=hg.fixed<=usize::MAX
    &&& slot(name,hg)==Some(hg.fixed as usize)
    &&& pg.vararg.is_none() && 0<=pg.fixed<ps.locals.len()<=usize::MAX
    &&& slot(name,pg)==Some(pg.fixed as usize) && ps.locals[pg.fixed]==Value::Table(id)
    &&& bind::constructor::fresh(&px.l,initial.0,initial.1,id)
    &&& hx.l.args@==px.l.args@ && hx.l.n_token==px.l.n_token
    &&& private_log(id,ps.log)==private_log(id,packed_fields(&px.l,initial.1,id,px.l.args@))
}

closed spec fn paired_keys(es:Seq<Expr>,keys:Seq<Value>,name:Seq<char>,
    hg:Scope,hx:Ctx,hs:Seq<Store>,pg:Scope,px:Ctx,ps:Seq<Store>,initial:Snapshot,id:usize) -> bool
{
    &&& es.len()==keys.len() && hs.len()==es.len()+1 && ps.len()==es.len()+1
    &&& forall |i:int| 0<=i<ps.len() ==> paired_index_frames(name,hg,hx,pg,px,#[trigger] ps[i],initial,id)
    &&& forall |i:int| 0<=i<es.len() ==> ({
        let e=#[trigger] es[i];
        &&& e is Index && (*e->Index_0) is Var && (*e->Index_0)->Var_0@==name
        &&& eval(*e->Index_1,hg,hx,hs[i])==Some((keys[i],hs[i+1]))
        &&& eval(*e->Index_1,pg,px,ps[i])==Some((keys[i],ps[i+1]))
    })
}

// Compose paired key evaluations in source order, carrying the store
// returned by each key to the next read rather than reusing the entry store.
#[verifier::spinoff_prover]
proof fn paired_index_list(es:Seq<Expr>,keys:Seq<Value>,name:Seq<char>,
    hg:Scope,hx:Ctx,hs:Seq<Store>,pg:Scope,px:Ctx,ps:Seq<Store>,initial:Snapshot,id:usize)
    requires paired_keys(es,keys,name,hg,hx,hs,pg,px,ps,initial,id),
    ensures ({
        let values=Seq::new(keys.len(),|i:int| variadic::indexed(&hx.l,keys[i]));
        &&& evals(es,hg,hx,hs[0])==Some((values,hs.last()))
        &&& evals(es,pg,px,ps[0])==Some((values,ps.last()))
    }),
    decreases es.len(),
{
    let values=Seq::new(keys.len(),|i:int| variadic::indexed(&hx.l,keys[i]));
    reveal(evals);
    reveal(paired_index_frames);
    reveal(paired_keys);
    if es.len()>0 {
        let prior=es.drop_last();
        let prior_keys=keys.drop_last();
        let (hprev,pprev)=(hs.drop_last(),ps.drop_last());
        assert forall |i:int| 0<=i<pprev.len() implies
            paired_index_frames(name,hg,hx,pg,px,#[trigger] pprev[i],initial,id) by { assert(pprev[i]==ps[i]); }
        assert forall |i:int| 0<=i<prior.len() implies ({
            let e=#[trigger] prior[i];
            &&& e is Index && (*e->Index_0) is Var && (*e->Index_0)->Var_0@==name
            &&& eval(*e->Index_1,hg,hx,hprev[i])==Some((prior_keys[i],hprev[i+1]))
            &&& eval(*e->Index_1,pg,px,pprev[i])==Some((prior_keys[i],pprev[i+1]))
        }) by { assert(prior[i]==es[i] && prior_keys[i]==keys[i]); }
        paired_index_list(prior,prior_keys,name,hg,hx,hprev,pg,px,pprev,initial,id);
        let n=es.len()-1;
        let e=es[n];
        let k=keys[n];
        assert(es.last()==e);
        hid_arg_name(*e->Index_0,hg,name);
        assert(hprev.last()==hs[n] && pprev.last()==ps[n]);
        assert(eval(e,hg,hx,hs[n])==Some((variadic::indexed(&hx.l,k),hs[n+1])));
        fresh_packed_index(e,pg,px,initial,ps[n],ps[n+1],id,k);
        variadic::indexed_value_meaning(&hx.l,k);
        variadic::indexed_value_meaning(&px.l,k);
        assert(variadic::indexed(&hx.l,k)==variadic::indexed(&px.l,k));
        let prev=Seq::new(prior_keys.len(),|i:int| variadic::indexed(&hx.l,prior_keys[i]));
        assert(prev.push(variadic::indexed(&hx.l,k)) =~= values);
    } else {
        assert(values =~= Seq::<Value>::empty());
    }
}

proof fn hid_arg_name(recv:Expr,g:Scope,name:Seq<char>)
    requires recv is Var, recv->Var_0@==name, g.vararg==Some(name), slot(name,g)==Some(g.fixed as usize),
    ensures hidden(recv,g),
{
    reveal(hidden);
    reveal(hidden_name);
    reveal(slot);
}

#[verifier::spinoff_prover]
proof fn paired_index_return(body:Block,es:Vec<Expr>,keys:Seq<Value>,name:Seq<char>,
    hg:Scope,hx:Ctx,hs:Seq<Store>,pg:Scope,px:Ctx,ps:Seq<Store>,initial:Snapshot,id:usize)
    requires body@==seq![Stmt::Return(es)], paired_keys(es@,keys,name,hg,hx,hs,pg,px,ps,initial,id),
        !close_pending(hs[0].log,hs[0].locals.len() as int), !close_pending(ps[0].log,ps[0].locals.len() as int),
        hs[0].locals.len()==hs.last().locals.len(), ps[0].locals.len()==ps.last().locals.len(),
    ensures ({
        let values=Seq::new(keys.len(),|i:int| variadic::indexed(&hx.l,keys[i]));
        &&& super::statement::block_run(body,hg,hx,hs[0])==Some((super::statement::Outcome::Returned(values,hs.last().locals),hs.last()))
        &&& super::statement::block_run(body,pg,px,ps[0])==Some((super::statement::Outcome::Returned(values,ps.last().locals),ps.last()))
    }),
{
    paired_index_list(es@,keys,name,hg,hx,hs,pg,px,ps,initial,id);
    reveal(paired_keys);
    reveal(argument_values);
    if es.len()>0 { assert(es@.last() is Index); }
    let values=Seq::new(keys.len(),|i:int| variadic::indexed(&hx.l,keys[i]));
    super::statement::return_with_values(body,es,hg,hx,hs[0],values,hs.last());
    super::statement::return_with_values(body,es,pg,px,ps[0],values,ps.last());
}

proof fn initial_packed_args(l:&Layout,log:Seq<Entry>,id:usize)
    requires l.args.len()<=1073741823,
        forall |key:Value| #[trigger] raw(log,Address {table:id,key})==Value::Nil,
    ensures variadic::packed(l,packed_fields(l,log,id,l.args@),Value::Table(id))==Some(l.args@),
{
    let table=packed_fields(l,log,id,l.args@);
    let n=Value::Text(l.n_token,1);
    indexed_pack_lookup(l,log,id,n);
    variadic::indexed_value_meaning(l,n);
    assert forall |i:int| 0<=i<l.args.len() implies
        #[trigger] raw(table,Address {table:id,key:Value::Int((i+1) as i64)})==l.args@[i] by {
        indexed_pack_lookup(l,log,id,Value::Int((i+1) as i64));
        variadic::indexed_value_meaning(l,Value::Int((i+1) as i64));
    }
    variadic::packed_sequence(l,table,id,l.args@);
}

closed spec fn variadic_label(n:Seq<char>) -> Seq<char> { if n.len()==0 { "(vararg table)"@ } else { n } }

pub(crate) closed spec fn child_prologue(a:Gen,b:Gen,name:Option<Seq<char>>) -> bool {
    match name {
        None => b==a,
        Some(n) => b.code==a.code.push(b.code.last()) && word(b.code.last(),83,0,0,0,false)
            && b.scope.locals.drop_last()==a.scope.locals
            && b.scope.locals.last().0@==variadic_label(n) && b.scope.locals.last().1==a.top
            && b.top==a.top+1,
    }
}

proof fn entry_words(a:Gen,ready:Gen,prep:Gen,b:Gen,name:Seq<char>)
    requires extended(a,ready), a.top<ready.stack, emits_vararg_prep(ready,prep),
        binds_child_slot(prep,b,if name.len()==0 { "(vararg table)"@ } else { name }),
    ensures child_prologue(a,b,Some(name)), sane(b),
{
    reveal(child_prologue);
    reveal(variadic_label);
    reveal(extended);
    vararg_prep_grows(ready,prep);
    super::closure_lowering::child_slot_layout(prep,b,variadic_label(name));
    reveal(grows);
    reveal(later);
}

proof fn no_entry_words(a:Gen)
    ensures child_prologue(a,a,None),
{ reveal(child_prologue); }

pub(super) closed spec fn after_packing(l:&Layout,c:Snapshot,id:usize) -> Snapshot {
    vm::reserve_vararg_identity((c.0.update(l.fixed as int,Value::Table(id)),packed_fields(l,c.1,id,l.args@),id,c.3))
}

proof fn packed_entry_is_private(l:&Layout,initial:Snapshot,id:usize)
    requires bind::constructor::fresh(l,initial.0,initial.1,id), id<usize::MAX,
        l.fixed<l.regs.len()<=initial.0.len(), l.args.len()<=i64::MAX,
        super::super::super::capture::open_below(initial.1,l.fixed as int),
    ensures ({
        let h=heap(*l,after_packing(l,initial,id));
        &&& inaccessible(id,Seq::empty(),h) && bind::no_metatable(h.log,id)
        &&& super::super::super::capture::open_slots(h.log)==super::super::super::capture::open_slots(initial.1)
        &&& public_heap(id,h)==public_heap(id,Heap {id:(id+1) as usize,..heap(*l,initial)})
    }),
{
    let h=Heap {id:(id+1) as usize,..heap(*l,initial)};
    fresh_entry_heap(l,initial,id,(id+1) as usize);
    pack_is_private(l,h,id,Seq::empty(),l.args@);
    reveal(after_packing);
    reveal(heap);
    let packed=packed_fields(l,initial.1,id,l.args@);
    bind::no_metatable_after(packed.drop_last(),Entry::Metatable {table:id,meta:None},id);
    assert(packed.drop_last().push(packed.last()) =~= packed);
    reveal(packed_fields);
    let d=after_packing(l,initial,id);
    assert(d.0.skip(l.regs.len() as int) =~= initial.0.skip(l.regs.len() as int));
    use super::super::super::capture;
    let tail=positional_fields(initial.1,id,l.args@);
    let count=Entry::Write {at:Address{table:id,key:Value::Text(l.n_token,1)},value:Value::Int(l.args.len() as i64)};
    positional_preserves_open(initial.1,id,l.args@);
    capture::open_after(tail,count);
    capture::open_after(tail.push(count),Entry::Metatable {table:id,meta:None});
    let slots=capture::open_slots(initial.1);
    capture::published(slots,d.0);
    capture::published(slots,initial.0);
    assert forall |r:int| #[trigger] slots.contains(r) implies d.0[r]==initial.0[r] by {}
    assert(heap(*l,d).open =~= h.open);
    assert(heap(*l,d)==(Heap {log:packed,..h}));
}

// The packed and hidden entry projections agree in the original
// identity space. Only the packed mode publishes the reserved table.
#[verifier::spinoff_prover]
pub(super) proof fn packed_entry_common(x:Ctx,g:Gen,initial:Snapshot,id:usize)
    requires bind::constructor::fresh(&x.l,initial.0,initial.1,id),
        x.l.fixed<g.top<=x.l.regs.len()<=initial.0.len(), x.l.args.len()<=i64::MAX,
        initial.2==id, id<usize::MAX, initial.0[x.l.fixed as int]==Value::Nil,
        super::super::super::capture::open_below(initial.1,x.l.fixed as int),
    ensures ({let h=store(g,x,vm::reserve_vararg_identity(initial));
        let t=store(g,x,after_packing(&x.l,initial,id));
        &&& h.id==id+1 && t.id==h.id
        &&& super::super::super::capture::open_below(h.log,h.locals.len() as int)
        &&& super::super::super::capture::open_below(t.log,t.locals.len() as int)
        &&& h.locals[x.l.fixed as int]==Value::Nil && !h.locals.contains(Value::Table(id))
        &&& t.locals==h.locals.update(x.l.fixed as int,Value::Table(id))
        &&& public_heap(id,store_heap(t))==store_heap(h)
        &&& inaccessible(id,Seq::empty(),store_heap(t))
        &&& private_log(id,t.log)==private_log(id,packed_fields(&x.l,initial.1,id,x.l.args@))
    }),
{
    use super::reply_frame::{owns,unowned_heap};
    packed_entry_is_private(&x.l,initial,id);
    bind::constructor::fresh_owners(&x.l,initial.0,initial.1,id);
    bind::constructor::fresh_refs(&x.l,initial.0,initial.1,id);
    reveal(heap);
    reveal(after_packing);
    reveal(store);
    reveal(store_heap);
    let without=heap(x.l,vm::reserve_vararg_identity(initial));
    assert forall |i:int| 0<=i<without.log.len() implies !owns(id,#[trigger] without.log[i]) by {
        assert(without.log[i]==initial.1[i]);
    }
    unowned_heap(id,without);
    let pack=after_packing(&x.l,initial,id);
    let entry=vm::reserve_vararg_identity(initial);
    use super::super::super::capture;
    let open=capture::open_slots(initial.1);
    assert(capture::open_slots(pack.1)==open);
    capture::published(open,pack.0);
    capture::published(open,initial.0);
    assert forall |i:int| #[trigger] open.contains(i) implies pack.0[i]==initial.0[i] by {}
    assert(heap(x.l,pack).open =~= without.open);
    assert(reflects(g,x,entry,store(g,x,entry))) by { reveal(reflects); }
    assert(reflects(g,x,pack,store(g,x,pack))) by { reveal(reflects); }
    reflected_heap(g,x,entry,store(g,x,entry));
    reflected_heap(g,x,pack,store(g,x,pack));
    let locals=initial.0.take(g.top);
    assert(pack.0.take(g.top) =~= locals.update(x.l.fixed as int,Value::Table(id)));
    if locals.contains(Value::Table(id)) {
        let i=choose |i:int| 0<=i<locals.len() && locals[i]==Value::Table(id);
        assert(locals[i]==initial.0[i]);
        assert(initial.0.contains(Value::Table(id)));
    }
}

// The two representations feed the same ordinary block semantics. The
// packed representation keeps the installed table in the normal local
// slot; subsequent reads of ... consult the updated fields, not l.args.
// Exercise the entry boundary before interpreting any body layout: the first
// NEWTABLE must allocate p+1 in both modes, and hidden must not expose p.
#[verifier::spinoff_prover]
proof fn immediate_newtable_after_vararg_entry(h:&Layout,p:&Layout)
    requires h.hidden, !p.hidden, h.fixed==0, p.fixed==0,
        h.regs@==seq![0usize,1usize], p.regs@==h.regs@,
        h.constants@.len()==0, p.constants@.len()==0, h.args@.len()==0, p.args@.len()==0,
    ensures ({let c=(seq![Value::Nil,Value::Nil],Seq::<Entry>::empty(),7usize,0int);
        let entry=vm::reserve_vararg_identity(c);
        let hidden=vm::trace(h,entry.0,entry.1,entry.2,0,seq![83u32,147u32,84u32],2);
        let pack=after_packing(p,(c.0,c.1,c.2,1),c.2);
        let packed=vm::trace(p,pack.0,pack.1,pack.2,1,seq![83u32,147u32,84u32],1);
        &&& hidden==Some((seq![Value::Nil,Value::Table(8)],c.1,9usize,3int))
        &&& packed==Some((seq![Value::Table(7),Value::Table(8)],pack.1,9usize,3int))
    }),
{
    reveal_with_fuel(vm::trace,3);
    reveal(vm::valid);
    reveal(vm::transition);
    reveal(after_packing);
    reveal(packed_fields);
    reveal(positional_fields);
    let c=(seq![Value::Nil,Value::Nil],Seq::<Entry>::empty(),7usize,0int);
    let code=seq![83u32,147u32,84u32];
    let entry=vm::reserve_vararg_identity(c);
    let hid=(entry.0,entry.1,entry.2,1int);
    let pack=after_packing(p,(c.0,c.1,c.2,1),c.2);
    assert(tag(83u32)==83 && tag(147u32)==19 && tag(84u32)==84
        && a_of(147u32)==1 && bind::constructor::count(147u32)==0 && delta(84u32)==-16777215
        && (147u32 & (1u32<<15))==0)
        by (bit_vector);
    variadic::prep_keeps_cells(h,entry.0,entry.1,code[0]);
    assert(vm::valid(h,entry.0,entry.1,entry.2,0,code));
    let w=code[1];
    bind::constructor::fresh_empty(h,c.0,c.2);
    bind::constructor::fresh_next(h,c.0,c.1,c.2);
    bind::constructor::admit_newtable(h,hid.0,hid.1,hid.2,w,0);
    bind::constructor::newtable_empty(h,hid.0,hid.1,hid.2,w,0,Value::Nil);
    assert(vm::valid(h,hid.0,hid.1,hid.2,1,code));
    bind::constructor::fresh_empty(p,pack.0,pack.2);
    let bare=Seq::<Entry>::empty();
    let count=Entry::Write {at:Address {table:7,key:Value::Text(p.n_token,1)},value:Value::Int(0)};
    bind::constructor::fresh_append(p,pack.0,bare,count,pack.2);
    bind::constructor::fresh_append(p,pack.0,bare.push(count),Entry::Metatable {table:7,meta:None},pack.2);
    bind::constructor::admit_newtable(p,pack.0,pack.1,pack.2,w,0);
    bind::constructor::newtable_empty(p,pack.0,pack.1,pack.2,w,0,Value::Nil);
    assert(vm::valid(p,pack.0,pack.1,pack.2,1,code));
    let width=table_lowering::batch_width(a_of(w));
    let hx=Ctx {l:*h,cap:Seq::empty(),child_at:Map::empty(),table_widths:Map::empty().insert(hid.2,width)};
    let px=Ctx {l:*p,cap:Seq::empty(),child_at:Map::empty(),table_widths:Map::empty().insert(pack.2,width)};
    assert(allocation_word(hx,code,hid) && allocation_word(px,code,pack)) by { reveal(allocation_word); }
    assert(hid.0.update(1,Value::Table(8)) =~= seq![Value::Nil,Value::Table(8)]);
    assert(pack.0.update(1,Value::Table(8)) =~= seq![Value::Table(7),Value::Table(8)]);
}

proof fn variadic_body(fixed:Gen,a:Gen,b:Gen,name:Seq<char>,body:Block,x:Ctx,initial:Snapshot,id:usize,c:Snapshot,args:Seq<Value>)
    requires child_prologue(fixed,a,Some(name)), fixed.code.len()==0, fixed.top==a.scope.fixed,
        child_vararg_choice(Some(name),a.scope.vararg,a.scope.flags,body),
        super::function_body::function_body_words(a,b,body,super::function_body::body_adjustment(a),false),
        super::statement::begins(a.code.len() as int,b,x,b.code,c), a.exits==b.exits,
        0<=fixed.top, a.top<=255, a.top<=x.l.regs.len()<=c.0.len(), x.l.fixed==fixed.top,
        x.l.args@==extras(args,fixed.top,true),
        id==initial.2, id<usize::MAX, initial.3==0,
        if x.l.hidden {a.scope.flags==1 && c==vm::reserve_vararg_identity((initial.0,initial.1,id,1))
            && x.l.args.len()<=i64::MAX} else {
            a.scope.flags==2 && c==after_packing(&x.l,(initial.0,initial.1,id,1),id) && x.l.args.len()<=1073741823
            && bind::constructor::fresh(&x.l,initial.0,initial.1,id)
            && super::super::super::capture::open_below(initial.1,fixed.top)
        },
        !close_pending(store(a,x,c).log,a.top), super::super::super::capture::open_below(c.1,a.top),
        super::statement::linear_block_run(body,a.scope,x,store(a,x,c)).is_some(),
    ensures a.scope.vararg.is_some() ==> confined_block(name,body,None),
        extra_values(a.scope,x.l,store(a,x,c))==Some(extras(args,fixed.top,true)), c.2==id+1,
        x.l.hidden ==> vm::trace(&x.l,initial.0,initial.1,(id+1) as usize,0,b.code,1)==Some(c),
        !x.l.hidden ==> inaccessible(id,Seq::empty(),heap(x.l,c)) && bind::no_metatable(c.1,id),
        super::function_body::body_returns(b,x,c,a.top,super::statement::block_run(body,a.scope,x,store(a,x,c))),
{
    reveal(child_prologue);
    reveal(extra_values);
    reveal(hidden_args);
    assert(a.code.last()==a.code[0]);
    if x.l.hidden {
        super::function_body::body_vararg_word(a,b,body,super::function_body::body_adjustment(a),false);
        vm::hidden_vararg_entry(&x.l,initial,b.code);
    } else {
        reveal(after_packing);
        packed_entry_is_private(&x.l,initial,id);
        bind::constructor::fresh_fields(&x.l,initial.0,initial.1,id);
        initial_packed_args(&x.l,initial.1,id);
        assert(store(a,x,c).locals[x.l.fixed as int]==Value::Table(id));
    }
    super::function_body::compiled_block_returns(a,b,body,super::function_body::body_adjustment(a),false,x,c);
}

} // verus!
