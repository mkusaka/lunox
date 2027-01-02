//! Argument tails and the two visible forms of a variadic entry.
use super::*;
use super::closure_lowering::{binds_child_slot, emits_vararg_prep, vararg_prep_grows};
use super::super::variadic;
use super::reply_frame::{framed_ask,framed_replies,inaccessible,private_log,private_lookup,private_write,public_heap};
use super::vararg_scan::{child_vararg_choice,confined_block};
use super::function_parameters::{padded_arg,kernels::{install_fixed_iter,install_fixed_prefix}};
use vstd::std_specs::iter::IteratorSpec;

#[path = "../../src/kernels/arguments.rs"]
mod arguments;
use arguments::{argument_gap, hole_prefix};
#[path = "../../src/kernels/vararg_entry.rs"]
pub(super) mod kernels;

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

closed spec fn packed_fields(l:&Layout,log:Seq<Entry>,id:usize,values:Seq<Value>) -> Seq<Entry> {
    positional_fields(log,id,values).push(Entry::Write {
        at:Address {table:id,key:Value::Text(l.n_token,1)}, value:Value::Int(values.len() as i64),
    })
}

proof fn pack_is_private(l:&Layout,h:Heap,id:usize,operands:Seq<Value>,values:Seq<Value>)
    requires inaccessible(id,operands,h), values.len()<=i64::MAX,
    ensures ({ let packed=Heap {log:packed_fields(l,h.log,id,values),..h};
        inaccessible(id,operands,packed) && public_heap(id,packed)==public_heap(id,h) }),
{
    reveal(packed_fields);
    positional_is_private(h,id,operands,values);
    let positions=Heap {log:positional_fields(h.log,id,values),..h};
    private_write(id,operands,positions,Entry::Write {
        at:Address {table:id,key:Value::Text(l.n_token,1)},value:Value::Int(values.len() as i64),
    });
}

proof fn positional_is_private(h:Heap,id:usize,operands:Seq<Value>,values:Seq<Value>)
    requires inaccessible(id,operands,h), values.len()<=i64::MAX,
    ensures ({ let packed=Heap {log:positional_fields(h.log,id,values),..h};
        inaccessible(id,operands,packed) && public_heap(id,packed)==public_heap(id,h) }),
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
    crate::bindings::last_write(before,entry,Address {table:id,key});
    positional_lookup(log,id,l.args@,key);
}

// A key evaluation may mutate public tables. Only the private projection
// needs to match the original packed fields at the next request.
proof fn indexed_after_reply(l:&Layout,id:usize,initial:Seq<Entry>,h:Heap,req:Request,operands:Seq<Value>)
    requires l.args.len()<=i64::MAX, !l.args@.contains(Value::Table(id)),
        private_log(id,h.log)==private_log(id,packed_fields(l,initial,id,l.args@)),
        forall |key:Value| #[trigger] raw(initial,Address {table:id,key})==Value::Nil,
        ask(req,operands,h).is_some(),
        framed_replies(id,operands,h,ask(req,operands,h),ask(req,operands,public_heap(id,h))),
    ensures ({
        let (vs,next)=ask(req,operands,h).unwrap();
        let key=first_result(vs);
        &&& ask(req,operands,public_heap(id,h))==Some((vs,public_heap(id,next)))
        &&& private_log(id,next.log)==private_log(id,packed_fields(l,initial,id,l.args@))
        &&& raw(next.log,Address {table:id,key})==variadic::indexed(l,key)
        &&& variadic::indexed(l,key)!=Value::Table(id)
        &&& inaccessible(id,vs,next)
    }),
{
    let key=first_result(ask(req,operands,h).unwrap().0);
    indexed_pack_lookup(l,initial,id,key);
    let at=Address {table:id,key};
    private_lookup(h.log,at);
    private_lookup(packed_fields(l,initial,id,l.args@),at);
    framed_ask(id,req,operands,h,at);
    variadic::indexed_value_meaning(l,key);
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

closed spec fn after_packing(l:&Layout,c:Snapshot,id:usize) -> Snapshot {
    (c.0.update(l.fixed as int,Value::Table(id)),packed_fields(l,c.1,id,l.args@),(id+1) as usize,c.3)
}

// The two representations feed the same ordinary block semantics. The
// packed representation keeps the installed table in the normal local
// slot; subsequent reads of ... consult the updated fields, not l.args.
proof fn variadic_body(fixed:Gen,a:Gen,b:Gen,name:Seq<char>,body:Block,x:Ctx,initial:Snapshot,id:usize,c:Snapshot,args:Seq<Value>)
    requires child_prologue(fixed,a,Some(name)), fixed.code.len()==0, fixed.top==a.scope.fixed,
        child_vararg_choice(Some(name),a.scope.vararg,a.scope.flags,body),
        super::function_body::function_body_words(a,b,body,super::function_body::body_adjustment(a),false),
        super::statement::begins(a.code.len() as int,b,x,b.code,c), a.exits==b.exits,
        0<=fixed.top, a.top<=255, a.top<=x.l.regs.len()<=c.0.len(), x.l.fixed==fixed.top,
        x.l.args@==extras(args,fixed.top,true),
        if x.l.hidden {a.scope.flags==1 && c==initial && x.l.args.len()<=i64::MAX} else {
            a.scope.flags==2 && id==initial.2 && id<usize::MAX && c==after_packing(&x.l,initial,id) && x.l.args.len()<=1073741823
            && forall |key:Value| #[trigger] raw(initial.1,Address {table:id,key})==Value::Nil
        },
        !close_pending(store(a,x,c).log,a.top), super::statement::linear_block_run(body,a.scope,x,store(a,x,c)).is_some(),
    ensures a.scope.vararg.is_some() ==> confined_block(name,body,None),
        extra_values(a.scope,x.l,store(a,x,c))==Some(extras(args,fixed.top,true)),
        super::function_body::body_returns(b,x,c,a.top,super::statement::block_run(body,a.scope,x,store(a,x,c))),
{
    reveal(child_prologue);
    reveal(extra_values);
    reveal(hidden_args);
    assert(a.code.last()==a.code[0]);
    if !x.l.hidden {
        reveal(after_packing);
        initial_packed_args(&x.l,initial.1,id);
        assert(store(a,x,c).locals[x.l.fixed as int]==Value::Table(id));
    }
    super::function_body::compiled_block_returns(a,b,body,super::function_body::body_adjustment(a),false,x,c);
}

} // verus!
