//! Lowered NEWTABLE/SETLIST words and their successful raw-table steps.
use super::*;
use crate::bindings::constructor as table;
use table::{constructor_batch,constructor_hints};
use crate::bindings::interleave as vm;
use super::statement::{assignment_places,constructor_places,field_of,field_stored,store_field,run_field_store,put_ref,multiple,opens,field_put_keeps_frame};

#[path = "../../src/kernels/table_lowering.rs"]
mod kernels;

verus! {

pub(crate) closed spec fn array_fields(fields:Seq<(Option<Expr>,Expr)>, n:nat) -> nat
    decreases n,
{
    if n==0 {0} else { array_fields(fields,(n-1) as nat) + if fields[n-1].0.is_none() {1nat} else {0nat} }
}

pub(crate) closed spec fn open_field(fields:Seq<(Option<Expr>,Expr)>) -> bool {
    fields.len()>0 && fields.last().0.is_none()
        && (fields.last().1 is Call || fields.last().1 is Method || fields.last().1 is Vararg)
}

pub(super) proof fn next_array_field(fields:Seq<(Option<Expr>,Expr)>, i:nat)
    requires i<fields.len(),
    ensures array_fields(fields,i+1)==array_fields(fields,i)+if fields[i as int].0.is_none() {1nat} else {0nat},
{
}

pub(crate) closed spec fn table_words_shape(new:bool,dest:int,count:int,offset:int,
                                          words:(Instruction,Option<Instruction>)) -> bool {
    let w=words.0.0;
    let hi=offset/1024;
    let lo=offset%1024;
    &&& tag(w)==(if new {19u32} else {78u32})
    &&& a_of(w)==dest
    &&& ((w>>16u32)&63u32)==count
    &&& ((w>>22u32)&1023u32)==lo
    &&& (w & 32768u32 != 0)==(hi!=0)
    &&& words.1.is_some()==(new || hi!=0)
    &&& (words.1.is_some() ==> tag(words.1.unwrap().0)==84 && delta(words.1.unwrap().0)+16777215==hi)
}

pub(super) proof fn table_fields(new:bool,d:u8,n:u8,offset:u32)
    requires n<64,
    ensures ({
        let hi=offset>>10u32;
        let lo=offset&1023u32;
        let op=if new {19u32} else {78u32};
        let w=op|((d as u32)<<7u32)|(((hi!=0) as u32)<<15u32)|((n as u32)<<16u32)|(lo<<22u32);
        let extra=if new || hi!=0 {Some(Instruction(84u32|(hi<<7u32)))} else {None};
        table_words_shape(new,d as int,n as int,offset as int,(Instruction(w),extra))
    }),
{
    let hi=offset>>10u32;
    let lo=offset&1023u32;
    assert(hi<=4194303 && hi==offset/1024u32 && lo==offset%1024u32) by(bit_vector)
        requires hi==offset>>10u32, lo==offset&1023u32;
    let op=if new {19u32} else {78u32};
    let w=op|((d as u32)<<7u32)|(((hi!=0) as u32)<<15u32)|((n as u32)<<16u32)|(lo<<22u32);
    assert(w&127u32==op && (w>>7u32)&255u32==d as u32 && (w>>16u32)&63u32==n as u32
        && (w>>22u32)&1023u32==lo && (w&32768u32!=0)==(hi!=0)) by(bit_vector)
        requires op<128, n<64, lo<1024,
            w==op|((d as u32)<<7u32)|(((hi!=0) as u32)<<15u32)|((n as u32)<<16u32)|(lo<<22u32);
    let extra=84u32|(hi<<7u32);
    assert(extra&127u32==84 && (extra>>7u32)&33554431u32==hi) by(bit_vector)
        requires hi<=4194303, extra==84u32|(hi<<7u32);
}

spec fn table_tail(a:Gen,b:Gen,words:(Instruction,Option<Instruction>)) -> bool {
    b.code==match words.1 {
        Some(extra) => a.code.push(words.0.0).push(extra.0),
        None => a.code.push(words.0.0),
    }
}

pub(crate) closed spec fn table_emitted(a:Gen,b:Gen,new:bool,dest:int,count:int,offset:int) -> bool {
    grows(a,b) && 0<=offset<=u32::MAX && 0<=count<64
    && exists |words:(Instruction,Option<Instruction>)| #[trigger] table_tail(a,b,words)
        && table_words_shape(new,dest,count,offset,words)
}

pub(super) proof fn emitted_table_words(a:Gen,m:Gen,b:Gen,new:bool,dest:int,count:int,offset:int,
                                        words:(Instruction,Option<Instruction>))
    requires pushed(a,m,words.0.0), 0<=offset<=u32::MAX, 0<=count<64,
        table_words_shape(new,dest,count,offset,words),
        match words.1 { Some(extra) => pushed(m,b,extra.0), None => b==m },
    ensures table_emitted(a,b,new,dest,count,offset),
{
    grown(a,m,b);
    assert(table_tail(a,b,words));
}

// A header reserves storage without writing bindings; an admitted fresh
// ID has no prior entries at any key. This is independent of the hints.
proof fn constructor_creates_empty(a:Gen,b:Gen,l:&Layout,cells:Seq<Value>,log:Seq<Entry>,id:usize,
                                   dest:int,count:int,array:int,key:Value)
    requires table_emitted(a,b,true,dest,count,array),
        vm::valid(l,cells,log,id,a.code.len() as int,b.code),
    ensures vm::trace(l,cells,log,id,a.code.len() as int,b.code,1)
        == Some((cells.update(dest,Value::Table(id)),log,(id+1) as usize,b.code.len() as int)),
        raw(log,Address{table:id,key})==Value::Nil,
{
    let start=a.code.len() as int;
    let words=choose |words:(Instruction,Option<Instruction>)| table_tail(a,b,words)
        && table_words_shape(true,dest,count,array,words);
    assert(b.code[start]==words.0.0 && b.code[start+1]==words.1.unwrap().0);
    reveal_with_fuel(vm::trace,2);
    let w=words.0.0;
    table::newtable_empty(l,cells,log,id,w,table::high(w,b.code,start),key);
}

spec fn initialized_table(a:Gen,b:Gen,l:Layout,cells:Seq<Value>,log:Seq<Entry>,id:usize,dest:int,key:Value) -> bool {
    let start=a.code.len() as int;
    vm::valid(&l,cells,log,id,start,b.code) ==> {
        &&& vm::trace(&l,cells,log,id,start,b.code,1)
            == Some((cells.update(dest,Value::Table(id)),log,(id+1) as usize,b.code.len() as int))
        &&& raw(log,Address{table:id,key})==Value::Nil
    }
}

// Executable proof harness uses the actual header emitter, and proves
// its successful raw allocation in the mixed VM model for every key.
fn lower_table_header(g:&mut Generator<'_>, dest:usize, count:usize, array:usize) -> (out:Result<()>)
    requires sane(old(g)@),
    ensures out.is_ok() ==> (forall |l:Layout,cells:Seq<Value>,log:Seq<Entry>,id:usize,key:Value|
        #[trigger] initialized_table(old(g)@,final(g)@,l,cells,log,id,dest as int,key)),
{
    g.table_instruction(true,dest,count,array)?;
    proof {
        assert forall |l:Layout,cells:Seq<Value>,log:Seq<Entry>,id:usize,key:Value|
            #[trigger] initialized_table(old(g)@,g@,l,cells,log,id,dest as int,key) by {
            if vm::valid(&l,cells,log,id,old(g)@.code.len() as int,g@.code) {
                constructor_creates_empty(old(g)@,g@,&l,cells,log,id,dest as int,count as int,array as int,key);
            }
        }
    }
    Ok(())
}

// Values in the consecutive slots are already evaluated. The primitive
// ignores no value, including nil, and preserves every unrelated key.
proof fn constructor_publishes_batch(a:Gen,b:Gen,l:&Layout,cells:Seq<Value>,log:Seq<Entry>,id:usize,
                                     dest:int,n:int,stored:int,at:Address)
    requires table_emitted(a,b,false,dest,n,stored),
        vm::valid(l,cells,log,id,a.code.len() as int,b.code),
    ensures ({
        let done=vm::trace(l,cells,log,id,a.code.len() as int,b.code,1);
        done.is_some() && done.unwrap().0==cells && done.unwrap().2==id && done.unwrap().3==b.code.len()
        && raw(done.unwrap().1,at)==table::observed(log,cells,dest,stored,n as nat,at)
    }),
{
    let start=a.code.len() as int;
    let words=choose |words:(Instruction,Option<Instruction>)| table_tail(a,b,words)
        && table_words_shape(false,dest,n,stored,words);
    let w=words.0.0;
    assert(b.code[start]==w);
    if words.1.is_some() { assert(b.code[start+1]==words.1.unwrap().0); }
    assert(1u32<<15u32==32768u32) by(bit_vector);
    assert(table::extended(w)==words.1.is_some());
    let hi=table::high(w,b.code,start);
    assert(table::count(w)==n);
    assert(hi==stored/1024);
    assert(stored==(stored/1024)*1024+stored%1024);
    assert(table::offset(w,hi)==stored);
    table::setlist_readback(l,cells,log,id,w,hi,at);
    reveal_with_fuel(vm::trace,2);
}

// Live part of a constructor frame. The receiver and queued values must
// survive a field evaluation; scratch registers start just above them.
spec fn list_window(cells:Seq<Value>,dest:int,id:usize,values:Seq<Value>) -> bool {
    &&& 0<=dest<=dest+values.len()<cells.len()
    &&& cells[dest]==Value::Table(id)
    &&& forall |i:int| 0<=i<values.len() ==> #[trigger] cells[dest+1+i]==values[i]
}

proof fn list_field_evaluates(a:Gen,b:Gen,e:Expr,x:Ctx,code:Seq<u32>,c:Snapshot,dest:int,id:usize,values:Seq<Value>)
    -> (d:Snapshot)
    requires
        grows(a,b), a.top<=dest,
        emits(a,b,e,dest+1+values.len(),dest+1+values.len(),false),
        table_expr(e) ==> placed_table(a,b,e,dest+1+values.len()),
        fresh_path(x.l,code,c),
        starts(a.code.len() as int,b,x,code,c), list_window(c.0,dest,id,values),
        eval(e,at_slot(e,a.scope,dest+1+values.len()),x,store(a,x,c)).is_some(),
    ensures ({
        let (v,s)=eval(e,at_slot(e,a.scope,dest+1+values.len()),x,store(a,x,c)).unwrap();
        &&& lands(b,x,code,c,(v,s),d,dest+1+values.len(),dest+1+values.len(),false)
        &&& list_window(d.0,dest,id,values.push(v))
        &&& reflects(b,x,d,s)
    }),
{
    earlier(a.code.len() as int,a,b,x,code,c);
    let next=dest+1+values.len();
    let (v,s)=eval(e,at_slot(e,a.scope,next),x,store(a,x,c)).unwrap();
    let d=run_at_slot(a,b,e,x,code,c,next,next,next);
    assert(super::super::super::capture::open_below(d.1,b.top as int));
    assert(d.0[dest]==c.0[dest]);
    assert forall |i:int| 0<=i<values.push(v).len() implies
        #[trigger] d.0[dest+1+i]==values.push(v)[i] by {
        if i<values.len() { assert(d.0[dest+1+i]==c.0[dest+1+i]); }
    }
    d
}

// Publication is independent of how pending expressions were lowered.
// Keep the exact resulting log for the next field, not just key readback.
proof fn flush_list_window(a:Gen,b:Gen,x:Ctx,code:Seq<u32>,c:Snapshot,
                           dest:int,id:usize,stored:int,values:Seq<Value>)
    requires
        table_emitted(a,b,false,dest,values.len() as int,stored),
        starts(a.code.len() as int,b,x,code,c), list_window(c.0,dest,id,values),
        0<values.len(), dest+values.len()<x.l.regs.len(), c.1.len()+values.len()<=usize::MAX,
    ensures reaches(x.l,code,c,(c.0,table::publish_values(c.1,id,stored,values,values.len()),c.2,b.code.len() as int)),
{
    let start=a.code.len() as int;
    let words=choose |words:(Instruction,Option<Instruction>)| table_tail(a,b,words)
        && table_words_shape(false,dest,values.len() as int,stored,words);
    let w=words.0.0;
    assert(code[start]==b.code[start]==w);
    assert(1u32<<15u32==32768u32) by(bit_vector);
    assert(table::extended(w)==words.1.is_some());
    if words.1.is_some() { assert(code[start+1]==b.code[start+1]==words.1.unwrap().0); }
    let hi=table::high(w,code,start);
    assert(hi==stored/1024);
    assert(stored==(stored/1024)*1024+stored%1024);
    table::admit_setlist(&x.l,c.0,c.1,c.2,w,hi);
    table::setlist_publish(&x.l,c.0,c.1,c.2,w,hi,values);
    once(x.l,code,c);
}

// One completed batch iteration: the list expression is evaluated only
// once and all queued values are then published at their source positions.
proof fn list_batch_finishes(a:Gen,m:Gen,b:Gen,e:Expr,x:Ctx,code:Seq<u32>,c:Snapshot,
                             dest:int,id:usize,stored:int,values:Seq<Value>)
    -> (done:Snapshot)
    requires
        grows(a,m), a.top<=dest,
        emits(a,m,e,dest+1+values.len(),dest+1+values.len(),false),
        table_expr(e) ==> placed_table(a,m,e,dest+1+values.len()),
        fresh_path(x.l,code,c),
        table_emitted(m,b,false,dest,values.len() as int+1,stored),
        starts(a.code.len() as int,b,x,code,c), list_window(c.0,dest,id,values),
        eval(e,at_slot(e,a.scope,dest+1+values.len()),x,store(a,x,c)).is_some(),
        eval(e,at_slot(e,a.scope,dest+1+values.len()),x,store(a,x,c)).unwrap().1.log.len()+values.len()+1<=usize::MAX,
    ensures ({
        let (v,s)=eval(e,at_slot(e,a.scope,dest+1+values.len()),x,store(a,x,c)).unwrap();
        &&& reaches(x.l,code,c,done) && done.3==b.code.len()
        &&& list_window(done.0,dest,id,values.push(v))
        &&& frame(x,c,done,dest+1+values.len(),0,false)
        &&& reflects(b,x,done,Store { log:table::publish_values(s.log,id,stored,values.push(v),values.len()+1), ..s })
    }),
{
    let start=a.code.len() as int;
    let next=dest+1+values.len();
    earlier(start,m,b,x,code,c);
    let d=list_field_evaluates(a,m,e,x,code,c,dest,id,values);
    let (v,s)=eval(e,at_slot(e,a.scope,next),x,store(a,x,c)).unwrap();
    resume(start,m,b,x,code,c,(v,s),d,next,next);
    let queued=values.push(v);
    flush_list_window(m,b,x,code,d,dest,id,stored,queued);
    table::publish_keeps_registrations(d.1,id,stored,queued,queued.len());
    let done=(d.0,table::publish_values(s.log,id,stored,queued,queued.len()),d.2,b.code.len() as int);
    join(x.l,code,c,d,done);
    done
}

pub(crate) closed spec fn specialized_key(b:Gen,e:Expr,op:Op,i:usize) -> bool {
    i<=255 && operand_syntax(e).name.is_none() && exists |source:Expr| #[trigger] stands_for(source,e) && (
        (op is Setfield && source is Bytes && i<b.constants.len()
            && constant_key(b.constants[i as int])==Key::Bytes(source->Bytes_0@)
            && source->Bytes_0@.len()<=MAX_SHORT_STRING)
        || (op is Seti && folds_to(source,Constant::Int(i as i64)))
    )
}

pub(super) proof fn string_key(b:Gen,e:Expr,source:Expr,i:usize)
    requires stands_for(source,e), operand_syntax(e).name.is_none(), source is Bytes, source->Bytes_0@.len()<=MAX_SHORT_STRING,
        i<=255, i<b.constants.len(), same_constant(b.constants[i as int],Constant::Bytes(source->Bytes_0)),
    ensures specialized_key(b,e,Op::Setfield,i),
{
}

pub(super) proof fn numeric_key(b:Gen,e:Expr,source:Expr,i:u8)
    requires stands_for(source,e), operand_syntax(e).name.is_none(), folds_to(source,Constant::Int(i as i64)),
    ensures specialized_key(b,e,Op::Seti,i as usize),
{
}

pub(super) proof fn specialized_place(b:Gen,key:Expr,t:usize,op:Op,i:usize,n:int)
    requires specialized_key(b,key,op,i), t<n,
    ensures field_of(op,t,i).is_some(), settled(field_of(op,t,i).unwrap(),n),
{
    constructor_places(t,i);
}

spec fn field_parts(a:Gen,mid:Gen,b:Gen,t:usize,key:Expr,value:Expr,next:int,
                    op:Op,i:usize,end:int) -> bool {
    &&& grows(a,mid) && grows(mid,b)
    &&& if op is Settable {
        &&& placed(a,mid,key,i as int,next,end)
        &&& table_expr(key) ==> i==next && end==next+1 && placed_table(a,mid,key,next)
    } else { !table_expr(key) && end==next && extended(a,mid) && specialized_key(mid,key,op,i) }
    &&& field_of(op,t,i).is_some()
    &&& field_stored(mid,b,field_of(op,t,i).unwrap(),value,end)
}

pub(crate) closed spec fn constructor_field_words(a:Gen,b:Gen,t:usize,key:Expr,value:Expr,next:int) -> bool {
    exists |mid:Gen,op:Op,i:usize,end:int| #[trigger] field_parts(a,mid,b,t,key,value,next,op,i,end)
        && record_placement_refines(a,b,t,key,value,next)
}

pub(super) proof fn emit_specialized_field(a:Gen,mid:Gen,b:Gen,t:usize,key:Expr,value:Expr,op:Op,i:usize,next:int)
    requires extended(a,mid), grows(mid,b), t<next, !table_expr(key), specialized_key(mid,key,op,i),
        field_of(op,t,i).is_some(), field_stored(mid,b,field_of(op,t,i).unwrap(),value,next),
    ensures grows(a,b), constructor_field_words(a,b,t,key,value,next),
{
    grown(a,mid,b);
    assert(field_parts(a,mid,b,t,key,value,next,op,i,next));
    assert(!(op is Settable));
    record_placement(a,mid,b,t,key,value,next,op,i,next);
}

pub(super) proof fn emit_computed_field(a:Gen,pooled:Gen,mid:Gen,b:Gen,t:usize,key:Expr,value:Expr,i:usize,next:int,end:int)
    requires extended(a,pooled), grows(pooled,mid), grows(mid,b), t<next, a.top<=next,
        placed(pooled,mid,key,i as int,next,end),
        table_expr(key) ==> i==next && end==next+1 && placed_table(pooled,mid,key,next),
        field_stored(mid,b,Place::Index(t,i),value,end),
    ensures grows(a,b), constructor_field_words(a,b,t,key,value,next),
{
    constructor_places(t,i);
    grown(a,pooled,mid);
    grown(a,mid,b);
    assert(placed(a,mid,key,i as int,next,end));
    if table_expr(key) { same_entry_placement(a,pooled,mid,key,next); }
    assert(field_parts(a,mid,b,t,key,value,next,Op::Settable,i,end));
    record_placement(a,mid,b,t,key,value,next,Op::Settable,i,end);
}

// Source behavior of a record field: key, value, then write.
#[verifier::opaque]
pub(super) open spec fn record_value(g:Scope,x:Ctx,id:usize,f:(Option<Expr>,Expr),s:Store) -> Option<Store>
    decreases f,0int,
{
    if f.0.is_none() { None } else { match eval(f.0.unwrap(),g,x,s) {
        Some((k,t)) => match eval(f.1,g,x,t) {
            Some((v,u)) => match field(Value::Table(id),operand_read(f.0.unwrap(),g,u,k)) {
                Some(r) => put_ref(x,u,r,v), None => None,
            },
            None => None,
        },
        None => None,
    } }
}

proof fn literal_key_value(g:Gen,x:Ctx,key:Expr,op:Op,i:usize,s:Store)
    requires serves(x,g), specialized_key(g,key,op,i), eval(key,g.scope,x,s).is_some(),
    ensures eval(key,g.scope,x,s) == Some((if op is Setfield { x.l.constants@[i as int] } else {
        Value::Int(i as i64)
    },s)),
{
    let e=choose |e:Expr| #[trigger] stands_for(e,key) && (
        (op is Setfield && e is Bytes && i<g.constants.len()
            && constant_key(g.constants[i as int])==Key::Bytes(e->Bytes_0@) && e->Bytes_0@.len()<=MAX_SHORT_STRING)
        || (op is Seti && folds_to(e,Constant::Int(i as i64)))
    );
    assert(eval(e,g.scope,x,s)==eval(key,g.scope,x,s));
    if op is Setfield {
        let k=g.constants[i as int];
        assert(k is Bytes && k->Bytes_0@==e->Bytes_0@);
        assert(x.l.constants@[i as int]==constant_value(k,x.l));
    }
}

proof fn record_field_at(a:Gen,mid:Gen,b:Gen,x:Ctx,code:Seq<u32>,c:Snapshot,dest:usize,id:usize,
                         key:Expr,value:Expr,queued:Seq<Value>,op:Op,i:usize,end:int) -> (d:Snapshot)
    requires
        a.top<=dest, dest+queued.len()<x.l.regs.len(), list_window(c.0,dest as int,id,queued),
        starts(a.code.len() as int,b,x,code,c),
        field_parts(a,mid,b,dest,key,value,dest+1+queued.len(),op,i,end),
        record_value(a.scope,x,id,(Some(key),value),store(a,x,c)).is_some(),
    ensures
        reaches(x.l,code,c,d), d.3==b.code.len(),
        frame(x,c,d,dest+1+queued.len(),0,false), list_window(d.0,dest as int,id,queued),
        reflects(b,x,d,record_value(a.scope,x,id,(Some(key),value),store(a,x,c)).unwrap()),
{
    reveal(record_value);
    let start=a.code.len() as int;
    let next=dest+1+queued.len();
    let p=field_of(op,dest,i).unwrap();
    earlier(start,mid,b,x,code,c);
    let s=store(a,x,c);
    started_fresh(start,b,x,code,c);
    let (k,t)=eval(key,a.scope,x,s).unwrap();
    constructor_places(dest,i);
    let ready=if op is Settable {
        let low=if next==end {255int} else {next};
        let read=run_at_slot(a,mid,key,x,code,c,i as int,low,next);
        resume(start,mid,b,x,code,c,(k,t),read,i as int,low);
        assert(frame(x,c,read,next,0,false));
        assert(read.0[dest as int]==Value::Table(id));
        read
    } else {
        literal_key_value(mid,x,key,op,i,s);
        assert(mid.code==a.code);
        stay(x.l,code,c);
        c
    };
    assert(!(p is Upfield));
    let initial=Ref::Field(Address {table:id,key:k});
    assert(denotes(x,ready.0,p,initial));
    assert(starts(mid.code.len() as int,b,x,code,ready));
    assert(store(b,x,ready)==t);
    let (v,u)=eval(value,a.scope,x,t).unwrap();
    if table_expr(value) { fresh_suffix(x.l,code,c,ready); }
    assert(a.top==b.top && next<=end);
    eval_locals(key,a.scope,x,s);
    eval_locals(value,at_slot(value,a.scope,end),x,t);
    assert(u.locals.len()==b.top);
    assignment_places::constructor_field_ref(b,x,ready,p,id,k,key,u);
    let actual=operand_read(key,a.scope,u,k);
    if !(op is Settable) { assert(operand_syntax(key).name.is_none()); }
    let r=Ref::Field(Address {table:id,key:actual});
    let d=run_field_store(mid,b,x,code,ready,p,r,value,end,v,u);
    join(x.l,code,c,ready,d);
    compose_frame(x,c,ready,d,next,end,next);
    assert(super::super::super::capture::open_below(d.1,b.top as int));
    assert(d.0[dest as int]==c.0[dest as int]);
    assert forall |j:int| 0<=j<queued.len() implies #[trigger] d.0[dest+1+j]==queued[j] by {
        assert(c.0[dest+1+j]==queued[j]);
    }
    d
}

spec fn record_placement_refines(a:Gen,b:Gen,t:usize,key:Expr,value:Expr,next:int) -> bool {
    forall |x:Ctx,code:Seq<u32>,c:Snapshot,id:usize,q:Seq<Value>|
        #[trigger] starts(a.code.len() as int,b,x,code,c) && next==t+1+q.len()
        && a.top<=t && t+q.len()<x.l.regs.len() && #[trigger] list_window(c.0,t as int,id,q)
        && record_value(a.scope,x,id,(Some(key),value),store(a,x,c)).is_some() ==>
        exists |d:Snapshot| #[trigger] reaches(x.l,code,c,d) && d.3==b.code.len()
            && frame(x,c,d,next,0,false) && list_window(d.0,t as int,id,q)
            && store(b,x,d)==record_value(a.scope,x,id,(Some(key),value),store(a,x,c)).unwrap()
}

proof fn record_placement(a:Gen,mid:Gen,b:Gen,t:usize,key:Expr,value:Expr,next:int,op:Op,i:usize,end:int)
    requires field_parts(a,mid,b,t,key,value,next,op,i,end),
    ensures record_placement_refines(a,b,t,key,value,next),
{
    assert forall |x:Ctx,code:Seq<u32>,c:Snapshot,id:usize,q:Seq<Value>|
        #[trigger] starts(a.code.len() as int,b,x,code,c) && next==t+1+q.len()
        && a.top<=t && t+q.len()<x.l.regs.len() && #[trigger] list_window(c.0,t as int,id,q)
        && record_value(a.scope,x,id,(Some(key),value),store(a,x,c)).is_some() implies
        exists |d:Snapshot| #[trigger] reaches(x.l,code,c,d) && d.3==b.code.len()
            && frame(x,c,d,next,0,false) && list_window(d.0,t as int,id,q)
            && store(b,x,d)==record_value(a.scope,x,id,(Some(key),value),store(a,x,c)).unwrap() by {
        record_field_at(a,mid,b,x,code,c,t,id,key,value,q,op,i,end);
    }
}

#[verifier::spinoff_prover]
proof fn record_field_finishes(a:Gen,b:Gen,x:Ctx,code:Seq<u32>,c:Snapshot,dest:usize,id:usize,
                              key:Expr,value:Expr,queued:Seq<Value>) -> (d:Snapshot)
    requires
        a.top<=dest, dest+queued.len()<x.l.regs.len(), list_window(c.0,dest as int,id,queued),
        starts(a.code.len() as int,b,x,code,c),
        constructor_field_words(a,b,dest,key,value,dest+1+queued.len()),
        record_value(a.scope,x,id,(Some(key),value),store(a,x,c)).is_some(),
    ensures
        reaches(x.l,code,c,d), d.3==b.code.len(),
        frame(x,c,d,dest+1+queued.len(),0,false), list_window(d.0,dest as int,id,queued),
        reflects(b,x,d,record_value(a.scope,x,id,(Some(key),value),store(a,x,c)).unwrap()),
{
    hide(record_value);
    let next=dest+1+queued.len();
    let (mid,op,i,end)=choose |mid:Gen,op:Op,i:usize,end:int| #[trigger] field_parts(a,mid,b,dest,key,value,next,op,i,end);
    record_field_at(a,mid,b,x,code,c,dest,id,key,value,queued,op,i,end)
}

// Lua's maxtostore is contextual: when a record key overlaps a list
// index, batches and record stores need not commute. Carry that width
// in the source constructor judgment, rather than pretending they do.
pub(crate) open spec fn batch_width(dest:int) -> int {
    let free=254-dest;
    if free>=160 { free/5 } else if free>=80 { 10 } else { 1 }
}

pub(super) struct Progress { pub(super) mem:Store, pub(super) stored:int, pub(super) queued:Seq<Value> }

pub(super) open spec fn publish_pending(id:usize,p:Progress) -> Store {
    Store { log:table::publish_values(p.mem.log,id,p.stored,p.queued,p.queued.len()), ..p.mem }
}

pub(super) closed spec fn queue_field(id:usize,width:int,p:Progress,v:Value,mem:Store) -> Option<Progress> {
    let q = Progress { mem, queued:p.queued.push(v), ..p };
    if q.queued.len()==width {
        if q.mem.log.len()+q.queued.len()>usize::MAX { None }
        else { Some(Progress { mem:publish_pending(id,q), stored:q.stored+width, queued:Seq::empty() }) }
    } else { Some(q) }
}

pub(super) open spec fn field_progress(id:usize,width:int,g:Scope,x:Ctx,p:Progress,f:(Option<Expr>,Expr)) -> Option<Progress>
    decreases f,2int,
{
    if f.0.is_some() {
        match record_value(g,x,id,f,p.mem) {
            Some(mem) => Some(Progress { mem, ..p }),
            None => None,
        }
    } else {
        match eval(f.1,g,x,p.mem) {
            Some((v,mem)) => queue_field(id,width,p,v,mem),
            None => None,
        }
    }
}

pub(super) closed spec fn source_prefix(fs:Seq<(Option<Expr>,Expr)>,i:nat,width:int,g:Scope,x:Ctx,s:Store) -> Option<Progress>
    decreases fs,2int,i,
{
    if i==0 { Some(Progress { mem:Store{ id:(s.id+1) as usize, ..s },stored:0,queued:Seq::empty() }) }
    else if i>fs.len() { None }
    else {
        match source_prefix(fs,(i-1) as nat,width,g,x,s) {
            Some(p) => field_progress(s.id,width,g,x,p,fs[i-1]),
            None => None,
        }
    }
}

pub(super) proof fn record_progress_view(id:usize,width:int,g:Scope,x:Ctx,p:Progress,f:(Option<Expr>,Expr))
    requires f.0.is_some(),
    ensures field_progress(id,width,g,x,p,f)==match record_value(g,x,id,f,p.mem) {
        Some(mem)=>Some(Progress{mem,..p}),None=>None,
    },
{
    hide(record_value);
    hide(eval);
    reveal(field_progress);
}

pub(super) open spec fn source_constructor(fs:Seq<(Option<Expr>,Expr)>,width:int,g:Scope,x:Ctx,s:Store) -> Option<(Value,Store)>
    decreases fs,3int,
{
    match source_prefix(fs,fs.len(),width,g,x,s) {
        Some(p) => if p.mem.log.len()+p.queued.len()<=usize::MAX {
            Some((Value::Table(s.id),publish_pending(s.id,p)))
        } else { None },
        None => None,
    }
}

proof fn source_prefix_next(fs:Seq<(Option<Expr>,Expr)>,i:nat,width:int,g:Scope,x:Ctx,s:Store)
    requires i<fs.len(), source_prefix(fs,i+1,width,g,x,s).is_some(),
    ensures source_prefix(fs,i,width,g,x,s).is_some(),
        source_prefix(fs,i+1,width,g,x,s)==field_progress(s.id,width,g,x,source_prefix(fs,i,width,g,x,s).unwrap(),fs[i as int]),
{
}

pub(super) open spec fn constructor_out(fs:Seq<(Option<Expr>,Expr)>,width:int,g:Scope,x:Ctx,s:Store) -> Option<(Value,Store)>
    decreases fs,4int,
{
    if open_field(fs) {
        match expanded_result(g,fs,width,x,s) { Some(t) => Some((Value::Table(s.id),t)), None => None }
    } else { source_constructor(fs,width,g,x,s) }
}

pub(super) open spec fn eval_table(fs:Seq<(Option<Expr>,Expr)>,width:int,g:Scope,x:Ctx,s:Store) -> Option<(Value,Store)>
    decreases fs,5int,
{
    if s.id==usize::MAX { None } else { constructor_out(fs,width,g,x,s) }
}

pub(super) proof fn table_progress_view(fs:Seq<(Option<Expr>,Expr)>,n:nat,width:int,g:Scope,x:Ctx,s:Store)
    requires n<=fs.len(),
    ensures source_prefix(fs,n,width,g,x,s)==if n==0 {
        Some(Progress{mem:Store{id:(s.id+1) as usize,..s},stored:0,queued:Seq::empty()})
    } else {match source_prefix(fs,(n-1) as nat,width,g,x,s) {
        Some(p)=>field_progress(s.id,width,g,x,p,fs[n-1]),None=>None,
    }},
{ hide(field_progress); reveal(source_prefix); }

pub(super) proof fn table_queue_view(id:usize,width:int,p:Progress,v:Value,mem:Store)
    ensures queue_field(id,width,p,v,mem)==({
        let queued=p.queued.push(v);
        if queued.len()==width {
            if mem.log.len()+queued.len()>usize::MAX {None}
            else {Some(Progress{
                mem:Store{log:table::publish_values(mem.log,id,p.stored,queued,queued.len()),..mem},
                stored:p.stored+width,queued:Seq::empty(),
            })}
        } else {Some(Progress{mem,queued,..p})}
    }),
{ reveal(queue_field); reveal(publish_pending); }

pub(super) proof fn open_fields_nonempty(fs:Seq<(Option<Expr>,Expr)>)
    requires open_field(fs),
    ensures fs.len()>0,
{ reveal(open_field); }

pub(super) proof fn empty_table_value(g:Scope,x:Ctx,s:Store)
    requires s.id<usize::MAX, s.log.len()<=usize::MAX,
    ensures eval_table(Seq::empty(),constructor_width(x,s.id),g,x,s)==Some((Value::Table(s.id),Store{id:(s.id+1) as usize,..s})),
{
    reveal(eval_table);
    reveal(source_prefix);
    reveal(open_field);
    table::publish_empty(s.log,s.id,0,Seq::empty());
}

proof fn singleton_table_child(fields:Seq<(Option<Expr>,Expr)>,g:Scope,x:Ctx,s:Store,v:Value,t:Store)
    requires fields.len()==1, fields[0].0.is_none(), !open_field(fields), s.id<usize::MAX,
        eval(fields[0].1,g,x,Store {id:(s.id+1) as usize,..s})==Some((v,t)),
        t.log.len()<usize::MAX, t.locals==s.locals,
    ensures eval_table(fields,constructor_width(x,s.id),g,x,s)==Some((Value::Table(s.id),Store {
        log:t.log.push(Entry::Write {at:Address {table:s.id,key:Value::Int(1)},value:v}),..t
    })),
{
    assert(fields.last()==fields[0]);
    table::publish_one(t.log,s.id,v);
    table::publish_empty(t.log.push(Entry::Write {at:Address {table:s.id,key:Value::Int(1)},value:v}),
        s.id,1,Seq::empty());
    reveal_with_fuel(source_prefix,2);
    reveal(field_progress);
    reveal(queue_field);
    reveal(eval_table);
}

pub(super) proof fn singleton_table_value(fields:Seq<(Option<Expr>,Expr)>,g:Scope,x:Ctx,s:Store,v:i64)
    requires fields==seq![(None,Expr::Int(v))], s.id<usize::MAX, s.log.len()<usize::MAX,
    ensures eval_table(fields,constructor_width(x,s.id),g,x,s)==Some((Value::Table(s.id),Store {
        log:s.log.push(Entry::Write {at:Address {table:s.id,key:Value::Int(1)},value:Value::Int(v)}),
        id:(s.id+1) as usize,..s
    })),
{
    let t=Store {id:(s.id+1) as usize,..s};
    singleton_table_child(fields,g,x,s,Value::Int(v),t);
}

proof fn closure_list_value(e:Expr,g:Scope,x:Ctx,s:Store)
    requires e is Table, e->Table_0@.len()==1, e->Table_0@[0].0.is_none(), e->Table_0@[0].1 is Function,
        s.id+1<usize::MAX, s.log.len()+1<usize::MAX,
        child_prototype::make_source_closure(x,Store {id:(s.id+1) as usize,..s}).is_some(),
    ensures ({
        let (v,t)=child_prototype::make_source_closure(x,Store {id:(s.id+1) as usize,..s}).unwrap();
        eval(e,g,x,s)==Some((Value::Table(s.id),Store {
            log:t.log.push(Entry::Write {at:Address {table:s.id,key:Value::Int(1)},value:v}),..t
        }))
    }),
{
    let t=Store {id:(s.id+1) as usize,..s};
    let (v,u)=child_prototype::make_source_closure(x,t).unwrap();
    let child=child_prototype::child_index(x,t.id);
    if child<x.l.descriptors.len() {
        super::super::super::capture::opened_child_cells(&x.l,t.log,child as int);
    }
    singleton_table_child(e->Table_0@,g,x,s,v,u);
}

pub(super) proof fn record_view(g:Scope,x:Ctx,id:usize,f:(Option<Expr>,Expr),s:Store)
    ensures record_value(g,x,id,f,s)==(if f.0.is_none() { None } else { match eval(f.0.unwrap(),g,x,s) {
        Some((k,t)) => match eval(f.1,g,x,t) {
            Some((v,u)) => match field(Value::Table(id),operand_read(f.0.unwrap(),g,u,k)) {
                Some(r) => put_ref(x,u,r,v), None => None,
            },
            None => None,
        },
        None => None,
    } }),
{
    reveal(record_value);
}

#[verifier::spinoff_prover]
proof fn record_keeps_registrations(g:Scope,x:Ctx,id:usize,f:(Option<Expr>,Expr),s:Store)
    requires f.0.is_some(), record_value(g,x,id,f,s).is_some(),
    ensures expression_effect(s,record_value(g,x,id,f,s).unwrap()),
    decreases f,0int,
{
    hide(eval);
    hide(record_value);
    record_view(g,x,id,f,s);
    if let Some((k,t))=eval(f.0.unwrap(),g,x,s) {
        if let Some((v,u))=eval(f.1,g,x,t) {
            let r=field(Value::Table(id),operand_read(f.0.unwrap(),g,u,k)).unwrap();
            eval_locals(f.0.unwrap(),g,x,s);
            eval_locals(f.1,g,x,t);
            field_put_keeps_frame(x,u,r,v,put_ref(x,u,r,v).unwrap());
            effect_trans(t,u,put_ref(x,u,r,v).unwrap());
            effect_trans(s,t,put_ref(x,u,r,v).unwrap());
        }
    }
}

pub(super) proof fn array_progress_view(id:usize,width:int,g:Scope,x:Ctx,p:Progress,e:Expr)
    ensures field_progress(id,width,g,x,p,(None,e)) == (match eval(e,at_slot(e,g,0),x,p.mem) {
        Some((v,mem)) => queue_field(id,width,p,v,mem),
        None => None,
    }),
{
}

#[verifier::spinoff_prover]
proof fn array_field_keeps_registrations(id:usize,width:int,g:Scope,x:Ctx,p:Progress,e:Expr,v:Value,t:Store)
    requires eval(e,at_slot(e,g,0),x,p.mem) == Some((v,t)),
        field_progress(id,width,g,x,p,(None,e)).is_some(), expression_effect(p.mem,t),
    ensures expression_effect(p.mem,field_progress(id,width,g,x,p,(None,e)).unwrap().mem),
{
    hide(field_progress);
    hide(eval);
    array_progress_view(id,width,g,x,p,e);
    let q = p.queued.push(v);
    table::publish_keeps_registrations(t.log,id,p.stored,q,q.len());
}

#[verifier::spinoff_prover]
proof fn prefix_keeps_registrations(fs:Seq<(Option<Expr>,Expr)>,i:nat,width:int,g:Scope,x:Ctx,s:Store)
    requires source_prefix(fs,i,width,g,x,s).is_some(),
    ensures expression_effect(s,source_prefix(fs,i,width,g,x,s).unwrap().mem),
    decreases fs,2int,i,
{
    hide(field_progress);
    hide(source_prefix);
    if i > 0 {
        assert(i <= fs.len()) by { reveal_with_fuel(source_prefix,1); }
        source_prefix_next(fs,(i-1) as nat,width,g,x,s);
        let p = source_prefix(fs,(i-1) as nat,width,g,x,s).unwrap();
        prefix_keeps_registrations(fs,(i-1) as nat,width,g,x,s);
        let f = fs[i-1];
        if f.0.is_some() {
            assert(record_value(g,x,s.id,f,p.mem).is_some()
                && source_prefix(fs,i,width,g,x,s).unwrap().mem==record_value(g,x,s.id,f,p.mem).unwrap()) by {
                reveal(field_progress);
            }
            record_keeps_registrations(g,x,s.id,f,p.mem);
        }
        else {
            let e = f.1;
            assert(f == (None,e));
            array_progress_view(s.id,width,g,x,p,e);
            let scope = at_slot(e,g,0);
            let (v,t) = eval(e,scope,x,p.mem).unwrap();
            assert(decreases_to!(fs => f));
            assert(decreases_to!(f => e));
            eval_locals(e,scope,x,p.mem);
            array_field_keeps_registrations(s.id,width,g,x,p,e,v,t);
        }
        effect_trans(s,p.mem,source_prefix(fs,i,width,g,x,s).unwrap().mem);
    } else {
        assert(source_prefix(fs,i,width,g,x,s).unwrap().mem==Store {id:(s.id+1) as usize,..s}) by { reveal_with_fuel(source_prefix,1); }
    }
}

#[verifier::spinoff_prover]
pub(super) proof fn table_keeps_locals(fs:Seq<(Option<Expr>,Expr)>,width:int,g:Scope,x:Ctx,s:Store)
    ensures eval_table(fs,width,g,x,s).is_some() ==> expression_effect(s,eval_table(fs,width,g,x,s).unwrap().1),
    decreases fs,4int,
{
    if eval_table(fs,width,g,x,s).is_some() {
        if open_field(fs) {
            let i = (fs.len()-1) as nat;
            let p = source_prefix(fs,i,width,g,x,s).unwrap();
            prefix_keeps_registrations(fs,i,width,g,x,s);
            assert(fs.last() == fs[fs.len()-1]);
            let e = fs.last().1;
            eval_all_locals(e,g,x,p.mem);
            let (vs,h) = eval_all(e,g,x,p.mem).unwrap();
            effect_trans(s,p.mem,h);
            table::publish_keeps_registrations(h.log,s.id,p.stored,p.queued+vs,p.queued.len()+vs.len());
        } else {
            let p = source_prefix(fs,fs.len(),width,g,x,s).unwrap();
            prefix_keeps_registrations(fs,fs.len(),width,g,x,s);
            table::publish_keeps_registrations(p.mem.log,s.id,p.stored,p.queued,p.queued.len());
        }
    }
}

spec fn header_written(a:Gen,h:Gen,fs:Seq<(Option<Expr>,Expr)>,dest:int) -> bool {
    let array=array_fields(fs,fs.len());
    let hash=fs.len()-array;
    let bits=if hash==0 {0int} else {usize::BITS - ((hash-1) as usize).leading_zeros() + 1};
    0<=bits<=32 && table_emitted(a,h,true,dest,bits,array-(if open_field(fs) {1int} else {0int}))
}

pub(crate) closed spec fn constructor_header(a:Gen,b:Gen,fs:Seq<(Option<Expr>,Expr)>,dest:int) -> bool {
    exists |h:Gen| #[trigger] header_written(a,h,fs,dest) && grows(h,b)
}

pub(crate) open spec fn header_slot(a:Gen,b:Gen,dest:int) -> bool {
    let pc=a.code.len() as int;
    &&& pc<b.code.len()
    &&& tag(b.code[pc])==19 && a_of(b.code[pc])==dest
}

// The allocation premise applies at every reached NEWTABLE, not only
// to the first allocation in a nested constructor.
pub(super) closed spec fn fresh_path(l:Layout,code:Seq<u32>,c:Snapshot) -> bool {
    forall |d:Snapshot| #[trigger] reaches(l,code,c,d) && l.regs.len()<=d.0.len()
        && 0<=d.3<code.len() && tag(code[d.3])==19 ==> table::fresh(&l,d.0,d.1,d.2)
}

proof fn fresh_suffix(l:Layout,code:Seq<u32>,c:Snapshot,d:Snapshot)
    requires fresh_path(l,code,c), reaches(l,code,c,d),
    ensures fresh_path(l,code,d),
{
    assert forall |e:Snapshot| #[trigger] reaches(l,code,d,e) && l.regs.len()<=e.0.len()
        && 0<=e.3<code.len() && tag(code[e.3])==19 implies
        table::fresh(&l,e.0,e.1,e.2) by { join(l,code,c,d,e); }
}

pub(super) proof fn started_fresh(start:int,b:Gen,x:Ctx,code:Seq<u32>,c:Snapshot)
    requires starts(start,b,x,code,c),
    ensures fresh_path(x.l,code,c),
{ reveal(allocation_schedule); reveal(allocation_word); }

proof fn header_policy(start:int,b:Gen,x:Ctx,code:Seq<u32>,c:Snapshot)
    requires starts(start,b,x,code,c), 0<=c.3<code.len(), tag(code[c.3])==19,
    ensures table::fresh(&x.l,c.0,c.1,c.2), constructor_width(x,c.2)==batch_width(a_of(code[c.3])),
{
    stay(x.l,code,c);
    reveal(allocation_schedule);
    reveal(allocation_word);
}

spec fn constructor_starts(a:Gen,b:Gen,x:Ctx,code:Seq<u32>,c:Snapshot,dest:int) -> bool {
    &&& starts(a.code.len() as int,b,x,code,c)
    &&& 0<=a.top<=dest<x.l.regs.len()
    &&& table::fresh(&x.l,c.0,c.1,c.2) && fresh_path(x.l,code,c)
}

spec fn prefix_landed(a:Gen,b:Gen,x:Ctx,code:Seq<u32>,c:Snapshot,d:Snapshot,p:Progress,dest:int,stored:int,pending:int) -> bool {
    &&& reaches(x.l,code,c,d) && d.3==b.code.len()
    &&& frame(x,c,d,dest,0,false)
    &&& reflects(b,x,d,p.mem)
    &&& p.stored==stored && p.queued.len()==pending
    &&& dest+pending<x.l.regs.len() && list_window(d.0,dest,c.2,p.queued)
}

pub(crate) closed spec fn constructor_prefix(a:Gen,b:Gen,fs:Seq<(Option<Expr>,Expr)>,dest:int,i:nat,stored:int,pending:int) -> bool {
    forall |x:Ctx,code:Seq<u32>,c:Snapshot| #[trigger] constructor_starts(a,b,x,code,c,dest)
        && source_prefix(fs,i,batch_width(dest),a.scope,x,store(a,x,c)).is_some() ==>
        exists |d:Snapshot| #[trigger] prefix_landed(a,b,x,code,c,d,
            source_prefix(fs,i,batch_width(dest),a.scope,x,store(a,x,c)).unwrap(),dest,stored,pending)
}

pub(crate) closed spec fn constructed(a:Gen,b:Gen,fs:Seq<(Option<Expr>,Expr)>,dest:int) -> bool {
    forall |x:Ctx,code:Seq<u32>,c:Snapshot| #[trigger] constructor_starts(a,b,x,code,c,dest)
        && source_constructor(fs,batch_width(dest),a.scope,x,store(a,x,c)).is_some() ==>
        exists |d:Snapshot| #[trigger] lands(b,x,code,c,source_constructor(fs,batch_width(dest),a.scope,x,store(a,x,c)).unwrap(),d,dest,dest,false)
}

// Reserving the expression destination changes the frame watermark,
// not the original source state or the start of the code range.
pub(super) proof fn constructor_expression(a:Gen,m:Gen,b:Gen,fs:Seq<(Option<Expr>,Expr)>,dest:int)
    requires grows(a,m), a.code==m.code, constructor_header(m,b,fs,dest),
        !open_field(fs) ==> constructed(m,b,fs,dest),
    ensures constructor_header(a,b,fs,dest), header_slot(a,b,dest),
        !open_field(fs) ==> constructed(a,b,fs,dest),
{
    let h=choose |h:Gen| header_written(m,h,fs,dest) && grows(h,b);
    let array=array_fields(fs,fs.len());
    let hash=fs.len()-array;
    let bits=if hash==0 {0int} else {usize::BITS-((hash-1) as usize).leading_zeros()+1};
    let fixed=array-(if open_field(fs) {1int} else {0int});
    assert(table_emitted(m,h,true,dest,bits,fixed));
    let words=choose |w:(Instruction,Option<Instruction>)| table_tail(m,h,w) && table_words_shape(true,dest,bits,fixed,w);
    grown(a,m,h);
    assert(table_tail(a,h,words));
    assert(table_emitted(a,h,true,dest,bits,fixed));
    assert(header_written(a,h,fs,dest));
    reveal(table_emitted);
    reveal(table_tail);
    reveal(table_words_shape);
    assert(b.code[a.code.len() as int]==h.code[a.code.len() as int]);
    if open_field(fs) { return; }
    assert forall |x:Ctx,code:Seq<u32>,c:Snapshot| #[trigger] constructor_starts(a,b,x,code,c,dest)
        && source_constructor(fs,batch_width(dest),a.scope,x,store(a,x,c)).is_some() implies
        exists |d:Snapshot| #[trigger] lands(b,x,code,c,source_constructor(fs,batch_width(dest),a.scope,x,store(a,x,c)).unwrap(),d,dest,dest,false) by {
        assert(constructor_starts(m,b,x,code,c,dest));
        assert(store(a,x,c)==store(m,x,c));
    }
}

// Split the pending list window at the end of the fixed frame.
struct ListTail { base:int, values:Seq<Value> }

closed spec fn produce_list_tail(l:Layout,c:Snapshot,code:Seq<u32>,top:Option<OpenTop>) -> Option<(Snapshot,ListTail)> {
    let w=code[c.3];
    let a=a_of(w);
    if !(0<=c.3<code.len() && a<l.regs.len()<=c.0.len() && c_of(w)==0) { None }
    else if tag(w)==80 && top.is_none() && l.hidden && b_of(w)==l.fixed && w & (1u32<<15)==0 {
        Some(((c.0,c.1,c.2,c.3+1),ListTail {base:a,values:l.args@}))
    } else if let Some(args)=call_args(l,c,code,top) {
        match ask(Request::CallAll,args,heap(l,c)) {
            Some((values,h)) => Some(((reply_regs(l,c,h)+h.outside,h.log,h.id,c.3+1),ListTail {base:a,values})),
            None => None,
        }
    } else { None }
}

closed spec fn consume_list_tail(l:Layout,c:Snapshot,code:Seq<u32>,tail:ListTail) -> Option<Snapshot> {
    let w=code[c.3];
    let a=a_of(w);
    let extended=table::extended(w);
    let values=c.0.subrange(a+1,tail.base)+tail.values;
    let offset=table::offset(w,table::high(w,code,c.3));
    if 0<=c.3<code.len() && tag(w)==78 && table::count(w)==0
        && (!extended || (c.3+1<code.len() && tag(code[c.3+1])==84))
        && a+1<=tail.base<=l.regs.len()<=c.0.len() && c.0[a] is Table
        && 0<=offset && offset+values.len()<=usize::MAX && c.1.len()+values.len()<=usize::MAX
    {
        Some((c.0,table::publish_values(c.1,c.0[a]->Table_0,offset,values,values.len()),c.2,
            c.3+if extended {2int} else {1int}))
    } else { None }
}

pub(super) closed spec fn settle_list(l:Layout,c:Snapshot,code:Seq<u32>,top:OpenTop) -> Option<Snapshot> {
    let base=fixed_end(top,l.regs.len() as int);
    if top.spill.len()==top.end-base {
        consume_list_tail(l,c,code,ListTail {base,values:top.spill})
    } else { None }
}

pub(super) proof fn settle_forward(l:Layout,s:Snapshot,code:Seq<u32>,top:OpenTop,out:Snapshot)
    requires settle_list(l,s,code,top)==Some(out),
    ensures out.3>s.3,
{ reveal(settle_list); reveal(consume_list_tail); }

pub(super) proof fn settle_keeps_registrations(l:Layout,s:Snapshot,code:Seq<u32>,top:OpenTop,out:Snapshot)
    requires settle_list(l,s,code,top)==Some(out),
    ensures bind::close_slots(out.1)==bind::close_slots(s.1),
        super::super::super::capture::open_slots(out.1)==super::super::super::capture::open_slots(s.1),
{
    let w=code[s.3];
    let values=s.0.subrange(a_of(w)+1,fixed_end(top,l.regs.len() as int))+top.spill;
    table::publish_keeps_registrations(s.1,s.0[a_of(w)]->Table_0,
        table::offset(w,table::high(w,code,s.3)),values,values.len());
}

proof fn reached_settle_list(l:Layout,code:Seq<u32>,first:Snapshot,d:Snapshot,n:nat,top:OpenTop,f:Snapshot)
    requires n>0, open_run(l,first,code,None,n)==Some((d,Some(top))), settle_list(l,d,code,top)==Some(f),
    ensures reaches(l,code,first,f),
{
    assert(0<=d.3<code.len() && tag(code[d.3])==78);
    answer_open(l,first,code,n,d,top,f);
}

pub(super) proof fn same_settle_list(l:Layout,d:Snapshot,a:Seq<u32>,b:Seq<u32>,top:OpenTop)
    requires a.len()==b.len(), 0<=d.3<a.len() ==> {
        &&& (tag(a[d.3])==78 || tag(b[d.3])==78) ==> a[d.3]==b[d.3]
        &&& tag(a[d.3])==78 && table::extended(a[d.3]) && d.3+1<a.len()
            && (tag(a[d.3+1])==84 || tag(b[d.3+1])==84) ==> a[d.3+1]==b[d.3+1]
    },
    ensures settle_list(l,d,a,top)==settle_list(l,d,b,top),
{}

closed spec fn open_list_edge(l:Layout,c:Snapshot,code:Seq<u32>,top:Option<OpenTop>) -> Option<Snapshot> {
    match produce_list_tail(l,c,code,top) {
        Some((d,tail)) => consume_list_tail(l,d,code,tail),
        None => None,
    }
}

proof fn threaded_open_list(l:Layout,c:Snapshot,a:Seq<u32>,b:Seq<u32>,top:Option<OpenTop>)
    requires crate::branch::same_jump_exits(a,b),
    ensures open_list_edge(l,c,a,top)==open_list_edge(l,c,b,top),
{
    use crate::branch::threading::{is_jump,unchanged_non_jump};
    unchanged_non_jump(a,b,c.3);
    assert(produce_list_tail(l,c,a,top)==produce_list_tail(l,c,b,top));
    if let Some((d,t))=produce_list_tail(l,c,a,top) {
        unchanged_non_jump(a,b,d.3);
        unchanged_non_jump(a,b,d.3+1);
        if 0<=d.3<a.len() && !is_jump(a,d.3) && tag(a[d.3])==78 && table::extended(a[d.3])
            && d.3+1<a.len() && tag(a[d.3+1])==84 {
            assert(a[d.3+1]==b[d.3+1]);
        }
        assert(consume_list_tail(l,d,a,t)==consume_list_tail(l,d,b,t));
    }
}

// In particular this admits nonempty replies even when all 255 slots
// of the fixed frame are present. The bounds are allocation bounds.
proof fn open_call_publishes(a:Gen,b:Gen,x:Ctx,code:Seq<u32>,c:Snapshot,top:Option<OpenTop>,dest:int,
    stored:int,id:usize,queued:Seq<Value>,args:Seq<Value>,reply:Seq<Value>,h:Heap)
    requires
        table_emitted(a,b,false,dest,0,stored), 0<=c.3+1==a.code.len(),
        b.code.len()<=code.len(), forall |i:int| a.code.len()<=i<b.code.len() ==> #[trigger] code[i]==b.code[i],
        0<=c.3, c_of(code[c.3])==0, a_of(code[c.3])==dest+1+queued.len(),
        a_of(code[c.3])<x.l.regs.len()<=c.0.len(),
        call_args(x.l,c,code,top)==Some(args), ask(Request::CallAll,args,heap(x.l,c))==Some((reply,h)),
        list_window(reply_regs(x.l,c,h),dest,id,queued), stored+queued.len()+reply.len()<=usize::MAX,
        h.log.len()+queued.len()+reply.len()<=usize::MAX,
    ensures open_list_edge(x.l,c,code,top)==Some((reply_regs(x.l,c,h)+h.outside,
        table::publish_values(h.log,id,stored,queued+reply,queued.len()+reply.len()),h.id,b.code.len() as int)),
{
    let pc=c.3+1;
    let words=choose |w:(Instruction,Option<Instruction>)| table_tail(a,b,w) && table_words_shape(false,dest,0,stored,w);
    let w=code[pc];
    assert(w==words.0.0);
    if words.1.is_some() { assert(code[pc+1]==words.1.unwrap().0); }
    let base=dest+1+queued.len();
    let cells=reply_regs(x.l,c,h)+h.outside;
    let d=(cells,h.log,h.id,pc);
    let tail=ListTail {base,values:reply};
    assert(produce_list_tail(x.l,c,code,top)==Some((d,tail)));
    assert(1u32<<15u32==32768u32) by(bit_vector);
    assert(table::extended(w)==words.1.is_some());
    assert(table::high(w,code,pc)==stored/1024);
    assert(stored==(stored/1024)*1024+stored%1024);
    assert(table::offset(w,table::high(w,code,pc))==stored);
    assert(pc+if table::extended(w) {2int} else {1int} == b.code.len());
    super::super::super::capture::refresh_length(c.0.take(x.l.regs.len() as int),h.open);
    assert(cells[dest]==Value::Table(id));
    assert(cells.subrange(dest+1,base) =~= queued) by {
        assert forall |i:int| 0<=i<queued.len() implies #[trigger] cells.subrange(dest+1,base)[i]==queued[i] by {
            assert(cells[dest+1+i]==reply_regs(x.l,c,h)[dest+1+i]);
        }
    }
}

// An open result is a two-part trace: ordinary execution up to the
// open chain, followed by the chain and the SETLIST consumer.
spec fn open_constructor_lands(a:Gen,b:Gen,x:Ctx,code:Seq<u32>,c:Snapshot,f:Snapshot,dest:int,t:Store) -> bool {
    &&& f.3==b.code.len() && f.0[dest]==Value::Table(c.2) && store(b,x,f)==t
    &&& frame(x,c,f,dest,0,false)
    &&& exists |first:Snapshot,call:Snapshot,top:Option<OpenTop>,n:nat|
        #![trigger open_run(x.l,first,code,None,n), open_list_edge(x.l,call,code,top)]
        reaches(x.l,code,c,first) && open_run(x.l,first,code,None,n)==Some((call,top))
            && open_list_edge(x.l,call,code,top)==Some(f)
}

spec fn open_constructor_result(a:Gen,fs:Seq<(Option<Expr>,Expr)>,dest:int,x:Ctx,s:Store) -> Option<Store> {
    if !open_field(fs) { None }
    else if let Some(p)=source_prefix(fs,(fs.len()-1) as nat,batch_width(dest),a.scope,x,s) {
        match call_window(fs.last().1,a.scope,x,p.mem) {
            Some((args,t)) if super::super::super::calls::external(&x.l,args[0]) =>
                match ask(Request::CallAll,args,store_heap(t)) {
                    Some((reply,h)) if p.stored+p.queued.len()+reply.len()<=usize::MAX
                        && h.log.len()+p.queued.len()+reply.len()<=usize::MAX => {
                        let values=p.queued+reply;
                        Some(Store { log:table::publish_values(h.log,s.id,p.stored,values,values.len()), ..reply_store(t,h) })
                    },
                    _ => None,
                },
            _ => None,
        }
    } else { None }
}

pub(crate) closed spec fn constructed_open_call(a:Gen,b:Gen,fs:Seq<(Option<Expr>,Expr)>,dest:int) -> bool {
    forall |x:Ctx,code:Seq<u32>,c:Snapshot| #[trigger] constructor_starts(a,b,x,code,c,dest)
        && open_constructor_result(a,fs,dest,x,store(a,x,c)).is_some() ==>
        exists |f:Snapshot| #[trigger] open_constructor_lands(a,b,x,code,c,f,dest,
            open_constructor_result(a,fs,dest,x,store(a,x,c)).unwrap())
}

#[verifier::spinoff_prover]
pub(super) proof fn finish_open_constructor(a:Gen,m:Gen,tail:Gen,b:Gen,fs:Seq<(Option<Expr>,Expr)>,dest:int,i:nat,stored:int,pending:int)
    requires grows(a,m), grows(m,tail), i+1==fs.len(), open_field(fs),
        0<=pending, constructor_prefix(a,m,fs,dest,i,stored,pending),
        (fs.last().1 is Call || fs.last().1 is Method) ==>
            statement::calls_with(m,tail,fs.last().1,dest+1+pending,68,0,false),
        table_emitted(tail,b,false,dest,0,stored),
    ensures constructed_open_call(a,b,fs,dest),
{
    grown(m,tail,b);
    let base=dest+1+pending;
    assert forall |x:Ctx,code:Seq<u32>,c:Snapshot| #[trigger] constructor_starts(a,b,x,code,c,dest)
        && open_constructor_result(a,fs,dest,x,store(a,x,c)).is_some() implies
        exists |f:Snapshot| #[trigger] open_constructor_lands(a,b,x,code,c,f,dest,
            open_constructor_result(a,fs,dest,x,store(a,x,c)).unwrap()) by {
        let s=store(a,x,c);
        let p=source_prefix(fs,i,batch_width(dest),a.scope,x,s).unwrap();
        let d=prefix_end(a,m,b,fs,dest,i,stored,pending,x,code,c,p);
        let e=fs.last().1;
        let (args,t)=call_window(e,a.scope,x,p.mem).unwrap();
        assert(e is Call || e is Method);
        earlier(m.code.len() as int,tail,b,x,code,d);
        let (first,call,top,n)=statement::open_call_input(m,tail,e,base,x,code,d);
        let (reply,h)=ask(Request::CallAll,args,store_heap(t)).unwrap();
        let after=place_reply(x.l,call,base,0,x.l.regs.len() as int,reply,h);
        place_reply_current(tail,x,call,t,base,0,x.l.regs.len() as int,reply,h);
        assert(after.0==reply_regs(x.l,call,h)+h.outside) by {
            let regs=reply_regs(x.l,call,h);
            super::super::super::capture::refresh_length(call.0.take(x.l.regs.len() as int),h.open);
            assert(Seq::new(x.l.regs.len() as nat,|i:int| regs[i]) =~= regs);
            assert(after.0 =~= regs+h.outside);
        };
        compose_frame(x,d,call,after,base,base,base);
        assert(list_window(reply_regs(x.l,call,h),dest,c.2,p.queued)) by {
            assert(super::super::super::capture::open_below(after.1,tail.top as int));
            assert(after.0[dest]==d.0[dest]);
            assert forall |j:int| 0<=j<p.queued.len() implies #[trigger] reply_regs(x.l,call,h)[dest+1+j]==p.queued[j] by {
                assert(after.0[dest+1+j]==d.0[dest+1+j]);
            }
        }
        open_call_publishes(tail,b,x,code,call,top,dest,stored,c.2,p.queued,args,reply,h);
        let f=open_list_edge(x.l,call,code,top).unwrap();
        join(x.l,code,c,d,first);
        table::publish_keeps_registrations(h.log,c.2,stored,p.queued+reply,p.queued.len()+reply.len());
        assert(frame(x,d,f,base,0,false));
        compose_frame(x,c,d,f,dest,base,dest);
        assert(f.3==b.code.len() && f.0[dest]==Value::Table(c.2));
        let expected=open_constructor_result(a,fs,dest,x,s).unwrap();
        assert(store(b,x,f)==expected);
        assert(open_constructor_lands(a,b,x,code,c,f,dest,expected));
    }
}

proof fn consume_emitted_tail(a:Gen,b:Gen,l:Layout,code:Seq<u32>,d:Snapshot,dest:int,stored:int,id:usize,
    pending:Seq<Value>,reply:Seq<Value>)
    requires table_emitted(a,b,false,dest,0,stored), d.3==a.code.len(), b.code.len()<=code.len(),
        forall |i:int| a.code.len()<=i<b.code.len() ==> #[trigger] code[i]==b.code[i],
        list_window(d.0,dest,id,pending), dest+1+pending.len()<=l.regs.len()<=d.0.len(),
        open_values(l,d,dest+1+pending.len(),written_top(dest+1+pending.len(),l.regs.len() as int,reply))==reply,
        stored+pending.len()+reply.len()<=usize::MAX, d.1.len()+pending.len()+reply.len()<=usize::MAX,
    ensures settle_list(l,d,code,written_top(dest+1+pending.len(),l.regs.len() as int,reply))
        ==Some((d.0,table::publish_values(d.1,id,stored,pending+reply,pending.len()+reply.len()),d.2,b.code.len() as int)),
{
    let words=choose |w:(Instruction,Option<Instruction>)| table_tail(a,b,w) && table_words_shape(false,dest,0,stored,w);
    let w=code[d.3];
    assert(w==words.0.0);
    assert(1u32<<15u32==32768u32) by(bit_vector);
    assert(table::extended(w)==words.1.is_some());
    if words.1.is_some() { assert(code[d.3+1]==words.1.unwrap().0); }
    assert(table::high(w,code,d.3)==stored/1024);
    assert(stored==(stored/1024)*1024+stored%1024);
    let base=dest+1;
    let n=l.regs.len() as int;
    let top=written_top(base+pending.len(),n,reply);
    assert(d.0.subrange(base,base+pending.len()) =~= pending) by {
        assert forall |j:int| 0<=j<pending.len() implies #[trigger] d.0.subrange(base,base+pending.len())[j]==pending[j] by {
            assert(d.0.subrange(base,base+pending.len())[j]==d.0[base+j]);
        }
    }
    join_top(l,d,base,pending,reply);
    assert(open_values(l,d,base,top)==pending+reply);
}

pub(super) proof fn expanded_result_view(g:Scope,fs:Seq<(Option<Expr>,Expr)>,width:int,x:Ctx,s:Store)
    requires open_field(fs),
    ensures expanded_result(g,fs,width,x,s)==match source_prefix(fs,(fs.len()-1) as nat,width,g,x,s) {
        Some(p)=>match eval_all(fs.last().1,g,x,p.mem) {
            Some((reply,h)) if p.stored+p.queued.len()+reply.len()<=usize::MAX
                && h.log.len()+p.queued.len()+reply.len()<=usize::MAX => Some(Store {
                    log:table::publish_values(h.log,s.id,p.stored,p.queued+reply,p.queued.len()+reply.len()), ..h
                }),
            _=>None,
        },
        None=>None,
    },
{
    reveal(expanded_result);
}

pub(super) open spec fn expanded_result(g:Scope,fs:Seq<(Option<Expr>,Expr)>,width:int,x:Ctx,s:Store) -> Option<Store>
    decreases fs,3int,
{
    if !open_field(fs) { None } else {
        match source_prefix(fs,(fs.len()-1) as nat,width,g,x,s) {
            Some(p) => match eval_all(fs.last().1,g,x,p.mem) {
                Some((reply,h)) if p.stored+p.queued.len()+reply.len()<=usize::MAX
                    && h.log.len()+p.queued.len()+reply.len()<=usize::MAX => Some(Store {
                    log:table::publish_values(h.log,s.id,p.stored,p.queued+reply,p.queued.len()+reply.len()), ..h
                }),
                _ => None,
            },
            None => None,
        }
    }
}

spec fn expanded_lands(b:Gen,x:Ctx,code:Seq<u32>,c:Snapshot,dest:int,expected:Store) -> bool {
    &&& exists |f:Snapshot| #[trigger] lands(b,x,code,c,(Value::Table(c.2),expected),f,dest,dest,false)
    &&& exists |first:Snapshot,d:Snapshot,n:nat,top:OpenTop|
        #![trigger open_run(x.l,first,code,None,n), settle_list(x.l,d,code,top)] {
        &&& n>0 && reaches(x.l,code,c,first) && open_run(x.l,first,code,None,n)==Some((d,Some(top)))
        &&& match settle_list(x.l,d,code,top) {
            Some(f) => f.3==b.code.len() && f.0[dest]==Value::Table(c.2) && store(b,x,f)==expected
                && frame(x,c,f,dest,0,false) && reaches(x.l,code,c,f),
            None => false,
        }
    }
}

pub(crate) closed spec fn constructed_expanded(a:Gen,b:Gen,fs:Seq<(Option<Expr>,Expr)>,dest:int) -> bool {
    forall |x:Ctx,code:Seq<u32>,c:Snapshot| #[trigger] constructor_starts(a,b,x,code,c,dest)
        && expanded_result(a.scope,fs,batch_width(dest),x,store(a,x,c)).is_some() ==>
        expanded_lands(b,x,code,c,dest,expanded_result(a.scope,fs,batch_width(dest),x,store(a,x,c)).unwrap())
}

#[verifier::spinoff_prover]
#[verifier::rlimit(30)]
pub(super) proof fn finish_expanded_constructor(a:Gen,m:Gen,tail:Gen,b:Gen,fs:Seq<(Option<Expr>,Expr)>,dest:int,i:nat,stored:int,pending:int)
    requires grows(a,m), grows(m,tail), i+1==fs.len(), open_field(fs),
        0<=pending, constructor_prefix(a,m,fs,dest,i,stored,pending),
        statement::open_yields(m.code.len() as int,tail,
            |x:Ctx,s:Store| eval_all(fs.last().1,m.scope,x,s),dest+1+pending),
        table_emitted(tail,b,false,dest,0,stored),
    ensures constructed_expanded(a,b,fs,dest),
{
    grown(m,tail,b);
    let base=dest+1+pending;
    let meaning=|x:Ctx,s:Store| eval_all(fs.last().1,m.scope,x,s);
    assert forall |x:Ctx,code:Seq<u32>,c:Snapshot| #[trigger] constructor_starts(a,b,x,code,c,dest)
        && expanded_result(a.scope,fs,batch_width(dest),x,store(a,x,c)).is_some() implies
        expanded_lands(b,x,code,c,dest,expanded_result(a.scope,fs,batch_width(dest),x,store(a,x,c)).unwrap()) by {
        let s=store(a,x,c);
        let p=source_prefix(fs,i,batch_width(dest),a.scope,x,s).unwrap();
        let d=prefix_end(a,m,b,fs,dest,i,stored,pending,x,code,c,p);
        earlier(m.code.len() as int,tail,b,x,code,d);
        let (first,filled,n)=statement::open_yields_at(m.code.len() as int,tail,meaning,base,x,code,d);
        let (reply,h)=meaning(x,p.mem).unwrap();
        assert(list_window(filled.0,dest,c.2,p.queued)) by {
            assert(super::super::super::capture::open_below(filled.1,tail.top as int));
            assert(filled.0[dest]==d.0[dest]);
            assert forall |j:int| 0<=j<p.queued.len() implies #[trigger] filled.0[dest+1+j]==p.queued[j] by {
                assert(filled.0[dest+1+j]==d.0[dest+1+j]);
            }
        }
        consume_emitted_tail(tail,b,x.l,code,filled,dest,stored,c.2,p.queued,reply);
        let top=written_top(base,x.l.regs.len() as int,reply);
        let f=settle_list(x.l,filled,code,top).unwrap();
        reached_settle_list(x.l,code,first,filled,n,top,f);
        join(x.l,code,c,d,first);
        join(x.l,code,c,first,f);
        assert(a.scope==m.scope);
        assert(eval_all(fs.last().1,a.scope,x,p.mem)==Some((reply,h)));
        table::publish_keeps_registrations(h.log,c.2,p.stored,p.queued+reply,p.queued.len()+reply.len());
        assert(f.0==filled.0);
        assert(frame(x,filled,f,base,0,false));
        compose_frame(x,d,filled,f,base,base,dest);
        compose_frame(x,c,d,f,dest,dest,dest);
        assert(store(b,x,f)==expanded_result(a.scope,fs,batch_width(dest),x,s).unwrap());
        assert(frame(x,c,f,dest,0,false));
        let expected=expanded_result(a.scope,fs,batch_width(dest),x,s).unwrap();
        assert(lands(b,x,code,c,(Value::Table(c.2),expected),f,dest,dest,false));
        assert(expanded_lands(b,x,code,c,dest,expected));
    }
}

pub(crate) open spec fn table_expr(e:Expr) -> bool {
    bare(e) is Table
}

pub(super) open spec fn at_slot(e:Expr,g:Scope,dest:int) -> Scope { g }

pub(crate) closed spec fn placed_table(a:Gen,b:Gen,e:Expr,dest:int) -> bool {
    table_expr(e) ==> forall |x:Ctx,code:Seq<u32>,c:Snapshot| {
        let result=eval(e,at_slot(e,a.scope,dest),x,store(a,x,c));
        #[trigger] starts(a.code.len() as int,b,x,code,c) && fresh_path(x.l,code,c) && result.is_some() ==>
            exists |d:Snapshot| #[trigger] lands(b,x,code,c,result.unwrap(),d,dest,dest,false)
    }
}

pub(super) proof fn run_at_slot(a:Gen,b:Gen,e:Expr,x:Ctx,code:Seq<u32>,c:Snapshot,r:int,lo:int,slot:int) -> (d:Snapshot)
    requires starts(a.code.len() as int,b,x,code,c), store(a,x,c)==store(b,x,c),
        eval(e,at_slot(e,a.scope,slot),x,store(a,x,c)).is_some(),
        if table_expr(e) { placed_table(a,b,e,slot) && fresh_path(x.l,code,c) && r==slot && lo==slot }
        else { yields(a.code.len() as int,b,meaning(e,a.scope),r,lo,false) },
    ensures lands(b,x,code,c,eval(e,at_slot(e,a.scope,slot),x,store(a,x,c)).unwrap(),d,r,lo,false),
{
    if table_expr(e) {
        let out=eval(e,at_slot(e,a.scope,slot),x,store(a,x,c)).unwrap();
        choose |d:Snapshot| #[trigger] lands(b,x,code,c,out,d,r,lo,false)
    } else { run(a.code.len() as int,b,meaning(e,a.scope),r,lo,false,x,code,c) }
}

proof fn same_entry_placement(a:Gen,m:Gen,b:Gen,e:Expr,dest:int)
    requires grows(a,m), a.code==m.code, placed_table(m,b,e,dest),
    ensures placed_table(a,b,e,dest),
{
    if table_expr(e) {
        assert(at_slot(e,a.scope,dest)==at_slot(e,m.scope,dest));
        assert forall |x:Ctx,code:Seq<u32>,c:Snapshot|
            #[trigger] starts(a.code.len() as int,b,x,code,c) && fresh_path(x.l,code,c)
            && eval(e,at_slot(e,a.scope,dest),x,store(a,x,c)).is_some() implies
            exists |d:Snapshot| #[trigger] lands(b,x,code,c,eval(e,at_slot(e,a.scope,dest),x,store(a,x,c)).unwrap(),d,dest,dest,false) by {};
    }
}

pub(super) proof fn parenthesized_table(a:Gen,m:Gen,b:Gen,e:Expr,dest:int)
    requires e is Paren, grows(a,m), a.code==m.code,
        table_expr(*e->Paren_0) ==> placed_table(m,b,*e->Paren_0,dest),
    ensures table_expr(e) ==> placed_table(a,b,e,dest),
{
    if table_expr(e) {
        let u=*e->Paren_0;
        assert(bare(e)==bare(u));
        assert(at_slot(e,a.scope,dest)==at_slot(u,m.scope,dest));
        assert forall |x:Ctx,code:Seq<u32>,c:Snapshot|
            #[trigger] starts(a.code.len() as int,b,x,code,c) && fresh_path(x.l,code,c)
            && eval(e,at_slot(e,a.scope,dest),x,store(a,x,c)).is_some() implies
            exists |d:Snapshot| #[trigger] lands(b,x,code,c,eval(e,at_slot(e,a.scope,dest),x,store(a,x,c)).unwrap(),d,dest,dest,false) by {
            assert(eval(e,at_slot(e,a.scope,dest),x,store(a,x,c))==eval(u,at_slot(u,m.scope,dest),x,store(m,x,c)));
        };
    }
}

spec fn header_allocated(a:Gen,x:Ctx,code:Seq<u32>,c:Snapshot,dest:int,d:Snapshot) -> bool {
    &&& reaches(x.l,code,c,d) && d.3==a.code.len()+2
    &&& d.0==c.0.update(dest,Value::Table(c.2)) && d.1==c.1 && d.2==c.2+1
    &&& forall |key:Value| #[trigger] crate::bindings::raw(d.1,Address {table:c.2,key})==Value::Nil
}

// The source retains the chosen flush width, not the result slot.
pub(crate) closed spec fn contextual_table(a:Gen,b:Gen,e:Expr,dest:int) -> bool {
    e is Table && forall |x:Ctx,code:Seq<u32>,c:Snapshot| {
        let result=eval(e,a.scope,x,store(a,x,c));
        #[trigger] constructor_starts(a,b,x,code,c,dest) && result.is_some() ==> {
            &&& exists |d:Snapshot| #[trigger] header_allocated(a,x,code,c,dest,d)
            &&& if open_field(e->Table_0@) {
                expanded_lands(b,x,code,c,dest,result.unwrap().1)
            } else {
                exists |d:Snapshot| #[trigger] lands(b,x,code,c,result.unwrap(),d,dest,dest,false)
            }
        }
    }
}

#[verifier::spinoff_prover]
#[verifier::rlimit(24)]
pub(super) proof fn table_expression_at(a:Gen,m:Gen,b:Gen,e:Expr,dest:int)
    requires grows(a,m), a.code==m.code, e is Table,
        a.top<=dest<b.stack, constructor_header(a,b,e->Table_0@,dest),
        if open_field(e->Table_0@) { constructed_expanded(m,b,e->Table_0@,dest) }
        else { constructed(m,b,e->Table_0@,dest) },
    ensures contextual_table(a,b,e,dest), placed_table(a,b,e,dest), emits(a,b,e,dest,dest,false),
{
    let g=a.scope;
    let fs=e->Table_0@;
    let header=choose |h:Gen| #[trigger] header_written(a,h,fs,dest) && grows(h,b);
    let array=array_fields(fs,fs.len());
    let hash=fs.len()-array;
    let count=if hash==0 {0int} else {usize::BITS-((hash-1) as usize).leading_zeros()+1};
    let fixed=array-(if open_field(fs) {1int} else {0int});
    let w=choose |w:(Instruction,Option<Instruction>)| #[trigger] table_tail(a,header,w)
        && table_words_shape(true,dest,count,fixed,w);
    assert(b.code[a.code.len() as int]==w.0.0);
    assert forall |x:Ctx,code:Seq<u32>,c:Snapshot| #[trigger] constructor_starts(a,b,x,code,c,dest)
        && eval(e,g,x,store(a,x,c)).is_some() implies {
            let r=eval(e,g,x,store(a,x,c)).unwrap();
            &&& exists |d:Snapshot| #[trigger] header_allocated(a,x,code,c,dest,d)
            &&& if open_field(fs) { expanded_lands(b,x,code,c,dest,r.1) }
            else { exists |d:Snapshot| #[trigger] lands(b,x,code,c,r,d,dest,dest,false) }
        } by {
        assert(constructor_starts(m,b,x,code,c,dest));
        assert(store(m,x,c)==store(a,x,c));
        assert(m.scope==a.scope);
        let s=store(a,x,c);
        let r=eval(e,g,x,s).unwrap();
        earlier(a.code.len() as int,header,b,x,code,c);
        assert(constructor_starts(a,header,x,code,c,dest));
        let d=open_constructor(a,header,x,code,c,dest,count,fixed);
        assert(header_allocated(a,x,code,c,dest,d));
        header_policy(a.code.len() as int,b,x,code,c);
        assert(eval(e,g,x,s)==eval_table(fs,batch_width(dest),a.scope,x,s));
        if open_field(fs) {
            assert(expanded_result(m.scope,fs,batch_width(dest),x,store(m,x,c))==Some(r.1));
        } else {
            assert(source_constructor(fs,batch_width(dest),m.scope,x,store(m,x,c))==Some(r));
        }
    }
    {
        assert forall |x:Ctx,code:Seq<u32>,c:Snapshot|
            #[trigger] starts(a.code.len() as int,b,x,code,c)
            && eval(e,at_slot(e,a.scope,dest),x,store(a,x,c)).is_some() implies
            exists |d:Snapshot| #[trigger] lands(b,x,code,c,eval(e,at_slot(e,a.scope,dest),x,store(a,x,c)).unwrap(),d,dest,dest,false) by {
            assert(code[c.3]==b.code[a.code.len() as int]);
            assert(tag(code[c.3])==19);
            started_fresh(a.code.len() as int,b,x,code,c);
            header_policy(a.code.len() as int,b,x,code,c);
            assert(constructor_starts(a,b,x,code,c,dest));
            if open_field(fs) {
                let s=store(a,x,c);
                let r=eval(e,g,x,s).unwrap();
                assert(eval(e,g,x,s)==eval_table(fs,batch_width(dest),a.scope,x,s));
                assert(r.0==Value::Table(s.id));
                assert(expanded_lands(b,x,code,c,dest,r.1));
            }
        };
    }
}

pub(super) proof fn last_open(fs:Seq<(Option<Expr>,Expr)>,i:nat)
    requires i+1==fs.len(), fs[i as int].0.is_none(), opens(fs[i as int].1),
    ensures open_field(fs),
{
    assert(fs.last()==fs[i as int]);
}

pub(super) proof fn constructor_grows(a:Gen,m:Gen,b:Gen,fs:Seq<(Option<Expr>,Expr)>,dest:int)
    requires grows(a,m), grows(m,b), constructor_header(a,m,fs,dest),
    ensures grows(a,b), constructor_header(a,b,fs,dest),
{
    let h=choose |h:Gen| #[trigger] header_written(a,h,fs,dest) && grows(h,m);
    grown(a,m,b);
    grown(h,m,b);
}

// Instantiates the NEWTABLE target at the exact code range of the source
// header, including the suffix consumed by the VM.
proof fn open_constructor(a:Gen,b:Gen,x:Ctx,code:Seq<u32>,c:Snapshot,dest:int,count:int,array:int) -> (d:Snapshot)
    requires table_emitted(a,b,true,dest,count,array), count<=32, constructor_starts(a,b,x,code,c,dest),
    ensures header_allocated(a,x,code,c,dest,d), d.3==b.code.len(),
{
    let start=a.code.len() as int;
    let words=choose |words:(Instruction,Option<Instruction>)| table_tail(a,b,words)
        && table_words_shape(true,dest,count,array,words);
    let w=words.0.0;
    assert(words.1.is_some());
    assert(b.code.len()==start+2);
    assert(code[start]==b.code[start]==w && code[start+1]==b.code[start+1]==words.1.unwrap().0);
    assert(1u32<<15u32==32768u32) by(bit_vector);
    let hi=table::high(w,code,start);
    assert(hi==array/1024);
    table::admit_newtable(&x.l,c.0,c.1,c.2,w,hi);
    table::newtable_empty(&x.l,c.0,c.1,c.2,w,hi,Value::Int(0));
    let d=(c.0.update(dest,Value::Table(c.2)),c.1,(c.2+1) as usize,b.code.len() as int);
    assert forall |key:Value| #[trigger] crate::bindings::raw(d.1,Address {table:c.2,key})==Value::Nil by {
        table::newtable_empty(&x.l,c.0,c.1,c.2,w,hi,key);
    }
    once(x.l,code,c);
    assert(reaches(x.l,code,c,d));
    assert(d.2==c.2+1);
    d
}

pub(super) proof fn started_constructor(a:Gen,b:Gen,fs:Seq<(Option<Expr>,Expr)>,dest:int,count:int,array:int,width:int)
    requires
        table_emitted(a,b,true,dest,count,array), 0<=count<=32, width==batch_width(dest),
        array==array_fields(fs,fs.len())-(if open_field(fs) {1int} else {0int}),
        count==if fs.len()==array_fields(fs,fs.len()) {0int} else {
            usize::BITS - ((fs.len()-array_fields(fs,fs.len())-1) as usize).leading_zeros()+1
        },
    ensures grows(a,b), constructor_header(a,b,fs,dest), constructor_prefix(a,b,fs,dest,0,0,0),
{
    same(b);
    assert(header_written(a,b,fs,dest));
    assert forall |x:Ctx,code:Seq<u32>,c:Snapshot| #[trigger] constructor_starts(a,b,x,code,c,dest)
        implies exists |d:Snapshot| #[trigger] prefix_landed(a,b,x,code,c,d,
            source_prefix(fs,0,batch_width(dest),a.scope,x,store(a,x,c)).unwrap(),dest,0,0) by {
        let d=open_constructor(a,b,x,code,c,dest,count,array);
        assert(d.0.take(b.top) =~= c.0.take(a.top));
        assert(d.0.skip(x.l.regs.len() as int) =~= c.0.skip(x.l.regs.len() as int));
        assert(prefix_landed(a,b,x,code,c,d,source_prefix(fs,0,batch_width(dest),a.scope,x,store(a,x,c)).unwrap(),dest,0,0));
    }
}

#[verifier::spinoff_prover]
proof fn prefix_end(a:Gen,m:Gen,b:Gen,fs:Seq<(Option<Expr>,Expr)>,dest:int,i:nat,stored:int,pending:int,
                    x:Ctx,code:Seq<u32>,c:Snapshot,p:Progress) -> (d:Snapshot)
    requires grows(a,m), grows(m,b), constructor_prefix(a,m,fs,dest,i,stored,pending), constructor_starts(a,b,x,code,c,dest),
        source_prefix(fs,i,batch_width(dest),a.scope,x,store(a,x,c))==Some(p),
    ensures prefix_landed(a,m,x,code,c,d,p,dest,stored,pending),
        starts(m.code.len() as int,b,x,code,d), store(b,x,d)==p.mem,
{
    earlier(a.code.len() as int,m,b,x,code,c);
    assert(constructor_starts(a,m,x,code,c,dest));
    let d=choose |d:Snapshot| #[trigger] prefix_landed(a,m,x,code,c,d,p,dest,stored,pending);
    assert(d.0.len()==c.0.len());
    assert(d.3>=a.code.len());
    allocation_schedule_reached(x,code,c,d);
    assert(starts(d.3,b,x,code,d));
    d
}

#[verifier::spinoff_prover]
#[verifier::rlimit(12)]
pub(super) proof fn constructor_record(a:Gen,m:Gen,b:Gen,fs:Seq<(Option<Expr>,Expr)>,dest:int,i:nat,stored:int,pending:int)
    requires grows(m,b), constructor_header(a,m,fs,dest), grows(a,m),
        0<=dest<=usize::MAX, i<fs.len(), fs[i as int].0.is_some(), constructor_prefix(a,m,fs,dest,i,stored,pending),
        constructor_field_words(m,b,dest as usize,fs[i as int].0.unwrap(),fs[i as int].1,dest+1+pending),
    ensures grows(a,b), constructor_header(a,b,fs,dest), constructor_prefix(a,b,fs,dest,i+1,stored,pending),
{
    constructor_grows(a,m,b,fs,dest);
    let start=a.code.len() as int;
    let width=batch_width(dest);
    assert forall |x:Ctx,code:Seq<u32>,c:Snapshot| #[trigger] constructor_starts(a,b,x,code,c,dest)
        && source_prefix(fs,i+1,batch_width(dest),a.scope,x,store(a,x,c)).is_some() implies
        exists |d:Snapshot| #[trigger] prefix_landed(a,b,x,code,c,d,
            source_prefix(fs,i+1,batch_width(dest),a.scope,x,store(a,x,c)).unwrap(),dest,stored,pending) by {
        let p=source_prefix(fs,i,batch_width(dest),a.scope,x,store(a,x,c)).unwrap();
        let z=prefix_end(a,m,b,fs,dest,i,stored,pending,x,code,c,p);
        source_prefix_next(fs,i,batch_width(dest),a.scope,x,store(a,x,c));
        let (key,value)=fs[i as int];
        fresh_suffix(x.l,code,c,z);
        let d=record_field_finishes(m,b,x,code,z,dest as usize,c.2,key.unwrap(),value,p.queued);
        join(x.l,code,c,z,d);
        compose_frame(x,c,z,d,dest,dest+1+pending,dest);
        assert(prefix_landed(a,b,x,code,c,d,source_prefix(fs,i+1,batch_width(dest),a.scope,x,store(a,x,c)).unwrap(),dest,stored,pending));
    }
}

#[verifier::spinoff_prover]
pub(super) proof fn constructor_list(a:Gen,m:Gen,r:Gen,b:Gen,fs:Seq<(Option<Expr>,Expr)>,dest:int,i:nat,stored:int,pending:int)
    requires grows(a,m), grows(m,r), grows(r,b), constructor_header(a,m,fs,dest),
        i<fs.len(), fs[i as int].0.is_none(), 0<=pending<batch_width(dest),
        constructor_prefix(a,m,fs,dest,i,stored,pending),
        emits(m,r,fs[i as int].1,dest+1+pending,dest+1+pending,false),
        table_expr(fs[i as int].1) ==> placed_table(m,r,fs[i as int].1,dest+1+pending),
        if pending+1==batch_width(dest) { table_emitted(r,b,false,dest,pending+1,stored) } else { b==r },
    ensures grows(a,b), constructor_header(a,b,fs,dest),
        (if pending+1==batch_width(dest) { constructor_prefix(a,b,fs,dest,i+1,stored+pending+1,0) }
         else { constructor_prefix(a,b,fs,dest,i+1,stored,pending+1) }),
{
    grown(m,r,b);
    constructor_grows(a,m,b,fs,dest);
    let width=batch_width(dest);
    let flush=pending+1==width;
    let done_stored=if flush {stored+pending+1} else {stored};
    let done_pending=if flush {0int} else {pending+1};
    assert forall |x:Ctx,code:Seq<u32>,c:Snapshot| #[trigger] constructor_starts(a,b,x,code,c,dest)
        && source_prefix(fs,i+1,batch_width(dest),a.scope,x,store(a,x,c)).is_some() implies
        exists |d:Snapshot| #[trigger] prefix_landed(a,b,x,code,c,d,
            source_prefix(fs,i+1,batch_width(dest),a.scope,x,store(a,x,c)).unwrap(),dest,done_stored,done_pending) by {
        let p=source_prefix(fs,i,batch_width(dest),a.scope,x,store(a,x,c)).unwrap();
        let z=prefix_end(a,m,b,fs,dest,i,stored,pending,x,code,c,p);
        source_prefix_next(fs,i,batch_width(dest),a.scope,x,store(a,x,c));
        let e=fs[i as int].1;
        let next=dest+1+pending;
        assert(eval(e,at_slot(e,m.scope,next),x,p.mem).is_some()) by {
            assert(m.scope==a.scope && p.queued.len()==pending);
            assert(field_progress(c.2,batch_width(dest),a.scope,x,p,fs[i as int]).is_some());
        };
        let (v,s)=eval(e,at_slot(e,m.scope,next),x,p.mem).unwrap();
        fresh_suffix(x.l,code,c,z);
        let d=if flush {
            list_batch_finishes(m,r,b,e,x,code,z,dest,c.2,stored,p.queued)
        } else {
            list_field_evaluates(m,b,e,x,code,z,dest,c.2,p.queued)
        };
        join(x.l,code,c,z,d);
        compose_frame(x,c,z,d,dest,next,dest);
        if flush { assert(Seq::<Value>::empty().len()==0); }
        assert(prefix_landed(a,b,x,code,c,d,source_prefix(fs,i+1,batch_width(dest),a.scope,x,store(a,x,c)).unwrap(),dest,done_stored,done_pending));
    }
    assert(constructor_prefix(a,b,fs,dest,i+1,done_stored,done_pending));
}

#[verifier::spinoff_prover]
pub(super) proof fn finish_constructor(a:Gen,m:Gen,b:Gen,fs:Seq<(Option<Expr>,Expr)>,dest:int,stored:int,pending:int)
    requires grows(a,m), grows(m,b), constructor_header(a,m,fs,dest), 0<=pending,
        constructor_prefix(a,m,fs,dest,fs.len(),stored,pending),
        if pending>0 {table_emitted(m,b,false,dest,pending,stored)} else {b==m},
    ensures grows(a,b), constructor_header(a,b,fs,dest), constructed(a,b,fs,dest),
{
    constructor_grows(a,m,b,fs,dest);
    assert forall |x:Ctx,code:Seq<u32>,c:Snapshot| #[trigger] constructor_starts(a,b,x,code,c,dest)
        && source_constructor(fs,batch_width(dest),a.scope,x,store(a,x,c)).is_some() implies
        exists |d:Snapshot| #[trigger] lands(b,x,code,c,source_constructor(fs,batch_width(dest),a.scope,x,store(a,x,c)).unwrap(),d,dest,dest,false) by {
        let p=source_prefix(fs,fs.len(),batch_width(dest),a.scope,x,store(a,x,c)).unwrap();
        let z=prefix_end(a,m,b,fs,dest,fs.len(),stored,pending,x,code,c,p);
        let log=publish_pending(c.2,p).log;
        let d=(z.0,log,z.2,b.code.len() as int);
        if pending>0 {
            flush_list_window(m,b,x,code,z,dest,c.2,stored,p.queued);
        } else {
            table::publish_empty(p.mem.log,c.2,p.stored,p.queued);
            assert(d==z);
            stay(x.l,code,z);
        }
        join(x.l,code,c,z,d);
        table::publish_keeps_registrations(p.mem.log,c.2,p.stored,p.queued,p.queued.len());
        assert(frame(x,c,d,dest,0,false));
        assert(lands(b,x,code,c,source_constructor(fs,batch_width(dest),a.scope,x,store(a,x,c)).unwrap(),d,dest,dest,false));
    }
}

} // verus!
