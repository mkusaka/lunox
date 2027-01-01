//! Lowered NEWTABLE/SETLIST words and their successful raw-table steps.
use super::*;
use crate::bindings::constructor as table;
use crate::bindings::interleave as vm;
use super::statement::{constructor_places,field_of,field_stored,store_field};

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
        starts(a.code.len() as int,b,x,code,c), list_window(c.0,dest,id,values),
        eval(e,a.scope,x,store(a,x,c)).is_some(),
    ensures ({
        let (v,s)=eval(e,a.scope,x,store(a,x,c)).unwrap();
        &&& lands(b,x,code,c,(v,s),d,dest+1+values.len(),dest+1+values.len(),false)
        &&& list_window(d.0,dest,id,values.push(v))
        &&& store(b,x,d)==s
    }),
{
    earlier(a.code.len() as int,a,b,x,code,c);
    let next=dest+1+values.len();
    let (v,s)=eval(e,a.scope,x,store(a,x,c)).unwrap();
    let d=run(a.code.len() as int,b,meaning(e,a.scope),next,next,false,x,code,c);
    assert(d.0.take(b.top) =~= c.0.take(b.top));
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
        table_emitted(m,b,false,dest,values.len() as int+1,stored),
        starts(a.code.len() as int,b,x,code,c), list_window(c.0,dest,id,values),
        eval(e,a.scope,x,store(a,x,c)).is_some(),
        eval(e,a.scope,x,store(a,x,c)).unwrap().1.log.len()+values.len()+1<=usize::MAX,
    ensures ({
        let (v,s)=eval(e,a.scope,x,store(a,x,c)).unwrap();
        &&& reaches(x.l,code,c,done) && done.3==b.code.len()
        &&& list_window(done.0,dest,id,values.push(v))
        &&& frame(x,c.0,done.0,dest+1+values.len(),0,false)
        &&& store(b,x,done)==Store { log:table::publish_values(s.log,id,stored,values.push(v),values.len()+1), ..s }
    }),
{
    let start=a.code.len() as int;
    let next=dest+1+values.len();
    earlier(start,m,b,x,code,c);
    let d=list_field_evaluates(a,m,e,x,code,c,dest,id,values);
    let (v,s)=eval(e,a.scope,x,store(a,x,c)).unwrap();
    resume(start,m,b,x,code,c,(v,s),d,next,next);
    let queued=values.push(v);
    flush_list_window(m,b,x,code,d,dest,id,stored,queued);
    let done=(d.0,table::publish_values(s.log,id,stored,queued,queued.len()),d.2,b.code.len() as int);
    join(x.l,code,c,d,done);
    done
}

pub(crate) closed spec fn specialized_key(b:Gen,e:Expr,op:Op,i:usize) -> bool {
    i<=255 && exists |source:Expr| #[trigger] stands_for(source,e) && (
        (op is Setfield && source is Bytes && i<b.constants.len()
            && constant_key(b.constants[i as int])==Key::Bytes(source->Bytes_0@)
            && source->Bytes_0@.len()<=MAX_SHORT_STRING)
        || (op is Seti && folds_to(source,Constant::Int(i as i64)))
    )
}

pub(super) proof fn string_key(b:Gen,e:Expr,source:Expr,i:usize)
    requires stands_for(source,e), source is Bytes, source->Bytes_0@.len()<=MAX_SHORT_STRING,
        i<=255, i<b.constants.len(), same_constant(b.constants[i as int],Constant::Bytes(source->Bytes_0)),
    ensures specialized_key(b,e,Op::Setfield,i),
{
}

pub(super) proof fn numeric_key(b:Gen,e:Expr,source:Expr,i:u8)
    requires stands_for(source,e), folds_to(source,Constant::Int(i as i64)),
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
    &&& if op is Settable { placed(a,mid,key,i as int,next,end) }
        else { end==next && extended(a,mid) && specialized_key(mid,key,op,i) }
    &&& field_of(op,t,i).is_some()
    &&& field_stored(mid,b,field_of(op,t,i).unwrap(),value,end)
}

pub(crate) closed spec fn constructor_field_words(a:Gen,b:Gen,t:usize,key:Expr,value:Expr,next:int) -> bool {
    exists |mid:Gen,op:Op,i:usize,end:int| #[trigger] field_parts(a,mid,b,t,key,value,next,op,i,end)
}

pub(super) proof fn emit_specialized_field(a:Gen,mid:Gen,b:Gen,t:usize,key:Expr,value:Expr,op:Op,i:usize,next:int)
    requires extended(a,mid), grows(mid,b), t<next, specialized_key(mid,key,op,i),
        field_of(op,t,i).is_some(), field_stored(mid,b,field_of(op,t,i).unwrap(),value,next),
    ensures grows(a,b), constructor_field_words(a,b,t,key,value,next),
{
    grown(a,mid,b);
    assert(field_parts(a,mid,b,t,key,value,next,op,i,next));
}

pub(super) proof fn emit_computed_field(a:Gen,pooled:Gen,mid:Gen,b:Gen,t:usize,key:Expr,value:Expr,i:usize,next:int,end:int)
    requires extended(a,pooled), grows(pooled,mid), grows(mid,b), t<next, a.top<=next,
        placed(pooled,mid,key,i as int,next,end),
        field_stored(mid,b,Place::Index(t,i),value,end),
    ensures grows(a,b), constructor_field_words(a,b,t,key,value,next),
{
    constructor_places(t,i);
    grown(a,pooled,mid);
    grown(a,mid,b);
    assert(placed(a,mid,key,i as int,next,end));
    assert(field_parts(a,mid,b,t,key,value,next,Op::Settable,i,end));
}

} // verus!
