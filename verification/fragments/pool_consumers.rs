//! Constant operands at the boundary between emitted words, the published
//! prototype and the ordinary evaluator. Prototype and jump offsets are not
//! constant indexes. In particular NEWTABLE's EXTRAARG is not LOADKX's Ax.
use super::*;
use super::function_body::{body_pool_word, body_returns, body_supported, compiled_block_returns, emitted_body_words,
    emitted_group, emitted_group_bounds, emitted_group_word, finalized_body_word, function_body_words};
use super::statement::{begins, block_run};

verus! {
pub(crate) enum PoolUse { Load, Key, Stored, Compare, Arithmetic, Helper, DiagnosticName }

pub(crate) enum Field { B, C, Bx, ExtraAx, NameBx }

// Key and stored value are distinct: SETTABUP and SETFIELD can read two slots.
pub(crate) open spec fn pool_field(t:u32,k:bool,use_:PoolUse) -> Option<Field> {
    match use_ {
        PoolUse::Load => if t==3 { Some(Field::Bx) } else if t==4 { Some(Field::ExtraAx) } else { None },
        PoolUse::Key => if t==11 || t==14 || t==20 { Some(Field::C) }
            else if t==15 || t==18 { Some(Field::B) } else { None },
        PoolUse::Stored => if 15<=t<=18 && k { Some(Field::C) } else { None },
        PoolUse::Compare => if t==60 { Some(Field::B) } else { None },
        PoolUse::Arithmetic => if 22<=t<=31 { Some(Field::C) } else { None },
        PoolUse::Helper => if t==48 { Some(Field::B) } else { None },
        PoolUse::DiagnosticName => if t==82 { Some(Field::NameBx) } else { None },
    }
}

pub(crate) open spec fn word_slot(w:u32,extra:Option<u32>,use_:PoolUse) -> Option<int> {
    match pool_field(tag(w),w & 32768u32 != 0,use_) {
        Some(Field::B) => Some(b_of(w)),
        Some(Field::C) => Some(c_of(w)),
        Some(Field::Bx) => Some(bx_of(w)),
        Some(Field::ExtraAx) if extra.is_some() && tag(extra.unwrap())==84 => Some(delta(extra.unwrap())+16777215),
        Some(Field::NameBx) if bx_of(w)>0 => Some(bx_of(w)-1),
        _ => None,
    }
}

pub(crate) open spec fn pool_index(code:Seq<u32>,pc:int,use_:PoolUse) -> Option<int> {
    if 0<=pc<code.len() {
        word_slot(code[pc],if pc+1<code.len() {Some(code[pc+1])} else {None},use_)
    } else { None }
}

proof fn descriptor_fields()
    ensures
        pool_field(3,false,PoolUse::Load)==Some(Field::Bx),
        pool_field(4,false,PoolUse::Load)==Some(Field::ExtraAx),
        pool_field(11,false,PoolUse::Key)==Some(Field::C),
        pool_field(14,false,PoolUse::Key)==Some(Field::C),
        pool_field(20,false,PoolUse::Key)==Some(Field::C),
        pool_field(15,true,PoolUse::Key)==Some(Field::B),
        pool_field(15,true,PoolUse::Stored)==Some(Field::C),
        pool_field(16,false,PoolUse::Stored)==None,
        pool_field(18,true,PoolUse::Stored)==Some(Field::C),
        pool_field(60,true,PoolUse::Compare)==Some(Field::B),
        pool_field(22,false,PoolUse::Arithmetic)==Some(Field::C),
        pool_field(48,true,PoolUse::Helper)==Some(Field::B),
        pool_field(82,false,PoolUse::DiagnosticName)==Some(Field::NameBx),
        pool_field(84,false,PoolUse::Load)==None,
{}

// These witnesses are the inputs to the shared emitters, not operands
// decoded back out of the final prototype.
pub(crate) enum PoolEmission {
    Load(Gen, int, int),
    Abc(Gen, u32, int, int, int, bool),
    Diagnostic(Gen, int, int),
    Word(Gen, u32),
}

pub(crate) open spec fn emitter_start(w:PoolEmission) -> Gen {
    match w {
        PoolEmission::Load(a, ..) | PoolEmission::Abc(a, ..) | PoolEmission::Diagnostic(a, ..) | PoolEmission::Word(a, ..) => a,
    }
}

pub(crate) open spec fn emission_pc(w:PoolEmission) -> int { emitter_start(w).code.len() as int }

pub(crate) open spec fn abc_slot(tag:u32,left:int,right:int,k:bool,use_:PoolUse) -> Option<int> {
    match pool_field(tag,k,use_) {
        Some(Field::B) => Some(left),
        Some(Field::C) => Some(right),
        _ => None,
    }
}

pub(crate) open spec fn abc_operand(tag:u32,left:int,right:int,k:bool,use_:PoolUse,index:int) -> bool {
    abc_slot(tag,left,right,k,use_)==Some(index)
}

pub(crate) open spec fn input_slot(w:PoolEmission,use_:PoolUse) -> Option<int> {
    match w {
        PoolEmission::Load(_,_,slot) if use_ is Load => Some(slot),
        PoolEmission::Diagnostic(_,_,slot) if use_ is DiagnosticName && 0<=slot<131071 => Some(slot),
        PoolEmission::Abc(_,tag,_,left,right,k) => abc_slot(tag,left,right,k,use_),
        PoolEmission::Word(_,word) => word_slot(word,None,use_),
        _ => None,
    }
}

pub(crate) open spec fn emission_words(b:Gen,w:PoolEmission) -> bool {
    match w {
        PoolEmission::Load(a,dest,slot) => index_load(a,b,dest,slot),
        PoolEmission::Diagnostic(a,dest,slot) => declarations::emits_global_check(a,b,dest,slot),
        PoolEmission::Abc(a,tag,dest,left,right,k) => emitted(a,b,tag,dest,left,right,k),
        PoolEmission::Word(a,word) => b.code==a.code.push(word),
    }
}

pub(crate) closed spec fn operand_emitted(b:Gen,w:PoolEmission,use_:PoolUse,index:int) -> bool {
    emission_words(b,w) && input_slot(w,use_)==Some(index)
}

pub(super) proof fn decoded_emission(b:Gen,w:PoolEmission,use_:PoolUse,index:int)
    requires operand_emitted(b,w,use_,index),
    ensures pool_index(b.code,emission_pc(w),use_)==Some(index),
{
    match w {
        PoolEmission::Load(a,dest,slot) => load_index(a,b,b.code,dest,slot),
        PoolEmission::Diagnostic(a,dest,slot) => diagnostic_index(a,b,dest,slot),
        PoolEmission::Abc(a,tag,dest,left,right,k) => { reveal(emitted); reveal(pushed); },
        PoolEmission::Word(..) => {},
    }
}

pub(crate) closed spec fn selected_at(site:Gen,pc:int,use_:PoolUse,value:Constant) -> bool {
    exists |after:Gen,w:PoolEmission,i:int| #[trigger] operand_emitted(after,w,use_,i)
        && pc==emission_pc(w) && pool_index(site.code,pc,use_)==Some(i) && prefix(after.constants,site.constants)
        && 0<=i<after.constants.len() && same_constant(after.constants[i],value)
}

pub(super) proof fn certify_selection(after:Gen,site:Gen,w:PoolEmission,use_:PoolUse,index:int,value:Constant)
    requires operand_emitted(after,w,use_,index), prefix(after.code,site.code), prefix(after.constants,site.constants),
        0<=index<after.constants.len(), same_constant(after.constants[index],value),
    ensures selected_at(site,emission_pc(w),use_,value),
{
    preserve_decoded_operand(after,site,w,use_,index);
}

// A single production postcondition for all fields selected by the input.
// A dual-operand store certifies both fields; ERRNNIL's zero and a bare
// LOADKX prefix supply no operand.
pub(crate) closed spec fn leaves_pool(after:Gen,input:PoolEmission) -> bool {
    forall |usage:PoolUse| (#[trigger] input_slot(input,usage)).is_some() ==> {
        let i=input_slot(input,usage).unwrap();
        0<=i<emitter_start(input).constants.len() ==> pool_index(after.code,emission_pc(input),usage)==Some(i)
            && selected_at(after,emission_pc(input),usage,emitter_start(input).constants[i])
    }
}

#[verifier::spinoff_prover]
pub(super) proof fn seal_emission(after:Gen,input:PoolEmission)
    requires emission_words(after,input), prefix(emitter_start(input).constants,after.constants),
    ensures leaves_pool(after,input),
{
    assert forall |usage:PoolUse| (#[trigger] input_slot(input,usage)).is_some() implies {
        let i=input_slot(input,usage).unwrap();
        0<=i<emitter_start(input).constants.len() ==> pool_index(after.code,emission_pc(input),usage)==Some(i)
            && selected_at(after,emission_pc(input),usage,emitter_start(input).constants[i])
    } by {
        let i=input_slot(input,usage).unwrap();
        if 0<=i<emitter_start(input).constants.len() {
            reveal(prefix); reveal(same_constant);
            decoded_emission(after,input,usage,i);
            certify_selection(after,after,input,usage,i,emitter_start(input).constants[i]);
        }
    }
}

pub(super) proof fn emitted_selection(after:Gen,input:PoolEmission,usage:PoolUse,i:int)
    requires leaves_pool(after,input), input_slot(input,usage)==Some(i), 0<=i<emitter_start(input).constants.len(),
    ensures selected_at(after,emission_pc(input),usage,emitter_start(input).constants[i]),
        pool_index(after.code,emission_pc(input),usage)==Some(i),
{}

pub(super) proof fn emitted_constant(after:Gen,input:PoolEmission,usage:PoolUse,i:int,k:Constant)
    requires leaves_pool(after,input), input_slot(input,usage)==Some(i), 0<=i<emitter_start(input).constants.len(),
        same_constant(emitter_start(input).constants[i],k),
    ensures selected_at(after,emission_pc(input),usage,k),
{
    emitted_selection(after,input,usage,i);
    reveal(same_constant);
}

pub(super) proof fn certify_load(a:Gen,b:Gen,dest:int,index:int,value:Constant)
    requires index_load(a,b,dest,index), 0<=index<b.constants.len(), same_constant(b.constants[index],value),
    ensures selected_at(b,a.code.len() as int,PoolUse::Load,value),
{
    certify_selection(b,b,PoolEmission::Load(a,dest,index),PoolUse::Load,index,value);
}

pub(crate) open spec fn place_key(p:Place) -> Option<int> {
    match p { Place::Field(_,i) | Place::Upfield(_,i) => Some(i as int), _ => None }
}

// The place was selected before emission, while the key was still a source operand.
pub(super) proof fn certify_field_key(a:Gen,b:Gen,p:Place,tag:u32,dest:int,left:int,right:int,k:bool)
    requires leaves_pool(b,PoolEmission::Abc(a,tag,dest,left,right,k)),
        place_key(p).is_some() ==> abc_operand(tag,left,right,k,PoolUse::Key,place_key(p).unwrap()),
    ensures match place_key(p) {
        Some(i) if 0<=i<a.constants.len() => selected_at(b,a.code.len() as int,PoolUse::Key,a.constants[i]),
        _ => true,
    },
{
    if let Some(i)=place_key(p) {
        if 0<=i<a.constants.len() {
            emitted_selection(b,PoolEmission::Abc(a,tag,dest,left,right,k),PoolUse::Key,i);
        }
    }
}

pub(super) proof fn certify_diagnostic(a:Gen,b:Gen,dest:int,i:int)
    requires declarations::emits_global_check(a,b,dest,i), 0<=i<131071, i<a.constants.len(),
    ensures selected_at(b,a.code.len() as int,PoolUse::DiagnosticName,a.constants[i]),
{
    reveal(pushed); reveal(grows); reveal(later); reveal(prefix); reveal(same_constant);
    assert(b.constants[i]==a.constants[i]);
    certify_selection(b,b,PoolEmission::Diagnostic(a,dest,i),PoolUse::DiagnosticName,i,a.constants[i]);
}

pub(crate) closed spec fn selected_key_at(site:Gen,pc:int,bytes:Seq<u8>) -> bool {
    exists |k:Constant| #[trigger] selected_at(site,pc,PoolUse::Key,k) && constant_key(k)==Key::Bytes(bytes)
}

pub(super) proof fn certify_key_source(site:Gen,pc:int,bytes:Seq<u8>,k:Constant)
    requires selected_at(site,pc,PoolUse::Key,k), constant_key(k)==Key::Bytes(bytes),
    ensures selected_key_at(site,pc,bytes),
{}

pub(crate) closed spec fn selected_source_at(site:Gen,pc:int,use_:PoolUse,e:Expr) -> bool {
    exists |k:Constant| #[trigger] selected_at(site,pc,use_,k) && stands_constant(e,k)
}

pub(super) proof fn selected_source_constant(site:Gen,pc:int,use_:PoolUse,e:Expr) -> (k:Constant)
    requires selected_source_at(site,pc,use_,e),
    ensures selected_at(site,pc,use_,k), stands_constant(e,k),
{
    choose |k:Constant| #[trigger] selected_at(site,pc,use_,k) && stands_constant(e,k)
}

pub(super) proof fn certify_source(site:Gen,pc:int,use_:PoolUse,e:Expr,k:Constant)
    requires selected_at(site,pc,use_,k), stands_constant(e,k),
    ensures selected_source_at(site,pc,use_,e),
{}

pub(crate) closed spec fn pool_image(p:Proto,g:Gen) -> bool {
    p.code@==g.code && p.constants@.len()==g.constants.len()
    && forall |i:int| 0<=i<g.constants.len() ==> same_constant(#[trigger] p.constants@[i],g.constants[i])
}

pub(super) proof fn pool_code(p:Proto,g:Gen)
    requires pool_image(p,g),
    ensures p.code@==g.code,
{}

pub(super) proof fn publish_pool(raw:Proto,p:Proto,g:Gen)
    requires raw.code@==g.code, raw.constants@==g.constants, same_executable(raw,p),
    ensures pool_image(p,g),
{
    published_header(raw,p);
    published_constants(raw,p);
    reveal(same_constant);
}

// k is the term's emitter-side operand, established at its constant()
// call, not retrieved from the final VM pool.
pub(crate) closed spec fn source_pool_site(g:Gen,pc:int,use_:PoolUse,e:Expr,k:Constant) -> bool {
    stands_constant(e,k) && match pool_index(g.code,pc,use_) {
        Some(i) => 0<=i<g.constants.len() && same_constant(g.constants[i],k),
        None => false,
    }
}

pub(crate) closed spec fn pool_value(p:Proto,l:Layout,pc:int,use_:PoolUse) -> Option<Value> {
    match pool_index(p.code@,pc,use_) {
        Some(i) if 0<=i<p.constants.len() => Some(constant_value(p.constants@[i],l)),
        _ => None,
    }
}

pub(super) proof fn load_index(a:Gen,b:Gen,code:Seq<u32>,dest:int,k:int)
    requires index_load(a,b,dest,k), b.code.len()<=code.len(),
        code[a.code.len() as int]==b.code[a.code.len() as int],
        b.code.len()==a.code.len()+2 ==> code[a.code.len() as int+1]==b.code[a.code.len() as int+1],
    ensures pool_index(code,a.code.len() as int,PoolUse::Load)==Some(k),
{}

// ERRNNIL keeps the declaration name when key+1 fits in Bx. Zero
// deliberately carries no constant operand.
proof fn diagnostic_index(a:Gen,b:Gen,dest:int,key:int)
    requires declarations::emits_global_check(a,b,dest,key), key>=0,
    ensures pool_index(b.code,a.code.len() as int,PoolUse::DiagnosticName)
        == if key<131071 {Some(key)} else {None},
{ reveal(pushed); }

pub(super) proof fn published_diagnostic_name(a:Gen,site:Gen,b:Gen,p:Proto,x:Ctx,dest:int,key:int,name:Seq<char>)
    requires declarations::emits_global_check(a,site,dest,key), grows(site,b), pool_image(p,b), serves(x,b),
        0<=key<b.constants.len(), b.constants[key] is Bytes,
        constant_key(b.constants[key])==Key::Bytes(vstd::utf8::encode_utf8(name)),
    ensures pool_value(p,x.l,a.code.len() as int,PoolUse::DiagnosticName)
        == if key<131071 {Some(text(x.l,vstd::utf8::encode_utf8(name)))} else {None},
        key<131071 ==> x.l.constants@[key]==text(x.l,vstd::utf8::encode_utf8(name)),
{
    diagnostic_index(a,site,dest,key);
    reveal(grows); reveal(later);
    let pc=a.code.len() as int;
    assert(0<=pc<site.code.len() && p.code@[pc]==site.code[pc]);
    if key<131071 {
        if key<a.constants.len() {
            certify_diagnostic(a,site,dest,key);
            selected_slot(site,pc,PoolUse::DiagnosticName,a.constants[key]);
        }
        all_pool_reads(p,b,x);
        reveal(constant_value);
        reveal(constant_key);
    }
}

proof fn diagnostic_slot_example()
    ensures pool_index(seq![32850u32],0,PoolUse::DiagnosticName)==Some(0),
        pool_index(seq![82u32],0,PoolUse::DiagnosticName)==None,
{
    assert(tag(32850u32)==82 && bx_of(32850u32)==1 && tag(82u32)==82 && bx_of(82u32)==0) by(compute_only);
}

// Every source-selected slot is interpreted identically in the runtime
// pool. Both the source operand and the instruction field are needed.
pub(super) proof fn read_pool(b:Gen,x:Ctx,code:Seq<u32>,pc:int,use_:PoolUse,i:int,k:Constant)
    requires serves(x,b), pool_index(code,pc,use_)==Some(i), 0<=i<b.constants.len(),
        same_constant(b.constants[i],k),
    ensures i<x.l.constants.len(), x.l.constants@[i]==constant_value(k,x.l),
{
    reveal(serves);
    reveal(same_constant);
    reveal(constant_key);
    reveal(constant_value);
}

// A successful read of any pool operand is independent of publication
// and of how the runtime lays out the frame's constant values.
pub(super) proof fn all_pool_reads(p:Proto,b:Gen,x:Ctx)
    requires pool_image(p,b), serves(x,b),
    ensures forall |pc:int,use_:PoolUse| (#[trigger] pool_value(p,x.l,pc,use_)).is_some() ==> {
        let i=pool_index(p.code@,pc,use_).unwrap();
        pool_value(p,x.l,pc,use_)==Some(constant_value(b.constants[i],x.l))
            && x.l.constants@[i]==constant_value(b.constants[i],x.l)
    },
{
    assert forall |pc:int,use_:PoolUse| (#[trigger] pool_value(p,x.l,pc,use_)).is_some() implies {
        let i=pool_index(p.code@,pc,use_).unwrap();
        pool_value(p,x.l,pc,use_)==Some(constant_value(b.constants[i],x.l))
            && x.l.constants@[i]==constant_value(b.constants[i],x.l)
    } by {
        let i=pool_index(p.code@,pc,use_).unwrap();
        read_pool(b,x,p.code@,pc,use_,i,p.constants@[i]);
        reveal(same_constant);
        reveal(constant_key);
        reveal(constant_value);
    }
}

proof fn source_slot(p:Proto,b:Gen,x:Ctx,pc:int,use_:PoolUse,e:Expr,k:Constant,g:Scope,s:Store)
    requires pool_image(p,b), serves(x,b), source_pool_site(b,pc,use_,e,k), eval(e,g,x,s).is_some(),
    ensures pool_value(p,x.l,pc,use_)==Some(eval(e,g,x,s).unwrap().0),
        x.l.constants@[pool_index(p.code@,pc,use_).unwrap()]==eval(e,g,x,s).unwrap().0,
{
    let i=pool_index(b.code,pc,use_).unwrap();
    all_pool_reads(p,b,x);
    read_pool(b,x,b.code,pc,use_,i,k);
    reveal(same_constant);
    reveal(constant_key);
    reveal(constant_value);
}

proof fn preserve_decoded_operand(after:Gen,site:Gen,w:PoolEmission,use_:PoolUse,index:int)
    requires operand_emitted(after,w,use_,index), prefix(after.code,site.code),
    ensures pool_index(site.code,emission_pc(w),use_)==Some(index),
{
    decoded_emission(after,w,use_,index);
    reveal(prefix);
    let pc=emission_pc(w);
    assert(after.code[pc]==site.code[pc]);
    if tag(after.code[pc])==4 && use_ is Load {
        assert(after.code[pc+1]==site.code[pc+1]);
    }
}

pub(super) proof fn selected_slot(site:Gen,pc:int,use_:PoolUse,k:Constant)
    requires selected_at(site,pc,use_,k),
    ensures pool_index(site.code,pc,use_).is_some(),
        0<=pool_index(site.code,pc,use_).unwrap()<site.constants.len(),
        same_constant(site.constants[pool_index(site.code,pc,use_).unwrap()],k),
{
    let (after,w,index)=choose |after:Gen,w:PoolEmission,i:int| #[trigger] operand_emitted(after,w,use_,i)
        && pc==emission_pc(w) && pool_index(site.code,pc,use_)==Some(i) && prefix(after.constants,site.constants)
        && 0<=i<after.constants.len() && same_constant(after.constants[i],k);
    reveal(prefix);
    assert(site.constants[index]==after.constants[index]);
}

pub(super) proof fn carry_selected(site:Gen,end:Gen,pc:int,use_:PoolUse,k:Constant)
    requires selected_at(site,pc,use_,k), prefix(site.constants,end.constants),
        pool_index(site.code,pc,use_)==pool_index(end.code,pc,use_),
    ensures selected_at(end,pc,use_,k),
{
    let (after,w,i)=choose |after:Gen,w:PoolEmission,i:int| #[trigger] operand_emitted(after,w,use_,i)
        && pc==emission_pc(w) && pool_index(site.code,pc,use_)==Some(i) && prefix(after.constants,site.constants)
        && 0<=i<after.constants.len() && same_constant(after.constants[i],k);
    reveal(prefix);
    assert(prefix(after.constants,end.constants)) by {
        assert forall |j:int| 0<=j<after.constants.len() implies #[trigger] end.constants[j]==after.constants[j] by {
            assert(end.constants[j]==site.constants[j]);
        }
    }
}

proof fn carry_group_operand(a:Gen,b:Gen,body:Block,adj:int,main:bool,site:Gen,end:Gen,pc:int,use_:PoolUse,k:Constant)
    requires emitted_group(a,b,body,adj,main,end,site,pc), selected_at(site,pc,use_,k),
        pool_index(end.code,pc,use_).is_some(),
    ensures emitted_body_words(a,b,body,adj,main,end), selected_at(end,pc,use_,k),
{
    selected_slot(site,pc,use_,k);
    emitted_group_word(a,b,body,adj,main,end,site,pc,pc);
    if use_ is Load && tag(end.code[pc])==4 {
        emitted_group_word(a,b,body,adj,main,end,site,pc,pc+1);
    }
    carry_selected(site,end,pc,use_,k);
}

proof fn published_key(p:Proto,a:Gen,b:Gen,body:Block,adj:int,main:bool,x:Ctx,site:Gen,pc:int,bytes:Seq<u8>)
    requires pool_image(p,b), serves(x,b), selected_key_at(site,pc,bytes), emitted_body_words(a,b,body,adj,main,site),
    ensures pool_value(p,x.l,pc,PoolUse::Key)==Some(text(x.l,bytes)),
{
    let k=choose |k:Constant| #[trigger] selected_at(site,pc,PoolUse::Key,k) && constant_key(k)==Key::Bytes(bytes);
    selected_slot(site,pc,PoolUse::Key,k);
    finalized_operand(a,b,body,adj,main,site,pc,PoolUse::Key);
    let i=pool_index(site.code,pc,PoolUse::Key).unwrap();
    assert(b.constants[i]==site.constants[i]);
    all_pool_reads(p,b,x);
    read_pool(b,x,b.code,pc,PoolUse::Key,i,k);
    reveal(constant_key); reveal(constant_value);
}

proof fn published_operand(p:Proto,b:Gen,x:Ctx,site:Gen,pc:int,use_:PoolUse,e:Expr,g:Scope,s:Store)
    requires pool_image(p,b), serves(x,b), selected_source_at(site,pc,use_,e), eval(e,g,x,s).is_some(),
        prefix(site.constants,b.constants), pool_index(site.code,pc,use_)==pool_index(b.code,pc,use_),
    ensures pool_value(p,x.l,pc,use_)==Some(eval(e,g,x,s).unwrap().0),
        x.l.constants@[pool_index(b.code,pc,use_).unwrap()]==eval(e,g,x,s).unwrap().0,
{
    let k=choose |k:Constant| #[trigger] selected_at(site,pc,use_,k) && stands_constant(e,k);
    selected_slot(site,pc,use_,k);
    let index=pool_index(site.code,pc,use_).unwrap();
    assert(b.constants[index]==site.constants[index]);
    assert(source_pool_site(b,pc,use_,e,k));
    source_slot(p,b,x,pc,use_,e,k,g,s);
}

proof fn finalized_operand(a:Gen,b:Gen,body:Block,adj:int,main:bool,site:Gen,pc:int,use_:PoolUse)
    requires emitted_body_words(a,b,body,adj,main,site), pool_index(site.code,pc,use_).is_some(),
    ensures prefix(site.constants,b.constants), pool_index(site.code,pc,use_)==pool_index(b.code,pc,use_),
{
    finalized_body_word(a,b,body,adj,main,site,pc);
    if use_ is Load && tag(site.code[pc])==4 {
        finalized_body_word(a,b,body,adj,main,site,pc+1);
    }
}

pub(super) proof fn published_pool_composes(a:Gen,b:Gen,p:Proto,body:Block,adj:int,main:bool,x:Ctx,c:Snapshot,
    site:Gen,pc:int,use_:PoolUse,e:Expr,s:Store)
    requires
        function_body_words(a,b,body,adj,main), pool_image(p,b), begins(a.code.len() as int,b,x,b.code,c),
        0<=a.top<=255, a.exits==b.exits,
        x.l.hidden || a.scope.flags==2 ==> a.code.len()>0 && tag(a.code[0])==83,
        !close_pending(store(a,x,c).log,a.top), crate::bindings::capture::open_below(c.1,a.top),
        body_supported(body,a.scope,x,store(a,x,c)),
        emitted_body_words(a,b,body,adj,main,site), selected_source_at(site,pc,use_,e), eval(e,a.scope,x,s).is_some(),
    ensures
        pool_value(p,x.l,pc,use_)==Some(eval(e,a.scope,x,s).unwrap().0),
        x.l.constants@[pool_index(b.code,pc,use_).unwrap()]==eval(e,a.scope,x,s).unwrap().0,
        body_returns(b,x,c,a.top,block_run(body,a.scope,x,store(a,x,c))),
{
    let k=choose |k:Constant| #[trigger] selected_at(site,pc,use_,k) && stands_constant(e,k);
    selected_slot(site,pc,use_,k);
    finalized_operand(a,b,body,adj,main,site,pc,use_);
    statement::begins_frame(a.code.len() as int,b,x,b.code,c);
    reveal(starts);
    published_operand(p,b,x,site,pc,use_,e,a.scope,s);
    compiled_block_returns(a,b,body,adj,main,x,c);
}

// Appending bytes before the group closes cannot change a selected index.
pub(super) proof fn carry_appended_operand(site:Gen,group:Gen,pc:int,use_:PoolUse,k:Constant)
    requires selected_at(site,pc,use_,k), prefix(site.code,group.code), prefix(site.constants,group.constants),
    ensures selected_at(group,pc,use_,k), pool_index(group.code,pc,use_)==pool_index(site.code,pc,use_),
{
    selected_slot(site,pc,use_,k);
    reveal(prefix);
    assert(site.code[pc]==group.code[pc]);
    if use_ is Load && tag(site.code[pc])==4 { assert(site.code[pc+1]==group.code[pc+1]); }
    carry_selected(site,group,pc,use_,k);
}

// Moving a pending result edits A only, including when the pool index
// lives in Bx or C and the fallback still uses B for its own pool read.
proof fn carry_retargeted_selection(site:Gen,group:Gen,start:int,from:int,to:int,at:int,pc:int,use_:PoolUse,k:Constant)
    requires retargeted(site,group,start,from,to), 0<=start<=at, result_suffix(site,from,at),
        selected_at(site,pc,use_,k),
    ensures selected_at(group,pc,use_,k), pool_index(group.code,pc,use_)==pool_index(site.code,pc,use_),
{
    selected_slot(site,pc,use_,k);
    retarget::retarget_keeps_operand_fields(site,group,start,from,to,at,pc);
    if use_ is Load && tag(site.code[pc])==4 {
        retarget::retarget_keeps_operand_fields(site,group,start,from,to,at,pc+1);
    }
    carry_selected(site,group,pc,use_,k);
}

proof fn carry_retargeted_operand(site:Gen,group:Gen,start:int,from:int,to:int,at:int,pc:int,use_:PoolUse,e:Expr)
    requires retargeted(site,group,start,from,to), 0<=start<=at, result_suffix(site,from,at),
        selected_source_at(site,pc,use_,e),
    ensures selected_source_at(group,pc,use_,e),
{
    let k=selected_source_constant(site,pc,use_,e);
    carry_retargeted_selection(site,group,start,from,to,at,pc,use_,k);
    certify_source(group,pc,use_,e,k);
}

// The word's route to the group comes from ordinary emitter and retarget
// contracts; no equality of decoded pool operands is supplied by callers.
enum Placement {
    Appended,
    Retargeted { before:Gen, after:Gen, start:int, at:int, from:int, to:int },
}

closed spec fn placed_in(a:Gen,b:Gen,p:Placement) -> bool {
    match p {
        Placement::Appended => prefix(a.code,b.code) && prefix(a.constants,b.constants),
        Placement::Retargeted {before,after,start,at,from,to} => {
            &&& prefix(a.code,before.code) && prefix(a.constants,before.constants)
            &&& retargeted(before,after,start,from,to) && 0<=start<=at && result_suffix(before,from,at)
            &&& prefix(after.code,b.code) && prefix(after.constants,b.constants)
        },
    }
}

proof fn placed_selection(a:Gen,b:Gen,p:Placement,pc:int,usage:PoolUse,k:Constant)
    requires placed_in(a,b,p), selected_at(a,pc,usage,k),
    ensures selected_at(b,pc,usage,k), pool_index(b.code,pc,usage)==pool_index(a.code,pc,usage),
{
    match p {
        Placement::Appended => carry_appended_operand(a,b,pc,usage,k),
        Placement::Retargeted {before,after,start,at,from,to} => {
            carry_appended_operand(a,before,pc,usage,k);
            carry_retargeted_selection(before,after,start,from,to,at,pc,usage,k);
            carry_appended_operand(after,b,pc,usage,k);
        },
    }
}

// Recover both words of an extended load; all other operand fields live
// entirely in the reached word. Neither label patching nor specialization
// creates a pool-reading word.
#[verifier::spinoff_prover]
pub(super) proof fn final_group_selection(a:Gen,b:Gen,body:Block,adj:int,main:bool,end:Gen,group:Gen,pc:int,usage:PoolUse,k:Constant)
    requires emitted_group(a,b,body,adj,main,end,group,pc), selected_at(group,pc,usage,k),
        pool_index(b.code,pc,usage).is_some(),
    ensures selected_at(b,pc,usage,k), pool_index(b.code,pc,usage)==pool_index(group.code,pc,usage),
{
    emitted_group_bounds(a,b,body,adj,main,end,group,pc);
    selected_slot(group,pc,usage,k);
    body_pool_word(a,b,body,adj,main,end,pc);
    emitted_group_word(a,b,body,adj,main,end,group,pc,pc);
    if usage is Load && tag(b.code[pc])==4 {
        assert(pc+1<group.code.len()<=end.code.len());
        body_pool_word(a,b,body,adj,main,end,pc+1);
        emitted_group_word(a,b,body,adj,main,end,group,pc,pc+1);
    }
    assert(prefix(group.constants,b.constants)) by {
        reveal(prefix);
        assert forall |j:int| 0<=j<group.constants.len() implies #[trigger] b.constants[j]==group.constants[j] by {
            assert(end.constants[j]==group.constants[j]);
        }
    }
    carry_selected(group,b,pc,usage,k);
}

// The certificate is the shared emitter postcondition on the actual
// packing inputs, not an equality supplied about the published operand.
#[verifier::spinoff_prover]
proof fn reached_emitted_pool(p:Proto,a:Gen,b:Gen,body:Block,adj:int,main:bool,x:Ctx,c:Snapshot,d:Snapshot,
    end:Gen,group:Gen,after:Gen,route:Placement,input:PoolEmission,usage:PoolUse,i:int)
    requires pool_image(p,b), serves(x,b), reaches(x.l,p.code@,c,d),
        emitted_group(a,b,body,adj,main,end,group,d.3), placed_in(after,group,route),
        leaves_pool(after,input), emission_pc(input)==d.3,
        input_slot(input,usage)==Some(i), 0<=i<emitter_start(input).constants.len(),
    ensures pool_index(p.code@,d.3,usage).is_some() ==> {
        let k=emitter_start(input).constants[i];
        &&& pool_index(p.code@,d.3,usage)==Some(i)
        &&& pool_value(p,x.l,d.3,usage)==Some(constant_value(k,x.l))
        &&& x.l.constants@[i]==constant_value(k,x.l)
    },
{
    let pc=d.3;
    let k=emitter_start(input).constants[i];
    if pool_index(p.code@,pc,usage).is_some() {
        emitted_selection(after,input,usage,i);
        placed_selection(after,group,route,pc,usage,k);
        final_group_selection(a,b,body,adj,main,end,group,pc,usage,k);
        reveal(pool_image); reveal(same_constant); reveal(constant_key); reveal(constant_value);
        selected_slot(b,pc,usage,k);
        all_pool_reads(p,b,x);
        read_pool(b,x,p.code@,pc,usage,i,k);
    }
}

// At a reached pool-reading word the label patch cannot have replaced
// either its word or its LOADKX suffix with a branch.
proof fn published_reached_pool(a:Gen,b:Gen,p:Proto,body:Block,adj:int,main:bool,x:Ctx,c:Snapshot,
    site:Gen,group:Gen,end:Gen,pc:int,use_:PoolUse,e:Expr,s:Store)
    requires function_body_words(a,b,body,adj,main), pool_image(p,b), begins(a.code.len() as int,b,x,b.code,c),
        0<=a.top<=255, a.exits==b.exits,
        x.l.hidden || a.scope.flags==2 ==> a.code.len()>0 && tag(a.code[0])==83,
        !close_pending(store(a,x,c).log,a.top), crate::bindings::capture::open_below(c.1,a.top),
        body_supported(body,a.scope,x,store(a,x,c)),
        emitted_group(a,b,body,adj,main,end,group,pc), pool_index(end.code,pc,use_).is_some(),
        prefix(site.code,group.code), prefix(site.constants,group.constants),
        selected_source_at(site,pc,use_,e), eval(e,a.scope,x,s).is_some(),
    ensures pool_value(p,x.l,pc,use_)==Some(eval(e,a.scope,x,s).unwrap().0),
        x.l.constants@[pool_index(b.code,pc,use_).unwrap()]==eval(e,a.scope,x,s).unwrap().0,
        body_returns(b,x,c,a.top,block_run(body,a.scope,x,store(a,x,c))),
{
    let k=choose |k:Constant| #[trigger] selected_at(site,pc,use_,k) && stands_constant(e,k);
    carry_appended_operand(site,group,pc,use_,k);
    carry_group_operand(a,b,body,adj,main,group,end,pc,use_,k);
    certify_source(end,pc,use_,e,k);
    published_pool_composes(a,b,p,body,adj,main,x,c,end,pc,use_,e,s);
}

// Method and lexical environment names are source bytes rather than
// separate expression nodes, but use the same transported certificate.
proof fn published_reached_named_key(a:Gen,b:Gen,p:Proto,body:Block,adj:int,main:bool,x:Ctx,
    site:Gen,group:Gen,end:Gen,pc:int,bytes:Seq<u8>)
    requires pool_image(p,b), serves(x,b),
        emitted_group(a,b,body,adj,main,end,group,pc), pool_index(end.code,pc,PoolUse::Key).is_some(),
        prefix(site.code,group.code), prefix(site.constants,group.constants), selected_key_at(site,pc,bytes),
    ensures pool_value(p,x.l,pc,PoolUse::Key)==Some(text(x.l,bytes)),
{
    let k=choose |k:Constant| #[trigger] selected_at(site,pc,PoolUse::Key,k) && constant_key(k)==Key::Bytes(bytes);
    carry_appended_operand(site,group,pc,PoolUse::Key,k);
    carry_group_operand(a,b,body,adj,main,group,end,pc,PoolUse::Key,k);
    certify_key_source(end,pc,bytes,k);
    published_key(p,a,b,body,adj,main,x,end,pc,bytes);
}

pub(crate) open spec fn literal_syntax(e:Expr) -> bool { e is Int || e is Float || e is Bytes }

// This is a production-emission certificate, before any publication
// code or constant operands are inspected by the consumer.
pub(crate) open spec fn literal_site(pc:int,b:Gen,e:Expr) -> bool {
    0<=pc<b.code.len() && (tag(b.code[pc])==1 || tag(b.code[pc])==2 || selected_source_at(b,pc,PoolUse::Load,e))
}

pub(crate) open spec fn literal_return_exprs(es:Seq<Expr>) -> bool {
    es.len()==1 && literal_syntax(es[0])
}

pub(crate) open spec fn literal_return(st:Stmt) -> bool {
    st is Return && literal_return_exprs(st->Return_0@)
}

pub(crate) open spec fn literal_return_body(body:Block) -> bool {
    body.len()==1 && literal_return(body@[0])
}

pub(super) proof fn append_literal_site(site:Gen,b:Gen,pc:int,e:Expr)
    requires literal_site(pc,site,e), grows(site,b),
    ensures literal_site(pc,b,e),
{
    reveal(grows); reveal(later);
    assert(prefix(site.code,b.code));
    if !(tag(site.code[pc])==1 || tag(site.code[pc])==2) {
        let k=choose |k:Constant| #[trigger] selected_at(site,pc,PoolUse::Load,k) && stands_constant(e,k);
        carry_appended_operand(site,b,pc,PoolUse::Load,k);
        certify_source(b,pc,PoolUse::Load,e,k);
    }
}

pub(super) proof fn finalize_literal_site(a:Gen,b:Gen,body:Block,adj:int,main:bool,site:Gen,e:Expr)
    requires emitted_body_words(a,b,body,adj,main,site), literal_site(a.code.len() as int,site,e),
    ensures literal_site(a.code.len() as int,b,e),
{
    let pc=a.code.len() as int;
    if tag(site.code[pc])==1 || tag(site.code[pc])==2 {
        finalized_body_word(a,b,body,adj,main,site,pc);
    } else {
        let k=choose |k:Constant| #[trigger] selected_at(site,pc,PoolUse::Load,k) && stands_constant(e,k);
        selected_slot(site,pc,PoolUse::Load,k);
        finalized_operand(a,b,body,adj,main,site,pc,PoolUse::Load);
        carry_selected(site,b,pc,PoolUse::Load,k);
        certify_source(b,pc,PoolUse::Load,e,k);
    }
}

pub(crate) closed spec fn published_literal(p:Proto,e:Expr) -> bool {
    exists |b:Gen| #[trigger] pool_image(p,b) && literal_site(1,b,e)
}

pub(super) proof fn publish_literal(raw:Proto,p:Proto,b:Gen,e:Expr)
    requires raw.code@==b.code, raw.constants@==b.constants, same_executable(raw,p), literal_site(1,b,e),
    ensures published_literal(p,e),
{
    publish_pool(raw,p,b);
}

pub(super) proof fn published_selected_source(p:Proto,b:Gen,x:Ctx,pc:int,use_:PoolUse,e:Expr,g:Scope,s:Store)
    requires pool_image(p,b), selected_source_at(b,pc,use_,e), eval(e,g,x,s).is_some(),
    ensures pool_value(p,x.l,pc,use_)==Some(eval(e,g,x,s).unwrap().0),
{
    let k=choose |k:Constant| #[trigger] selected_at(b,pc,use_,k) && stands_constant(e,k);
    selected_slot(b,pc,use_,k);
    reveal(pool_image); reveal(same_constant); reveal(stands_constant); reveal(constant_value);
}

// A reached LOADK(X) in a compiled singleton literal return has the
// certificate from its real source emitter, not a premise on its slot.
pub(super) proof fn singleton_return_pool(p:Proto,e:Expr,g:Scope,x:Ctx,s:Store)
    requires published_literal(p,e), eval(e,g,x,s).is_some(),
    ensures pool_index(p.code@,1,PoolUse::Load).is_some() ==>
        pool_value(p,x.l,1,PoolUse::Load)==Some(eval(e,g,x,s).unwrap().0),
{
    let b=choose |b:Gen| #[trigger] pool_image(p,b) && literal_site(1,b,e);
    reveal(pool_image);
    if pool_index(p.code@,1,PoolUse::Load).is_some() {
        published_selected_source(p,b,x,1,PoolUse::Load,e,g,s);
    }
}

// A source integer outside LOADI's range, loaded from slot zero.
proof fn loadk_example(p:Proto,a:Gen,b:Gen,x:Ctx,g:Scope,s:Store)
    requires pool_image(p,b), serves(x,b), a.code.len()==0, index_load(a,b,0,0), b.constants==seq![Constant::Int(65537)],
    ensures eval(Expr::Int(65537),g,x,s)==Some((Value::Int(65537),s)),
        pool_value(p,x.l,0,PoolUse::Load)==Some(Value::Int(65537)),
{
    let e=Expr::Int(65537);
    let k=Constant::Int(65537);
    reveal(same_constant);
    certify_load(a,b,0,0,k);
    literal_constant(e,k);
    certify_source(b,0,PoolUse::Load,e,k);
    published_operand(p,b,x,b,0,PoolUse::Load,e,g,s);
}
}
