//! Constant operands at the boundary between emitted words, the published
//! prototype and the ordinary evaluator. Prototype and jump offsets are not
//! constant indexes. In particular NEWTABLE's EXTRAARG is not LOADKX's Ax.
use super::*;
use super::function_body::{body_returns, body_supported, compiled_block_returns, function_body_words};
use super::statement::{begins, block_run};

verus! {
pub(crate) enum PoolUse { Load, Key, Stored, Compare, Arithmetic, Helper, DiagnosticName }

// Key and stored value are distinct: SETTABUP and SETFIELD can read two slots.
pub(crate) open spec fn pool_index(code:Seq<u32>,pc:int,use_:PoolUse) -> Option<int> {
    let w=code[pc];
    let t=tag(w);
    if !(0<=pc<code.len()) { None } else { match use_ {
        PoolUse::Load => if t==3 { Some(bx_of(w)) }
            else if t==4 && pc+1<code.len() && tag(code[pc+1])==84 { Some(delta(code[pc+1])+16777215) }
            else { None },
        PoolUse::Key => if t==11 || t==14 || t==20 { Some(c_of(w)) }
            else if t==15 || t==18 { Some(b_of(w)) } else { None },
        PoolUse::Stored => if 15<=t<=18 && (w & 32768u32)!=0 { Some(c_of(w)) } else { None },
        PoolUse::Compare => if t==60 { Some(b_of(w)) } else { None },
        PoolUse::Arithmetic => if 22<=t<=31 { Some(c_of(w)) } else { None },
        PoolUse::Helper => if t==48 { Some(b_of(w)) } else { None },
        PoolUse::DiagnosticName => if t==82 && bx_of(w)>0 { Some(bx_of(w)-1) } else { None },
    } }
}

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

pub(super) proof fn published_pool_composes(a:Gen,b:Gen,p:Proto,body:Block,adj:int,main:bool,x:Ctx,c:Snapshot,
                                             pc:int,use_:PoolUse,e:Expr,k:Constant,s:Store)
    requires
        function_body_words(a,b,body,adj,main), pool_image(p,b), begins(a.code.len() as int,b,x,b.code,c),
        0<=a.top<=255, a.exits==b.exits,
        x.l.hidden || a.scope.flags==2 ==> a.code.len()>0 && tag(a.code[0])==83,
        !close_pending(store(a,x,c).log,a.top), body_supported(body,a.scope,x,store(a,x,c)),
        source_pool_site(b,pc,use_,e,k), eval(e,a.scope,x,s).is_some(),
    ensures
        pool_value(p,x.l,pc,use_)==Some(eval(e,a.scope,x,s).unwrap().0),
        x.l.constants@[pool_index(p.code@,pc,use_).unwrap()]==eval(e,a.scope,x,s).unwrap().0,
        body_returns(b,x,c,a.top,block_run(body,a.scope,x,store(a,x,c))),
{
    statement::begins_frame(a.code.len() as int,b,x,b.code,c);
    reveal(starts);
    source_slot(p,b,x,pc,use_,e,k,a.scope,s);
    compiled_block_returns(a,b,body,adj,main,x,c);
}

// A source integer outside LOADI's range, loaded from slot zero.
proof fn loadk_example(p:Proto,b:Gen,x:Ctx,g:Scope,s:Store)
    requires pool_image(p,b), serves(x,b), b.code==seq![3u32], b.constants==seq![Constant::Int(65537)],
    ensures eval(Expr::Int(65537),g,x,s)==Some((Value::Int(65537),s)),
        pool_value(p,x.l,0,PoolUse::Load)==Some(Value::Int(65537)),
{
    let e=Expr::Int(65537);
    assert(bx_of(3u32)==0 && tag(3u32)==3) by(compute_only);
    literal_constant(e,Constant::Int(65537));
    source_slot(p,b,x,0,PoolUse::Load,e,Constant::Int(65537),g,s);
}
}
