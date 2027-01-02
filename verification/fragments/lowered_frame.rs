//! Register bounds for generated code and nested capture descriptors.
//! Open results use a dynamically checked window, not additional fixed slots.
use super::*;
use super::function_body::{body_frame,body_returns,body_supported,compiled_block_returns,function_body_words};
use super::statement::{begins,block_run};

verus! {
pub(crate) open spec fn max(a:int,b:int) -> int { if a<b { b } else { a } }

pub(crate) open spec fn fixed_end(w:u32) -> int {
    frame_need(tag(w),a_of(w),b_of(w),c_of(w),w & 32768u32 != 0)
}

pub(crate) open spec fn frame_need(t:u32,a:int,b:int,c:int,k:bool) -> int {
    match t {
        0 | 13 | 14 | 21..=33 | 46 | 49..=52 | 57..=59 | 67 => max(a,b)+1,
        1..=7 | 9..=11 | 19 | 47..=48 | 55 | 60..=66 | 72 | 79 | 82 => a+1,
        8 => a+b+1,
        12 | 34..=45 => max(max(a,b),c)+1,
        81 => max(a,c)+1,
        15 => if k { 0 } else { c+1 },
        16 => if k { max(a,b)+1 } else { max(max(a,b),c)+1 },
        17..=18 => if k { a+1 } else { max(a,c)+1 },
        20 => max(a+2,b+1),
        53 => a+b,
        54 => a,
        68 => a+max(max(1,b),c-1),
        69 => a+max(1,b),
        70 => a+max(0,b-1),
        73..=74 => a+3,
        75 | 77 => a+4,
        76 => a+3+c,
        78 => a+1+((b as u32)&63u32) as int,
        80 => max(a+max(c-1,0),if k { b+1 } else { 0 }),
        _ => 0,
    }
}

pub(crate) open spec fn place_frame(p:Place,n:int) -> bool {
    match p {
        Place::Local(r) => r<n,
        Place::Integer(r,_) | Place::Field(r,_) => r<n,
        Place::Index(r,k) => r<n && k<n,
        _ => true,
    }
}

pub(crate) open spec fn frame_covers(code:Seq<u32>,n:int) -> bool {
    forall |i:int| 0<=i<code.len() ==> fixed_end(#[trigger] code[i])<=n
}

pub(crate) open spec fn capture_fits(p:Proto,n:int) -> bool {
    forall |i:int| 0<=i<p.upvalues.len() && (#[trigger] p.upvalues@[i]).in_stack ==> p.upvalues@[i].index<n
}

pub(crate) closed spec fn framed(p:Proto) -> bool
    decreases p,
{
    &&& p.num_params<=p.max_stack
    &&& p.flags==2 ==> p.num_params<p.max_stack
    &&& frame_covers(p.code@,p.max_stack as int)
    &&& forall |i:int| 0<=i<p.protos.len() ==> framed(#[trigger] p.protos@[i])
        && capture_fits(p.protos@[i],p.max_stack as int)
}

pub(crate) open spec fn children_fit(ps:Seq<Proto>,n:int) -> bool {
    forall |i:int| 0<=i<ps.len() ==> framed(#[trigger] ps[i]) && capture_fits(ps[i],n)
}

pub(crate) closed spec fn published_frame(p:Proto,b:Gen) -> bool {
    framed(p) && p.code@==b.code && p.max_stack==b.stack && p.num_params==b.scope.fixed && p.flags==b.scope.flags
}

pub(super) proof fn publish_frame(raw:Proto,p:Proto,b:Gen)
    requires sane(b), raw.code@==b.code, raw.max_stack==b.stack, raw.num_params==b.scope.fixed,
        raw.flags==b.scope.flags, raw.protos@==b.children, same_executable(raw,p),
    ensures published_frame(p,b), framed(p),
{
    reveal(sane);
    assert(framed(raw));
    preserve_frame(raw,p);
    published_header(raw,p);
}

proof fn preserve_frame(a:Proto,b:Proto)
    requires framed(a), same_executable(a,b),
    ensures framed(b),
    decreases a,
{
    published_children(a,b);
    published_header(a,b);
    assert forall |i:int| 0<=i<b.protos.len() implies framed(#[trigger] b.protos@[i])
        && capture_fits(b.protos@[i],b.max_stack as int) by {
        preserve_frame(a.protos@[i],b.protos@[i]);
        published_header(a.protos@[i],b.protos@[i]);
    }
}

proof fn whole_function_frame(a:Gen,b:Gen,p:Proto,body:Block,adj:int,main:bool,x:Ctx,c:Snapshot)
    requires function_body_words(a,b,body,adj,main), published_frame(p,b),
        begins(a.code.len() as int,b,x,b.code,c), 0<=a.top<=255, a.exits==b.exits,
        x.l.hidden || a.scope.flags==2 ==> a.code.len()>0 && tag(a.code[0])==83,
        !close_pending(store(a,x,c).log,a.top), crate::bindings::capture::open_below(c.1,a.top),
        body_supported(body,a.scope,x,store(a,x,c)),
    ensures frame_covers(p.code@,p.max_stack as int), p.num_params<=p.max_stack, framed(p),
        body_returns(b,x,c,a.top,block_run(body,a.scope,x,store(a,x,c))),
{
    body_frame(a,b,body,adj,main);
    reveal(sane);
    compiled_block_returns(a,b,body,adj,main,x,c);
}
}
