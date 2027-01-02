//! X-lines: preserve the recorded prefix and flush the outstanding line
//! before observing the published executable.
use super::*;
use super::function_body::{body_returns,body_supported,compiled_block_returns,function_body_words};
use super::statement::{begins,block_run};

verus! {
closed spec fn anchor_at(records:Seq<(u32,u32)>,pc:int) -> Option<u32>
    decreases records.len(),
{
    if records.len()==0 {None}
    else if records.last().0==pc {Some(records.last().1)}
    else {anchor_at(records.drop_last(),pc)}
}

pub(crate) closed spec fn resolve_line(d:Seq<i8>,absolute:Seq<(u32,u32)>,base:u32,pc:int) -> Option<int>
    decreases pc+1,
{
    if pc<0 { Some(base as int) }
    else if pc>=d.len() { None }
    else if d[pc]==-128 { match anchor_at(absolute,pc) {Some(line)=>Some(line as int),None=>None} }
    else { match resolve_line(d,absolute,base,pc-1) {
        Some(line)=>Some(line+d[pc]), None=>None,
    } }
}

// A flush appends a leading delta (or an anchor marker), then zeros.
// It cannot change which anchor an earlier word uses.
pub(super) proof fn append_keeps_lines(d:Seq<i8>,tail:Seq<i8>,abs:Seq<(u32,u32)>,base:u32,line:u32,pc:int)
    requires tail.len()>0, d.len()<=u32::MAX, pc<d.len(),
    ensures resolve_line(d+tail,if tail[0]==-128 {abs.push((d.len() as u32,line))} else {abs},base,pc)
        ==resolve_line(d,abs,base,pc),
    decreases pc+1,
{
    if pc>=0 {
        let next_abs=if tail[0]==-128 {abs.push((d.len() as u32,line))} else {abs};
        assert((d+tail)[pc]==d[pc]);
        if d[pc]!=-128 {
            append_keeps_lines(d,tail,abs,base,line,pc-1);
        } else if tail[0]==-128 {
            assert(next_abs.drop_last() =~= abs);
            assert(anchor_at(next_abs,pc)==anchor_at(abs,pc));
        }
    }
}

pub(super) proof fn append_line(d:Seq<i8>,tail:Seq<i8>,abs:Seq<(u32,u32)>,base:u32,line:u32,i:int)
    requires tail.len()>0, d.len()<=u32::MAX, 0<=i<tail.len(),
        forall |j:int| 0<j<tail.len() ==> #[trigger] tail[j]==0,
        tail[0]!=-128 ==> resolve_line(d,abs,base,d.len() as int-1).is_some()
            && resolve_line(d,abs,base,d.len() as int-1).unwrap()+tail[0]==line,
    ensures resolve_line(d+tail,if tail[0]==-128 {abs.push((d.len() as u32,line))} else {abs},base,d.len()+i)
        ==Some(line as int),
    decreases i,
{
    let pc=d.len()+i;
    let next_abs=if tail[0]==-128 {abs.push((d.len() as u32,line))} else {abs};
    assert((d+tail)[pc]==tail[i]);
    if i==0 {
        if tail[0]==-128 {
            assert(anchor_at(next_abs,pc)==Some(line));
        } else {
            append_keeps_lines(d,tail,abs,base,line,pc-1);
        }
    } else {
        append_line(d,tail,abs,base,line,i-1);
        assert(d.len()+i-1==pc-1);
    }
}

closed spec fn line_image(p:Proto,selected:Seq<u32>) -> bool {
    &&& selected.len()==p.code.len()==p.debug.line_deltas.len()
    &&& forall |pc:int| 0<=pc<p.code.len() ==>
        #[trigger] resolve_line(p.debug.line_deltas@,p.debug.absolute_lines@,p.line_defined,pc)==Some(selected[pc] as int)
}

closed spec fn selected_lines(b:Gen,raw:Proto,pending:u32,selected:Seq<u32>) -> bool {
    &&& raw.code@==b.code && selected.len()==raw.code.len()
    &&& forall |pc:int| 0<=pc<selected.len() ==> (#[trigger] selected[pc]) as int
        == if pc<raw.debug.line_deltas.len() {
            resolve_line(raw.debug.line_deltas@,raw.debug.absolute_lines@,raw.line_defined,pc).unwrap()
        } else {pending as int}
    &&& forall |pc:int| 0<=pc<raw.debug.line_deltas.len() ==>
        (#[trigger] resolve_line(raw.debug.line_deltas@,raw.debug.absolute_lines@,raw.line_defined,pc)).is_some()
}

proof fn publication(b:Gen,raw:Proto,p:Proto,pending:u32,selected:Seq<u32>)
    requires selected_lines(b,raw,pending,selected), same_executable(raw,p), raw.line_defined==p.line_defined,
        records_flushed(raw.debug,p.debug,raw.line_defined,pending,raw.code.len() as int),
    ensures line_image(p,selected),
{
    published_header(raw,p);
    assert forall |pc:int| 0<=pc<p.code.len() implies
        #[trigger] resolve_line(p.debug.line_deltas@,p.debug.absolute_lines@,p.line_defined,pc)==Some(selected[pc] as int)
        by { let line=selected[pc]; }
}

// Observers are out of scope: the published body uses the same words,
// not necessarily the same line table, names or hooks as the raw one.
proof fn published_body_values(a:Gen,b:Gen,raw:Proto,p:Proto,path:Seq<int>,body:Block,adj:int,main:bool,x:Ctx,c:Snapshot)
    requires function_body_words(a,b,body,adj,main), same_executable(raw,p),
        prototype_at(raw,path).is_some() && prototype_at(raw,path).unwrap().code@==b.code,
        begins(a.code.len() as int,b,x,b.code,c), 0<=a.top<=255, a.exits==b.exits,
        x.l.hidden || a.scope.flags==2 ==> a.code.len()>0 && tag(a.code[0])==83,
        !close_pending(store(a,x,c).log,a.top), crate::bindings::capture::open_below(c.1,a.top),
        body_supported(body,a.scope,x,store(a,x,c)),
    ensures prototype_at(p,path).is_some(),
        body_returns(Gen {code:prototype_at(p,path).unwrap().code@,..b},x,c,a.top,
            block_run(body,a.scope,x,store(a,x,c))),
{
    executable_at(raw,p,path);
    published_header(prototype_at(raw,path).unwrap(),prototype_at(p,path).unwrap());
    compiled_block_returns(a,b,body,adj,main,x,c);
}

proof fn published_body_lines(a:Gen,b:Gen,raw:Proto,p:Proto,body:Block,adj:int,main:bool,x:Ctx,c:Snapshot,
                              pending:u32,selected:Seq<u32>)
    requires function_body_words(a,b,body,adj,main), raw.code@==b.code,
        selected_lines(b,raw,pending,selected), same_executable(raw,p), raw.line_defined==p.line_defined,
        records_flushed(raw.debug,p.debug,raw.line_defined,pending,raw.code.len() as int),
        begins(a.code.len() as int,b,x,b.code,c), 0<=a.top<=255, a.exits==b.exits,
        x.l.hidden || a.scope.flags==2 ==> a.code.len()>0 && tag(a.code[0])==83,
        !close_pending(store(a,x,c).log,a.top), crate::bindings::capture::open_below(c.1,a.top),
        body_supported(body,a.scope,x,store(a,x,c)),
    ensures p.code@==b.code, line_image(p,selected),
        body_returns(b,x,c,a.top,block_run(body,a.scope,x,store(a,x,c))),
{
    publication(b,raw,p,pending,selected);
    prototype_root(raw);
    prototype_root(p);
    published_header(raw,p);
    published_body_values(a,b,raw,p,Seq::empty(),body,adj,main,x,c);
}
}
