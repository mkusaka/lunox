//! Bridge the actual child body and installed descriptor vector to source functions.
use super::*;
use super::function_body::{body_adjustment,body_returns,body_supported,child_fallthrough,compiled_block_returns,kernels::lower_child_words};
use crate::lowering::fixed::sequence::upvalues::{self,descriptors};
use super::closure_lowering::{closure_opcode,closure_range,installed_closure,installs_child};
use super::function_parameters::kernels::parameter_layout;
use super::vararg_entry::kernels::child_vararg_entry;
use super::vararg_scan::kernels::select_child_vararg;
use upvalues::environment::child_environment;
use std::collections::HashSet;
use crate::bindings::{capture,interleave as vm};

use vstd::std_specs::hash::hash_set_inv;

#[path = "../../src/kernels/child_prototype.rs"]
pub(super) mod kernels;

verus! {

// The source closure carries the body and its formal shape. The value
// stores the fresh identity and the context's corresponding body index;
// captured cells are interpreted by binding, not saved register payloads.
pub(super) open spec fn child_index(x:Ctx,id:usize) -> usize {
    if x.child_at.dom().contains(id) { x.child_at[id] } else { 0 }
}

pub(super) open spec fn source_closure_log(x:Ctx,id:usize,log:Seq<Entry>) -> Seq<Entry> {
    let child=child_index(x,id);
    if child<x.l.descriptors.len() { capture::opened_child(&x.l,log,child as int) } else { log }
}

pub(super) open spec fn make_source_closure(x:Ctx,s:Store) -> Option<(Value,Store)> {
    let log=source_closure_log(x,s.id,s.log);
    if s.id<usize::MAX && capture::open_below(log,s.locals.len() as int) {
        Some((Value::Closure(s.id,child_index(x,s.id)),Store {log,id:(s.id+1) as usize,..s}))
    } else { None }
}

pub(super) proof fn source_closure_effect(x:Ctx,s:Store)
    ensures make_source_closure(x,s).is_some() ==> expression_effect(s,make_source_closure(x,s).unwrap().1),
{
    if make_source_closure(x,s).is_some() && child_index(x,s.id)<x.l.descriptors.len() {
        capture::opened_child_cells(&x.l,s.log,child_index(x,s.id) as int);
    }
}

pub(crate) closed spec fn closure_bindings(parent:Gen,p:Proto,order:Seq<String>) -> bool {
    p.upvalues.len()==order.len() && forall |i:int| 0<=i<order.len() ==>
        upvalues::selects(parent.scope.locals,parent.captured,order[i]@,#[trigger] p.upvalues@[i])
}

pub(crate) closed spec fn prepared_child(before:Gen,parent:Gen,entry:Gen,p:Proto,body:Block) -> bool {
    &&& grows(before,parent) && parent==(Gen {captured:parent.captured,..before})
    &&& upvalues::extends(before.captured,parent.captured)
    &&& lowered_frame::framed(p) && lowered_frame::capture_fits(p,parent.stack)
    &&& exists |finished:Gen| #[trigger] child_fallthrough(entry,finished,body) && pool_consumers::pool_image(p,finished)
        && closure_bindings(parent,p,finished.captured) && lowered_frame::published_frame(p,finished)
}

proof fn child_publication(before:Gen,parent:Gen,entry:Gen,finished:Gen,raw:Proto,p:Proto,body:Block,outer:&HashSet<String>)
    requires sane(before), parent.outer==outer@, parent==(Gen {captured:parent.captured,..before}),
        upvalues::extends(before.captured,parent.captured),
        forall |i:int| before.captured.len()<=i<parent.captured.len() ==> upvalues::visible(outer,(#[trigger] parent.captured[i])@),
        sane(finished), child_fallthrough(entry,finished,body), raw.code@==finished.code, raw.constants@==finished.constants,
        raw.max_stack==finished.stack, raw.num_params==finished.scope.fixed, raw.flags==finished.scope.flags,
        raw.protos@==finished.children, same_executable(raw,p),
        raw.upvalues.len()==finished.captured.len(),
        forall |i:int| 0<=i<finished.captured.len() ==>
            upvalues::selects(parent.scope.locals,parent.captured,finished.captured[i]@,#[trigger] raw.upvalues@[i]),
    ensures prepared_child(before,parent,entry,p,body),
{
    published_header(raw,p);
    pool_consumers::publish_pool(raw,p,finished);
    lowered_frame::publish_frame(raw,p,finished);
    reveal(sane);
    assert forall |i:int| 0<=i<p.upvalues.len() && (#[trigger] p.upvalues@[i]).in_stack implies p.upvalues@[i].index<parent.stack by {
        upvalues::selected_stack_index(parent.scope.locals,parent.captured,finished.captured[i]@,raw.upvalues@[i]);
        let j=choose |j:int| 0<=j<parent.scope.locals.len() && (#[trigger] parent.scope.locals[j]).1==raw.upvalues@[i].index;
        assert(parent.scope.locals[j].1<parent.top);
    }
    reveal(grows);
    reveal(later);
    upvalues::extension_indices(before.captured,parent.captured);
    assert(prefix(before.captured,parent.captured));
    assert forall |i:int| 0<=i<parent.captured.len() implies visible(parent.outer,(#[trigger] parent.captured[i])@) by {
        if i<before.captured.len() { assert(parent.captured[i]==before.captured[i]); }
    }
    reveal(closure_bindings);
    reveal(prepared_child);
    assert(closure_bindings(parent,p,finished.captured));
}

proof fn child_seed_sane(g:Gen,params:Seq<String>)
    requires g.top==params.len(), g.scope.locals.len()==params.len(),
        forall |i:int| 0<=i<params.len() ==> (#[trigger] g.scope.locals[i]).1==i,
        g.captured.len()==0, g.scope.fixed==g.top, g.top<=g.stack<=255, g.code.len()==0, g.children.len()==0,
        g.constants.len()==0, g.hashed, g.index.is_none(),
    ensures prelude_sane(g), g.scope.flags!=2 ==> sane(g),
{ reveal(prelude_sane); reveal(sane); reveal(distinct); }

pub(crate) open spec fn appended_closure(a:Gen,b:Gen,dest:int) -> bool {
    grows(a,b) && b.code==a.code.push(b.code.last()) && tag(b.code.last())==79 && a_of(b.code.last())==dest
}

proof fn prepared_names(before:Gen,parent:Gen,entry:Gen,p:Proto,body:Block)
    requires prepared_child(before,parent,entry,p,body),
    ensures super::closure_lowering::captures_named(parent,p),
{
    reveal(prepared_child);
    let finished=choose |f:Gen| #[trigger] child_fallthrough(entry,f,body) && pool_consumers::pool_image(p,f)
        && closure_bindings(parent,p,f.captured);
    reveal(closure_bindings);
    let order=finished.captured;
    assert forall |i:int| 0<=i<p.upvalues.len() && (#[trigger] p.upvalues@[i]).in_stack
        && p.upvalues@[i].index<parent.top implies super::closure_lowering::named_slot(parent,p.upvalues@[i].index as int) by {
        upvalues::selected_stack_index(parent.scope.locals,parent.captured,order[i]@,p.upvalues@[i]);
        let j=choose |j:int| 0<=j<parent.scope.locals.len() && (#[trigger] parent.scope.locals[j]).1==p.upvalues@[i].index;
        super::closure_lowering::named_slot_at(parent,j);
    }
}

proof fn installed_prepared(before:Gen,parent:Gen,after:Gen,entry:Gen,p:Proto,body:Block,dest:int,i:int)
    requires prepared_child(before,parent,entry,p,body), installs_child(parent,after,dest,i),
    ensures appended_closure(before,after,dest),
{
    reveal(prepared_child);
    closure_opcode(parent,after,dest,i);
    grown(before,parent,after);
}

// A source closure's captured cells are the lexical addresses at
// definition time. Relate the published prototype's descriptor order to
// those addresses before observing the CLOSURE word's result.
pub(super) proof fn compiled_child_closure(before:Gen,parent:Gen,after:Gen,entry:Gen,p:Proto,
    params:Vec<String>,variadic:Option<String>,body:Block,info:FunctionLines,
    x:Ctx,c:Snapshot,at:usize,dest:int)
    requires prepared_child(before,parent,entry,p,body), installs_child(parent,after,dest,at as int),
        serves(x,parent), before.top<=x.l.regs.len()<=c.0.len(), capture::open_below(c.1,before.top),
        forall |i:int| 0<=i<x.l.up.len() ==> #[trigger] x.l.up@[i]>=x.l.regs.len(),
        vm::valid(&x.l,c.0,c.1,c.2,parent.code.len() as int,after.code),
        child_index(x,c.2)==at, c.2<usize::MAX, p.num_params==params.len(),
        at<x.l.bodies.len(), x.l.bodies@[at as int].code@==p.code@,
        at<x.l.descriptors.len(), p.upvalues.len()==x.l.descriptors@[at as int].len(),
        forall |i:int| 0<=i<p.upvalues.len() ==> {
            let d=#[trigger] p.upvalues@[i];
            let bound=x.l.descriptors@[at as int]@[i];
            d.in_stack==bound.in_stack && d.index==bound.index && upvalues::valid(d,x.l.regs@,x.l.up@)
        },
    ensures eval(Expr::Function(params,variadic,body,info),before.scope,x,store(before,x,c))
            ==Some((Value::Closure(c.2,at),Store {log:capture::opened_child(&x.l,c.1,at as int),
                id:(c.2+1) as usize,..store(before,x,c)})),
        vm::trace(&x.l,c.0,c.1,c.2,parent.code.len() as int,after.code,1)==
            Some((c.0.update(dest,Value::Closure(c.2,at)),c.1,(c.2+1) as usize,after.code.len() as int)),
        exists |order:Seq<String>| #[trigger] closure_bindings(parent,p,order)
            && (forall |i:int| 0<=i<order.len() ==> upvalues::lexical(parent.scope.locals,parent.captured,
                order[i]@,x.l.regs@,x.l.up@,#[trigger] capture::captured(&x.l,x.l.descriptors@[at as int]@)[i])),
{
    installed_closure(parent,after,dest,at as int,&x.l,c.0,c.1,c.2);
    reveal(eval);
    reveal(store);
    reveal(prepared_child);
    let b=choose |finished:Gen| #[trigger] child_fallthrough(entry,finished,body) && pool_consumers::pool_image(p,finished)
        && closure_bindings(parent,p,finished.captured);
    reveal(closure_bindings);
    let order=b.captured;
    let slots=capture::captured(&x.l,x.l.descriptors@[at as int]@);
    assert forall |i:int| 0<=i<order.len() implies upvalues::lexical(parent.scope.locals,parent.captured,
        order[i]@,x.l.regs@,x.l.up@,#[trigger] slots[i]) by {
        let d=p.upvalues@[i];
        capture::captured_at(&x.l,x.l.descriptors@[at as int]@,i);
        upvalues::selected(parent.scope.locals,parent.captured,order[i]@,x.l.regs@,x.l.up@,d);
    }
    assert(closure_bindings(parent,p,order));
    reveal(sane);
    capture::captured_len(&x.l,x.l.descriptors@[at as int]@);
    assert forall |i:int| 0<=i<slots.len() && #[trigger] slots[i]<x.l.regs.len() implies slots[i]<before.top by {
        let d=p.upvalues@[i];
        let name=order[i]@;
        capture::captured_at(&x.l,x.l.descriptors@[at as int]@,i);
        assert(d.in_stack);
        upvalues::selected_stack_index(parent.scope.locals,parent.captured,name,d);
        let j=choose |j:int| 0<=j<parent.scope.locals.len() && (#[trigger] parent.scope.locals[j]).1==d.index;
        assert(d.index==parent.scope.locals[j].1 && slots[i]==d.index);
    }
    capture::opened_child_below(&x.l,c.1,at as int,before.top);
}

proof fn child_means_body(before:Gen,parent:Gen,entry:Gen,p:Proto,body:Block,x:Ctx,c:Snapshot)
    requires prepared_child(before,parent,entry,p,body), 0<=entry.top<=255,
        (!x.l.hidden && entry.scope.flags!=2 || entry.code.len()>0 && tag(entry.code[0])==83),
        !close_pending(store(entry,x,c).log,entry.top), capture::open_below(c.1,entry.top),
        body_supported(body,entry.scope,x,store(entry,x,c)),
        forall |b:Gen| #[trigger] child_fallthrough(entry,b,body) && p.code@==b.code && closure_bindings(parent,p,b.captured)
            ==> statement::begins(entry.code.len() as int,b,x,p.code@,c) && b.exits==entry.exits,
    ensures exists |b:Gen| b.code==p.code@ && #[trigger] body_returns(b,x,c,entry.top,
        statement::block_run(body,entry.scope,x,store(entry,x,c))),
{
    reveal(prepared_child);
    let b=choose |finished:Gen| #[trigger] child_fallthrough(entry,finished,body) && pool_consumers::pool_image(p,finished)
        && closure_bindings(parent,p,finished.captured);
    pool_consumers::pool_code(p,b);
    super::function_body::child_word_body(entry,b,body);
    compiled_block_returns(entry,b,body,body_adjustment(entry),false,x,c);
}

} // verus!
