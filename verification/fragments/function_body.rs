//! Common compilation certificate for a function body, before publication.
use super::*;
use crate::bindings::interleave as vm;
use crate::branch::{same_jump_exits, thread_jumps};
use crate::lowering::fixed::sequence::{rewritten, specialize_code};
#[path = "../../src/kernels/return_shape.rs"]
mod return_shape;
use return_shape::vararg_adjustment;

use super::closure_lowering::{emits_vararg_prep, implicit_return, implicit_return_grows, main_generator, vararg_prep_grows};
use super::statement::linear_goto::linear_function_cannot_goto;
use super::statement::source_layout::{LayoutBlock, empty_layout, layout_block, pending_recorded};
use super::statement::statement_runs::{group_pool_prefix, grouped_runs,layout_image};
use super::statement::{Outcome, Run, begins, body_meaning, block_run, clip, declares_label, ended, ended_at, entered, entered_sane, ended_heap, leave_store_heap,
    function_block_view, function_statement_exit, housed, leave_store_quiet_cut, linear_block_run, runs, statements, steps, stmt_run,
    terminal_entry_goto, terminal_goto_block, upto};
use super::exit_rewrite::{rewritten_reaches, rewritten_return};
use super::world_threading::{threaded_reaches, threaded_rejection, threaded_return};
use crate::branch::threading::{is_jump, same_jump_lengths, unchanged_non_jump};

#[path = "../../src/kernels/function_body.rs"]
pub(super) mod kernels;

verus! {

// Keep the indexed runs and actual label patch across RETURN finalization.
// The linear body certificate alone cannot recover either after a goto.
closed spec fn body_layout(a:Gen,b:Gen,body:Block,l:LayoutBlock) -> bool {
    let unpatched=layout_image(l,a);
    &&& layout_block(body,l) && l.left==a.code.len() && l.right==b.code.len()<=usize::MAX
    &&& grouped_runs(body@,l.sites,l.runs,a,unpatched) && unpatched.code.len()==b.code.len()
    &&& unpatched.constants==b.constants
    &&& goto_lowering::patched_scope(unpatched.code,b.code,l.labels)
    &&& goto_lowering::keeps_goto_closes(unpatched.code,b.code,l.labels)
    &&& goto_lowering::scope_sites(l.labels,unpatched.code,a.code.len() as usize)
    &&& goto_lowering::layout_targets(body@,l.sites,l.labels)
    &&& goto_lowering::layout_levels(body@,l.labels,false,a.top)
}

closed spec fn body_pipeline(a:Gen,b:Gen,body:Block,adj:int,main:bool,emitted:Gen,raw:Gen,special:Seq<u32>,layout:LayoutBlock) -> bool {
    &&& entered(a,emitted) && housed(a,emitted)
    &&& body_layout(a,emitted,body,layout) && layout.pending.is_empty()
    &&& runs(a,emitted,body_meaning(body,a.scope))
    &&& !declares_label(body@) ==> steps(a,emitted,upto(body@,a.scope,body@.len() as int))
    &&& implicit_return(emitted,raw,adj)
    &&& main ==> emitted.exits.len()==0
    &&& special.len()==raw.code.len()
    &&& (special==raw.code || forall |i:int| 0<=i<raw.code.len() ==> rewritten(raw.code[i],#[trigger] special[i]))
    &&& same_jump_exits(special,b.code)
    &&& b==(Gen {code:b.code,..raw})
}

pub(crate) closed spec fn function_body_words(a:Gen,b:Gen,body:Block,adj:int,main:bool) -> bool {
    sane(b) && exists |emitted:Gen,raw:Gen,special:Seq<u32>,layout:LayoutBlock| #[trigger] body_pipeline(a,b,body,adj,main,emitted,raw,special,layout)
}

// The end of statement emission, before the implicit return and final passes.
pub(super) closed spec fn emitted_body_words(a:Gen,b:Gen,body:Block,adj:int,main:bool,emitted:Gen) -> bool {
    exists |raw:Gen,special:Seq<u32>,layout:LayoutBlock|
        #[trigger] body_pipeline(a,b,body,adj,main,emitted,raw,special,layout)
}

pub(super) closed spec fn emitted_group(a:Gen,b:Gen,body:Block,adj:int,main:bool,emitted:Gen,site:Gen,pc:int) -> bool {
    exists |raw:Gen,special:Seq<u32>,layout:LayoutBlock,j:int|
        #[trigger] body_pipeline(a,b,body,adj,main,emitted,raw,special,layout)
        && 0<=j<layout.runs.len() && (#[trigger] layout.runs[j]).post==site
        && layout.runs[j].pre.code.len()<=pc<site.code.len()
}

pub(super) proof fn emitted_group_bounds(a:Gen,b:Gen,body:Block,adj:int,main:bool,emitted:Gen,site:Gen,pc:int)
    requires emitted_group(a,b,body,adj,main,emitted,site,pc),
    ensures emitted_body_words(a,b,body,adj,main,emitted), 0<=pc<site.code.len()<=emitted.code.len(),
{
    let (raw,special,l,j)=choose |raw:Gen,special:Seq<u32>,l:LayoutBlock,j:int|
        #[trigger] body_pipeline(a,b,body,adj,main,emitted,raw,special,l)
        && 0<=j<l.runs.len() && (#[trigger] l.runs[j]).post==site
        && l.runs[j].pre.code.len()<=pc<site.code.len();
    reveal(body_pipeline); reveal(body_layout); reveal(prefix);
    group_pool_prefix(body@,l.sites,l.runs,a,layout_image(l,a),j);
}

// A reached non-JMP did not come from a label patch. Recover its group
// word and constant prefix from the same function-body emission witness.
pub(super) proof fn emitted_group_word(a:Gen,b:Gen,body:Block,adj:int,main:bool,emitted:Gen,site:Gen,entry:int,pc:int)
    requires emitted_group(a,b,body,adj,main,emitted,site,entry),
        0<=pc<site.code.len() && pc<emitted.code.len(), tag(emitted.code[pc])!=56,
    ensures emitted_body_words(a,b,body,adj,main,emitted),
        prefix(site.constants,emitted.constants), site.code[pc]==emitted.code[pc],
{
    let (raw,special,layout,j)=choose |raw:Gen,special:Seq<u32>,layout:LayoutBlock,j:int|
        #[trigger] body_pipeline(a,b,body,adj,main,emitted,raw,special,layout)
        && 0<=j<layout.runs.len() && (#[trigger] layout.runs[j]).post==site
        && layout.runs[j].pre.code.len()<=entry<site.code.len();
    reveal(body_pipeline);
    reveal(body_layout);
    let unpatched=layout_image(layout,a);
    group_pool_prefix(body@,layout.sites,layout.runs,a,unpatched,j);
    goto_lowering::patch_keeps_non_jump(unpatched.code,emitted.code,layout.labels,pc);
    assert(site.code[pc]==unpatched.code[pc]);
}

pub(super) proof fn finalized_body_word(a:Gen,b:Gen,body:Block,adj:int,main:bool,emitted:Gen,pc:int)
    requires emitted_body_words(a,b,body,adj,main,emitted), 0<=pc<emitted.code.len(),
        tag(emitted.code[pc])!=56 && tag(emitted.code[pc])!=69 && tag(emitted.code[pc])!=70,
    ensures prefix(emitted.constants,b.constants), 0<=pc<b.code.len(), b.code[pc]==emitted.code[pc],
{
    let (raw,special,layout)=choose |raw:Gen,special:Seq<u32>,layout:LayoutBlock|
        #[trigger] body_pipeline(a,b,body,adj,main,emitted,raw,special,layout);
    reveal(body_pipeline);
    implicit_return_grows(emitted,raw,adj);
    reveal(grows); reveal(later);
    assert(raw.code[pc]==emitted.code[pc]);
    assert(special[pc]==raw.code[pc]);
    unchanged_non_jump(special,b.code,pc);
}

// Only JMP, TAILCALL and RETURN (including their short forms) can change.
pub(super) proof fn body_pool_word(a:Gen,b:Gen,body:Block,adj:int,main:bool,emitted:Gen,pc:int)
    requires emitted_body_words(a,b,body,adj,main,emitted), 0<=pc<emitted.code.len(),
        tag(b.code[pc])!=56, !(69<=tag(b.code[pc])<=72),
    ensures prefix(emitted.constants,b.constants), b.code[pc]==emitted.code[pc],
{
    let (raw,special,layout)=choose |raw:Gen,special:Seq<u32>,layout:LayoutBlock|
        #[trigger] body_pipeline(a,b,body,adj,main,emitted,raw,special,layout);
    reveal(body_pipeline);
    implicit_return_grows(emitted,raw,adj);
    reveal(grows); reveal(later);
    unchanged_non_jump(special,b.code,pc);
    assert(!is_jump(special,pc));
    assert(raw.code[pc]==special[pc]);
}

// Match the parser's statement position to its physical entry without
// asking the caller to identify the emitting group or a constant slot.
closed spec fn body_site(a:Gen,b:Gen,body:Block,adj:int,main:bool,i:int,pc:int) -> bool {
    exists |emitted:Gen,raw:Gen,special:Seq<u32>,layout:LayoutBlock|
        #[trigger] body_pipeline(a,b,body,adj,main,emitted,raw,special,layout)
        && 0<=i<layout.sites.len() && layout.sites[i].left==pc
}

#[verifier::spinoff_prover]
proof fn literal_group_at(a:Gen,b:Gen,body:Block,adj:int,main:bool,i:int,pc:int) -> (out:(Gen,Gen))
    requires body_site(a,b,body,adj,main,i,pc), 0<=i<body.len(), pool_consumers::literal_return(body@[i]),
    ensures emitted_group(a,b,body,adj,main,out.0,out.1,pc), emitted_body_words(a,b,body,adj,main,out.0),
        out.1.code.len()<=out.0.code.len(), pool_consumers::literal_site(pc,out.1,body@[i]->Return_0@[0]),
{
    let (emitted,raw,special,l)=choose |emitted:Gen,raw:Gen,special:Seq<u32>,l:LayoutBlock|
        #[trigger] body_pipeline(a,b,body,adj,main,emitted,raw,special,l)
        && 0<=i<l.sites.len() && l.sites[i].left==pc;
    reveal(body_pipeline); reveal(body_layout); reveal(prefix);
    let r=statement::statement_runs::literal_group(body@,l,a,i);
    (emitted,r.post)
}

#[verifier::spinoff_prover]
proof fn reached_literal_group_pool(p:Proto,a:Gen,b:Gen,body:Block,adj:int,main:bool,i:int,x:Ctx,c:Snapshot,d:Snapshot)
    requires pool_consumers::pool_image(p,b), reaches(x.l,p.code@,c,d), body_site(a,b,body,adj,main,i,d.3),
        0<=i<body.len(), pool_consumers::literal_return(body@[i]),
        eval(body@[i]->Return_0@[0],a.scope,x,store(a,x,d)).is_some(),
    ensures pool_consumers::pool_index(p.code@,d.3,pool_consumers::PoolUse::Load).is_some() ==>
        pool_consumers::pool_value(p,x.l,d.3,pool_consumers::PoolUse::Load)
            ==Some(eval(body@[i]->Return_0@[0],a.scope,x,store(a,x,d)).unwrap().0),
{
    hide(body_site); hide(body_pipeline); hide(body_layout); hide(emitted_group); hide(emitted_body_words);
    let pc=d.3;
    let usage=pool_consumers::PoolUse::Load;
    pool_consumers::pool_code(p,b);
    if pool_consumers::pool_index(p.code@,pc,usage).is_some() {
        let (emitted,site)=literal_group_at(a,b,body,adj,main,i,pc);
        let e=body@[i]->Return_0@[0];
        body_pool_word(a,b,body,adj,main,emitted,pc);
        emitted_group_word(a,b,body,adj,main,emitted,site,pc,pc);
        let k=pool_consumers::selected_source_constant(site,pc,usage,e);
        pool_consumers::final_group_selection(a,b,body,adj,main,emitted,site,pc,usage,k);
        pool_consumers::certify_source(b,pc,usage,e,k);
        pool_consumers::published_selected_source(p,b,x,pc,usage,e,a.scope,store(a,x,d));
    }
}

pub(super) proof fn body_frame(a:Gen,b:Gen,body:Block,adj:int,main:bool)
    requires function_body_words(a,b,body,adj,main),
    ensures sane(b),
{}

proof fn body_words(a:Gen,emitted:Gen,raw:Gen,b:Gen,body:Block,adj:int,main:bool,special:Seq<u32>,layout:LayoutBlock)
    requires entered(a,emitted), housed(a,emitted), body_layout(a,emitted,body,layout),
        pending_recorded(layout,Seq::empty()),
        runs(a,emitted,body_meaning(body,a.scope)),
        !declares_label(body@) ==> steps(a,emitted,upto(body@,a.scope,body@.len() as int)),
        implicit_return(emitted,raw,adj), main ==> emitted.exits.len()==0,
        special.len()==raw.code.len(),
        special==raw.code || (forall |i:int| 0<=i<raw.code.len() ==> rewritten(raw.code[i],#[trigger] special[i])),
        same_jump_exits(special,b.code), b==(Gen {code:b.code,..raw}),
    ensures function_body_words(a,b,body,adj,main), emitted_body_words(a,b,body,adj,main,emitted),
{
    reveal(body_pipeline);
    assert(layout.pending.is_empty()) by {
        assert forall |o:super::goto_lowering::SiteOrigin| !layout.pending.contains(o) by {
            if layout.pending.contains(o) { assert(super::goto_lowering::stack_holds(Seq::empty(),o)); }
        }
    }
    assert(body_pipeline(a,b,body,adj,main,emitted,raw,special,layout));
    entered_sane(a,emitted);
    implicit_return_grows(emitted,raw,adj);
    reveal(grows); reveal(later); reveal(sane);
    frame_pipeline::frame_finalizes(raw.code,special,b.code,raw.stack);
    reveal(function_body_words);
}

pub(crate) closed spec fn main_seed(a:Gen) -> bool {
    &&& sane(a) && a.code.len()==0 && a.top==0 && a.scope.fixed==0 && a.scope.flags==1 && a.exits.len()==0
    &&& a.scope.locals.len()==0 && a.captured.len()==1 && a.captured[0]@=="_ENV"@
}

pub(super) proof fn seeded_main(a:Gen)
    requires a.code.len()==0, a.top==0, a.scope.fixed==0, a.scope.flags==1, a.exits.len()==0,
        a.scope.locals.len()==0, a.captured.len()==1, a.captured[0]@=="_ENV"@,
        a.hashed, a.index.is_none(), a.constants.len()==0, a.stack==2, a.children.len()==0,
    ensures main_seed(a),
{
    reveal(main_seed);
    reveal(sane);
    reveal(visible);
    reveal(distinct);
}

pub(crate) closed spec fn main_words(a:Gen,b:Gen,body:Block) -> bool {
    exists |e:Gen| #[trigger] emits_vararg_prep(a,e) && function_body_words(e,b,body,1,true)
}

proof fn main_body_words(a:Gen,e:Gen,b:Gen,body:Block)
    requires emits_vararg_prep(a,e), function_body_words(e,b,body,1,true),
    ensures main_words(a,b,body),
{ reveal(main_words); }

pub(crate) closed spec fn published_main(proto:Proto, body:Block) -> bool {
    &&& proto.flags==1 && proto.num_params==0
    &&& proto.upvalues@.len()==1 && proto.upvalues@[0].in_stack
    &&& proto.upvalues@[0].index==0 && proto.upvalues@[0].kind==0
    &&& exists |a:Gen,b:Gen| #[trigger] main_words(a,b,body) && main_seed(a) && pool_consumers::pool_image(proto,b)
        && lowered_frame::published_frame(proto,b)
}

proof fn main_word_fields(a:Gen,b:Gen,body:Block)
    requires main_seed(a), main_words(a,b,body),
    ensures b.scope.flags==1, b.scope.fixed==0,
{
    reveal(main_seed);
    reveal(main_words);
    let e=choose |e:Gen| #[trigger] emits_vararg_prep(a,e) && function_body_words(e,b,body,1,true);
    vararg_prep_grows(a,e);
    reveal(function_body_words);
    let (emitted,raw,special,_)=choose |emitted:Gen,raw:Gen,special:Seq<u32>,layout:LayoutBlock|
        #[trigger] body_pipeline(e,b,body,1,true,emitted,raw,special,layout);
    reveal(body_pipeline);
    entered_sane(e,emitted);
    implicit_return_grows(emitted,raw,1);
    reveal(grows);
    reveal(later);
}

proof fn publish_main(a:Gen,b:Gen,p:Proto,out:Proto,body:Block)
    requires main_seed(a), main_words(a,b,body), sane(b), p.code@==b.code, p.constants@==b.constants,
        p.max_stack==b.stack, p.protos@==b.children,
        p.flags==b.scope.flags, p.num_params==b.scope.fixed, p.upvalues@.len()==1,
        p.upvalues@[0].in_stack, p.upvalues@[0].index==0, p.upvalues@[0].kind==0,
        same_executable(p,out),
    ensures published_main(out,body),
{
    main_word_fields(a,b,body);
    published_header(p,out);
    pool_consumers::publish_pool(p,out,b);
    lowered_frame::publish_frame(p,out,b);
    reveal(published_main);
}

// A return terminal is reached in the published executable. The
// fallthrough case then drains the same close window as block_run.
closed spec fn body_rejects(b:Gen,x:Ctx,c:Snapshot,out:Run) -> bool {
    out.is_some() && out.unwrap().0 is Raised && exists |d:Snapshot| #[trigger] reaches(x.l,b.code,c,d)
        && d.3 == -1 && d.1.len()>0 && d.1.last()==Entry::CloseError(out.unwrap().0->Raised_0)
        && heap(x.l,d)==store_heap(out.unwrap().1)
}

pub(super) closed spec fn body_returns(b:Gen,x:Ctx,c:Snapshot,entry:int,out:Run) -> bool {
    body_rejects(b,x,c,out) || out.is_some() && exists |d:Snapshot,vs:Seq<Value>,h:Heap|
        #[trigger] return_trace(x.l,b.code,c,d,vs,h) && match out.unwrap().0 {
            Outcome::Returned(values,regs) => vs==values && h==store_heap(Store {locals:regs,..out.unwrap().1}),
            o => d.3==b.code.len()-1 && vs.len()==0 && drain_scope(entry as usize,d.0.take(x.l.regs.len() as int),h,None)
                ==Some((if o is Raised {Some(o->Raised_0)} else {None},store_heap(out.unwrap().1))),
        }
}

proof fn published_schedule(x:Ctx,raw:Seq<u32>,special:Seq<u32>,finished:Seq<u32>,c:Snapshot)
    requires allocation_schedule(x,finished,c), raw.len()==special.len(),
        raw==special || forall |i:int| 0<=i<raw.len() ==> rewritten(raw[i],#[trigger] special[i]),
        same_jump_exits(special,finished),
    ensures allocation_schedule(x,raw,c),
{
    reveal(allocation_schedule);
    assert forall |d:Snapshot| #[trigger] reaches(x.l,raw,c,d) && x.l.regs.len()<=d.0.len()
        && 0<=d.3<raw.len() implies allocation_word(x,raw,d) by {
        if tag(raw[d.3])==79 || tag(raw[d.3])==19 {
            if raw!=special { rewritten_reaches(x.l,c,d,raw,special); }
            assert(raw[d.3]==special[d.3]);
            assert(!is_jump(special,d.3));
            threaded_reaches(x.l,special,finished,c,d);
            unchanged_non_jump(special,finished,d.3);
            same_jump_lengths(special,finished);
            assert(finished[d.3]==raw[d.3]);
            assert(allocation_word(x,finished,d));
            reveal(vm::valid);
        }
        reveal(allocation_word);
    }
}

proof fn raw_body_start(a:Gen,emitted:Gen,raw:Gen,b:Gen,x:Ctx,c:Snapshot,adj:int,special:Seq<u32>)
    requires entered(a,emitted), implicit_return(emitted,raw,adj), b==(Gen {code:b.code,..raw}),
        raw.code.len()==special.len(), raw.code==special || forall |i:int| 0<=i<raw.code.len() ==> rewritten(raw.code[i],#[trigger] special[i]),
        same_jump_exits(special,b.code),
        begins(a.code.len() as int,b,x,b.code,c),
        x.l.hidden || raw.scope.flags==2 ==> tag(raw.code[0])==83,
    ensures begins(a.code.len() as int,emitted,x,raw.code,c),
{
    implicit_return_grows(emitted,raw,adj);
    statement::begins_frame(a.code.len() as int,b,x,b.code,c);
    published_schedule(x,raw.code,special,b.code,c);
    assert(starts(a.code.len() as int,raw,x,raw.code,c)) by {
        reveal(serves);
        reveal(starts);
        assert(x.l.hidden || raw.scope.flags==2 ==> tag(raw.code[0])==83);
    }
    earlier(a.code.len() as int,emitted,raw,x,raw.code,c);
    statement::begins_recode(a.code.len() as int,b,emitted,x,c,b.code,raw.code);
}

proof fn publish_return(x:Ctx,raw:Seq<u32>,special:Seq<u32>,finished:Seq<u32>,c:Snapshot,d:Snapshot,
    values:Seq<Value>,h:Heap)
    requires x.l.regs.len()<=c.0.len(), return_trace(x.l,raw,c,d,values,h), raw.len()==special.len(),
        raw==special || forall |i:int| 0<=i<raw.len() ==> rewritten(raw[i],#[trigger] special[i]),
        same_jump_exits(special,finished),
    ensures return_trace(x.l,finished,c,d,values,h),
{
    if raw!=special {
        reveal(return_trace);
        let (first,top,n)=choose |first:Snapshot,top:Option<OpenTop>,n:nat|
            #![trigger open_run(x.l,first,raw,None,n),return_at(x.l,d,raw,top)]
            reaches(x.l,raw,c,first) && open_run(x.l,first,raw,None,n)==Some((d,top))
                && return_at(x.l,d,raw,top)==Some((values,h));
        rewritten_return(x.l,c,first,d,raw,special,n,top);
    }
    threaded_return(x.l,special,finished,c,d,values,h);
}

proof fn terminal_return(a:Gen,b:Gen,raw:Gen,adj:int,x:Ctx,c:Snapshot,d:Snapshot,t:Store)
    requires implicit_return(b,raw,adj), reaches(x.l,raw.code,c,d),
        d.3==b.code.len(), d.0.len()==c.0.len(), reflects(b,x,d,t),
        0<=a.top<=b.top<=x.l.regs.len()<=c.0.len(),
    ensures return_trace(x.l,raw.code,c,d,Seq::<Value>::empty(),store_heap(t)),
        d.0.take(x.l.regs.len() as int).take(t.locals.len() as int)==t.locals,
        t.locals.len()<=x.l.regs.len(),
{
    implicit_return_grows(b,raw,adj);
    assert(raw.code[d.3]==raw.code.last());
    reveal(return_at);
    assert(d.0.subrange(b.top,b.top) =~= Seq::<Value>::empty());
    reflected_heap(b,x,d,t);
    assert(return_at(x.l,d,raw.code,None)==Some((Seq::<Value>::empty(),store_heap(t))));
    assert(open_run(x.l,d,raw.code,None,0)==Some((d,None)));
    reveal(return_trace);
    reveal(store);
    assert(d.0.take(x.l.regs.len() as int).take(t.locals.len() as int) =~= t.locals);
}

// An initial goto to the final mark skips the intervening statements.
// It reaches the ordinary empty return after the production label patch.
#[verifier::spinoff_prover]
proof fn compiled_terminal_goto(a:Gen,b:Gen,body:Block,adj:int,main:bool,x:Ctx,c:Snapshot)
    requires function_body_words(a,b,body,adj,main), terminal_entry_goto(body),
        begins(a.code.len() as int,b,x,b.code,c), 0<=a.top<=255,
        !close_pending(store(a,x,c).log,a.top), super::super::super::capture::open_below(c.1,a.top),
    ensures body_returns(b,x,c,a.top,block_run(body,a.scope,x,store(a,x,c))),
{
    reveal(function_body_words);
    let (mid,raw,special,l)=choose |mid:Gen,raw:Gen,special:Seq<u32>,l:LayoutBlock|
        #[trigger] body_pipeline(a,b,body,adj,main,mid,raw,special,l);
    reveal(body_pipeline);
    reveal(body_layout);
    implicit_return_grows(mid,raw,adj);
    reveal(grows);
    reveal(later);
    statement::begins_frame(a.code.len() as int,b,x,b.code,c);
    reveal(starts);
    reveal(wired);
    reveal(serves);
    statement::housed_top(a,mid,x.l.regs.len() as int);
    let s=store(a,x,c);
    reveal(store);
    terminal_goto_block(body,a.scope,x,s);
    let last=(body.len()-1) as int;
    let p=l.sites[0];
    assert(p.jump_words.is_some());
    statement::statement_runs::first_goto_group(body@,l,a);
    let origin=p.jump.unwrap();
    let target=goto_lowering::laid_goto_target(body,l,a,false,0,last,mid.code,raw.code);
    assert(statement::label_frontier(body@,last,false)==0);
    goto_lowering::no_declared_slots(body@);
    assert(origin.level==a.top && p.left==c.3 && origin.pc==c.3);
    goto_lowering::jump_at(x.l,raw.code,c,target);
    let d=(c.0,c.1,c.2,target);
    let t=store(mid,x,d);
    assert(t.locals.len()==mid.top && t.locals.take(a.top) =~= s.locals);
    assert(reflects(a,x,c,s) && reflects(mid,x,d,t));
    reflected_heap(a,x,c,s);
    reflected_heap(mid,x,d,t);
    assert(heap(x.l,c)==heap(x.l,d));
    assert(store_heap(t)==store_heap(s));
    terminal_return(a,mid,raw,adj,x,c,d,t);
    publish_return(x,raw.code,special,b.code,c,d,Seq::empty(),store_heap(s));
    same_jump_lengths(special,b.code);
    assert(d.3==b.code.len()-1);
    let regs=d.0.take(x.l.regs.len() as int);
    assert(regs.take(a.top) =~= s.locals);
    leave_store_quiet_cut(s,a.top);
    drain_prefix(a.top as usize,regs,s.locals,store_heap(s),None,(None,store_heap(s)));
    reveal(body_returns);
}

pub(super) open spec fn body_supported(body:Block,g:Scope,x:Ctx,s:Store) -> bool {
    terminal_entry_goto(body) || linear_block_run(body,g,x,s).is_some()
}

// The same certificate is used for a child or the main chunk. The
// return terminal and a reached rejecting close are distinct exits.
pub(super) proof fn compiled_block_returns(a:Gen,b:Gen,body:Block,adj:int,main:bool,x:Ctx,c:Snapshot)
    requires function_body_words(a,b,body,adj,main),
        begins(a.code.len() as int,b,x,b.code,c),
        0<=a.top<=255, a.exits==b.exits,
        x.l.hidden || a.scope.flags==2 ==> a.code.len()>0 && tag(a.code[0])==83,
        !close_pending(store(a,x,c).log,a.top), super::super::super::capture::open_below(c.1,a.top),
        body_supported(body,a.scope,x,store(a,x,c)),
    ensures body_returns(b,x,c,a.top,block_run(body,a.scope,x,store(a,x,c))),
{
    if terminal_entry_goto(body) {
        compiled_terminal_goto(a,b,body,adj,main,x,c);
        return;
    }
    reveal(function_body_words);
    let (mid,raw,special,layout)=choose |mid:Gen,raw:Gen,special:Seq<u32>,layout:LayoutBlock|
        #[trigger] body_pipeline(a,b,body,adj,main,mid,raw,special,layout);
    reveal(body_pipeline);
    entered_sane(a,mid);
    implicit_return_grows(mid,raw,adj);
    assert(a.exits==mid.exits) by { reveal(grows); reveal(later); }
    let s=store(a,x,c);
    statement::begins_frame(a.code.len() as int,b,x,b.code,c);
    assert(s.locals.len()==a.top && x.l.regs.len()<=c.0.len() && mid.top<=x.l.regs.len()) by {
        reveal(starts); reveal(serves); reveal(store); reveal(grows); reveal(later);
        statement::housed_top(a,mid,x.l.regs.len() as int);
    }
    function_block_view(body,a.scope,x,s);
    linear_function_cannot_goto(body,layout,a.scope,x,s);
    if x.l.hidden || raw.scope.flags==2 {
        reveal(grows);
        reveal(later);
        assert(raw.scope.flags==a.scope.flags);
        assert(mid.code[0]==a.code[0] && raw.code[0]==mid.code[0]) by { reveal(prefix); }
    }
    raw_body_start(a,mid,raw,b,x,c,adj,special);
    let d=function_statement_exit(a,mid,body,x,raw.code,c);
    let (_,o,t)=stmt_run(body@,a.scope,x,s).unwrap();
    if let Outcome::Returned(values,regs)=o {
        publish_return(x,raw.code,special,b.code,c,d,values,store_heap(Store {locals:regs,..t}));
        reveal(body_returns);
    } else if let Outcome::Raised(error)=o {
        if raw.code!=special { rewritten_reaches(x.l,c,d,raw.code,special); }
        threaded_rejection(x.l,special,b.code,c,d);
        reveal(body_returns);
        reveal(body_rejects);
        assert(heap(x.l,d)==store_heap(clip(t,a.top))) by { reveal(store); reveal(heap); }
    } else {
        ended_at(mid,x,raw.code,c,d,t);
        terminal_return(a,mid,raw,adj,x,c,d,t);
        assert(d.3==b.code.len()-1) by {
            implicit_return_grows(mid,raw,adj);
            same_jump_lengths(special,b.code);
        }
        publish_return(x,raw.code,special,b.code,c,d,Seq::empty(),store_heap(t));
        let base=a.top as usize;
        let h=store_heap(t);
        let reply=drain_scope(base,t.locals,h,None).unwrap();
        drain_prefix(base,d.0.take(x.l.regs.len() as int),t.locals,h,None,reply);
        leave_store_heap(base,t,reply);
        reveal(body_returns);
    }
}

// No successful linear execution or source trace is an input for this fragment.
pub(super) proof fn compiled_flat_returns(a:Gen,b:Gen,body:Block,adj:int,main:bool,x:Ctx,c:Snapshot)
    requires function_body_words(a,b,body,adj,main), statement::flat_returns::flat_body(body),
        begins(a.code.len() as int,b,x,b.code,c),
        0<=a.top<=255, a.exits==b.exits,
        x.l.hidden || a.scope.flags==2 ==> a.code.len()>0 && tag(a.code[0])==83,
        !close_pending(store(a,x,c).log,a.top), super::super::super::capture::open_below(c.1,a.top),
        block_run(body,a.scope,x,store(a,x,c)).is_some(),
    ensures body_returns(b,x,c,a.top,block_run(body,a.scope,x,store(a,x,c))),
{
    statement::flat_returns::flat_ordinary_linear(body,a.scope,x,store(a,x,c));
    compiled_block_returns(a,b,body,adj,main,x,c);
}

// Non-label control flow with flat branch and loop bodies. The ordinary
// result survives both return specialization and source-generated jumps.
pub(super) proof fn compiled_if_while_returns(a:Gen,b:Gen,body:Block,adj:int,main:bool,x:Ctx,c:Snapshot)
    requires function_body_words(a,b,body,adj,main), statement::flat_returns::structured_body(body),
        begins(a.code.len() as int,b,x,b.code,c),
        0<=a.top<=255, a.exits==b.exits,
        x.l.hidden || a.scope.flags==2 ==> a.code.len()>0 && tag(a.code[0])==83,
        !close_pending(store(a,x,c).log,a.top), super::super::super::capture::open_below(c.1,a.top),
        block_run(body,a.scope,x,store(a,x,c)).is_some(),
    ensures body_returns(b,x,c,a.top,block_run(body,a.scope,x,store(a,x,c))),
{
    statement::flat_returns::structured_ordinary_linear(body,a.scope,x,store(a,x,c));
    compiled_block_returns(a,b,body,adj,main,x,c);
}

proof fn main_entry_words(a:Gen,b:Gen,body:Block) -> (e:Gen)
    requires main_seed(a), main_words(a,b,body),
    ensures function_body_words(e,b,body,1,true),
        e.code==seq![b.code[0]], word(b.code[0],83,0,0,0,false),
        e.scope==a.scope, e.top==a.top, e.exits==b.exits,
{
    reveal(main_seed);
    reveal(main_words);
    let e=choose |e:Gen| #[trigger] emits_vararg_prep(a,e) && function_body_words(e,b,body,1,true);
    vararg_prep_grows(a,e);
    reveal(function_body_words);
    let (mid,raw,special,_)=choose |mid:Gen,raw:Gen,special:Seq<u32>,layout:LayoutBlock|
        #[trigger] body_pipeline(e,b,body,1,true,mid,raw,special,layout);
    reveal(body_pipeline);
    entered_sane(e,mid);
    implicit_return_grows(mid,raw,1);
    reveal(grows);
    reveal(later);
    reveal(prefix);
    assert(e.code =~= seq![e.code.last()]);
    assert(raw.code[0]==e.code[0]);
    if special!=raw.code { assert(rewritten(raw.code[0],special[0])); }
    assert(!is_jump(special,0));
    unchanged_non_jump(special,b.code,0);
    assert(e.exits =~= mid.exits);
    e
}

proof fn prepend_body_returns(b:Gen,x:Ctx,start:Snapshot,entry:Snapshot,base:int,out:Run)
    requires reaches(x.l,b.code,start,entry), body_returns(b,x,entry,base,out),
    ensures body_returns(b,x,start,base,out),
{
    reveal(body_returns);
    if body_rejects(b,x,entry,out) {
        reveal(body_rejects);
        let d=choose |d:Snapshot| #[trigger] reaches(x.l,b.code,entry,d)
            && d.3 == -1 && d.1.len()>0 && d.1.last()==Entry::CloseError(out.unwrap().0->Raised_0)
            && heap(x.l,d)==store_heap(out.unwrap().1);
        join(x.l,b.code,start,entry,d);
        return;
    }
    let (d,vs,h)=choose |d:Snapshot,vs:Seq<Value>,h:Heap|
        #[trigger] return_trace(x.l,b.code,entry,d,vs,h) && match out.unwrap().0 {
            Outcome::Returned(values,regs) => vs==values && h==store_heap(Store {locals:regs,..out.unwrap().1}),
            o => d.3==b.code.len()-1 && vs.len()==0 && drain_scope(base as usize,d.0.take(x.l.regs.len() as int),h,None)
                ==Some((if o is Raised {Some(o->Raised_0)} else {None},store_heap(out.unwrap().1))),
        };
    return_prepend(x.l,b.code,start,entry,d,vs,h);
}

// Interpret the published main certificate at a hidden-argument frame.
proof fn published_main_returns(p:Proto,a:Gen,b:Gen,body:Block,x:Ctx,c:Snapshot,env:Value,args:Seq<Value>)
    requires published_main(p,body), main_seed(a), main_words(a,b,body), p.code@==b.code,
        begins(0,b,x,b.code,c),
        x.l.hidden, x.l.fixed==0, x.l.args@==args, args.len()<=i64::MAX,
        0<x.l.regs.len()<c.0.len(), x.l.up@==seq![x.l.regs.len()], c.0[x.l.regs.len() as int]==env,
        !close_pending(c.1,0), super::super::super::capture::open_below(c.1,0),
        body_supported(body,a.scope,x,store(a,x,c)),
    ensures body_returns(b,x,c,0,block_run(body,a.scope,x,store(a,x,c))),
{
    let e=main_entry_words(a,b,body);
    let d:Snapshot=(c.0,c.1,c.2,1);
    statement::begins_frame(0,b,x,b.code,c);
    assert(c.3==0) by { reveal(starts); }
    super::super::variadic::prep_keeps_cells(&x.l,c.0,c.1,b.code[0]);
    assert(vm::valid(&x.l,c.0,c.1,c.2,0,b.code)) by { reveal(vm::valid); }
    once(x.l,b.code,c);
    assert(vm::transition(&x.l,c.0,c.1,c.2,0,b.code)==d);
    statement::begins_pc(b,x,b.code,c,d);
    reveal(main_seed);
    assert(store(e,x,d)==store(a,x,c));
    compiled_block_returns(e,b,body,1,true,x,d);
    prepend_body_returns(b,x,c,d,0,block_run(body,a.scope,x,store(a,x,c)));
}

closed spec fn main_frame(b:Gen,x:Ctx,c:Snapshot,env:Value,args:Seq<Value>) -> bool {
    begins(0,b,x,b.code,c) && x.l.hidden && x.l.fixed==0 && x.l.args@==args && args.len()<=i64::MAX
        && 0<x.l.regs.len()<c.0.len() && x.l.up@==seq![x.l.regs.len()] && c.0[x.l.regs.len() as int]==env
        && !close_pending(c.1,0) && super::super::super::capture::open_below(c.1,0)
}

// VARARGPREP reaches the singleton source expression. Selection at that
// PC comes only from the production publication postcondition.
proof fn reached_singleton_return_pool(p:Proto,body:Block,a:Gen,b:Gen,x:Ctx,c:Snapshot,env:Value,args:Seq<Value>)
    requires main_refines(p,body), pool_consumers::literal_return_body(body),
        pool_consumers::published_literal(p,body@[0]->Return_0@[0]),
        main_seed(a), main_words(a,b,body), p.code@==b.code, main_frame(b,x,c,env,args),
        body_supported(body,a.scope,x,store(a,x,c)),
        eval(body@[0]->Return_0@[0],a.scope,x,store(a,x,c)).is_some(),
    ensures reaches(x.l,p.code@,c,(c.0,c.1,c.2,1)),
        pool_consumers::pool_index(p.code@,1,pool_consumers::PoolUse::Load).is_some() ==>
            pool_consumers::pool_value(p,x.l,1,pool_consumers::PoolUse::Load)
                ==Some(eval(body@[0]->Return_0@[0],a.scope,x,store(a,x,c)).unwrap().0),
        body_returns(b,x,c,0,block_run(body,a.scope,x,store(a,x,c))),
{
    reveal(main_refines); reveal(main_frame);
    main_entry_words(a,b,body);
    statement::begins_frame(0,b,x,b.code,c);
    assert(c.3==0) by { reveal(starts); }
    super::super::variadic::prep_keeps_cells(&x.l,c.0,c.1,b.code[0]);
    assert(vm::valid(&x.l,c.0,c.1,c.2,0,b.code)) by { reveal(vm::valid); }
    once(x.l,b.code,c);
    pool_consumers::singleton_return_pool(p,body@[0]->Return_0@[0],a.scope,x,store(a,x,c));
    published_main_returns(p,a,b,body,x,c,env,args);
}

// This is the postcondition of the shared production main emitter,
// not a premise to be supplied about the already lowered body.
pub(crate) closed spec fn main_refines(p:Proto,body:Block) -> bool {
    &&& published_main(p,body)
    &&& forall |a:Gen,b:Gen,x:Ctx,c:Snapshot,env:Value,args:Seq<Value>|
        #![trigger main_words(a,b,body), main_frame(b,x,c,env,args)] {
        main_seed(a) && main_words(a,b,body) && p.code@==b.code && main_frame(b,x,c,env,args)
            && body_supported(body,a.scope,x,store(a,x,c))
            ==> body_returns(b,x,c,0,block_run(body,a.scope,x,store(a,x,c)))
    }
}

proof fn main_refinement(p:Proto,body:Block)
    requires published_main(p,body),
    ensures main_refines(p,body),
{
    reveal(main_refines);
    assert forall |a:Gen,b:Gen,x:Ctx,c:Snapshot,env:Value,args:Seq<Value>|
        #![trigger main_words(a,b,body),main_frame(b,x,c,env,args)] {
            main_seed(a) && main_words(a,b,body) && p.code@==b.code && main_frame(b,x,c,env,args)
            && body_supported(body,a.scope,x,store(a,x,c))
        } implies body_returns(b,x,c,0,block_run(body,a.scope,x,store(a,x,c))) by {
        reveal(main_frame);
        published_main_returns(p,a,b,body,x,c,env,args);
    }
}

pub(crate) closed spec fn body_adjustment(g:Gen) -> int {
    if g.scope.flags==1 { g.scope.fixed+1 } else { 0 }
}

closed spec fn empty_fallthrough(a:Gen,b:Gen,x:Ctx,c:Snapshot,s:Store) -> bool {
    exists |d:Snapshot,h:Heap| #[trigger] return_trace(x.l,b.code,c,d,Seq::<Value>::empty(),h)
        && d.3==b.code.len()-1
        && drain_scope(a.top as usize,d.0.take(x.l.regs.len() as int),h,None)==Some((None,store_heap(s)))
}

pub(crate) closed spec fn child_fallthrough(a:Gen,b:Gen,body:Block) -> bool {
    &&& function_body_words(a,b,body,body_adjustment(a),false)
    &&& forall |x:Ctx,c:Snapshot| #[trigger] begins(a.code.len() as int,b,x,b.code,c) && a.exits==b.exits
        && 0<=a.top<=255 && (!x.l.hidden && a.scope.flags!=2 || a.code.len()>0 && tag(a.code[0])==83)
        && !close_pending(store(a,x,c).log,a.top) && super::super::super::capture::open_below(c.1,a.top)
        && body_supported(body,a.scope,x,store(a,x,c))
        && block_run(body,a.scope,x,store(a,x,c)).unwrap().0 is Normal ==>
        empty_fallthrough(a,b,x,c,block_run(body,a.scope,x,store(a,x,c)).unwrap().1)
}

pub(super) proof fn child_word_body(a:Gen,b:Gen,body:Block)
    requires child_fallthrough(a,b,body),
    ensures function_body_words(a,b,body,body_adjustment(a),false),
{ reveal(child_fallthrough); }

proof fn body_empty_result(a:Gen,b:Gen,x:Ctx,c:Snapshot,s:Store)
    requires body_returns(b,x,c,a.top,Some((Outcome::Normal,s))),
    ensures empty_fallthrough(a,b,x,c,s),
{
    reveal(body_returns);
    reveal(body_rejects);
    let (d,vs,h)=choose |d:Snapshot,vs:Seq<Value>,h:Heap|
        #[trigger] return_trace(x.l,b.code,c,d,vs,h) && d.3==b.code.len()-1 && vs.len()==0
        && drain_scope(a.top as usize,d.0.take(x.l.regs.len() as int),h,None)==Some((None,store_heap(s)));
    assert(vs =~= Seq::<Value>::empty());
    reveal(empty_fallthrough);
}

proof fn child_return_rule(a:Gen,b:Gen,body:Block,adj:int)
    requires function_body_words(a,b,body,adj,false), adj==body_adjustment(a),
    ensures child_fallthrough(a,b,body),
{
    reveal(child_fallthrough);
    assert forall |x:Ctx,c:Snapshot| #[trigger] begins(a.code.len() as int,b,x,b.code,c) && a.exits==b.exits
        && 0<=a.top<=255 && (!x.l.hidden && a.scope.flags!=2 || a.code.len()>0 && tag(a.code[0])==83)
        && !close_pending(store(a,x,c).log,a.top) && super::super::super::capture::open_below(c.1,a.top)
        && body_supported(body,a.scope,x,store(a,x,c))
        && block_run(body,a.scope,x,store(a,x,c)).unwrap().0 is Normal implies
        empty_fallthrough(a,b,x,c,block_run(body,a.scope,x,store(a,x,c)).unwrap().1) by {
        compiled_block_returns(a,b,body,adj,false,x,c);
        body_empty_result(a,b,x,c,block_run(body,a.scope,x,store(a,x,c)).unwrap().1);
    }
}

proof fn published_return_allocations(a:Gen,b:Gen,body:Block,es:Vec<Expr>,x:Ctx,c:Snapshot)
    requires function_body_words(a,b,body,body_adjustment(a),false),
        begins(a.code.len() as int,b,x,b.code,c), 0<=a.top<=255, a.exits==b.exits,
        x.l.hidden || a.scope.flags==2 ==> a.code.len()>0 && tag(a.code[0])==83,
        body@==seq![Stmt::Return(es)], es@.len()==2,
        es@[0] is Table, es@[0]->Table_0@==seq![(None,Expr::Int(1))], es@[1] is Function,
        c.2+1<usize::MAX, c.1.len()<usize::MAX, !close_pending(c.1,a.top),
        super::super::super::capture::open_below(c.1,a.top),
        child_prototype::make_source_closure(x,statement::table_before_return(store(a,x,c))).is_some(),
    ensures exists |d:Snapshot,h:Heap,vs:Seq<Value>| #[trigger] return_trace(x.l,b.code,c,d,vs,h)
        && vs==seq![Value::Table(c.2),Value::Closure((c.2+1) as usize,child_prototype::child_index(x,(c.2+1) as usize))],
{
    statement::begins_frame(a.code.len() as int,b,x,b.code,c);
    let s=store(a,x,c);
    assert(s.locals.len()==a.top && s.id==c.2 && s.log==c.1) by { reveal(store); reveal(starts); reveal(wired); }
    statement::return_allocations(body,es,a.scope,x,s);
    compiled_block_returns(a,b,body,body_adjustment(a),false,x,c);
    reveal(body_returns);
    reveal(body_rejects);
}

proof fn published_child_empty(a:Gen,b:Gen,raw:Proto,p:Proto,body:Block,x:Ctx,c:Snapshot)
    requires child_fallthrough(a,b,body), raw.code@==b.code, same_executable(raw,p),
        begins(a.code.len() as int,b,x,p.code@,c), a.exits==b.exits, 0<=a.top<=255,
        !x.l.hidden && a.scope.flags!=2 || a.code.len()>0 && tag(a.code[0])==83,
        !close_pending(store(a,x,c).log,a.top), super::super::super::capture::open_below(c.1,a.top), body_supported(body,a.scope,x,store(a,x,c)),
        block_run(body,a.scope,x,store(a,x,c)).unwrap().0 is Normal,
    ensures empty_fallthrough(a,Gen {code:p.code@,..b},x,c,block_run(body,a.scope,x,store(a,x,c)).unwrap().1),
{
    published_header(raw,p);
    reveal(child_fallthrough);
}

} // verus!
