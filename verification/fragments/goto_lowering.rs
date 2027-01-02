//! One label's patched sites, and goto's scope-exit instruction order.
use super::*;
use vstd::std_specs::cmp::PartialEqSpec;
use vstd::std_specs::hash::{group_hash_axioms,hash_set_inv};
use super::statement::{Outcome, Step, label_fallthrough, label_frontier, label_index, leave_jump, stmt_run};
use super::statement::source_layout::{LayoutBlock,ScopeId,bound_goto,label_resume_pc,layout_at,layout_block,layout_lookup,layout_map,layout_mark,scope_path,scope_path_with,source_at,source_at_root};

#[path = "../../src/kernels/goto_lowering.rs"]
pub(super) mod kernels;

verus! {

// Ghost provenance, erased from the emitter. Depth counts the declaring
// scopes active at the jump; scope names the innermost one owning this site.
pub(crate) struct SiteOrigin {
    pub name: Seq<char>,
    pub pc: usize,
    pub top: usize,
    pub depth: usize,
    pub scope: usize,
    pub level: usize,
}

// The site, parked machine frame and cells belong to the original goto.
// `visible` changes as enclosing source blocks return; CLOSE is deferred
// to the single word at the jump site, never a block's fallthrough word.
struct PendingGoto<R> {
    site:SiteOrigin,
    frame:Snapshot,
    cells:R,
    live:Store,
    visible:int,
    scopes:Seq<ScopeEntry>,
}

pub(crate) struct ScopeEntry {
    pub body:Block,
    pub pc:int,
    pub scope:Scope,
    pub repeat:bool,
    pub store:Store,
    pub regs:Seq<usize>,
    pub cells:Seq<int>,
}

// A left scope keeps its entry's names, slots and cell IDs. The values
// at the exit come from the jumping store, not from this saved entry.
pub(super) open spec fn scope_entry(a:Gen,body:Block,x:Ctx,c:Snapshot) -> ScopeEntry {
    ScopeEntry {body,pc:a.code.len() as int,scope:a.scope,repeat:false,store:store(a,x,c),
        regs:x.l.regs@.take(a.top),cells:Seq::new(a.top as nat,|i:int| x.l.regs@[i] as int)}
}

pub(super) open spec fn scope_entry_domain(e:ScopeEntry,x:Ctx) -> bool {
    &&& e.store.locals.len()<=x.l.regs.len()
    &&& e.regs==x.l.regs@.take(e.store.locals.len() as int) && e.cells.len()==e.regs.len()
    &&& forall |i:int| 0<=i<e.scope.locals.len() ==> (#[trigger] e.scope.locals[i]).1<e.regs.len()
}

spec fn recorded_escape(e:ScopeEntry,x:Ctx,name:Seq<char>,live:Store) -> bool {
    use super::statement::{block_steps,clip};
    let n=e.store.locals.len() as int;
    if e.repeat {
        !close_pending(e.store.log,n) && exists |last:Scope,post:Store|
            #[trigger] block_steps(e.body,e.scope,x,e.store,true)==Some((last,Outcome::Goto(name,live),post))
            && clip(post,n)==clip(live,n)
    } else {
        super::statement::block_run(e.body,e.scope,x,e.store)==Some((Outcome::Goto(name,live),clip(live,n)))
    }
}

proof fn recorded_escape_name(e:ScopeEntry,x:Ctx,name:Seq<char>,live:Store)
    requires recorded_escape(e,x,name,live),
    ensures label_index(e.body@,name).is_none(),
{
    use super::statement::{block_steps,clip,escaped_block_name,escaping_head};
    let n=e.store.locals.len() as int;
    if e.repeat {
        let (last,post)=choose |last:Scope,post:Store|
            #[trigger] block_steps(e.body,e.scope,x,e.store,true)==Some((last,Outcome::Goto(name,live),post))
            && clip(post,n)==clip(live,n);
        escaping_head(e.body,e.scope,x,e.store,true,last,name,live,post);
    } else { escaped_block_name(e.body,e.scope,x,e.store,name,live,clip(live,n)); }
}

spec fn pending_frame<R:crate::aliasing::Detach>(p:PendingGoto<R>,x:Ctx) -> bool {
    &&& p.site.level<=p.site.top && p.site.scope<p.site.depth
    &&& 0<=p.visible<=p.site.top<=x.l.regs.len()<=p.frame.0.len()
    &&& p.live.locals.len()==p.site.top && p.live.locals==p.frame.0.take(p.site.top as int)
    &&& store_heap(p.live)==heap(x.l,p.frame) && p.cells.ids().len()==x.l.regs.len()
    &&& forall |i:int| 0<=i<p.scopes.len() ==> ({let e=#[trigger] p.scopes[i];
        scope_entry_domain(e,x) && e.cells==p.cells.ids().take(e.store.locals.len() as int)
            && recorded_escape(e,x,p.site.name,p.live)
    })
    &&& p.scopes.len()>0 ==> p.visible==p.scopes[0].store.locals.len()
    &&& p.frame.3==if p.site.level<p.site.top {p.site.pc as int-1} else {p.site.pc as int}
}

struct GotoBoundary {
    entry:ScopeEntry,
    last:Scope,
    post:Store,
}

spec fn escapes_pending<R:crate::aliasing::Detach>(p:PendingGoto<R>,b:GotoBoundary,x:Ctx) -> bool {
    let e=b.entry;
    &&& !e.repeat && e.body.len()>0 && !close_pending(e.store.log,e.store.locals.len() as int)
    &&& scope_entry_domain(e,x) && e.store.locals.len()<=p.visible
    &&& e.cells==p.cells.ids().take(e.store.locals.len() as int)
    &&& super::statement::block_steps(e.body,e.scope,x,e.store,false)==Some((b.last,Outcome::Goto(p.site.name,p.live),b.post))
    &&& super::statement::clip(b.post,e.store.locals.len() as int)==super::statement::clip(p.live,e.store.locals.len() as int)
}

spec fn push_scope<R>(p:PendingGoto<R>,e:ScopeEntry) -> PendingGoto<R> {
    PendingGoto {visible:e.store.locals.len() as int, scopes:seq![e]+p.scopes,..p}
}

spec fn through_boundary<R>(p:PendingGoto<R>,b:GotoBoundary) -> PendingGoto<R> {
    push_scope(p,b.entry)
}

proof fn record_pending_scope<R:crate::aliasing::Detach>(p:PendingGoto<R>,e:ScopeEntry,x:Ctx)
    requires pending_frame(p,x), scope_entry_domain(e,x), e.store.locals.len()<=p.visible,
        e.cells==p.cells.ids().take(e.store.locals.len() as int), recorded_escape(e,x,p.site.name,p.live),
    ensures pending_frame(push_scope(p,e),x),
{
    let next=push_scope(p,e);
    assert forall |i:int| 0<=i<next.scopes.len() implies ({let u=#[trigger] next.scopes[i];
        scope_entry_domain(u,x) && u.cells==p.cells.ids().take(u.store.locals.len() as int)
            && recorded_escape(u,x,p.site.name,p.live)
    }) by { if i>0 { assert(next.scopes[i]==p.scopes[i-1]); } else { assert(next.scopes[i]==e); } }
}

#[verifier::spinoff_prover]
proof fn record_emitted_scope<R:crate::aliasing::Detach>(p:PendingGoto<R>,body:Block,l:LayoutBlock,
    x:Ctx,code:Seq<u32>,c:Snapshot,entry_cells:R,t:Store,to:int) -> (q:PendingGoto<R>)
    requires pending_frame(p,x), layout_block(body,l), l.closed.is_some(),
        ({let a=l.image.unwrap().entry; let b=l.closed.unwrap();
            &&& super::statement::halts(a,b,x,code,c,to)
            &&& super::statement::arrived(a,b,x,code,c,p.frame,Outcome::Goto(p.site.name,p.live),t,to)
            &&& super::statement::linear_block_run(body,a.scope,x,store(a,x,c))==Some((Outcome::Goto(p.site.name,p.live),t))
            &&& recorded_escape(scope_entry(a,body,x,c),x,p.site.name,p.live)
            &&& a.top<=p.visible && a.top<=entry_cells.ids().len()
            &&& entry_cells.ids().take(a.top)==p.cells.ids().take(a.top)
        }),
    ensures ({let a=l.image.unwrap().entry;
        let e=ScopeEntry {cells:entry_cells.ids().take(a.top),..scope_entry(a,body,x,c)};
        q==push_scope(p,e) && pending_frame(q,x) && t==super::statement::clip(p.live,q.visible)
    }),
{
    hide(layout_block);
    let e=super::statement::emitted_scope_departure(body,l,x,code,c,to,p.site.name,p.live,t);
    let record=ScopeEntry {cells:entry_cells.ids().take(l.image.unwrap().entry.top),..e};
    record_pending_scope(p,record,x);
    push_scope(p,record)
}

#[verifier::spinoff_prover]
proof fn indexed_do_record<R:crate::aliasing::Detach>(ast:Block,l:LayoutBlock,i:int,x:Ctx,code:Seq<u32>,c:Snapshot,
    to:int,g:Scope,s:Store,h:Scope,name:Seq<char>,live:Store,t:Store,entry_cells:R,jump_cells:R)
    -> (out:(PendingGoto<R>,Seq<int>,ScopeInputs<R>))
    requires layout_block(ast,l), 0<=i<ast.len(), ast@[i] is Do,
        super::statement::statement_runs::related_group_entry(ast,l,i,x,code,c,to,g,s),
        super::statement::statement_runs::span(ast@,i,l.runs[super::statement::statement_runs::group_index(l.runs,i)].to,g)(x,s)
            ==Some((h,Outcome::Goto(name,live),t)),
        s.locals.len()<=entry_cells.ids().len(), jump_cells.ids().len()==x.l.regs.len(),
        entry_cells.ids().take(s.locals.len() as int)==jump_cells.ids().take(s.locals.len() as int),
    ensures ({let (p,path,input)=out;
        &&& pending_frame(p,x) && reaches(x.l,code,c,p.frame) && p.site.name==name && p.live==live
        &&& p.scopes.len()==1 && p.scopes[0].body==ast@[i]->Do_0 && p.scopes[0].store==s
        &&& p.scopes[0].cells==entry_cells.ids().take(s.locals.len() as int)
        &&& layout_at(l,path).is_some() && layout_at(l,path).unwrap().jump==Some(p.site)
        &&& path.len()==3 ==> p.scopes==scope_records(ast,l,path,x,input)
    }),
{
    use super::statement::source_layout::{do_layout,scope_path_root,scope_path_step,selected_layout_child};
    hide(layout_block);
    let (e,d,site,path)=super::statement::statement_runs::indexed_do_entry(ast,l,i,x,code,c,to,g,s,h,name,live,t);
    let p=PendingGoto {site,frame:d,cells:jump_cells,live,visible:site.top as int,scopes:Seq::empty()};
    let record=ScopeEntry {cells:entry_cells.ids().take(s.locals.len() as int),..e};
    let input=|id:ScopeId| EnteredScope {frame:c,cells:entry_cells};
    if path.len()==3 {
        selected_layout_child(ast,l,path);
        do_layout(ast,l,i);
        assert(path[1]==0);
        let child=ast@[i]->Do_0;
        let image=l.sites[i].blocks[0];
        let id=ScopeId {body:child,pc:image.left};
        let make=|id:ScopeId,image:LayoutBlock| entered_record(id,image,x,input);
        stay(x.l,code,c);
        assert(e.pc==id.pc && image.image.unwrap().entry.top==s.locals.len() && !image.image.unwrap().repeat);
        assert(entered_record(id,image,x,input)==record);
        assert(observed_scope(p,id,image,x,code,input));
        scope_path_root(child,image,path.skip(2),make);
        assert(path.skip(2).len()==1 && observed_route(p,child,image,path.skip(2),x,code,c,input));
        assert(observed_route(p,ast,l,path,x,code,c,input));
        let q=record_selected_scope(p,ast,l,path,x,code,c,input);
        scope_path_step(ast,l,path,make);
        assert(q.scopes =~= seq![record]);
        (q,path,input)
    } else {
        record_pending_scope(p,record,x);
        (push_scope(p,record),path,input)
    }
}

struct EnteredScope<R> { frame:Snapshot, cells:R }

type ScopeInputs<R> = spec_fn(ScopeId) -> EnteredScope<R>;

spec fn entered_record<R:crate::aliasing::Detach>(id:ScopeId,l:LayoutBlock,x:Ctx,input:ScopeInputs<R>) -> ScopeEntry {
    let a=l.image.unwrap().entry;
    let e=input(id);
    ScopeEntry {pc:id.pc,repeat:l.image.unwrap().repeat,cells:e.cells.ids().take(a.top),..scope_entry(a,id.body,x,e.frame)}
}

spec fn scope_records<R:crate::aliasing::Detach>(body:Block,l:LayoutBlock,pos:Seq<int>,x:Ctx,input:ScopeInputs<R>) -> Seq<ScopeEntry> {
    scope_path_with(body,l,pos,|id:ScopeId,image:LayoutBlock| entered_record(id,image,x,input))
}

proof fn scope_records_project<R:crate::aliasing::Detach>(body:Block,l:LayoutBlock,pos:Seq<int>,x:Ctx,input:ScopeInputs<R>)
    ensures scope_records(body,l,pos,x,input).map_values(|e:ScopeEntry| ScopeId {body:e.body,pc:e.pc})==scope_path(body,l,pos),
{
    use super::statement::source_layout::project_scope_path;
    let make=|id:ScopeId,image:LayoutBlock| entered_record(id,image,x,input);
    let project=|e:ScopeEntry| ScopeId {body:e.body,pc:e.pc};
    assert((|id:ScopeId,image:LayoutBlock| project(make(id,image))) =~= (|id:ScopeId,image:LayoutBlock| id));
    project_scope_path(body,l,pos,make,project);
}

spec fn observed_scope<R:crate::aliasing::Detach>(p:PendingGoto<R>,id:ScopeId,image:LayoutBlock,x:Ctx,
    code:Seq<u32>,input:ScopeInputs<R>) -> bool {
    let o=input(id);
    let e=entered_record(id,image,x,input);
    &&& o.frame.3==id.pc && reaches(x.l,code,o.frame,p.frame)
    &&& scope_entry_domain(e,x) && recorded_escape(e,x,p.site.name,p.live)
    &&& e.cells==p.cells.ids().take(e.store.locals.len() as int)
}

spec fn recorded_frontier(records:Seq<ScopeEntry>,base:int) -> int {
    if records.len()==0 {base} else {records[0].store.locals.len() as int}
}

closed spec fn observed_route<R:crate::aliasing::Detach>(p:PendingGoto<R>,body:Block,l:LayoutBlock,pos:Seq<int>,
    x:Ctx,code:Seq<u32>,start:Snapshot,input:ScopeInputs<R>) -> bool
    decreases pos.len(),
{
    if pos.len()<=1 {true} else {
        let child=super::statement::source_layout::source_child(body@[pos[0]],pos[1]).unwrap();
        let image=l.sites[pos[0]].blocks[pos[1]];
        let id=ScopeId {body:child,pc:image.left};
        &&& reaches(x.l,code,start,input(id).frame)
        &&& observed_route(p,child,image,pos.skip(2),x,code,input(id).frame,input)
        &&& observed_scope(p,id,image,x,code,input)
        &&& entered_record(id,image,x,input).store.locals.len()
            <=recorded_frontier(scope_records(child,image,pos.skip(2),x,input),p.visible)
    }
}

// Descend through the selected layout, then record that child's entry as
// it leaves. Both the payload and its projection come from the same path.
#[verifier::spinoff_prover]
proof fn record_selected_scope<R:crate::aliasing::Detach>(p:PendingGoto<R>,body:Block,l:LayoutBlock,path:Seq<int>,
    x:Ctx,code:Seq<u32>,start:Snapshot,input:ScopeInputs<R>) -> (q:PendingGoto<R>)
    requires pending_frame(p,x), p.scopes.len()==0, layout_block(body,l),
        layout_at(l,path).is_some() && layout_at(l,path).unwrap().jump==Some(p.site),
        observed_route(p,body,l,path,x,code,start,input),
    ensures pending_frame(q,x), q.site==p.site && q.frame==p.frame && q.cells==p.cells && q.live==p.live,
        q.visible==recorded_frontier(scope_records(body,l,path,x,input),p.visible),
        q.scopes==scope_records(body,l,path,x,input),
        q.scopes.map_values(|e:ScopeEntry| ScopeId {body:e.body,pc:e.pc})==scope_path(body,l,path),
    decreases path.len(),
{
    use super::statement::source_layout::{scope_path_root,scope_path_step,selected_layout_child,source_child};
    hide(layout_block);
    let make=|id:ScopeId,image:LayoutBlock| entered_record(id,image,x,input);
    scope_records_project(body,l,path,x,input);
    if path.len()<=1 {
        scope_path_root(body,l,path,make);
        assert(p.scopes =~= scope_records(body,l,path,x,input));
        p
    } else {
        selected_layout_child(body,l,path);
        let child=source_child(body@[path[0]],path[1]).unwrap();
        let image=l.sites[path[0]].blocks[path[1]];
        let id=ScopeId {body:child,pc:image.left};
        let o=input(id);
        let before=record_selected_scope(p,child,image,path.skip(2),x,code,o.frame,input);
        let e=entered_record(id,image,x,input);
        record_pending_scope(before,e,x);
        let q=push_scope(before,e);
        scope_path_step(body,l,path,make);
        assert(q.scopes==scope_records(body,l,path,x,input));
        q
    }
}

proof fn pending_scope_exit<R:crate::aliasing::Detach>(p:PendingGoto<R>,b:GotoBoundary,x:Ctx)
    requires pending_frame(p,x), escapes_pending(p,b,x),
    ensures pending_frame(through_boundary(p,b),x), label_index(b.entry.body@,p.site.name).is_none(),
        super::statement::block_run(b.entry.body,b.entry.scope,x,b.entry.store)
            == Some((Outcome::Goto(p.site.name,p.live),super::statement::clip(p.live,through_boundary(p,b).visible))),
{
    let e=b.entry;
    super::statement::escaping_scope_projection(e.body,e.scope,x,e.store,b.last,p.site.name,p.live,b.post);
    record_pending_scope(p,e,x);
    super::statement::escaping_name(e.body,e.scope,x,e.store,b.last,p.site.name,p.live,b.post);
}

// Innermost exit first. The frames are reached source evaluations; this
// relation does not assume that any of the emitted edges already run.
closed spec fn escape_chain<R:crate::aliasing::Detach>(p:PendingGoto<R>,bs:Seq<GotoBoundary>,x:Ctx) -> bool
    decreases bs.len(),
{
    bs.len()==0 || (escapes_pending(p,bs[0],x) && escape_chain(through_boundary(p,bs[0]),bs.skip(1),x))
}

proof fn pending_scope_exits<R:crate::aliasing::Detach>(p:PendingGoto<R>,bs:Seq<GotoBoundary>,x:Ctx)
    -> (q:PendingGoto<R>)
    requires pending_frame(p,x), escape_chain(p,bs,x),
    ensures pending_frame(q,x), q.site==p.site && q.frame==p.frame && q.cells==p.cells && q.live==p.live,
        q.visible==if bs.len()==0 {p.visible} else {bs.last().entry.store.locals.len() as int},
        q.scopes==bs.reverse().map_values(|b:GotoBoundary| b.entry)+p.scopes,
        forall |i:int| 0<=i<bs.len() ==> ({let e=(#[trigger] bs[i]).entry;
            scope_entry_domain(e,x) && label_index(e.body@,p.site.name).is_none()
                && super::statement::block_run(e.body,e.scope,x,e.store)
                    ==Some((Outcome::Goto(p.site.name,p.live),super::statement::clip(p.live,e.store.locals.len() as int)))
        }),
    decreases bs.len(),
{
    let entries=bs.reverse().map_values(|b:GotoBoundary| b.entry);
    if bs.len()==0 {
        assert(entries+p.scopes =~= p.scopes);
        p
    } else {
        let b=bs[0];
        pending_scope_exit(p,b,x);
        let rest=bs.skip(1);
        let q=pending_scope_exits(through_boundary(p,b),rest,x);
        assert(bs.reverse() =~= rest.reverse().push(b));
        assert(entries =~= rest.reverse().map_values(|b:GotoBoundary| b.entry).push(b.entry));
        assert(q.scopes =~= entries+p.scopes);
        assert forall |i:int| 0<=i<bs.len() implies ({let e=(#[trigger] bs[i]).entry;
            scope_entry_domain(e,x) && label_index(e.body@,p.site.name).is_none()
                && super::statement::block_run(e.body,e.scope,x,e.store)
                    ==Some((Outcome::Goto(p.site.name,p.live),super::statement::clip(p.live,e.store.locals.len() as int)))
        }) by { if i>0 { assert(bs[i]==rest[i-1]); } }
        if bs.len()>1 { assert(rest.last()==bs.last()); } else { assert(bs.last()==b); }
        q
    }
}

// The first non-empty route: an escaping goto inside a do, with its
// label in the enclosing block. Obtain the step from ordinary execution.
#[verifier::spinoff_prover]
proof fn one_child_escape<R:crate::aliasing::Detach>(b:Block,l:LayoutBlock,p:PendingGoto<R>,x:Ctx,g:Scope,s:Store,t:Store,entry_cells:Seq<int>)
    -> (bs:Seq<GotoBoundary>)
    requires layout_block(b,l), super::statement::source_layout::block_goto(l.sites,p.site),
        b.len()==2, b@[0] is Do, b@[1] is Label && b@[1]->Label_0@==p.site.name,
        b@[0]->Do_0.len()>0 && b@[0]->Do_0@.last() is Goto,
        forall |i:int| 0<=i<b@[0]->Do_0.len()-1 ==> (#[trigger] b@[0]->Do_0@[i]) is Assign,
        super::statement::step_in(b@[0],g,x,s,true)==Some((g,Outcome::Goto(p.site.name,p.live),t)),
        pending_frame(p,x), s.locals.len()<=p.visible==p.live.locals.len(),
        entry_cells==p.cells.ids().take(s.locals.len() as int),
        forall |j:int| 0<=j<g.locals.len() ==> (#[trigger] g.locals[j]).1<s.locals.len(),
    ensures escape_chain(p,bs,x), bs.len()==1, bs[0].entry.body==b@[0]->Do_0 && bs[0].entry.store==s,
        scope_path(b,l,l.routes[p.site])==seq![ScopeId {body:bs[0].entry.body,pc:bs[0].entry.pc}],
{
    use super::statement::{assignment_does_not_escape,direct_goto,do_escaping_head};
    use super::statement::source_layout::{one_child_route,select_route};
    hide(layout_block);
    let path=select_route(b,l,p.site);
    layout_lookup(b,l,path);
    assert(source_at(b,path).unwrap() is Goto);
    one_child_route(b,l,path);
    let child=b@[0]->Do_0;
    let (last,visible,i,entry,u)=do_escaping_head(b@[0],g,x,s,p.site.name,p.live,t);
    if i<child.len()-1 { assignment_does_not_escape(child@[i],entry,x,u); assert(false); }
    assert(child@[i]==child@.last());
    direct_goto(child@[i],entry,x,u);
    assert(visible==p.live);
    let record=ScopeEntry {body:child,pc:l.sites[0].blocks[0].left,scope:g,repeat:false,store:s,
        regs:x.l.regs@.take(s.locals.len() as int),cells:entry_cells};
    assert(scope_entry_domain(record,x));
    let frame=GotoBoundary {entry:record,last,post:visible};
    assert(escapes_pending(p,frame,x));
    pending_scope_exit(p,frame,x);
    let bs=seq![frame];
    reveal_with_fuel(escape_chain,2);
    assert(bs.skip(1) =~= Seq::<GotoBoundary>::empty());
    bs
}

pub(crate) struct LabelPosition {
    pub body:Block,
    pub layout:LayoutBlock,
    pub path:Seq<int>,
}

pub(crate) open spec fn names_position(p:LabelPosition,name:Seq<char>,pc:int) -> bool {
    &&& layout_block(p.body,p.layout)
    &&& source_at(p.body,p.path).is_some()
    &&& source_at(p.body,p.path).unwrap() is Label
    &&& source_at(p.body,p.path).unwrap()->Label_0@==name
    &&& layout_map(p.layout).dom().contains(p.path)
    &&& layout_map(p.layout)[p.path]==pc
}

pub(crate) open spec fn last_statement(ss:Seq<Stmt>,i:int) -> bool {
    &&& 0<=i<=ss.len()
    &&& i>0 ==> i<ss.len() && !(ss[i] is Label)
    &&& forall |j:int| i<j<ss.len() ==> #[trigger] ss[j] is Label
}

pub(crate) open spec fn limits_labels(ss:Seq<Stmt>,repeat:bool,limit:int) -> bool {
    if repeat { limit==ss.len() } else { last_statement(ss,limit) }
}

pub(crate) closed spec fn declared_slots(ss:Seq<Stmt>,n:nat) -> nat
    decreases n,
{
    if n==0 {0} else {
        declared_slots(ss,(n-1) as nat)+match ss[n-1] {
            Stmt::Local(names,_) | Stmt::CloseLocal(names,_,_) => names.len() as nat,
            Stmt::LocalFunction(..) => 1nat,
            _ => 0nat,
        }
    }
}

pub(super) proof fn no_declared_slots(ss:Seq<Stmt>)
    ensures declared_slots(ss,0)==0,
{
}

pub(super) proof fn next_declared_slots(ss:Seq<Stmt>,i:nat)
    requires i<ss.len(),
    ensures declared_slots(ss,i+1)==declared_slots(ss,i)+match ss[i as int] {
        Stmt::Local(names,_) | Stmt::CloseLocal(names,_,_) => names.len() as nat,
        Stmt::LocalFunction(..) => 1nat,
        _ => 0nat,
    },
{}

pub(super) proof fn declared_slots_include(ss:Seq<Stmt>,i:nat,n:nat)
    requires i<n<=ss.len(), ss[i as int] is CloseLocal,
    ensures ss[i as int]->CloseLocal_0.len()<=declared_slots(ss,n),
    decreases n,
{
    next_declared_slots(ss,(n-1) as nat);
    if i+1<n { declared_slots_include(ss,i,(n-1) as nat); }
}

pub(crate) type LabelEntries = Seq<(String,kernels::Label)>;

pub(crate) open spec fn has_label(a:LabelEntries,name:Seq<char>) -> bool {
    exists |j:int| 0<=j<a.len() && (#[trigger] a[j]).0@==name
}

proof fn fresh_name(a:LabelEntries,known:Set<String>,name:String)
    requires forall |key:String| #[trigger] known.contains(key) ==> !name.eq_spec(&key),
        forall |j:int| 0<=j<a.len() ==> known.contains((#[trigger] a[j]).0),
    ensures !has_label(a,name@),
{
    if has_label(a,name@) {
        let j=choose |j:int| 0<=j<a.len() && (#[trigger] a[j]).0@==name@;
        assert(name.eq_spec(&a[j].0));
    }
}

pub(crate) open spec fn unique_labels(a:LabelEntries) -> bool {
    forall |j:int,k:int| 0<=j<k<a.len() ==> (#[trigger] a[j]).0@!=(#[trigger] a[k]).0@
}

pub(crate) open spec fn predeclared(a:LabelEntries,ss:Seq<Stmt>,i:int,top:int,limit:int) -> bool {
    &&& unique_labels(a)
    &&& forall |j:int,k:int| 0<=j<k<i && (#[trigger] ss[j]) is Label && (#[trigger] ss[k]) is Label ==>
        ss[j]->Label_0@!=ss[k]->Label_0@
    &&& forall |j:int| 0<=j<i && #[trigger] ss[j] is Label ==> has_label(a,ss[j]->Label_0@)
    &&& forall |k:int| 0<=k<a.len() ==> ({
        let p=#[trigger] a[k];
        &&& p.1.pc==0 && p.1.jumps@.len()==0 && p.1.marked@.is_none() && p.1.origins@.len()==0
        &&& p.1.declaration@==p.0@
        &&& exists |j:int| 0<=j<i && #[trigger] ss[j] is Label && ss[j]->Label_0@==p.0@
            && p.1.level==top+if j<limit { declared_slots(ss,j as nat) as int } else { 0 }
    })
}

pub(super) proof fn advance_plan(a:LabelEntries,b:LabelEntries,ss:Seq<Stmt>,i:int,top:int,limit:int)
    requires 0<=i<ss.len(), predeclared(a,ss,i,top,limit),
        if ss[i] is Label { let p=b.last();
            &&& b==a.push(p) && p.0@==ss[i]->Label_0@ && !has_label(a,p.0@)
            &&& p.1.pc==0 && p.1.jumps@.len()==0 && p.1.marked@.is_none() && p.1.origins@.len()==0
            &&& p.1.declaration@==p.0@ && p.1.level==top+if i<limit {declared_slots(ss,i as nat) as int} else {0}
        } else { b==a },
    ensures predeclared(b,ss,i+1,top,limit),
{
    assert forall |j:int| 0<=j<=i && #[trigger] ss[j] is Label implies has_label(b,ss[j]->Label_0@) by {
        if j<i {
            let k=choose |k:int| 0<=k<a.len() && (#[trigger] a[k]).0@==ss[j]->Label_0@;
            assert(b[k]==a[k]);
        } else { assert(b[a.len() as int]==b.last()); }
    }
    assert forall |k:int| 0<=k<b.len() implies ({
        let p=#[trigger] b[k];
        &&& p.1.pc==0 && p.1.jumps@.len()==0 && p.1.marked@.is_none() && p.1.origins@.len()==0
        &&& p.1.declaration@==p.0@
        &&& exists |j:int| 0<=j<=i && #[trigger] ss[j] is Label && ss[j]->Label_0@==p.0@
            && p.1.level==top+if j<limit {declared_slots(ss,j as nat) as int} else {0}
    }) by { if k<a.len() { assert(a[k]==b[k]); } }
    assert forall |j:int,k:int| 0<=j<k<=i && (#[trigger] ss[j]) is Label && (#[trigger] ss[k]) is Label
        implies ss[j]->Label_0@!=ss[k]->Label_0@ by {
        if k==i { assert(has_label(a,ss[j]->Label_0@)); }
    }
    assert forall |j:int,k:int| 0<=j<k<b.len() implies (#[trigger] b[j]).0@!=(#[trigger] b[k]).0@ by {
        assert(b[j]==a[j]);
        if k<a.len() { assert(b[k]==a[k]); }
        else { assert(b[k]==b.last()); }
    }
}

pub(crate) closed spec fn label_plan(a:LabelEntries,ss:Seq<Stmt>,repeat:bool,top:int) -> bool {
    exists |limit:int| limits_labels(ss,repeat,limit) && #[trigger] predeclared(a,ss,ss.len() as int,top,limit)
}

pub(super) proof fn planned(a:LabelEntries,ss:Seq<Stmt>,repeat:bool,top:int,limit:int)
    requires limits_labels(ss,repeat,limit), predeclared(a,ss,ss.len() as int,top,limit),
    ensures label_plan(a,ss,repeat,top), forall |owner:usize| #[trigger] pending_scope(a,owner,0),
{
    assert(exists |i:int| limits_labels(ss,repeat,i) && #[trigger] predeclared(a,ss,ss.len() as int,top,i));
    assert(forall |owner:usize| #[trigger] pending_scope(a,owner,0));
}

pub(super) proof fn planned_target(a:LabelEntries,ss:Seq<Stmt>,repeat:bool,top:int,name:Seq<char>,k:int)
    requires label_plan(a,ss,repeat,top), 0<=k<a.len(), a[k].0@==name,
    ensures label_index(ss,name).is_some(), a[k].1.level==top+declared_slots(ss,label_frontier(ss,label_index(ss,name).unwrap(),repeat)),
{
    let limit=choose |limit:int| limits_labels(ss,repeat,limit) && #[trigger] predeclared(a,ss,ss.len() as int,top,limit);
    super::statement::label_index_view(ss,name);
    let p=a[k];
    let i=choose |i:int| 0<=i<ss.len() && #[trigger] ss[i] is Label && ss[i]->Label_0@==name
        && p.1.level==top+if i<limit {declared_slots(ss,i as nat) as int} else {0};
    assert(label_index(ss,name).is_some());
    let j=label_index(ss,name).unwrap();
    assert(i==j);
    if !repeat && i<limit { assert(!(ss[limit] is Label)); }
    if !repeat && i>=limit { assert(forall |p:int| i<p<ss.len() ==> #[trigger] ss[p] is Label); }
}

pub(crate) closed spec fn resolved_site(scopes:Seq<kernels::Labels>,name:Seq<char>,out:Option<(usize,usize,usize)>) -> bool {
    match out {
        None => forall |i:int| 0<=i<scopes.len() ==> !has_label(#[trigger] scopes[i].entries@,name),
        Some((s,k,l)) => {
            &&& s<scopes.len() && k<scopes[s as int].entries.len()
            &&& scopes[s as int].entries@[k as int].0@==name && scopes[s as int].entries@[k as int].1.level==l
            &&& forall |i:int| s<i<scopes.len() ==> !has_label(#[trigger] scopes[i].entries@,name)
        },
    }
}

pub(crate) closed spec fn marked_name(a:LabelEntries,b:LabelEntries,name:Seq<char>,pc:usize,i:int) -> bool {
    0<=i<a.len() && a[i].0@==name
        && b==a.update(i,(a[i].0,b[i].1))
        && b[i].1.marked@==Some(pc) && b[i].1.pc==pc && b[i].1.declaration@==a[i].1.declaration@
        && b[i].1.origins@==a[i].1.origins@ && b[i].1.jumps@==a[i].1.jumps@ && b[i].1.level==a[i].1.level
}

pub(crate) open spec fn marked_active(a:Seq<kernels::Labels>,b:Seq<kernels::Labels>,name:Seq<char>,pc:usize) -> bool {
    let i=a.len() as int-1;
    &&& 0<=i && b==a.update(i,b[i])
    &&& marked_name(a[i].entries@,b[i].entries@,name,pc,b[i].next_mark as int-1)
}

pub(crate) open spec fn active_mark(b:Seq<kernels::Labels>) -> (String,kernels::Label) {
    b.last().entries@[b.last().next_mark as int-1]
}

pub(crate) proof fn active_mark_name(a:Seq<kernels::Labels>,b:Seq<kernels::Labels>,name:Seq<char>,pc:usize)
    requires marked_active(a,b,name,pc),
    ensures active_mark(b).0@==name, active_mark(b).1.marked@==Some(pc), active_mark(b).1.pc==pc,
{
    assert(b.last()==b[a.len()-1]);
}

pub(crate) proof fn marked_layout(a:Seq<kernels::Labels>,b:Seq<kernels::Labels>,name:Seq<char>,pc:usize,p:LabelPosition)
    requires marked_active(a,b,name,pc), names_position(p,name,pc as int),
    ensures b.last().entries@[b.last().next_mark as int-1].1.pc as int==layout_map(p.layout)[p.path],
{
    assert(b.last()==b[a.len()-1]);
}

pub(crate) closed spec fn marks_match(ss:Seq<Stmt>,sites:Seq<super::statement::source_layout::LayoutSite>,row:kernels::Labels) -> bool {
    forall |j:int| 0<=j<sites.len() && (#[trigger] ss[j]) is Label ==> ({
        let name=ss[j]->Label_0@;
        let pc=sites[j].left;
        exists |k:int| 0<=k<row.entries.len() && (#[trigger] row.entries@[k]).0@==name
            && row.entries@[k].1.marked@==Some(pc as usize) && row.entries@[k].1.pc==pc
    })
}

pub(crate) closed spec fn layout_targets(ss:Seq<Stmt>,sites:Seq<super::statement::source_layout::LayoutSite>,pairs:Set<(String,kernels::Label)>) -> bool {
    &&& forall |p:(String,kernels::Label)| #[trigger] pairs.contains(p) ==> label_index(ss,p.0@).is_some()
    &&& forall |j:int| 0<=j<sites.len() && (#[trigger] ss[j]) is Label ==> {
        exists |p:(String,kernels::Label)| #[trigger] pairs.contains(p) && p.0@==ss[j]->Label_0@
            && p.1.pc==sites[j].left && p.1.marked@==Some(p.1.pc)
    }
}

pub(crate) closed spec fn layout_levels(ss:Seq<Stmt>,pairs:Set<(String,kernels::Label)>,repeat:bool,base:int) -> bool {
    forall |p:(String,kernels::Label)| #[trigger] pairs.contains(p) ==> ({
        let i=label_index(ss,p.0@);
        i.is_some() && p.1.level==base+declared_slots(ss,label_frontier(ss,i.unwrap(),repeat))
    })
}

pub(crate) proof fn output_targets(body:Block,sites:Seq<super::statement::source_layout::LayoutSite>,
    repeat:bool,top:int,plan:kernels::Labels,row:kernels::Labels)
    requires marks_match(body@,sites,row), kept_label_row(plan,row), label_plan(plan.entries@,body@,repeat,top),
    ensures layout_targets(body@,sites,row.entries@.to_set()), layout_levels(body@,row.entries@.to_set(),repeat,top),
{
    let ss=body@;
    assert forall |p:(String,kernels::Label)| #[trigger] row.entries@.to_set().contains(p) implies ({
        let i=label_index(ss,p.0@);
        i.is_some() && p.1.level==top+declared_slots(ss,label_frontier(ss,i.unwrap(),repeat))
    }) by {
        let k=choose |k:int| 0<=k<row.entries.len() && #[trigger] row.entries@[k]==p;
        assert(row.entries@[k]==p && plan.entries@[k].0==p.0 && plan.entries@[k].1.level==p.1.level);
        planned_target(plan.entries@,ss,repeat,top,p.0@,k);
    }
    assert forall |j:int| 0<=j<sites.len() && (#[trigger] ss[j]) is Label implies ({
        exists |p:(String,kernels::Label)| #[trigger] row.entries@.to_set().contains(p) && p.0@==ss[j]->Label_0@
            && p.1.pc==sites[j].left && p.1.marked@==Some(p.1.pc)
    }) by {
        let k=choose |k:int| 0<=k<row.entries.len() && (#[trigger] row.entries@[k]).0@==ss[j]->Label_0@
            && row.entries@[k].1.marked@==Some(sites[j].left as usize) && row.entries@[k].1.pc==sites[j].left;
        assert(row.entries@.to_set().contains(row.entries@[k]));
    }
}

pub(crate) proof fn target_row(ss:Seq<Stmt>,sites:Seq<super::statement::source_layout::LayoutSite>,row:kernels::Labels,name:Seq<char>)
    requires layout_targets(ss,sites,row.entries@.to_set()), sites.len()==ss.len(),
    ensures has_label(row.entries@,name)==label_index(ss,name).is_some(),
{
    super::statement::label_index_view(ss,name);
    if let Some(i)=label_index(ss,name) {
        let p=choose |p:(String,kernels::Label)| #[trigger] row.entries@.to_set().contains(p) && p.0@==name
            && p.1.pc==sites[i].left && p.1.marked@==Some(p.1.pc);
        let j=choose |j:int| 0<=j<row.entries.len() && #[trigger] row.entries@[j]==p;
        assert(row.entries@[j].0@==name);
        assert(has_label(row.entries@,name));
    } else if has_label(row.entries@,name) {
        let j=choose |j:int| 0<=j<row.entries.len() && (#[trigger] row.entries@[j]).0@==name;
        assert(row.entries@.to_set().contains(row.entries@[j]));
    }
}

pub(crate) proof fn empty_patch(ss:Seq<Stmt>,sites:Seq<super::statement::source_layout::LayoutSite>,code:Seq<u32>,start:usize)
    requires !super::statement::declares_label(ss), sites.len()<=ss.len(),
    ensures patched_scope(code,code,Set::empty()), scope_sites(Set::empty(),code,start),
        keeps_goto_closes(code,code,Set::empty()), layout_targets(ss,sites,Set::empty()),
{ super::statement::label_declared_view(ss); }

pub(crate) proof fn empty_levels(ss:Seq<Stmt>,repeat:bool,base:int)
    ensures layout_levels(ss,Set::empty(),repeat,base),
{}

pub(crate) proof fn no_marks(ss:Seq<Stmt>,row:kernels::Labels)
    ensures marks_match(ss,Seq::empty(),row),
{}

pub(crate) proof fn marked_layout_entry(a:Seq<kernels::Labels>,b:Seq<kernels::Labels>,name:Seq<char>,pc:usize,
    site:super::statement::source_layout::LayoutSite)
    requires marked_active(a,b,name,pc), site.mark==Some(active_mark(b)), site.left==pc,
    ensures ({ let k=b.last().next_mark as int-1;
        0<=k<b.last().entries.len() && b.last().entries@[k].0@==name && b.last().entries@[k].1.marked@==Some(pc)
            && b.last().entries@[k].1.pc==pc }),
{
    active_mark_name(a,b,name,pc);
}

pub(crate) proof fn marks_append(ss:Seq<Stmt>,sites:Seq<super::statement::source_layout::LayoutSite>,
    p:super::statement::source_layout::LayoutSite,a:kernels::Labels,b:kernels::Labels)
    requires sites.len()<ss.len(), marks_match(ss,sites,a), kept_label_row(a,b),
        ss[sites.len() as int] is Label ==> ({
            let k=b.next_mark as int-1;
            &&& 0<=k<b.entries.len() && b.entries@[k].0@==ss[sites.len() as int]->Label_0@
            &&& b.entries@[k].1.marked@==Some(p.left as usize) && b.entries@[k].1.pc==p.left
        }),
    ensures marks_match(ss,sites.push(p),b),
{
    let next=sites.push(p);
    assert forall |j:int| 0<=j<next.len() && (#[trigger] ss[j]) is Label implies ({
        let name=ss[j]->Label_0@;
        let pc=next[j].left;
        exists |k:int| 0<=k<b.entries.len() && (#[trigger] b.entries@[k]).0@==name
            && b.entries@[k].1.marked@==Some(pc as usize) && b.entries@[k].1.pc==pc
    }) by {
        if j==sites.len() { assert(next[j]==p); }
        else {
            assert(next[j]==sites[j]);
            let k=choose |k:int| 0<=k<a.entries.len() && (#[trigger] a.entries@[k]).0@==ss[j]->Label_0@
                && a.entries@[k].1.marked@==Some(sites[j].left as usize) && a.entries@[k].1.pc==sites[j].left;
            assert(b.entries@[k].1.marked@==a.entries@[k].1.marked@ && b.entries@[k].1.pc==a.entries@[k].1.pc);
        }
    }
}

pub(crate) proof fn marks_complete(body:Block,repeat:bool,top:int,sites:Seq<super::statement::source_layout::LayoutSite>,
    plan:kernels::Labels,row:kernels::Labels)
    requires label_plan(plan.entries@,body@,repeat,top), sites.len()==body.len(),
        kept_label_row(plan,row), marks_match(body@,sites,row), unique_labels(row.entries@),
    ensures forall |k:int| 0<=k<row.entries.len() ==> (#[trigger] row.entries@[k]).1.marked@.is_some(),
{
    let limit=choose |l:int| limits_labels(body@,repeat,l)
        && #[trigger] predeclared(plan.entries@,body@,body.len() as int,top,l);
    assert forall |k:int| 0<=k<row.entries.len() implies (#[trigger] row.entries@[k]).1.marked@.is_some() by {
        let p=plan.entries@[k];
        let j=choose |j:int| 0<=j<body.len() && #[trigger] body@[j] is Label && body@[j]->Label_0@==p.0@;
        let l=choose |l:int| 0<=l<row.entries.len() && (#[trigger] row.entries@[l]).0@==body@[j]->Label_0@
            && row.entries@[l].1.marked@==Some(sites[j].left as usize) && row.entries@[l].1.pc==sites[j].left;
        assert(row.entries@[k].0@==p.0@ && l==k);
    }
}

pub(crate) proof fn ready_labels(body:&Block,sites:Seq<super::statement::source_layout::LayoutSite>,
    declared:Seq<kernels::Labels>,stack:Seq<kernels::Labels>,repeat:bool,top:int,start:usize,end:int)
    requires declared.len()>0, kept_label_stack(declared,stack), label_stack(stack,end),
        label_plan(declared.last().entries@,body@,repeat,top), declared.last().opened@==start,
        sites.len()==body.len(), marks_match(body@,sites,stack.last()),
    ensures stack.len()>0, stack.last().opened@==start,
        forall |j:int| 0<=j<stack.last().entries.len() ==> (#[trigger] stack.last().entries@[j]).1.marked@.is_some(),
{
    assert(stack.last()==stack[stack.len()-1]);
    assert(declared.last()==declared[declared.len()-1]);
    marks_complete(*body,repeat,top,sites,declared.last(),stack.last());
}

pub(crate) proof fn scoped_stack_done(a:Seq<kernels::Labels>,opened:Seq<kernels::Labels>,ran:Seq<kernels::Labels>,
    b:Seq<kernels::Labels>,declared:bool,end:int)
    requires label_stack(ran,end), kept_label_stack(opened,ran),
        if declared { opened==a.push(opened.last()) && b==ran.drop_last() } else { opened==a && b==ran },
    ensures label_stack(b,end), kept_label_stack(a,b),
{
    if declared {
        assert forall |j:int| 0<=j<b.len() implies label_row(#[trigger] b[j],j as usize,end)
            && kept_label_row(a[j],b[j]) by { assert(b[j]==ran[j] && a[j]==opened[j]); }
        assert forall |i:int,j:int,o:SiteOrigin,p:SiteOrigin| 0<=i<j<b.len()
            && #[trigger] row_holds(b[i],o) && #[trigger] row_holds(b[j],p)
            implies o.pc<goto_entry(p) || p.pc<goto_entry(o) by {
            assert(b[i]==ran[i] && b[j]==ran[j]);
        }
    }
}

pub(crate) closed spec fn recorded_site(a:LabelEntries,b:LabelEntries,k:int,o:SiteOrigin) -> bool {
    &&& 0<=k<a.len() && a[k].0@==o.name && a[k].1.level==o.level
    &&& b==a.update(k,(a[k].0,b[k].1))
    &&& b[k].1.level==a[k].1.level && b[k].1.pc==a[k].1.pc && b[k].1.marked@==a[k].1.marked@
    &&& b[k].1.declaration@==a[k].1.declaration@
    &&& b[k].1.jumps@==a[k].1.jumps@.push(o.pc) && b[k].1.origins@==a[k].1.origins@.push(o)
}

pub(crate) closed spec fn emitted_site(a:Gen,b:Gen,old:Seq<kernels::Labels>,new:Seq<kernels::Labels>,name:Seq<char>) -> bool {
    exists |scope:usize,index:usize,level:usize,pc:usize|
        #[trigger] resolved_site(old,name,Some((scope,index,level)))
        && #[trigger] goto_words(a,b,level as int,pc as int)
        && new.len()==old.len()
        && (forall |j:int| 0<=j<old.len() && j!=scope ==> #[trigger] new[j]==old[j])
        && new[scope as int].next_mark==old[scope as int].next_mark
        && recorded_site(old[scope as int].entries@,new[scope as int].entries@,index as int,
            SiteOrigin { name,pc,scope,level,top:a.top as usize,depth:old.len() as usize })
        && (forall |j:usize| j<old.len() && pending_scope(old[j as int].entries@,j,a.code.len() as int)
            ==> #[trigger] pending_scope(new[j as int].entries@,j,b.code.len() as int))
}

// The parked snapshot comes from reaching the emitted statement entry,
// not from executing the unpatched JMP (which has no source destination).
proof fn start_pending<R:crate::aliasing::Detach>(a:Gen,b:Gen,before:Seq<kernels::Labels>,after:Seq<kernels::Labels>,
    name:Seq<char>,x:Ctx,c:Snapshot,cells:R) -> (p:PendingGoto<R>)
    requires emitted_site(a,b,before,after,name), before.len()<=usize::MAX,
        c.3==a.code.len(), a.top<=x.l.regs.len()<=c.0.len(), cells.ids().len()==x.l.regs.len(),
    ensures pending_frame(p,x), p.frame==c && p.live==store(a,x,c) && p.cells==cells,
        p.site.top==a.top && p.visible==a.top && p.site.name==name,
        goto_words(a,b,p.site.level as int,p.site.pc as int),
        exists |index:usize| resolved_site(before,name,Some((p.site.scope,index,p.site.level)))
            && #[trigger] recorded_site(before[p.site.scope as int].entries@,after[p.site.scope as int].entries@,index as int,p.site),
{
    let (scope,index,level,pc)=choose |scope:usize,index:usize,level:usize,pc:usize|
        #[trigger] resolved_site(before,name,Some((scope,index,level)))
        && #[trigger] goto_words(a,b,level as int,pc as int)
        && recorded_site(before[scope as int].entries@,after[scope as int].entries@,index as int,
            SiteOrigin {name,pc,scope,level,top:a.top as usize,depth:before.len() as usize});
    let site=SiteOrigin {name,pc,scope,level,top:a.top as usize,depth:before.len() as usize};
    assert(scope<before.len() && level<=a.top && site.top==a.top);
    assert(recorded_site(before[scope as int].entries@,after[scope as int].entries@,index as int,site));
    assert(resolved_site(before,name,Some((site.scope,index,site.level))));
    assert(exists |k:usize| resolved_site(before,name,Some((site.scope,k,site.level)))
        && #[trigger] recorded_site(before[site.scope as int].entries@,after[site.scope as int].entries@,k as int,site));
    PendingGoto {site,frame:c,cells,live:store(a,x,c),visible:a.top,scopes:Seq::empty()}
}

proof fn selected_site(a:Gen,b:Gen,before:Seq<kernels::Labels>,after:Seq<kernels::Labels>,name:Seq<char>,
    scope:usize,index:usize,level:usize,pc:usize)
    requires resolved_site(before,name,Some((scope,index,level))), goto_words(a,b,level as int,pc as int),
        before.len()==after.len(), forall |j:int| 0<=j<before.len() && j!=scope ==> #[trigger] after[j]==before[j],
        after[scope as int].next_mark==before[scope as int].next_mark,
        recorded_site(before[scope as int].entries@,after[scope as int].entries@,index as int,
            SiteOrigin {name,pc,scope,level,top:a.top as usize,depth:before.len() as usize}),
        pending_scope(before[scope as int].entries@,scope,pc as int) ==>
            pending_scope(after[scope as int].entries@,scope,pc+1),
    ensures emitted_site(a,b,before,after,name),
{
    assert forall |j:usize| j<before.len() && pending_scope(before[j as int].entries@,j,a.code.len() as int)
        implies #[trigger] pending_scope(after[j as int].entries@,j,b.code.len() as int) by {
        if j==scope {
            pending_extends(before[j as int].entries@,j,a.code.len() as int,pc as int);
            pending_extends(after[j as int].entries@,j,pc+1,b.code.len() as int);
        } else {
            assert(after[j as int]==before[j as int]);
            pending_extends(after[j as int].entries@,j,a.code.len() as int,b.code.len() as int);
        }
    }
}

pub(crate) closed spec fn pending_scope(a:LabelEntries,owner:usize,end:int) -> bool {
    &&& unique_labels(a)
    &&& forall |k:int| 0<=k<a.len() ==> {
        let p=#[trigger] a[k];
        &&& p.1.origins@.len()==p.1.jumps.len() && p.1.declaration@==p.0@
        &&& p.1.marked@.is_some() ==> p.1.marked@==Some(p.1.pc) && p.1.pc<=end
    }
    &&& forall |k:int,i:int| 0<=k<a.len() && 0<=i<a[k].1.jumps.len() ==> {
        let p=a[k];
        let o=#[trigger] a[k].1.origins@[i];
        &&& o.pc==p.1.jumps@[i] && o.pc<end && o.name==p.0@ && o.scope==owner && owner<o.depth
        &&& o.level==p.1.level<=o.top
    }
    &&& forall |p:int,q:int,pc:usize| 0<=p<a.len() && 0<=q<a.len() && p!=q
        && #[trigger] a[p].1.jumps@.contains(pc) ==> !(#[trigger] a[q].1.jumps@.contains(pc))
}

pub(crate) open spec fn goto_entry(o:SiteOrigin) -> int {
    if o.level<o.top {o.pc as int-1} else {o.pc as int}
}

// Each emitted pending word has one owner. A named jump also reserves its
// preceding CLOSE, so neither kind of patch may take that word as a hole.
pub(crate) closed spec fn jump_ownership(a:Gen,b:Gen) -> bool {
    &&& prefix(a.exits,b.exits) && prefix(a.goto_sites,b.goto_sites)
    &&& forall |i:int| a.exits.len()<=i<b.exits.len() ==> a.code.len()<=#[trigger] b.exits[i]<b.code.len()
    &&& forall |i:int| a.goto_sites.len()<=i<b.goto_sites.len() ==> ({
        let o=#[trigger] b.goto_sites[i];
        a.code.len()<=goto_entry(o)<=o.pc<b.code.len()
    })
    &&& forall |i:int,j:int| a.exits.len()<=i<j<b.exits.len() ==> (#[trigger] b.exits[i])<(#[trigger] b.exits[j])
    &&& forall |i:int,j:int| a.goto_sites.len()<=i<j<b.goto_sites.len() ==>
        (#[trigger] b.goto_sites[i]).pc<goto_entry(#[trigger] b.goto_sites[j])
    &&& forall |i:int,j:int| a.exits.len()<=i<b.exits.len() && a.goto_sites.len()<=j<b.goto_sites.len() ==> ({
        let o=#[trigger] b.goto_sites[j]; let pc=#[trigger] b.exits[i];
        !(goto_entry(o)<=pc<=o.pc)
    })
}

pub(super) proof fn named_owner_words(a:Gen,b:Gen,j:int)
    requires jump_ownership(a,b), a.goto_sites.len()<=j<b.goto_sites.len(),
    ensures ({let o=b.goto_sites[j];
        &&& a.code.len()<=goto_entry(o)<=o.pc<b.code.len()
        &&& !super::statement::stopped(a,b,o.pc as int)
        &&& !super::statement::stopped(a,b,goto_entry(o))
    }),
{
    let o=b.goto_sites[j];
    assert forall |i:int| a.exits.len()<=i<b.exits.len() implies
        !(goto_entry(o)<=#[trigger] b.exits[i]<=o.pc) by {};
    super::statement::no_break_in_span(a,b,goto_entry(o),o.pc as int);
}

pub(super) proof fn break_ownership_bounds(a:Gen,b:Gen)
    requires jump_ownership(a,b),
    ensures prefix(a.exits,b.exits),
        forall |j:int| a.exits.len()<=j<b.exits.len() ==> a.code.len()<=#[trigger] b.exits[j]<b.code.len(),
{}

pub(super) proof fn separate_named_words(a:Gen,b:Gen,i:int,j:int)
    requires jump_ownership(a,b), a.goto_sites.len()<=i<b.goto_sites.len(),
        a.goto_sites.len()<=j<b.goto_sites.len(), i!=j,
    ensures b.goto_sites[i].pc<goto_entry(b.goto_sites[j]) || b.goto_sites[j].pc<goto_entry(b.goto_sites[i]),
{}

pub(super) proof fn one_break_owner(a:Gen,b:Gen,pc:usize)
    requires b.exits==a.exits.push(pc), b.goto_sites==a.goto_sites, a.code.len()<=pc<b.code.len(),
    ensures jump_ownership(a,b),
{
    assert(prefix(a.exits,b.exits));
}

pub(super) proof fn one_name_owner(a:Gen,b:Gen,o:SiteOrigin)
    requires b.exits==a.exits, b.goto_sites==a.goto_sites.push(o), goto_words(a,b,o.level as int,o.pc as int), o.top==a.top,
    ensures jump_ownership(a,b),
{
    goto_word_view(a,b,o.level as int,o.pc as int);
    assert(goto_entry(o)==a.code.len());
    assert(prefix(a.goto_sites,b.goto_sites));
}

pub(super) proof fn no_new_owner(a:Gen,b:Gen)
    requires a.exits==b.exits, a.goto_sites==b.goto_sites,
    ensures jump_ownership(a,b),
{}

pub(super) proof fn append_jump_ownership(a:Gen,m:Gen,b:Gen)
    requires jump_ownership(a,m), jump_ownership(m,b), a.code.len()<=m.code.len()<=b.code.len(),
    ensures jump_ownership(a,b),
{
    assert forall |i:int| 0<=i<a.exits.len() implies #[trigger] b.exits[i]==a.exits[i] by {
        assert(b.exits[i]==m.exits[i]);
    }
    assert forall |i:int| 0<=i<a.goto_sites.len() implies #[trigger] b.goto_sites[i]==a.goto_sites[i] by {
        assert(b.goto_sites[i]==m.goto_sites[i]);
    }
    assert forall |i:int| a.exits.len()<=i<b.exits.len() implies a.code.len()<=#[trigger] b.exits[i]<b.code.len() by {
        if i<m.exits.len() { assert(b.exits[i]==m.exits[i]); }
    }
    assert forall |j:int| a.goto_sites.len()<=j<b.goto_sites.len() implies ({
        let o=#[trigger] b.goto_sites[j]; a.code.len()<=goto_entry(o)<=o.pc<b.code.len()
    }) by { if j<m.goto_sites.len() { assert(b.goto_sites[j]==m.goto_sites[j]); } }
    assert forall |i:int,j:int| a.exits.len()<=i<j<b.exits.len() implies (#[trigger] b.exits[i])<(#[trigger] b.exits[j]) by {
        if i<m.exits.len() { assert(b.exits[i]==m.exits[i]); }
        if j<m.exits.len() { assert(b.exits[j]==m.exits[j]); }
    }
    assert forall |i:int,j:int| a.goto_sites.len()<=i<j<b.goto_sites.len() implies
        (#[trigger] b.goto_sites[i]).pc<goto_entry(#[trigger] b.goto_sites[j]) by {
        if i<m.goto_sites.len() { assert(b.goto_sites[i]==m.goto_sites[i]); }
        if j<m.goto_sites.len() { assert(b.goto_sites[j]==m.goto_sites[j]); }
    }
    assert forall |i:int,j:int| a.exits.len()<=i<b.exits.len() && a.goto_sites.len()<=j<b.goto_sites.len() implies ({
        let o=#[trigger] b.goto_sites[j]; let pc=#[trigger] b.exits[i]; !(goto_entry(o)<=pc<=o.pc)
    }) by {
        if i<m.exits.len() { assert(b.exits[i]==m.exits[i]); }
        if j<m.goto_sites.len() { assert(b.goto_sites[j]==m.goto_sites[j]); }
    }
}

// Resolving breaks removes a suffix; label patching changes neither owner list.
pub(super) proof fn retain_jump_ownership(a:Gen,b:Gen,c:Gen)
    requires jump_ownership(a,b), b.goto_sites==c.goto_sites, b.code.len()<=c.code.len(),
        a.exits.len()<=c.exits.len(), prefix(c.exits,b.exits),
    ensures jump_ownership(a,c),
{
    assert forall |i:int| 0<=i<a.exits.len() implies #[trigger] c.exits[i]==a.exits[i] by {
        assert(c.exits[i]==b.exits[i]);
    }
    assert forall |i:int| a.exits.len()<=i<c.exits.len() implies a.code.len()<=#[trigger] c.exits[i]<c.code.len() by {
        assert(c.exits[i]==b.exits[i]);
    }
    assert forall |i:int,j:int| a.exits.len()<=i<j<c.exits.len() implies (#[trigger] c.exits[i])<(#[trigger] c.exits[j]) by {
        assert(c.exits[i]==b.exits[i] && c.exits[j]==b.exits[j]);
    }
    assert forall |i:int,j:int| a.exits.len()<=i<c.exits.len() && a.goto_sites.len()<=j<c.goto_sites.len() implies ({
        let o=#[trigger] c.goto_sites[j]; let pc=#[trigger] c.exits[i]; !(goto_entry(o)<=pc<=o.pc)
    }) by { assert(c.exits[i]==b.exits[i]); }
}

pub(super) proof fn lift_jump_ownership(a:Gen,p:Gen,q:Gen,b:Gen)
    requires jump_ownership(p,q), a.code.len()<=p.code.len()<=q.code.len()<=b.code.len(),
        a.exits==p.exits, a.goto_sites==p.goto_sites,
        a.exits.len()<=b.exits.len(), prefix(b.exits,q.exits), b.goto_sites==q.goto_sites,
    ensures jump_ownership(a,b),
{
    no_new_owner(a,p);
    append_jump_ownership(a,p,q);
    retain_jump_ownership(a,q,b);
}

pub(crate) open spec fn clear_closers(a:LabelEntries) -> bool {
    &&& forall |k:int,i:int| 0<=k<a.len() && 0<=i<a[k].1.origins@.len()
        ==> 0<=goto_entry(#[trigger] a[k].1.origins@[i])
    &&& forall |k:int,i:int,j:int| 0<=k<a.len() && 0<=i<a[k].1.origins@.len() && 0<=j<a.len()
        && (#[trigger] a[k].1.origins@[i]).level<a[k].1.origins@[i].top
        ==> !(#[trigger] a[j]).1.jumps@.contains(goto_entry(a[k].1.origins@[i]) as usize)
}

pub(crate) open spec fn label_row(row:kernels::Labels,owner:usize,end:int) -> bool {
    &&& pending_scope(row.entries@,owner,end) && clear_closers(row.entries@)
    &&& row.opened@<=end && row.next_mark<=row.entries.len()
    &&& row_frontier(row)
    &&& forall |j:int| 0<=j<row.entries.len() && (#[trigger] row.entries@[j]).1.marked@.is_some() ==> j<row.next_mark
    &&& forall |j:int,i:int| 0<=j<row.entries.len() && 0<=i<row.entries@[j].1.jumps.len() ==>
        row.opened@<=#[trigger] row.entries@[j].1.jumps@[i]
}

pub(crate) closed spec fn separate_rows(s:Seq<kernels::Labels>) -> bool {
    forall |i:int,j:int,o:SiteOrigin,p:SiteOrigin| 0<=i<j<s.len()
        && #[trigger] row_holds(s[i],o) && #[trigger] row_holds(s[j],p)
        ==> o.pc<goto_entry(p) || p.pc<goto_entry(o)
}

pub(crate) open spec fn label_stack(stack:Seq<kernels::Labels>,end:int) -> bool {
    &&& forall |i:int| 0<=i<stack.len() ==> label_row(#[trigger] stack[i],i as usize,end)
    &&& separate_rows(stack)
}

#[verifier::opaque]
pub(crate) open spec fn row_frontier(row:kernels::Labels) -> bool {
    forall |o:SiteOrigin| #[trigger] row_holds(row,o) ==> o.level<=row.frontier
}

pub(crate) proof fn held_frontier(row:kernels::Labels,o:SiteOrigin,i:usize,end:int)
    requires label_row(row,i,end), row_holds(row,o),
    ensures o.level<=row.frontier,
{ reveal(row_frontier); }

pub(crate) closed spec fn row_holds(row:kernels::Labels,o:SiteOrigin) -> bool {
    exists |k:int| 0<=k<row.entries.len() && (#[trigger] row.entries@[k]).1.origins@.contains(o)
}

// Use the stored row even when a newer declaration shadows its name.
pub(crate) closed spec fn recorded_origin(stack:Seq<kernels::Labels>,o:SiteOrigin) -> bool {
    o.scope<stack.len() && row_holds(stack[o.scope as int],o)
}

pub(crate) closed spec fn records_from(before:Seq<kernels::Labels>,after:Seq<kernels::Labels>,new:ISet<SiteOrigin>) -> bool {
    forall |o:SiteOrigin| #[trigger] recorded_origin(after,o) && !recorded_origin(before,o) ==> new.contains(o)
}

pub(super) proof fn recorded_at(row:kernels::Labels,k:int,o:SiteOrigin)
    requires 0<=k<row.entries.len(), row.entries@[k].1.origins@.contains(o),
    ensures row_holds(row,o),
{}

pub(super) proof fn records_same(s:Seq<kernels::Labels>,new:ISet<SiteOrigin>)
    ensures records_from(s,s,new),
{}

pub(super) proof fn records_unchanged(a:Seq<kernels::Labels>,b:Seq<kernels::Labels>,new:ISet<SiteOrigin>)
    requires a.len()==b.len(), forall |j:int| 0<=j<b.len() ==> (#[trigger] b[j]).entries==a[j].entries,
    ensures records_from(a,b,new),
{}

pub(super) proof fn records_join(s:Seq<kernels::Labels>,t:Seq<kernels::Labels>,u:Seq<kernels::Labels>,a:ISet<SiteOrigin>,b:ISet<SiteOrigin>)
    requires records_from(s,t,a), records_from(t,u,b),
    ensures records_from(s,u,a.union(b)),
{
    assert forall |o:SiteOrigin| #[trigger] recorded_origin(u,o) && !recorded_origin(s,o) implies a.union(b).contains(o) by {
        if recorded_origin(t,o) { assert(a.contains(o)); } else { assert(b.contains(o)); }
    }
}

pub(super) proof fn records_drop(s:Seq<kernels::Labels>,t:Seq<kernels::Labels>,new:ISet<SiteOrigin>)
    requires s.len()>0, records_from(t,s,new),
    ensures records_from(t,s.drop_last(),new),
{
    assert forall |o:SiteOrigin| #[trigger] recorded_origin(s.drop_last(),o) && !recorded_origin(t,o) implies new.contains(o) by {
        assert(s.drop_last()[o.scope as int]==s[o.scope as int]);
        assert(recorded_origin(s,o));
    }
}

pub(super) proof fn records_mark(a:Seq<kernels::Labels>,b:Seq<kernels::Labels>,name:Seq<char>,pc:usize,new:ISet<SiteOrigin>)
    requires marked_active(a,b,name,pc),
    ensures records_from(a,b,new),
{
    let k=b.len()-1;
    let row=b[k];
    assert forall |o:SiteOrigin| #[trigger] recorded_origin(b,o) implies recorded_origin(a,o) by {
        if o.scope==k {
            let i=choose |i:int| 0<=i<row.entries.len() && (#[trigger] row.entries@[i]).1.origins@.contains(o);
            reveal(marked_name);
            assert(a[k].entries@[i].1.origins@==row.entries@[i].1.origins@);
        }
    }
}

pub(super) proof fn records_jump(s:Seq<kernels::Labels>,t:Seq<kernels::Labels>,k:int,o:SiteOrigin)
    requires s.len()==t.len(),o.scope<s.len(),
        forall |i:int| 0<=i<s.len() && i!=o.scope ==> #[trigger] t[i]==s[i],
        recorded_site(s[o.scope as int].entries@,t[o.scope as int].entries@,k,o),
    ensures records_from(s,t,ISet::empty().insert(o)),
{
    assert forall |p:SiteOrigin| #[trigger] recorded_origin(t,p) && !recorded_origin(s,p) implies p==o by {
        assert(p.scope==o.scope);
        let row=t[o.scope as int];
        let i=choose |i:int| 0<=i<row.entries.len() && (#[trigger] row.entries@[i]).1.origins@.contains(p);
        let old=s[o.scope as int];
        assert(row.entries.len()==old.entries.len());
        if i!=k {
            assert(row.entries@[i]==old.entries@[i]);
            recorded_at(old,i,p);
            assert(recorded_origin(s,p));
        }
        let origins=old.entries@[k].1.origins@;
        assert(row.entries@[k].1.origins@==origins.push(o));
        let j=choose |j:int| 0<=j<origins.len()+1 && #[trigger] origins.push(o)[j]==p;
        if j<origins.len() {
            assert(origins[j]==p && origins.contains(p));
            recorded_at(old,k,p);
            assert(recorded_origin(s,p));
        }
        assert(p==o);
    }
}

pub(super) proof fn records_to_outer(s:Seq<kernels::Labels>,opened:Seq<kernels::Labels>,t:Seq<kernels::Labels>,new:ISet<SiteOrigin>)
    requires s.len()==t.len(), opened==s || opened==s.push(opened.last()), records_from(opened,t,new),
    ensures records_from(s,t,new),
{
    assert forall |o:SiteOrigin| #[trigger] recorded_origin(t,o) && !recorded_origin(s,o) implies new.contains(o) by {
        assert(o.scope<s.len() && opened[o.scope as int]==s[o.scope as int]);
    }
}

pub(super) proof fn records_in_opened_row(opened:Seq<kernels::Labels>,ran:Seq<kernels::Labels>,new:ISet<SiteOrigin>,end:int)
    requires 0<opened.len()==ran.len()<=usize::MAX, pending_scope(opened.last().entries@,(opened.len()-1) as usize,0),
        label_stack(ran,end), records_from(opened,ran,new),
    ensures forall |o:SiteOrigin| #[trigger] row_holds(ran.last(),o) ==> new.contains(o),
{
    let k=ran.len() as int-1;
    assert(0<=k<ran.len() && ran.last()==ran[k] && opened.last()==opened[k]);
    assert(label_row(ran[k],k as usize,end));
    assert forall |o:SiteOrigin| #[trigger] row_holds(ran.last(),o) implies new.contains(o) by {
        let r=ran[k];
        let i=choose |i:int| 0<=i<r.entries.len() && (#[trigger] r.entries@[i]).1.origins@.contains(o);
        let os=r.entries@[i].1.origins@;
        let j=choose |j:int| 0<=j<os.len() && #[trigger] os[j]==o;
        assert(o.scope==k) by {
            reveal(pending_scope);
            assert(os.len()==r.entries@[i].1.jumps.len());
            assert(r.entries@[i].1.origins@[j]==o);
        }
        if row_holds(opened[k],o) { row_end(opened[k],k as usize,0,o); }
        assert(recorded_origin(ran,o));
    }
}

pub(super) proof fn records_restrict(before:Seq<kernels::Labels>,after:Seq<kernels::Labels>,all:ISet<SiteOrigin>,owner:Option<usize>)
    requires records_from(before,after,all), owner.is_some() ==> owner.unwrap()==after.len(),
    ensures records_from(before,after,ISet::new(|o:SiteOrigin| all.contains(o) && owner!=Some(o.scope))),
{
    assert forall |o:SiteOrigin| #[trigger] recorded_origin(after,o) && !recorded_origin(before,o)
        implies all.contains(o) && owner!=Some(o.scope) by { assert(o.scope<after.len()); }
}

proof fn row_end(r:kernels::Labels,i:usize,end:int,o:SiteOrigin)
    requires pending_scope(r.entries@,i,end), row_holds(r,o),
    ensures o.pc<end,
{
    let k=choose |k:int| 0<=k<r.entries.len() && (#[trigger] r.entries@[k]).1.origins@.contains(o);
    let os=r.entries@[k].1.origins@;
    let j=choose |j:int| 0<=j<os.len() && #[trigger] os[j]==o;
    assert(os.len()==r.entries@[k].1.jumps.len());
}

proof fn empty_frontier(row:kernels::Labels,owner:usize)
    requires pending_scope(row.entries@,owner,0),
    ensures row_frontier(row),
{
    reveal(row_frontier);
    assert forall |o:SiteOrigin| #[trigger] row_holds(row,o) implies o.level<=row.frontier by {
        row_end(row,owner,0,o);
    }
}

pub(super) proof fn empty_label_stack(end:int)
    ensures label_stack(Seq::empty(),end),
{}

pub(crate) proof fn marks_same(ss:Seq<Stmt>,sites:Seq<super::statement::source_layout::LayoutSite>,a:kernels::Labels,b:kernels::Labels)
    requires marks_match(ss,sites,a), a.entries==b.entries,
    ensures marks_match(ss,sites,b),
{}

pub(super) proof fn open_label_row(s:Seq<kernels::Labels>,r:kernels::Labels,end:int)
    requires label_stack(s,end), label_row(r,s.len() as usize,end), s.len()<=usize::MAX,
        pending_scope(r.entries@,s.len() as usize,0),
    ensures label_stack(s.push(r),end),
{
    let a=s.push(r);
    assert forall |i:int,j:int,o:SiteOrigin,p:SiteOrigin| 0<=i<j<a.len()
        && #[trigger] row_holds(a[i],o) && #[trigger] row_holds(a[j],p)
        implies o.pc<goto_entry(p) || p.pc<goto_entry(o) by {
        if j==s.len() { row_end(r,s.len() as usize,0,p); }
        else { assert(a[i]==s[i] && a[j]==s[j]); }
    }
}

// A child can extend the stack, but restoring it cannot advance the
// suspended frontier of any enclosing block.
pub(crate) open spec fn same_outer_frontiers(a:Seq<kernels::Labels>,b:Seq<kernels::Labels>) -> bool {
    &&& a.len()<=b.len()
    &&& forall |i:int| 0<=i<a.len() ==> (#[trigger] a[i]).frontier==(#[trigger] b[i]).frontier
}

pub(crate) proof fn keep_frontiers(a:Seq<kernels::Labels>,b:Seq<kernels::Labels>,c:Seq<kernels::Labels>)
    requires same_outer_frontiers(a,b), same_outer_frontiers(b,c),
    ensures same_outer_frontiers(a,c),
{
    assert forall |i:int| 0<=i<a.len() implies (#[trigger] a[i]).frontier==(#[trigger] c[i]).frontier by {
        assert(a[i].frontier==b[i].frontier);
    }
}

pub(crate) proof fn advance_frontier(a:Seq<kernels::Labels>,b:Seq<kernels::Labels>,top:usize,end:int)
    requires label_stack(a,end), 0<a.len()<=usize::MAX, a.last().frontier<=top,
        b==a.update(a.len()-1,kernels::Labels{frontier:top,..a.last()}),
    ensures label_stack(b,end), kept_label_stack(a,b), b.last().frontier==top,
        b.last().entries==a.last().entries, same_outer_frontiers(a.drop_last(),b),
{
    let k=(a.len()-1) as usize;
    let r=a[k as int]; let q=b[k as int];
    assert(r==a.last() && q==b.last());
    reveal(row_frontier);
    assert forall |o:SiteOrigin| #[trigger] row_holds(q,o) implies row_holds(r,o) by {
        assert(q.entries==r.entries);
    }
    label_stack_same(a);
    label_stack_update(a,b,k,end,end);
}

pub(crate) open spec fn stack_holds(stack:Seq<kernels::Labels>,o:SiteOrigin) -> bool {
    &&& o.scope<stack.len() && row_holds(stack[o.scope as int],o)
    &&& forall |i:int| o.scope<i<stack.len() ==> !has_label((#[trigger] stack[i]).entries@,o.name)
}

pub(crate) proof fn retain_site(a:Seq<kernels::Labels>,b:Seq<kernels::Labels>,o:SiteOrigin)
    requires stack_holds(a,o), kept_label_stack(a,b),
    ensures stack_holds(b,o),
{
    let p=a[o.scope as int]; let q=b[o.scope as int];
    let k=choose |k:int| 0<=k<p.entries.len() && (#[trigger] p.entries@[k]).1.origins@.contains(o);
    let before=p.entries@[k].1.origins@;
    let after=q.entries@[k].1.origins@;
    let j=choose |j:int| 0<=j<before.len() && #[trigger] before[j]==o;
    assert(prefix(before,after) && after[j]==o && after.contains(o));
    assert forall |i:int| o.scope<i<b.len() implies !has_label((#[trigger] b[i]).entries@,o.name) by {
        let u=a[i].entries@; let v=b[i].entries@;
        assert(same_declarations(u,v));
        if has_label(v,o.name) {
            let j=choose |j:int| 0<=j<v.len() && (#[trigger] v[j]).0@==o.name;
            assert(u[j].0==v[j].0);
            assert(has_label(u,o.name));
        }
    }
}

pub(crate) proof fn held_name(row:kernels::Labels,o:SiteOrigin,end:int)
    requires row_holds(row,o), label_row(row,o.scope,end),
    ensures has_label(row.entries@,o.name),
{
    let k=choose |k:int| 0<=k<row.entries.len() && (#[trigger] row.entries@[k]).1.origins@.contains(o);
    let e=row.entries@[k];
    let j=choose |j:int| 0<=j<e.1.origins@.len() && #[trigger] e.1.origins@[j]==o;
    assert(e.1.origins@.len()==e.1.jumps.len());
    assert(row.entries@[k].1.origins@[j].name==e.0@ && e.0@==o.name);
}

pub(crate) proof fn bind_recorded(row:kernels::Labels,o:SiteOrigin)
    requires row_holds(row,o),
    ensures super::statement::source_layout::bound_goto(row.entries@.to_set(),o),
{
    let k=choose |k:int| 0<=k<row.entries.len() && (#[trigger] row.entries@[k]).1.origins@.contains(o);
    assert(row.entries@.to_set().contains(row.entries@[k]));
}

proof fn holds_recorded(before:Seq<kernels::Labels>,after:Seq<kernels::Labels>,k:usize,o:SiteOrigin)
    requires resolved_site(before,o.name,Some((o.scope,k,o.level))), after.len()==before.len(),
        forall |j:int| 0<=j<before.len() && j!=o.scope ==> #[trigger] after[j]==before[j],
        recorded_site(before[o.scope as int].entries@,after[o.scope as int].entries@,k as int,o),
    ensures stack_holds(after,o),
{
    let row=after[o.scope as int];
    assert(row.entries@[k as int].1.origins@.last()==o);
    assert(row.entries@[k as int].1.origins@.contains(o));
    assert forall |j:int| o.scope<j<after.len() implies !has_label((#[trigger] after[j]).entries@,o.name) by {
        assert(after[j]==before[j]);
    }
}

pub(crate) open spec fn same_declarations(a:LabelEntries,b:LabelEntries) -> bool {
    a.len()==b.len() && forall |k:int| 0<=k<a.len() ==>
        (#[trigger] b[k]).0==a[k].0 && b[k].1.level==a[k].1.level
}

pub(crate) open spec fn kept_label_row(a:kernels::Labels,b:kernels::Labels) -> bool {
    &&& a.opened@==b.opened@ && a.next_mark<=b.next_mark
    &&& same_declarations(a.entries@,b.entries@)
    &&& forall |k:int| 0<=k<a.entries.len() ==> ({
        let p=#[trigger] a.entries@[k].1; let q=#[trigger] b.entries@[k].1;
        &&& prefix(p.jumps@,q.jumps@) && prefix(p.origins@,q.origins@)
        &&& p.marked@.is_some() ==> q.marked@==p.marked@ && q.pc==p.pc
    })
}

pub(crate) open spec fn kept_label_stack(a:Seq<kernels::Labels>,b:Seq<kernels::Labels>) -> bool {
    a.len()==b.len() && forall |k:int| 0<=k<a.len() ==> kept_label_row(#[trigger] a[k],#[trigger] b[k])
}

pub(crate) proof fn label_stack_same(s:Seq<kernels::Labels>)
    ensures kept_label_stack(s,s),
{
    assert forall |i:int| 0<=i<s.len() implies kept_label_row(#[trigger] s[i],s[i]) by {
        let r=s[i].entries@;
        assert forall |j:int| 0<=j<r.len() implies prefix((#[trigger] r[j]).1.jumps@,r[j].1.jumps@)
            && prefix(r[j].1.origins@,r[j].1.origins@) by {};
    }
}

pub(crate) proof fn label_row_extends(row:kernels::Labels,owner:usize,lo:int,hi:int)
    requires label_row(row,owner,lo), lo<=hi,
    ensures label_row(row,owner,hi),
{ pending_extends(row.entries@,owner,lo,hi); }

pub(crate) proof fn label_stack_extends(s:Seq<kernels::Labels>,lo:int,hi:int)
    requires label_stack(s,lo), lo<=hi,
    ensures label_stack(s,hi),
{
    assert forall |k:int| 0<=k<s.len() implies label_row(#[trigger] s[k],k as usize,hi) by {
        label_row_extends(s[k],k as usize,lo,hi);
    }
}

pub(crate) proof fn label_stack_update(a:Seq<kernels::Labels>,b:Seq<kernels::Labels>,k:usize,lo:int,hi:int)
    requires label_stack(a,lo), lo<=hi, k<a.len(), b==a.update(k as int,b[k as int]),
        label_row(b[k as int],k,hi), kept_label_row(a[k as int],b[k as int]),
        forall |o:SiteOrigin| #[trigger] row_holds(b[k as int],o) ==>
            row_holds(a[k as int],o) || lo<=goto_entry(o),
    ensures label_stack(b,hi), kept_label_stack(a,b),
{
    assert forall |j:int| 0<=j<b.len() implies label_row(#[trigger] b[j],j as usize,hi)
        && kept_label_row(a[j],b[j]) by {
        if j!=k {
            assert(b[j]==a[j]);
            label_row_extends(a[j],j as usize,lo,hi);
        }
    }
    assert forall |i:int,j:int,o:SiteOrigin,p:SiteOrigin| 0<=i<j<b.len()
        && #[trigger] row_holds(b[i],o) && #[trigger] row_holds(b[j],p)
        implies o.pc<goto_entry(p) || p.pc<goto_entry(o) by {
        if i==k && !row_holds(a[i],o) {
            assert(a[j]==b[j]);
            row_end(a[j],j as usize,lo,p);
        } else if j==k && !row_holds(a[j],p) {
            assert(a[i]==b[i]);
            row_end(a[i],i as usize,lo,o);
        } else {
            assert(row_holds(a[i],o) && row_holds(a[j],p));
        }
    }
}

pub(crate) proof fn label_row_kept(a:kernels::Labels,b:kernels::Labels,c:kernels::Labels)
    requires kept_label_row(a,b), kept_label_row(b,c),
    ensures kept_label_row(a,c),
{
    assert forall |k:int| 0<=k<a.entries.len() implies ({
        let p=#[trigger] a.entries@[k].1; let q=#[trigger] c.entries@[k].1;
        &&& prefix(p.jumps@,q.jumps@) && prefix(p.origins@,q.origins@)
        &&& p.marked@.is_some() ==> q.marked@==p.marked@ && q.pc==p.pc
    }) by {
        let p=a.entries@[k].1; let m=b.entries@[k].1; let q=c.entries@[k].1;
        assert(prefix(p.jumps@,m.jumps@) && prefix(m.jumps@,q.jumps@));
        assert(prefix(p.origins@,m.origins@) && prefix(m.origins@,q.origins@));
        assert forall |j:int| 0<=j<p.jumps.len() implies #[trigger] q.jumps@[j]==p.jumps@[j] by { assert(m.jumps@[j]==p.jumps@[j]); }
        assert forall |j:int| 0<=j<p.origins@.len() implies #[trigger] q.origins@[j]==p.origins@[j] by { assert(m.origins@[j]==p.origins@[j]); }
    }
}

pub(crate) proof fn label_stack_kept(a:Seq<kernels::Labels>,b:Seq<kernels::Labels>,c:Seq<kernels::Labels>)
    requires kept_label_stack(a,b), kept_label_stack(b,c),
    ensures kept_label_stack(a,c),
{
    assert forall |k:int| 0<=k<a.len() implies kept_label_row(#[trigger] a[k],#[trigger] c[k]) by {
        label_row_kept(a[k],b[k],c[k]);
    }
}

proof fn pending_extends(a:LabelEntries,owner:usize,lo:int,hi:int)
    requires pending_scope(a,owner,lo), lo<=hi,
    ensures pending_scope(a,owner,hi),
{}

proof fn marked_preserves_scope(a:LabelEntries,b:LabelEntries,owner:usize,name:Seq<char>,pc:usize,k:int)
    requires pending_scope(a,owner,pc as int), marked_name(a,b,name,pc,k),
    ensures pending_scope(b,owner,pc as int),
{
    assert forall |i:int| 0<=i<a.len() implies ({
        let u=#[trigger] a[i]; let v=#[trigger] b[i];
        &&& v.0==u.0 && v.1.declaration@==u.1.declaration@ && v.1.level==u.1.level
        &&& v.1.jumps@==u.1.jumps@ && v.1.origins@==u.1.origins@
        &&& v.1.marked@.is_some() ==> v.1.marked@==Some(v.1.pc) && v.1.pc<=pc
    }) by { if i!=k { assert(a[i]==b[i]); } }
    assert forall |p:int,q:int| 0<=p<q<b.len() implies (#[trigger] b[p]).0@!=(#[trigger] b[q]).0@ by {
        assert(b[p].0==a[p].0 && b[q].0==a[q].0);
    }
    assert forall |j:int,i:int| 0<=j<b.len() && 0<=i<b[j].1.jumps.len() implies ({
        let p=b[j]; let o=#[trigger] b[j].1.origins@[i];
        &&& o.pc==p.1.jumps@[i] && o.pc<pc && o.name==p.0@ && o.scope==owner && owner<o.depth
        &&& o.level==p.1.level<=o.top
    }) by { assert(b[j].1.origins@[i]==a[j].1.origins@[i]); }
}

proof fn mark_keeps_row(a:kernels::Labels,b:kernels::Labels,owner:usize,name:Seq<char>,pc:usize,k:int)
    requires label_row(a,owner,pc as int), marked_name(a.entries@,b.entries@,name,pc,k),
        a.next_mark<=k, b.next_mark==k+1, b.opened@==a.opened@, b.frontier==a.frontier,
    ensures label_row(b,owner,pc as int), kept_label_row(a,b),
        forall |o:SiteOrigin| #[trigger] row_holds(b,o) ==> row_holds(a,o),
{
    let x=a.entries@;
    let y=b.entries@;
    reveal(row_frontier);
    marked_preserves_scope(x,y,owner,name,pc,k);
    assert forall |j:int| 0<=j<x.len() implies ({
        let u=#[trigger] x[j]; let v=#[trigger] y[j];
        &&& v.0==u.0 && v.1.level==u.1.level && v.1.jumps@==u.1.jumps@ && v.1.origins@==u.1.origins@
        &&& u.1.marked@.is_some() ==> v.1.marked@==u.1.marked@ && v.1.pc==u.1.pc
    }) by { if j!=k { assert(x[j]==y[j]); } }
    assert forall |j:int| 0<=j<y.len() && (#[trigger] y[j]).1.marked@.is_some() implies j<b.next_mark by {
        if j!=k { assert(y[j]==x[j]); }
    }
    assert forall |o:SiteOrigin| #[trigger] row_holds(b,o) implies row_holds(a,o) by {
        let j=choose |j:int| 0<=j<y.len() && (#[trigger] y[j]).1.origins@.contains(o);
        assert(y[j].1.origins@==x[j].1.origins@);
    }
}

proof fn record_keeps_row(a:kernels::Labels,b:kernels::Labels,k:int,o:SiteOrigin)
    requires label_row(a,o.scope,goto_entry(o)), recorded_site(a.entries@,b.entries@,k,o),
        o.scope<o.depth, o.level<=o.top, a.next_mark==b.next_mark && a.opened@==b.opened@,
        o.level<=a.frontier && b.frontier==a.frontier,
    ensures label_row(b,o.scope,o.pc+1), kept_label_row(a,b),
        forall |p:SiteOrigin| #[trigger] row_holds(b,p) && p!=o ==> row_holds(a,p),
{
    let x=a.entries@;
    let y=b.entries@;
    reveal(row_frontier);
    label_row_extends(a,o.scope,goto_entry(o),o.pc as int);
    recorded_preserves_scope(x,y,k,o);
    assert forall |j:int| 0<=j<x.len() implies ({
        let u=#[trigger] x[j]; let v=#[trigger] y[j];
        &&& v.0==u.0 && v.1.level==u.1.level && prefix(u.1.jumps@,v.1.jumps@) && prefix(u.1.origins@,v.1.origins@)
        &&& v.1.marked@==u.1.marked@ && v.1.pc==u.1.pc
    }) by {
        if j!=k { assert(x[j]==y[j]); }
        else {
            let u=x[j]; let v=y[j];
            assert forall |i:int| 0<=i<u.1.jumps.len() implies #[trigger] v.1.jumps@[i]==u.1.jumps@[i] by {};
            assert forall |i:int| 0<=i<u.1.origins@.len() implies #[trigger] v.1.origins@[i]==u.1.origins@[i] by {};
        }
    }
    assert forall |j:int,i:int| 0<=j<y.len() && 0<=i<y[j].1.jumps.len() implies
        b.opened@<=#[trigger] y[j].1.jumps@[i] by {
        if j==k && i==x[k].1.jumps.len() { assert(y[j].1.jumps@[i]==o.pc); }
        else { assert(y[j].1.jumps@[i]==x[j].1.jumps@[i]); }
    }
    assert forall |j:int,i:int| 0<=j<y.len() && 0<=i<y[j].1.origins@.len()
        implies 0<=goto_entry(#[trigger] y[j].1.origins@[i]) by {
        if j==k && i==x[k].1.origins@.len() { assert(y[j].1.origins@[i]==o); }
        else { assert(y[j].1.origins@[i]==x[j].1.origins@[i]); }
    }
    assert forall |j:int,i:int,l:int| 0<=j<y.len() && 0<=i<y[j].1.origins@.len() && 0<=l<y.len()
        && (#[trigger] y[j].1.origins@[i]).level<y[j].1.origins@[i].top
        implies !(#[trigger] y[l]).1.jumps@.contains(goto_entry(y[j].1.origins@[i]) as usize) by {
        let q=y[j].1.origins@[i];
        let pc=goto_entry(q) as usize;
        if j==k && i==x[k].1.origins@.len() {
            assert(q==o && pc<o.pc);
            if y[l].1.jumps@.contains(pc) {
                assert(x[l].1.jumps@.contains(pc));
                let m=choose |m:int| 0<=m<x[l].1.jumps.len() && #[trigger] x[l].1.jumps@[m]==pc;
                assert(x[l].1.origins@[m].pc==pc && x[l].1.origins@[m].pc<goto_entry(o));
            }
        } else {
            assert(q==x[j].1.origins@[i] && q.pc<goto_entry(o) && pc<o.pc);
            if y[l].1.jumps@.contains(pc) { assert(x[l].1.jumps@.contains(pc)); }
        }
    }
    assert forall |p:SiteOrigin| #[trigger] row_holds(b,p) implies p==o || row_holds(a,p) by {
        let j=choose |j:int| 0<=j<y.len() && (#[trigger] y[j]).1.origins@.contains(p);
        if j==k { assert(y[j].1.origins@==x[j].1.origins@.push(o)); }
        else { assert(y[j]==x[j]); }
        if p!=o { assert(x[j].1.origins@.contains(p)); }
    }
}

#[verifier::spinoff_prover]
pub(super) proof fn recorded_preserves_scope(a:LabelEntries,b:LabelEntries,k:int,o:SiteOrigin)
    requires pending_scope(a,o.scope,o.pc as int), recorded_site(a,b,k,o), o.scope<o.depth, o.level<=o.top,
    ensures pending_scope(b,o.scope,o.pc+1),
{
    assert forall |p:int,q:int| 0<=p<q<b.len() implies (#[trigger] b[p]).0@!=(#[trigger] b[q]).0@ by {
        assert(b[p].0==a[p].0 && b[q].0==a[q].0);
    }
    assert forall |j:int,i:int| 0<=j<b.len() && 0<=i<b[j].1.jumps.len() implies ({
        let p=b[j];
        let z=#[trigger] b[j].1.origins@[i];
        &&& z.pc==p.1.jumps@[i] && z.pc<o.pc+1 && z.name==p.0@ && z.scope==o.scope && z.scope<z.depth
        &&& z.level==p.1.level<=z.top
    }) by {
        if j==k {
            if i<a[k].1.jumps.len() {
                assert(b[k].1.origins@[i]==a[k].1.origins@[i]);
                assert(b[k].1.jumps@[i]==a[k].1.jumps@[i]);
            } else { assert(i==a[k].1.jumps.len()); }
        }
    }
    assert forall |p:int,q:int,pc:usize| 0<=p<b.len() && 0<=q<b.len() && p!=q
        && #[trigger] b[p].1.jumps@.contains(pc) implies !(#[trigger] b[q].1.jumps@.contains(pc)) by {
        if b[q].1.jumps@.contains(pc) {
            if pc==o.pc {
                let j=if p==k {q} else {p};
                assert(a[j].1.jumps@.contains(pc));
                let n=choose |i:int| 0<=i<a[j].1.jumps.len() && a[j].1.jumps@[i]==pc;
                assert(a[j].1.origins@[n].pc==pc && a[j].1.origins@[n].pc<o.pc);
            } else { assert(a[p].1.jumps@.contains(pc) && a[q].1.jumps@.contains(pc)); }
        }
    }
}

pub(crate) closed spec fn patched_label(a:Seq<u32>,b:Seq<u32>,jumps:Seq<usize>,target:int) -> bool {
    &&& a.len()==b.len()<=usize::MAX
    &&& forall |p:int| 0<=p<a.len() ==> {
        let w=#[trigger] b[p];
        if jumps.contains(p as usize) { tag(w)==56 && p+1+delta(w)==target }
        else { w==a[p] }
    }
}

pub(super) proof fn patch_next(a:Seq<u32>,mid:Seq<u32>,b:Seq<u32>,jumps:Seq<usize>,i:int,target:int)
    requires 0<=i<jumps.len(), jumps[i]<a.len()==b.len(), patched_label(a,mid,jumps.take(i),target),
        b==mid.update(jumps[i] as int,b[jumps[i] as int]),
        tag(b[jumps[i] as int])==56, jumps[i]+1+delta(b[jumps[i] as int])==target,
    ensures patched_label(a,b,jumps.take(i+1),target),
{
    assert(jumps.take(i+1) =~= jumps.take(i).push(jumps[i]));
    assert forall |p:int| 0<=p<a.len() implies {
        let w=#[trigger] b[p];
        if jumps.take(i+1).contains(p as usize) { tag(w)==56 && p+1+delta(w)==target }
        else { w==a[p] }
    } by {
        let before=jumps.take(i);
        let after=jumps.take(i+1);
        let site=p as usize;
        if after.contains(site) {
            let k=choose |k:int| 0<=k<after.len() && after[k]==site;
            if k<i { assert(before[k]==site); } else { assert(site==jumps[i]); }
        }
        if before.contains(site) {
            let k=choose |k:int| 0<=k<before.len() && before[k]==site;
            assert(after[k]==site);
        }
        if p==jumps[i] { assert(after[i]==site); }
        else { assert(b[p]==mid[p]); }
    }
}

pub(crate) closed spec fn scope_sites(pairs:Set<(String,kernels::Label)>,code:Seq<u32>,start:usize) -> bool {
    &&& forall |p:(String,kernels::Label)| #[trigger] pairs.contains(p) ==>
        p.1.marked@==Some(p.1.pc) && p.1.origins@.len()==p.1.jumps.len()
    &&& forall |p:(String,kernels::Label),i:int| #[trigger] pairs.contains(p) && 0<=i<p.1.jumps.len() ==> {
        let pc=#[trigger] p.1.jumps@[i];
        let o=p.1.origins@[i];
        &&& start<=pc<code.len()
        &&& o.pc==pc && o.name==p.0@ && o.scope<o.depth && o.level==p.1.level<=o.top
    }
    &&& forall |p:(String,kernels::Label),q:(String,kernels::Label)|
        #[trigger] pairs.contains(p) && #[trigger] pairs.contains(q) && p.0@==q.0@ ==> p==q
    &&& forall |p:(String,kernels::Label),q:(String,kernels::Label),k:usize|
        #[trigger] pairs.contains(p) && #[trigger] pairs.contains(q) && p!=q && #[trigger] p.1.jumps@.contains(k) ==>
            !q.1.jumps@.contains(k)
}

pub(super) proof fn finished_scope(a:LabelEntries,owner:usize,code:Seq<u32>,start:usize)
    requires pending_scope(a,owner,code.len() as int),
        forall |j:int| 0<=j<a.len() ==> (#[trigger] a[j]).1.marked@.is_some(),
        forall |j:int,i:int| 0<=j<a.len() && 0<=i<a[j].1.jumps.len() ==> start<=#[trigger] a[j].1.jumps@[i],
    ensures scope_sites(a.to_set(),code,start), a.no_duplicates(),
        forall |j:int,i:int| 0<=j<a.len() && 0<=i<a[j].1.jumps.len() ==> start<=#[trigger] a[j].1.jumps@[i]<code.len(),
{
    assert forall |p:(String,kernels::Label)| #[trigger] a.to_set().contains(p) implies
        p.1.marked@==Some(p.1.pc) && p.1.origins@.len()==p.1.jumps.len() by {
        let j=choose |j:int| 0<=j<a.len() && #[trigger] a[j]==p;
        assert(a[j]==p);
    }
    assert forall |p:(String,kernels::Label),i:int| #[trigger] a.to_set().contains(p) && 0<=i<p.1.jumps.len() implies ({
        let pc=#[trigger] p.1.jumps@[i];
        let o=p.1.origins@[i];
        &&& start<=pc<code.len()
        &&& o.pc==pc && o.name==p.0@ && o.scope<o.depth && o.level==p.1.level<=o.top
    }) by { let j=choose |j:int| 0<=j<a.len() && #[trigger] a[j]==p; assert(a[j].1.origins@[i]==p.1.origins@[i]); }
    assert forall |p:(String,kernels::Label),q:(String,kernels::Label)|
        #[trigger] a.to_set().contains(p) && #[trigger] a.to_set().contains(q) && p.0@==q.0@
        implies p==q by {
        let j=choose |j:int| 0<=j<a.len() && #[trigger] a[j]==p;
        let k=choose |k:int| 0<=k<a.len() && #[trigger] a[k]==q;
        assert(j==k);
    }
    assert forall |p:(String,kernels::Label),q:(String,kernels::Label),pc:usize|
        #[trigger] a.to_set().contains(p) && #[trigger] a.to_set().contains(q) && p!=q && #[trigger] p.1.jumps@.contains(pc)
        implies !q.1.jumps@.contains(pc) by {
        let j=choose |j:int| 0<=j<a.len() && #[trigger] a[j]==p;
        let k=choose |k:int| 0<=k<a.len() && #[trigger] a[k]==q;
        assert(j!=k && a[j].1.jumps@.contains(pc));
    }
    assert forall |j:int,i:int| 0<=j<a.len() && 0<=i<a[j].1.jumps.len()
        implies start<=#[trigger] a[j].1.jumps@[i]<code.len() by {
        assert(a[j].1.origins@[i].pc==a[j].1.jumps@[i]);
    }
}

pub(super) closed spec fn owns_site(pairs:Set<(String,kernels::Label)>,pc:usize) -> bool {
    exists |p:(String,kernels::Label)| #[trigger] pairs.contains(p) && p.1.jumps@.contains(pc)
}

pub(super) proof fn owned_origin(pairs:Set<(String,kernels::Label)>,raw:Seq<u32>,start:usize,pc:usize) -> (o:SiteOrigin)
    requires scope_sites(pairs,raw,start), owns_site(pairs,pc),
    ensures bound_goto(pairs,o), o.pc==pc,
{
    let p=choose |p:(String,kernels::Label)| #[trigger] pairs.contains(p) && p.1.jumps@.contains(pc);
    let j=choose |j:int| 0<=j<p.1.jumps.len() && #[trigger] p.1.jumps@[j]==pc;
    let o=p.1.origins@[j];
    assert(p.1.origins@.contains(o));
    super::statement::source_layout::owned_by_label(pairs,p,o);
    o
}

proof fn patch_prefix(labels:LabelEntries,a:Seq<u32>,b:Seq<u32>,start:usize)
    requires patched_scope(a,b,labels.to_set()),
        forall |j:int,i:int| 0<=j<labels.len() && 0<=i<labels[j].1.jumps.len() ==> start<=#[trigger] labels[j].1.jumps@[i],
    ensures a.len()==b.len(), forall |i:int| 0<=i<start && i<a.len() ==> #[trigger] b[i]==a[i],
{
    assert forall |i:int| 0<=i<start && i<a.len() implies #[trigger] b[i]==a[i] by {
        if owns_site(labels.to_set(),i as usize) {
            let p=choose |p:(String,kernels::Label)| #[trigger] labels.to_set().contains(p) && p.1.jumps@.contains(i as usize);
            let j=choose |j:int| 0<=j<labels.len() && #[trigger] labels[j]==p;
            let n=choose |n:int| 0<=n<p.1.jumps.len() && #[trigger] p.1.jumps@[n]==i;
            assert(labels[j].1.jumps@[n]==i);
        }
    }
}

pub(crate) closed spec fn keeps_goto_closes(raw:Seq<u32>,code:Seq<u32>,pairs:Set<(String,kernels::Label)>) -> bool {
    forall |p:(String,kernels::Label),o:SiteOrigin| #[trigger] pairs.contains(p) && #[trigger] p.1.origins@.contains(o)
        && o.level<o.top ==> code[goto_entry(o)]==raw[goto_entry(o)]
}

proof fn patch_keeps_goto_closes(entries:LabelEntries,raw:Seq<u32>,code:Seq<u32>,start:usize)
    requires clear_closers(entries), patched_scope(raw,code,entries.to_set()),
        scope_sites(entries.to_set(),raw,start),
    ensures keeps_goto_closes(raw,code,entries.to_set()),
{
    let pairs=entries.to_set();
    assert forall |p:(String,kernels::Label),o:SiteOrigin| #[trigger] pairs.contains(p) && #[trigger] p.1.origins@.contains(o)
        && o.level<o.top implies code[goto_entry(o)]==raw[goto_entry(o)] by {
        let k=choose |k:int| 0<=k<entries.len() && #[trigger] entries[k]==p;
        let i=choose |i:int| 0<=i<p.1.origins@.len() && #[trigger] p.1.origins@[i]==o;
        let at=goto_entry(o);
        assert(0<=at<raw.len()) by {
            assert(p.1.origins@.len()==p.1.jumps.len());
            assert(p.1.jumps@[i]==o.pc && o.pc<raw.len());
        }
        if owns_site(pairs,at as usize) {
            let q=choose |q:(String,kernels::Label)| #[trigger] pairs.contains(q) && q.1.jumps@.contains(at as usize);
            let j=choose |j:int| 0<=j<entries.len() && #[trigger] entries[j]==q;
            assert(!entries[j].1.jumps@.contains(at as usize));
        }
    }
}

pub(crate) closed spec fn patched_scope(raw:Seq<u32>,code:Seq<u32>,pairs:Set<(String,kernels::Label)>) -> bool {
    &&& raw.len()==code.len()
    &&& forall |p:(String,kernels::Label),k:usize| #[trigger] pairs.contains(p) && #[trigger] p.1.jumps@.contains(k) ==>
        0<=k<code.len() && tag(code[k as int])==56 && k+1+delta(code[k as int])==p.1.pc
    &&& forall |k:int| 0<=k<code.len() && !owns_site(pairs,k as usize) ==> #[trigger] code[k]==raw[k]
}

pub(super) proof fn label_patch_width(raw:Seq<u32>,code:Seq<u32>,pairs:Set<(String,kernels::Label)>)
    requires patched_scope(raw,code,pairs),
    ensures raw.len()==code.len(),
{}

pub(super) proof fn patched_named_words(raw:Seq<u32>,code:Seq<u32>,pairs:Set<(String,kernels::Label)>,start:usize,o:SiteOrigin)
    requires patched_scope(raw,code,pairs), scope_sites(pairs,raw,start), keeps_goto_closes(raw,code,pairs), bound_goto(pairs,o),
    ensures tag(code[o.pc as int])==56,
        o.level<o.top ==> code[goto_entry(o)]==raw[goto_entry(o)],
{
    let p=choose |p:(String,kernels::Label)| #[trigger] pairs.contains(p) && p.1.origins@.contains(o);
    let j=choose |j:int| 0<=j<p.1.origins@.len() && #[trigger] p.1.origins@[j]==o;
    assert(p.1.origins@.len()==p.1.jumps.len() && p.1.jumps@[j]==o.pc);
    assert(p.1.jumps@.contains(o.pc));
}

// Closing the last row patches its JMPs, not a word reserved by any row
// that remains active. In particular an outward goto is still parked.
#[verifier::spinoff_prover]
pub(super) proof fn outer_words_unchanged(s:Seq<kernels::Labels>,raw:Seq<u32>,code:Seq<u32>)
    requires s.len()>0, s.len()<=usize::MAX, label_stack(s,raw.len() as int),
        patched_scope(raw,code,s.last().entries@.to_set()),
    ensures forall |o:SiteOrigin| #[trigger] stack_holds(s.drop_last(),o) ==> ({
        &&& code[o.pc as int]==raw[o.pc as int]
        &&& code[goto_entry(o)]==raw[goto_entry(o)]
    }),
{
    let k=s.len()-1;
    let row=s.last();
    assert(row==s[k]);
    assert forall |o:SiteOrigin| #[trigger] stack_holds(s.drop_last(),o) implies ({
        &&& code[o.pc as int]==raw[o.pc as int] && code[goto_entry(o)]==raw[goto_entry(o)]
    }) by {
        let i=o.scope as int;
        assert(s.drop_last()[i]==s[i]);
        row_end(s[i],o.scope,raw.len() as int,o);
        assert(0<=goto_entry(o)) by {
            let j=choose |j:int| 0<=j<s[i].entries.len() && (#[trigger] s[i].entries@[j]).1.origins@.contains(o);
            let os=s[i].entries@[j].1.origins@;
            let n=choose |n:int| 0<=n<os.len() && #[trigger] os[n]==o;
        }
        assert forall |at:int| goto_entry(o)<=at<=o.pc implies !(#[trigger] owns_site(row.entries@.to_set(),at as usize)) by {
            if owns_site(row.entries@.to_set(),at as usize) {
                let q=choose |q:(String,kernels::Label)| #[trigger] row.entries@.to_set().contains(q) && q.1.jumps@.contains(at as usize);
                let j=choose |j:int| 0<=j<row.entries.len() && #[trigger] row.entries@[j]==q;
                let n=choose |n:int| 0<=n<q.1.jumps.len() && #[trigger] q.1.jumps@[n]==at;
                let p=q.1.origins@[n];
                assert(q.1.origins@.len()==q.1.jumps.len() && p.pc==at);
                assert(row_holds(row,p));
                assert(o.pc<goto_entry(p) || p.pc<goto_entry(o));
            }
        }
    }
}

pub(super) proof fn unowned_patch_word(raw:Seq<u32>,patched:Seq<u32>,pairs:Set<(String,kernels::Label)>,pc:int)
    requires patched_scope(raw,patched,pairs), 0<=pc<patched.len(), !owns_site(pairs,pc as usize),
    ensures patched[pc]==raw[pc],
{}

#[verifier::spinoff_prover]
pub(super) proof fn patch_scope_next(raw:Seq<u32>,before:Seq<u32>,after:Seq<u32>,order:Seq<(String,kernels::Label)>,
    n:nat,pairs:Set<(String,kernels::Label)>,start:usize)
    requires n<order.len(), pairs==order.to_set(), order.no_duplicates(), scope_sites(pairs,raw,start),
        patched_scope(raw,before,order.take(n as int).to_set()),
        patched_label(before,after,order[n as int].1.jumps@,order[n as int].1.pc as int),
    ensures patched_scope(raw,after,order.take(n as int+1).to_set()),
{
    let old=order.take(n as int).to_set();
    let next=order[n as int];
    let seen=order.take(n as int+1).to_set();
    assert(order.take(n as int+1) =~= order.take(n as int).push(next));
    order.take(n as int).lemma_push_to_set_commute(next);
    assert(seen =~= old.insert(next));
    assert(pairs.contains(next));
    assert(!old.contains(next)) by {
        if old.contains(next) {
            let index=choose |i:int| 0<=i<n && order.take(n as int)[i]==next;
            assert(order[index]==order[n as int]);
        }
    }
    assert forall |p:(String,kernels::Label),k:usize| #[trigger] seen.contains(p) && #[trigger] p.1.jumps@.contains(k) implies
        0<=k<after.len() && tag(after[k as int])==56 && k+1+delta(after[k as int])==p.1.pc by {
        if p==next {
            let i=choose |i:int| 0<=i<p.1.jumps.len() && p.1.jumps@[i]==k;
            assert(pairs.contains(p));
            assert(start<=p.1.jumps@[i]<raw.len());
        } else {
            assert(old.contains(p));
            let index=choose |i:int| 0<=i<n && order.take(n as int)[i]==p;
            assert(order[index]==p && pairs.contains(p) && pairs.contains(next));
            assert(!next.1.jumps@.contains(k));
            assert(after[k as int]==before[k as int]);
        }
    }
    assert forall |k:int| 0<=k<after.len() && !owns_site(seen,k as usize) implies #[trigger] after[k]==raw[k] by {
        let pc=k as usize;
        if owns_site(old,pc) {
            let p=choose |p:(String,kernels::Label)| #[trigger] old.contains(p) && p.1.jumps@.contains(pc);
            assert(seen.contains(p));
            assert(owns_site(seen,pc));
        }
        if next.1.jumps@.contains(pc) {
            assert(seen.contains(next));
            assert(owns_site(seen,pc));
        }
        assert(after[k]==before[k] && before[k]==raw[k]);
    }
    assert(raw.len()==before.len()==after.len());
    assert(patched_scope(raw,after,seen)) by { reveal(patched_scope); }
}

pub(crate) closed spec fn goto_words(a:Gen,b:Gen,level:int,pc:int) -> bool {
    &&& control_grows(a,b) && 0<=level<=a.top
    &&& tag(b.code[pc])==56
    &&& if level<a.top {
        pc==a.code.len()+1 && b.code.len()==pc+1 && word(b.code[pc-1],54,level,0,0,false)
    } else {
        pc==a.code.len() && b.code.len()==pc+2 && word(b.code[pc+1],54,0,1,0,false)
    }
}

proof fn attach_origin(a:Gen,b:Gen,c:Gen,o:SiteOrigin)
    requires goto_words(a,b,o.level as int,o.pc as int),
        c==(Gen {goto_sites:a.goto_sites.push(o),..b}),
    ensures goto_words(a,c,o.level as int,o.pc as int),
{
    assert forall |i:int| 0<=i<a.goto_sites.len() implies #[trigger] c.goto_sites[i]==a.goto_sites[i] by {};
}

pub(super) proof fn goto_word_view(a:Gen,b:Gen,level:int,pc:int)
    requires goto_words(a,b,level,pc),
    ensures control_grows(a,b), 0<=level<=a.top, 0<=pc<b.code.len(), tag(b.code[pc])==56,
        if level<a.top {pc==a.code.len()+1 && b.code.len()==pc+1 && word(b.code[pc-1],54,level,0,0,false)}
            else {pc==a.code.len() && b.code.len()==pc+2},
{}

pub(super) proof fn emitted_goto(a:Gen,mid:Gen,j:Gen,b:Gen,level:int,pc:int)
    requires 0<=level<=a.top,
        if level<a.top { emitted(a,mid,54,level,0,0,false) } else { mid==a && grows(a,a) },
        pc==mid.code.len(), pushed(mid,j,j.code.last()), tag(j.code.last())==56,
        if level==a.top { emitted(j,b,54,0,1,0,false) } else { b==j },
    ensures goto_words(a,b,level,pc),
{
    grown(a,mid,j);
    if level==a.top { grown(a,j,b); }
    assert(b.code[pc]==j.code.last());
}

// A named edge retains its name until the declaring block handles it.
// This judgment handles one resolved edge, not label search or unwind.
closed spec fn named_exit(jump:Stmt,label:Stmt,level:int,target:int,s:Store) -> Option<(Store,int)> {
    match (jump,label) {
        (Stmt::Goto(from),Stmt::Label(to)) if from@==to@ && 0<=level<=s.locals.len() =>
            Some((Store { locals:s.locals.take(level),..s },target)),
        _ => None,
    }
}

// Entries to the suffix have no live capture or close callback modeled
// there. Under that projection, CLOSE only removes source-scope slots.
#[verifier::spinoff_prover]
proof fn resolved_goto_reaches_label(a:Gen,b:Gen,jump:Stmt,label:Stmt,level:int,pc:int,target:int,
    sites:Seq<usize>,original:Seq<u32>,code:Seq<u32>,x:Ctx,c:Snapshot)
    requires goto_words(a,b,level,pc), patched_label(original,code,sites,target),
        prefix(b.code,original), sites.contains(pc as usize),
        forall |i:int| 0<=i<sites.len() ==> tag(#[trigger] original[sites[i] as int])==56,
        0<=target<code.len(), c.3==a.code.len(), a.top<=x.l.regs.len()<=c.0.len(),
        level<a.top ==> detached(&x.l,level) && super::super::super::capture::detached(&x.l,level)
            && !close_pending(c.1,level),
        named_exit(jump,label,level,target,store(a,x,c)).is_some(),
    ensures reaches(x.l,code,c,(c.0,c.1,c.2,target)),
        named_exit(jump,label,level,target,store(a,x,c))==Some((Store {
            locals:c.0.take(level),..store(a,x,c)
        },target)),
{
    hide(goto_words);
    goto_word_view(a,b,level,pc);
    let at=(c.0,c.1,c.2,pc);
    if level<a.top {
        assert(original[pc-1]==b.code[pc-1]);
        if sites.contains((pc-1) as usize) {
            let i=choose |i:int| 0<=i<sites.len() && sites[i]==(pc-1) as usize;
            assert(tag(original[sites[i] as int])==56);
        }
        assert(code[pc-1]==original[pc-1]);
        let regs=c.0.take(x.l.regs.len() as int);
        assert(regs+c.0.skip(x.l.regs.len() as int) =~= c.0);
        once(x.l,code,c);
        assert(transition(&x.l,c.0,c.1,c.2,c.3,code)==at);
    } else {
        assert(c==at);
        stay(x.l,code,c);
    }
    jump_at(x.l,code,at,target);
    join(x.l,code,c,at,(c.0,c.1,c.2,target));
    assert(c.0.take(a.top).take(level) =~= c.0.take(level));
}

pub(super) proof fn jump_at(l:Layout,code:Seq<u32>,d:Snapshot,at:int)
    requires 0<=d.3<code.len(), 0<=at<code.len(), l.regs.len()<=d.0.len(),
        tag(code[d.3])==56, d.3+1+delta(code[d.3])==at,
    ensures reaches(l,code,d,(d.0,d.1,d.2,at)), world_trace(l,d,code,1)==Some((d.0,d.1,d.2,at)),
{
    assert(d.0.take(l.regs.len() as int)+d.0.skip(l.regs.len() as int) =~= d.0);
    once(l,code,d);
    assert(world_trace(l,d,code,1)==Some((d.0,d.1,d.2,at)));
}

// A close is an external boundary. Once Closing supplies its outgoing
// state at the recorded site, the patched JMP must take that state to
// the marked PC without another write, whether the close had effects or not.
proof fn transfer_after_closing(a:Seq<u32>,b:Seq<u32>,sites:Seq<usize>,site:int,at:int,l:Layout,d:Snapshot)
    requires patched_label(a,b,sites,at), 0<=site<b.len(), 0<=at<b.len(), sites.contains(site as usize),
        d.3==site, l.regs.len()<=d.0.len(),
    ensures reaches(l,b,d,(d.0,d.1,d.2,at)),
{
    assert(tag(b[site])==56 && site+1+delta(b[site])==at);
    jump_at(l,b,d,at);
}

// The declaring label supplies the scope frontier. The source's named
// jump keeps that name through a successful close, but an error aborts it.
closed spec fn goto_after_close(name:Seq<char>,level:usize,s:Store) -> Option<(Outcome,Store)> {
    match leave_jump(level as int,s) {
        Some((Outcome::Normal,t)) => Some((Outcome::Goto(name,t),t)),
        other => other,
    }
}

proof fn goto_close_word(a:Gen,b:Gen,level:usize,pc:int,target:int,
    sites:Seq<usize>,original:Seq<u32>,code:Seq<u32>)
    requires level<a.top, goto_words(a,b,level as int,pc), prefix(b.code,original),
        patched_label(original,code,sites,target),
        forall |i:int| 0<=i<sites.len() ==> tag(#[trigger] original[sites[i] as int])==56,
    ensures 0<=pc-1<code.len(), word(code[pc-1],54,level as int,0,0,false),
{
    assert(original[pc-1]==b.code[pc-1]);
    if sites.contains((pc-1) as usize) {
        let i=choose |i:int| 0<=i<sites.len() && sites[i]==(pc-1) as usize;
        assert(tag(original[sites[i] as int])==56);
    }
    assert(code[pc-1]==original[pc-1]);
}

#[verifier::spinoff_prover]
proof fn reached_goto_close(a:Gen,b:Gen,name:Seq<char>,level:usize,pc:int,target:int,
    sites:Seq<usize>,original:Seq<u32>,code:Seq<u32>,x:Ctx,c:Snapshot) -> (d:Snapshot)
    requires goto_words(a,b,level as int,pc), patched_label(original,code,sites,target),
        prefix(b.code,original), sites.contains(pc as usize),
        forall |i:int| 0<=i<sites.len() ==> tag(#[trigger] original[sites[i] as int])==56,
        0<=target<code.len(), c.3==a.code.len(), a.top<=x.l.regs.len()<=c.0.len(),
        goto_after_close(name,level,store(a,x,c)).is_some(),
    ensures ({
        let (o,s)=goto_after_close(name,level,store(a,x,c)).unwrap();
        &&& reaches(x.l,code,c,d) && d.0.take(level as int)==s.locals && heap(x.l,d)==store_heap(s)
        &&& d.3==if o is Raised {-1int} else {target}
    }),
{
    let s=store(a,x,c);
    let (out,post)=goto_after_close(name,level,s).unwrap();
    super::statement::leave_jump_view(level,s);
    let at=if level<a.top {
        goto_close_word(a,b,level,pc,target,sites,original,code);
        let reply=drain_scope(level,s.locals,store_heap(s),None).unwrap();
        let regs=c.0.take(x.l.regs.len() as int);
        assert(regs.take(a.top) =~= s.locals);
        drain_prefix(level,regs,s.locals,store_heap(s),None,reply);
        drained_step(x.l,code,c,level as int,reply)
    } else {
        stay(x.l,code,c);
        c
    };
    assert(at.0.take(level as int) =~= post.locals);
    assert(heap(x.l,at)==store_heap(post));
    if out is Raised { at } else {
        assert(at.3==pc);
        transfer_after_closing(original,code,sites,pc,target,x.l,at);
        let d=(at.0,at.1,at.2,target);
        join(x.l,code,c,at,d);
        d
    }
}

// A nonlocal goto uses the very same CLOSE projection as a lexical exit.
// The following JMP only changes PC; it cannot reattach the held cells.
#[verifier::spinoff_prover]
proof fn goto_leaves_scope<R:crate::aliasing::Detach>(a:Gen,b:Gen,name:Seq<char>,level:usize,pc:int,target:int,
    code:Seq<u32>,x:Ctx,c:Snapshot,before:R,detached:R,held:Seq<int>) -> (d:Snapshot)
    requires level<a.top, goto_words(a,b,level as int,pc),
        0<=pc-1<pc<code.len(), 0<=target<code.len(),
        word(code[pc-1],54,level as int,0,0,false), tag(code[pc])==56, pc+1+delta(code[pc])==target,
        c.3==a.code.len(), a.top<=x.l.regs.len()<=c.0.len(), goto_after_close(name,level,store(a,x,c)).is_some(),
        before.ids().len()==x.l.regs.len(), crate::aliasing::released(before,detached,level as int,before.ids().len() as int),
        forall |i:int| 0<=i<held.len() ==> before.heap().dom().contains(#[trigger] held[i]),
    ensures ({
        let (o,s)=goto_after_close(name,level,store(a,x,c)).unwrap();
        &&& reaches(x.l,code,c,d) && d.3==if o is Raised {-1int} else {target}
        &&& (d.0.take(level as int),heap(x.l,d),super::statement::held_cells(detached,held))
            ==(s.locals,store_heap(s),super::statement::held_cells(before,held))
        &&& detached.ids().take(level as int)==before.ids().take(level as int)
        &&& forall |i:int| level<=i<detached.ids().len() ==> !before.heap().dom().contains(#[trigger] detached.ids()[i])
    }),
{
    use super::statement::{ended_here, leave_store, scope_projection};
    let entry=Gen{top:level as int,..a};
    let after_close=Gen{code:b.code.take(pc),..entry};
    let live=store(a,x,c);
    ended_here(a,x,code,c);
    super::statement::leave_jump_view(level,live);
    let (o,s)=leave_store(level,live).unwrap();
    let d=scope_projection(entry,a,after_close,x,code,c,c,live,target,before,detached,held);
    assert(goto_after_close(name,level,live)==Some((if o is Normal {Outcome::Goto(name,s)} else {o},s)));
    if o is Raised { d } else {
        assert(d.3==pc);
        jump_at(x.l,code,d,target);
        let f=(d.0,d.1,d.2,target);
        join(x.l,code,c,d,f);
        f
    }
}

proof fn scoped_goto_words(a:Gen,b:Gen,pc:usize,label:(String,kernels::Label),
    all:Set<(String,kernels::Label)>,raw:Seq<u32>,code:Seq<u32>)
    requires all.contains(label), label.1.jumps@.contains(pc), patched_scope(raw,code,all),
        goto_words(a,b,label.1.level as int,pc as int), prefix(b.code,raw),
        forall |p:(String,kernels::Label),k:usize| #[trigger] all.contains(p) && #[trigger] p.1.jumps@.contains(k) ==>
            tag(raw[k as int])==56,
    ensures pc<code.len(), tag(code[pc as int])==56, pc+1+delta(code[pc as int])==label.1.pc,
        label.1.level<a.top ==> 0<=pc-1 && word(code[(pc-1) as int],54,label.1.level as int,0,0,false),
{
    if label.1.level<a.top {
        let i=pc as int-1;
        assert(raw[i]==b.code[i]);
        if owns_site(all,i as usize) {
            let p=choose |p:(String,kernels::Label)| #[trigger] all.contains(p) && p.1.jumps@.contains(i as usize);
            assert(tag(raw[i])==56);
        }
        assert(code[i]==raw[i]);
    }
}

// The declaring scope resolves the pending edge. Keep the entire jump-site
// bank for CLOSE, even when the source outcome has crossed several blocks.
#[verifier::spinoff_prover]
proof fn resolve_pending<R:crate::aliasing::Detach>(a:Gen,b:Gen,p:PendingGoto<R>,target:int,
    code:Seq<u32>,x:Ctx,detached:R,held:Seq<int>) -> (d:Snapshot)
    requires pending_frame(p,x), p.site.top==a.top,
        goto_words(a,b,p.site.level as int,p.site.pc as int),
        0<=target<code.len(), 0<=p.site.pc<code.len(),
        tag(code[p.site.pc as int])==56 && p.site.pc+1+delta(code[p.site.pc as int])==target,
        p.site.level<a.top ==> word(code[goto_entry(p.site)],54,p.site.level as int,0,0,false),
        leave_jump(p.site.level as int,p.live).is_some(),
        if p.site.level<a.top {crate::aliasing::released(p.cells,detached,p.site.level as int,p.cells.ids().len() as int)}
            else {detached==p.cells},
        forall |j:int| 0<=j<held.len() ==> p.cells.heap().dom().contains(#[trigger] held[j]),
    ensures ({
        let (o,s)=leave_jump(p.site.level as int,p.live).unwrap();
        &&& reaches(x.l,code,p.frame,d) && d.3==if o is Raised {-1int} else {target}
        &&& (d.0.take(p.site.level as int),heap(x.l,d),super::statement::held_cells(detached,held))
            ==(s.locals,store_heap(s),super::statement::held_cells(p.cells,held))
        &&& detached.ids().take(p.site.level as int)==p.cells.ids().take(p.site.level as int)
    }),
{
    let pc=p.site.pc;
    let level=p.site.level;
    let c=p.frame;
    assert(c.3==a.code.len());
    assert(store(a,x,c)==p.live);
    super::statement::leave_jump_view(level,p.live);
    if level<a.top {
        goto_leaves_scope(a,b,p.site.name,level,pc as int,target,code,x,c,p.cells,detached,held)
    } else {
        jump_at(x.l,code,c,target);
        (c.0,c.1,c.2,target)
    }
}

// Goto arm of walk_edges. An inner statement may leave a pending goto;
// only its declaring block binds it to a successor in the source layout.
#[verifier::spinoff_prover]
proof fn pending_goto_edge<R:crate::aliasing::Detach>(p:PendingGoto<R>,
    ast:Block,layout:LayoutBlock,path:Seq<int>,at:int,to:int,g:Scope,s:Store,h:Scope,t:Store,fuel:nat,
    code:Seq<u32>,x:Ctx,from:Snapshot,input:ScopeInputs<R>,detached:R,held:Seq<int>) -> (d:Snapshot)
    requires pending_frame(p,x), reaches(x.l,code,from,p.frame),
        0<=at<ast.len(), fuel>0,
        super::statement::step_in(ast@[at],g,x,s,true)==Some((h,Outcome::Goto(p.site.name,p.live),t)),
        layout_block(ast,layout), path.len()>0 && path[0]==at,
        layout_at(layout,path).is_some() && layout_at(layout,path).unwrap().jump==Some(p.site),
        p.scopes==scope_records(ast,layout,path,x,input),
        label_index(ast@,p.site.name)==Some(to), 0<=to<ast.len(),
        prefix(layout.image.unwrap().patched,code), layout.right<code.len(),
        leave_jump(p.site.level as int,p.live).is_some(),
        if p.site.level<p.site.top {crate::aliasing::released(p.cells,detached,p.site.level as int,p.cells.ids().len() as int)}
            else {detached==p.cells},
        forall |j:int| 0<=j<held.len() ==> p.cells.heap().dom().contains(#[trigger] held[j]),
    ensures ({
        let (o,u)=leave_jump(p.site.level as int,p.live).unwrap();
        let m=layout.image.unwrap();
        let target=super::statement::lexical_prefix(ast@,label_frontier(ast@,to,m.repeat),m.entry.scope,m.entry.top);
        &&& reaches(x.l,code,from,d)
        &&& d.3==if o is Raised {-1int} else if to+1==ast.len() {layout.right} else {layout.sites[to+1].left}
        &&& (d.0.take(p.site.level as int),heap(x.l,d),super::statement::held_cells(detached,held))
            ==(u.locals,store_heap(u),super::statement::held_cells(p.cells,held))
        &&& detached.ids().take(p.site.level as int)==p.cells.ids().take(p.site.level as int)
        &&& forall |j:int| 0<=j<p.scopes.len() ==> ({let e=#[trigger] p.scopes[j];
            let n=if e.cells.len()<p.site.level {e.cells.len() as int} else {p.site.level as int};
            &&& e.cells.take(n)==detached.ids().take(n)
            &&& recorded_escape(e,x,p.site.name,p.live)
        })
        &&& super::statement::label_walk(ast,m.entry.scope,m.entry.top,m.repeat,at,g,x,s,fuel)==
            if o is Normal {super::statement::label_walk(ast,m.entry.scope,m.entry.top,m.repeat,to+1,target,x,u,(fuel-1) as nat)}
            else {Some((target,o,u))}
    }),
{
    use super::statement::source_layout::{layout_emitted,layout_goto_owner,park_in_image};
    hide(layout_block);
    scope_records_project(ast,layout,path,x,input);
    assert forall |i:int| 0<=i<scope_path(ast,layout,path).len() implies
        label_index((#[trigger] scope_path(ast,layout,path)[i]).body@,p.site.name).is_none() by {
        let e=p.scopes[i];
        assert(scope_path(ast,layout,path)[i].body==e.body);
        assert(recorded_escape(e,x,p.site.name,p.live));
        recorded_escape_name(e,x,p.site.name,p.live);
    }
    layout_goto_owner(ast,layout,path,p.site);
    layout_lookup(ast,layout,path);
    layout_emitted(ast,layout);
    let m=layout.image.unwrap();
    let (a,b)=layout_at(layout,path).unwrap().jump_words.unwrap();
    let o=p.site;
    let label=layout_patch_target(ast,layout,o,to);
    label_resume_pc(ast,layout,to);
    goto_word_view(a,b,o.level as int,o.pc as int);
    park_in_image(ast,layout,at,o);
    assert(code[goto_entry(o)]==m.patched[goto_entry(o)]);
    super::statement::walk_jump(ast,m.entry.scope,m.entry.top,m.repeat,at,g,x,s,fuel,h,o.name,p.live,t,to);
    let d=resolve_pending(a,b,p,label.1.pc as int,code,x,detached,held);
    assert forall |j:int| 0<=j<p.scopes.len() implies ({let e=#[trigger] p.scopes[j];
        let n=if e.cells.len()<p.site.level {e.cells.len() as int} else {p.site.level as int};
        e.cells.take(n)==detached.ids().take(n)
    }) by {
        let e=p.scopes[j];
        let n=if e.cells.len()<p.site.level {e.cells.len() as int} else {p.site.level as int};
        assert(e.cells.take(n) =~= p.cells.ids().take(n));
        assert(p.cells.ids().take(n) =~= detached.ids().take(n));
    }
    join(x.l,code,from,p.frame,d);
    d
}

#[verifier::spinoff_prover]
pub(super) proof fn layout_patch_target(ast:Block,l:LayoutBlock,o:SiteOrigin,to:int) -> (p:(String,kernels::Label))
    requires super::statement::source_layout::emitted_block(ast,l),
        bound_goto(l.labels,o), label_index(ast@,o.name)==Some(to), 0<=to<l.sites.len() && to<ast.len(),
    ensures l.labels.contains(p), p.1.origins@.contains(o), p.1.jumps@.contains(o.pc),
        p.0@==o.name && p.1.level==o.level && p.1.pc==l.sites[to].left,
        o.level==l.image.unwrap().entry.top+declared_slots(ast@,label_frontier(ast@,to,l.image.unwrap().repeat)),
        ast@[to] is Label, o.pc<l.image.unwrap().patched.len(),
        tag(l.image.unwrap().patched[o.pc as int])==56 && o.pc+1+delta(l.image.unwrap().patched[o.pc as int])==p.1.pc,
{
    super::statement::label_index_view(ast@,o.name);
    let p=choose |p:(String,kernels::Label)| #[trigger] l.labels.contains(p) && p.1.origins@.contains(o);
    let i=choose |i:int| 0<=i<p.1.origins@.len() && #[trigger] p.1.origins@[i]==o;
    assert(p.1.origins@.len()==p.1.jumps.len());
    let pc=p.1.jumps@[i];
    assert(pc==o.pc && p.0@==o.name && p.1.level==o.level);
    assert(p.1.jumps@.contains(pc));
    let q=choose |q:(String,kernels::Label)| #[trigger] l.labels.contains(q) && q.0@==o.name
        && q.1.pc==l.sites[to].left && q.1.marked@==Some(q.1.pc);
    assert(p==q);
    p
}

#[verifier::spinoff_prover]
pub(super) proof fn laid_goto_target(ast:Block,l:LayoutBlock,first:Gen,repeat:bool,at:int,to:int,
    patched:Seq<u32>,code:Seq<u32>) -> (target:int)
    requires layout_block(ast,l), 0<=at<ast.len(), ast@[at] is Goto,
        label_index(ast@,ast@[at]->Goto_0@)==Some(to), 0<=to<ast.len(), l.right<code.len(),
        patched_scope(super::statement::statement_runs::layout_image(l,first).code,patched,l.labels),
        keeps_goto_closes(super::statement::statement_runs::layout_image(l,first).code,patched,l.labels),
        scope_sites(l.labels,super::statement::statement_runs::layout_image(l,first).code,first.code.len() as usize),
        layout_targets(ast@,l.sites,l.labels), layout_levels(ast@,l.labels,repeat,first.top), prefix(patched,code),
    ensures ({
        let o=l.sites[at].jump.unwrap(); let pc=o.pc as int;
        &&& o.level==first.top+declared_slots(ast@,label_frontier(ast@,to,repeat))
        &&& 0<=target<code.len() && 0<=pc<code.len()
        &&& tag(code[pc])==56 && pc+1+delta(code[pc])==target
        &&& (o.level<o.top ==> code[pc-1]==super::statement::statement_runs::layout_image(l,first).code[pc-1])
        &&& target==if to+1==ast.len() {l.right} else {l.sites[to+1].left}
    }),
{
    use super::statement::{label_index_view,source_layout::root_goto_bound};
    let o=l.sites[at].jump.unwrap();
    root_goto_bound(ast,l,at,o);
    label_index_view(ast@,o.name);
    let p=choose |p:(String,kernels::Label)| #[trigger] l.labels.contains(p) && p.1.origins@.contains(o);
    let i=choose |i:int| 0<=i<p.1.origins@.len() && #[trigger] p.1.origins@[i]==o;
    assert(p.1.jumps@[i]==o.pc && p.0@==o.name && p.1.level==o.level);
    let q=choose |q:(String,kernels::Label)| #[trigger] l.labels.contains(q) && q.0@==o.name
        && q.1.pc==l.sites[to].left && q.1.marked@==Some(q.1.pc);
    assert(p==q);
    label_resume_pc(ast,l,to);
    assert(p.1.jumps@.contains(o.pc));
    let target=p.1.pc as int;
    assert(tag(code[o.pc as int])==56 && o.pc+1+delta(code[o.pc as int])==target);
    target
}

// A direct goto needs no prefix trace: its mapped entry is the parked
// frame. Both its site and the target selected here come from statements.
#[verifier::spinoff_prover]
proof fn laid_goto_edge<R:crate::aliasing::Detach>(ast:Block,l:LayoutBlock,first:Gen,repeat:bool,at:int,to:int,fuel:nat,
    patched:Seq<u32>,code:Seq<u32>,x:Ctx,c:Snapshot,before:R,detached:R,held:Seq<int>) -> (d:Snapshot)
    requires layout_block(ast,l), 0<=at<ast.len(), ast@[at] is Goto, fuel>0,
        label_index(ast@,ast@[at]->Goto_0@)==Some(to), 0<=to<ast.len(), l.right<code.len(),
        l.image==Some(super::statement::source_layout::BlockImage {entry:first,patched,repeat}), prefix(patched,code),
        ({ let s=l.sites[at]; let a=s.jump_words.unwrap().0; let o=s.jump.unwrap();
            &&& c.3==s.left && a.top<=x.l.regs.len()<=c.0.len() && before.ids().len()==x.l.regs.len()
            &&& leave_jump(o.level as int,store(a,x,c)).is_some()
            &&& if o.level<a.top {crate::aliasing::released(before,detached,o.level as int,before.ids().len() as int)}
                else {detached==before}
        }),
        forall |j:int| 0<=j<held.len() ==> before.heap().dom().contains(#[trigger] held[j]),
    ensures ({
        let p=l.sites[at]; let a=p.jump_words.unwrap().0; let o=p.jump.unwrap();
        let (exit,t)=leave_jump(o.level as int,store(a,x,c)).unwrap();
        let g=super::statement::lexical_prefix(ast@,label_frontier(ast@,to,repeat),first.scope,first.top);
        &&& reaches(x.l,code,c,d)
        &&& d.3==if exit is Raised {-1int} else if to+1==ast.len() {l.right} else {l.sites[to+1].left}
        &&& (d.0.take(o.level as int),heap(x.l,d),super::statement::held_cells(detached,held))
            ==(t.locals,store_heap(t),super::statement::held_cells(before,held))
        &&& detached.ids().take(o.level as int)==before.ids().take(o.level as int)
        &&& super::statement::label_walk(ast,first.scope,first.top,repeat,at,a.scope,x,store(a,x,c),fuel)==
            if exit is Normal {super::statement::label_walk(ast,first.scope,first.top,repeat,to+1,g,x,t,(fuel-1) as nat)}
            else {Some((g,exit,t))}
    }),
{
    use super::statement::source_layout::{layout_emitted,root_layout_site};
    hide(layout_block);
    root_layout_site(ast,l,at);
    layout_emitted(ast,l);
    let s=l.sites[at];
    let (a,_)=s.jump_words.unwrap();
    let o=s.jump.unwrap();
    let live=store(a,x,c);
    let path=seq![at];
    let p=PendingGoto {site:o,frame:c,cells:before,live,visible:a.top,scopes:Seq::empty()};
    assert(layout_at(l,path)==Some(s));
    stay(x.l,code,c);
    super::statement::direct_goto(ast@[at],a.scope,x,live);
    let input=|id:ScopeId| EnteredScope {frame:c,cells:before};
    super::statement::source_layout::scope_path_root(ast,l,path,|id:ScopeId,image:LayoutBlock| entered_record(id,image,x,input));
    pending_goto_edge(p,ast,l,path,at,to,a.scope,live,a.scope,live,fuel,code,x,c,input,detached,held)
}

// A reached source goto uses the whole scope patch, including unrelated
// names. Only its own JMP and the immediately preceding CLOSE are read.
#[verifier::spinoff_prover]
proof fn source_goto_patched<R:crate::aliasing::Detach>(a:Gen,b:Gen,ast:Block,base:int,entry:Scope,repeat:bool,
    at:int,to:int,fuel:nat,plan:LabelEntries,key:int,label:(String,kernels::Label),i:int,
    all:Set<(String,kernels::Label)>,raw:Seq<u32>,code:Seq<u32>,start:usize,x:Ctx,c:Snapshot,before:R,detached:R,held:Seq<int>) -> (d:Snapshot)
    requires label_plan(plan,ast@,repeat,base), label_index(ast@,label.0@)==Some(to),
        0<=at<ast.len(), ast@[at] is Goto, ast@[at]->Goto_0@==label.0@, fuel>0,
        all.contains(label), scope_sites(all,raw,start), patched_scope(raw,code,all), label.1.pc<code.len(),
        0<=i<label.1.jumps.len(), label.1.origins@[i].top==a.top,
        0<=key<plan.len(), plan[key].0@==label.0@, label.1.level==plan[key].1.level, goto_words(a,b,label.1.level as int,label.1.jumps@[i] as int),
        prefix(b.code,raw), forall |p:(String,kernels::Label),k:usize| #[trigger] all.contains(p) && #[trigger] p.1.jumps@.contains(k) ==>
            tag(raw[k as int])==56,
        c.3==a.code.len(), a.top<=x.l.regs.len()<=c.0.len(), leave_jump(label.1.level as int,store(a,x,c)).is_some(),
        before.ids().len()==x.l.regs.len(),
        if label.1.level<a.top {crate::aliasing::released(before,detached,label.1.level as int,before.ids().len() as int)}
            else {detached==before},
        forall |j:int| 0<=j<held.len() ==> before.heap().dom().contains(#[trigger] held[j]),
    ensures ({
        let (o,s)=leave_jump(label.1.level as int,store(a,x,c)).unwrap();
        let k=label_frontier(ast@,to,repeat);
        let h=super::statement::lexical_prefix(ast@,k,entry,base);
        &&& reaches(x.l,code,c,d) && d.3==if o is Raised {-1int} else {label.1.pc as int}
        &&& (d.0.take(label.1.level as int),heap(x.l,d),super::statement::held_cells(detached,held))
            ==(s.locals,store_heap(s),super::statement::held_cells(before,held))
        &&& detached.ids().take(label.1.level as int)==before.ids().take(label.1.level as int)
        &&& super::statement::label_walk(ast,entry,base,repeat,at,a.scope,x,store(a,x,c),fuel)==
            if o is Normal {super::statement::label_walk(ast,entry,base,repeat,to+1,h,x,s,(fuel-1) as nat)}
            else {Some((h,o,s))}
    }),
{
    let pc=label.1.jumps@[i];
    let level=label.1.level;
    let s=store(a,x,c);
    assert(label.1.jumps@.contains(pc));
    planned_target(plan,ast@,repeat,base,label.0@,key);
    super::statement::source_goto(ast,entry,base,repeat,at,a.scope,x,s,fuel,label.0@,to);
    let origin=label.1.origins@[i];
    assert(origin.pc==pc && origin.level==level && origin.name==label.0@ && origin.scope<origin.depth);
    let p=PendingGoto{site:origin,frame:c,cells:before,live:s,visible:a.top,scopes:Seq::empty()};
    scoped_goto_words(a,b,pc as usize,label,all,raw,code);
    resolve_pending(a,b,p,label.1.pc as int,code,x,detached,held)
}

// A same-name mark is an entry point, not an executable word.
proof fn source_label_entry(a:Gen,ast:Block,entry:Scope,base:int,repeat:bool,i:int,fuel:nat,
    layout:LayoutBlock,x:Ctx,code:Seq<u32>,c:Snapshot)
    requires 0<=i<ast.len(), ast@[i] is Label, fuel>0,
        layout_block(ast,layout), c.3==layout_map(layout)[seq![i]],
    ensures reaches(x.l,code,c,c), c.3==if i+1==ast.len() {layout.right} else {layout.sites[i+1].left}, ({
        let s=store(a,x,c);
        super::statement::label_walk(ast,entry,base,repeat,i,a.scope,x,s,fuel)==
            super::statement::label_walk(ast,entry,base,repeat,i+1,a.scope,x,s,(fuel-1) as nat)
    }),
{
    source_at_root(ast,i);
    let mark=layout_mark(ast,layout,seq![i]);
    label_resume_pc(ast,layout,i);
    assert(mark.1.pc==c.3 && mark.1.marked@==Some(mark.1.pc));
    super::statement::source_label(ast,entry,base,repeat,i,a.scope,x,store(a,x,c),fuel);
    stay(x.l,code,c);
}

// Recording the goto under its resolved name supplies the patch site;
// the label's own mark supplies the destination, not the CLOSE reply.
proof fn recorded_goto_reaches(a:Gen,b:Gen,name:String,pc:usize,
    before:LabelEntries,after:LabelEntries,k:int,origin:SiteOrigin,label:kernels::Label,
    original:Seq<u32>,code:Seq<u32>,x:Ctx,c:Snapshot) -> (d:Snapshot)
    requires recorded_site(before,after,k,origin), origin.name==name@, origin.pc==pc,
        label.level==after[k].1.level, label.jumps@==after[k].1.jumps@,
        goto_words(a,b,label.level as int,pc as int), prefix(b.code,original),
        patched_label(original,code,label.jumps@,label.pc as int),
        forall |i:int| 0<=i<label.jumps.len() ==> tag(#[trigger] original[label.jumps@[i] as int])==56,
        label.pc<code.len(), c.3==a.code.len(), a.top<=x.l.regs.len()<=c.0.len(),
        goto_after_close(name@,label.level,store(a,x,c)).is_some(),
    ensures ({
        let (o,s)=goto_after_close(name@,label.level,store(a,x,c)).unwrap();
        &&& reaches(x.l,code,c,d) && d.0.take(label.level as int)==s.locals && heap(x.l,d)==store_heap(s)
        &&& d.3==if o is Raised {-1int} else {label.pc as int}
    }),
{
    assert(label.jumps@==before[k].1.jumps@.push(pc));
    assert(label.jumps@[label.jumps.len()-1]==pc);
    assert(label.jumps@.last()==pc && label.jumps@.contains(pc));
    reached_goto_close(a,b,name@,label.level,pc as int,label.pc as int,label.jumps@,original,code,x,c)
}

// Local simulation at a reached goto. The enclosing emitter still has to
// establish the binding from the source indices to these two bytecode PCs.
#[verifier::spinoff_prover]
proof fn source_goto_edge(a:Gen,b:Gen,ast:Block,base:int,entry:Scope,repeat:bool,at:int,to:int,fuel:nat,
    plan:LabelEntries,key:int,before:LabelEntries,after:LabelEntries,k:int,origin:SiteOrigin,
    name:String,label:kernels::Label,pc:usize,raw:Seq<u32>,code:Seq<u32>,x:Ctx,c:Snapshot) -> (d:Snapshot)
    requires label_plan(plan,ast@,repeat,base), label_index(ast@,name@)==Some(to),
        0<=at<ast.len(), ast@[at] is Goto, ast@[at]->Goto_0@==name@, fuel>0,
        recorded_site(before,after,k,origin), origin.name==name@, origin.pc==pc,
        0<=key<plan.len(), plan[key].0@==name@,
        label.level==after[k].1.level==plan[key].1.level, label.jumps@==after[k].1.jumps@,
        goto_words(a,b,label.level as int,pc as int), prefix(b.code,raw),
        patched_label(raw,code,label.jumps@,label.pc as int), label.pc<code.len(),
        forall |i:int| 0<=i<label.jumps.len() ==> tag(#[trigger] raw[label.jumps@[i] as int])==56,
        c.3==a.code.len(), a.top<=x.l.regs.len()<=c.0.len(),
        leave_jump(label.level as int,store(a,x,c)).is_some(),
    ensures ({
        let (o,s)=leave_jump(label.level as int,store(a,x,c)).unwrap();
        let k=label_frontier(ast@,to,repeat);
        let h=super::statement::lexical_prefix(ast@,k,entry,base);
        &&& reaches(x.l,code,c,d) && d.0.take(label.level as int)==s.locals && heap(x.l,d)==store_heap(s)
        &&& d.3==if o is Raised {-1int} else {label.pc as int}
        &&& super::statement::label_walk(ast,entry,base,repeat,at,a.scope,x,store(a,x,c),fuel)==
            if o is Normal {super::statement::label_walk(ast,entry,base,repeat,to+1,h,x,s,(fuel-1) as nat)}
            else {Some((h,o,s))}
    }),
{
    planned_target(plan,ast@,repeat,base,name@,key);
    super::statement::source_goto(ast,entry,base,repeat,at,a.scope,x,store(a,x,c),fuel,name@,to);
    super::statement::leave_jump_view(label.level,store(a,x,c));
    recorded_goto_reaches(a,b,name,pc,before,after,k,origin,label,raw,code,x,c)
}

closed spec fn resume_label(ss: Seq<Stmt>, at: int, g: Scope, x: Ctx, outcome: Outcome, s: Store) -> Step {
    if 0 <= at < ss.len() && outcome is Goto && ss[at] is Label && ss[at]->Label_0@ == outcome->Goto_0 {
        stmt_run(ss.skip(at), g, x, s)
    } else { None }
}

// The incoming block must actually have produced the named goto. Once a
// label site and its post-close state are related, the source suffix starts
// after that label and the bytecode starts at its marked PC.
#[verifier::spinoff_prover]
proof fn resume_patched_label(prefix: Seq<Stmt>, ss: Seq<Stmt>, index: int, from: Scope, label_scope: Scope,
    x: Ctx, s: Store, incoming: Store, name: Seq<char>,
    a: Seq<u32>, b: Seq<u32>, label: kernels::Label, d: Snapshot)
    requires
        stmt_run(prefix, from, x, s) == Some((from, Outcome::Goto(name,incoming), incoming)),
        0 <= index < ss.len(), ss[index] is Label, ss[index]->Label_0@ == name,
        patched_label(a, b, label.jumps@, label.pc as int), label.pc < b.len(), label.jumps@.contains(d.3 as usize),
        0 <= d.3 < b.len(), label.level <= x.l.regs.len() <= d.0.len(),
    ensures reaches(x.l, b, d, (d.0, d.1, d.2, label.pc as int)), ({
        let outgoing = Store { locals: d.0.take(label.level as int), outside: d.0.skip(x.l.regs.len() as int), log: d.1, id: d.2 };
        resume_label(ss, index, label_scope, x, Outcome::Goto(name,outgoing), outgoing)
            == stmt_run(ss.skip(index+1), label_scope, x, outgoing)
    }),
{
    transfer_after_closing(a, b, label.jumps@, d.3, label.pc as int, x.l, d);
    let tail = ss.skip(index);
    let rest = ss.skip(index+1);
    assert(tail =~= seq![ss[index]] + rest);
    let outgoing = Store { locals: d.0.take(label.level as int), outside: d.0.skip(x.l.regs.len() as int), log: d.1, id: d.2 };
    label_fallthrough(ss[index], rest, label_scope, x, outgoing);
}

fn mark_and_patch(label:&mut kernels::Label,code:&mut [u32],start:usize,at:usize) -> (out:Result<()>)
    requires
        at<old(code).len(),
        forall |i:int| 0<=i<old(label).jumps.len() ==> start<=#[trigger] old(label).jumps@[i]<old(code).len(),
    ensures out.is_ok() ==> ({
        &&& final(label).level==old(label).level && final(label).pc==at && final(label).jumps@==old(label).jumps@
        &&& forall |l:Layout,d:Snapshot| 0<=d.3<final(code).len() && l.regs.len()<=d.0.len()
            && old(label).jumps@.contains(d.3 as usize) ==>
                #[trigger] reaches(l,final(code)@,d,(d.0,d.1,d.2,at as int))
    }),
{
    let mut last_label_pc=0;
    label.mark(&code[..at],&mut last_label_pc);
    assert(last_label_pc==at);
    label.patch(code,start)?;
    proof {
        assert forall |l:Layout,d:Snapshot| 0<=d.3<code.len() && l.regs.len()<=d.0.len()
            && old(label).jumps@.contains(d.3 as usize) implies
                #[trigger] reaches(l,code@,d,(d.0,d.1,d.2,at as int)) by {
            transfer_after_closing(old(code)@,code@,label.jumps@,d.3,at as int,l,d);
        }
    }
    Ok(())
}

// At a patched site the scalar VM really transfers to the label, with
// a non-observable CLOSE placeholder after a same-level branch.
proof fn patched_jump_transfer(a:Seq<u32>,b:Seq<u32>,jumps:Seq<usize>,target:int,pc:int,
                               r:Seq<Value>,k:Seq<Value>)
    requires patched_label(a,b,jumps,target), 0<=pc<b.len(), 0<=target<b.len(), jumps.contains(pc as usize),
    ensures crate::trace(b,k,r,pc,1)==Some((r,target)),
{
    reveal_with_fuel(crate::trace,2);
}

} // verus!
