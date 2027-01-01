//! One label's patched sites, and goto's scope-exit instruction order.
use super::*;
use vstd::std_specs::cmp::PartialEqSpec;
use vstd::std_specs::hash::{group_hash_axioms,hash_set_inv};
use super::statement::{Outcome, Step, label_fallthrough, label_frontier, label_index, leave_jump, stmt_run};
use super::statement::source_layout::{LayoutBlock,enclosing_blocks,label_resume_pc,layout_block,layout_lookup,layout_map,layout_mark,source_at,source_at_root};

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
}

spec fn pending_frame<R:crate::aliasing::Detach>(p:PendingGoto<R>,x:Ctx) -> bool {
    &&& p.site.level<=p.site.top && p.site.scope<p.site.depth
    &&& 0<=p.visible<=p.site.top<=x.l.regs.len()<=p.frame.0.len()
    &&& p.live.locals.len()==p.site.top && p.live.locals==p.frame.0.take(p.site.top as int)
    &&& store_heap(p.live)==heap(x.l,p.frame) && p.cells.ids().len()==x.l.regs.len()
    &&& p.frame.3==if p.site.level<p.site.top {p.site.pc as int-1} else {p.site.pc as int}
}

struct GotoBoundary {
    body:Block,
    scope:Scope,
    entry:Store,
    last:Scope,
}

spec fn escapes_pending<R>(p:PendingGoto<R>,b:GotoBoundary,x:Ctx) -> bool {
    &&& b.body.len()>0 && !close_pending(b.entry.log,b.entry.locals.len() as int)
    &&& b.entry.locals.len()<=p.visible
    &&& super::statement::block_steps(b.body,b.scope,x,b.entry,false)
        == Some((b.last,Outcome::Goto(p.site.name,p.live),super::statement::clip(p.live,p.visible)))
}

spec fn through_boundary<R>(p:PendingGoto<R>,b:GotoBoundary) -> PendingGoto<R> {
    PendingGoto {visible:b.entry.locals.len() as int,..p}
}

proof fn pending_scope_exit<R:crate::aliasing::Detach>(p:PendingGoto<R>,b:GotoBoundary,x:Ctx)
    requires pending_frame(p,x), escapes_pending(p,b,x),
    ensures pending_frame(through_boundary(p,b),x),
        super::statement::block_run(b.body,b.scope,x,b.entry)
            == Some((Outcome::Goto(p.site.name,p.live),super::statement::clip(p.live,through_boundary(p,b).visible))),
{
    super::statement::escaping_goto(b.body,b.scope,x,b.entry,b.last,p.site.name,p.live,p.visible);
}

// Innermost exit first. The frames are reached source evaluations; this
// relation does not assume that any of the emitted edges already run.
closed spec fn escape_chain<R>(p:PendingGoto<R>,bs:Seq<GotoBoundary>,x:Ctx) -> bool
    decreases bs.len(),
{
    bs.len()==0 || (escapes_pending(p,bs[0],x) && escape_chain(through_boundary(p,bs[0]),bs.skip(1),x))
}

proof fn pending_scope_exits<R:crate::aliasing::Detach>(p:PendingGoto<R>,bs:Seq<GotoBoundary>,x:Ctx)
    -> (q:PendingGoto<R>)
    requires pending_frame(p,x), escape_chain(p,bs,x),
    ensures pending_frame(q,x), q.site==p.site && q.frame==p.frame && q.cells==p.cells && q.live==p.live,
        q.visible==if bs.len()==0 {p.visible} else {bs.last().entry.locals.len() as int},
        forall |i:int| 0<=i<bs.len() ==> ({let b=#[trigger] bs[i];
            super::statement::block_run(b.body,b.scope,x,b.entry)
                ==Some((Outcome::Goto(p.site.name,p.live),super::statement::clip(p.live,b.entry.locals.len() as int)))
        }),
    decreases bs.len(),
{
    if bs.len()==0 { p } else {
        let b=bs[0];
        pending_scope_exit(p,b,x);
        let rest=bs.skip(1);
        let q=pending_scope_exits(through_boundary(p,b),rest,x);
        assert forall |i:int| 0<=i<bs.len() implies ({let u=#[trigger] bs[i];
            super::statement::block_run(u.body,u.scope,x,u.entry)
                ==Some((Outcome::Goto(p.site.name,p.live),super::statement::clip(p.live,u.entry.locals.len() as int)))
        }) by { if i>0 { assert(bs[i]==rest[i-1]); } }
        if bs.len()>1 { assert(rest.last()==bs.last()); } else { assert(bs.last()==b); }
        q
    }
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
    PendingGoto {site,frame:c,cells,live:store(a,x,c),visible:a.top}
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

closed spec fn owns_site(pairs:Set<(String,kernels::Label)>,pc:usize) -> bool {
    exists |p:(String,kernels::Label)| #[trigger] pairs.contains(p) && p.1.jumps@.contains(pc)
}

pub(crate) closed spec fn patched_scope(raw:Seq<u32>,code:Seq<u32>,pairs:Set<(String,kernels::Label)>) -> bool {
    &&& raw.len()==code.len()
    &&& forall |p:(String,kernels::Label),k:usize| #[trigger] pairs.contains(p) && #[trigger] p.1.jumps@.contains(k) ==>
        0<=k<code.len() && tag(code[k as int])==56 && k+1+delta(code[k as int])==p.1.pc
    &&& forall |k:int| 0<=k<code.len() && !owns_site(pairs,k as usize) ==> #[trigger] code[k]==raw[k]
}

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
    &&& grows(a,b) && 0<=level<=a.top
    &&& tag(b.code[pc])==56
    &&& if level<a.top {
        pc==a.code.len()+1 && b.code.len()==pc+1 && word(b.code[pc-1],54,level,0,0,false)
    } else {
        pc==a.code.len() && b.code.len()==pc+2 && word(b.code[pc+1],54,0,1,0,false)
    }
}

pub(super) proof fn goto_word_view(a:Gen,b:Gen,level:int,pc:int)
    requires goto_words(a,b,level,pc),
    ensures grows(a,b), 0<=level<=a.top, 0<=pc<b.code.len(), tag(b.code[pc])==56,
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
    assert(0<=pc<code.len());
    assert(tag(code[pc])==56 && pc+1+delta(code[pc])==target);
    once(x.l,code,at);
    assert(c.0.take(x.l.regs.len() as int)+c.0.skip(x.l.regs.len() as int) =~= c.0);
    join(x.l,code,c,at,(c.0,c.1,c.2,target));
    assert(c.0.take(a.top).take(level) =~= c.0.take(level));
}

proof fn jump_at(l:Layout,code:Seq<u32>,d:Snapshot,at:int)
    requires 0<=d.3<code.len(), 0<=at<code.len(), l.regs.len()<=d.0.len(),
        tag(code[d.3])==56, d.3+1+delta(code[d.3])==at,
    ensures reaches(l,code,d,(d.0,d.1,d.2,at)),
{
    assert(d.0.take(l.regs.len() as int)+d.0.skip(l.regs.len() as int) =~= d.0);
    once(l,code,d);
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
proof fn resolve_pending<R:crate::aliasing::Detach>(a:Gen,b:Gen,p:PendingGoto<R>,bs:Seq<GotoBoundary>,
    label:(String,kernels::Label),all:Set<(String,kernels::Label)>,raw:Seq<u32>,code:Seq<u32>,x:Ctx,detached:R,held:Seq<int>)
    -> (d:Snapshot)
    requires pending_frame(p,x), escape_chain(p,bs,x), p.site.top==a.top,
        all.contains(label), label.0@==p.site.name, label.1.level==p.site.level,
        label.1.jumps@.contains(p.site.pc), label.1.pc<code.len(), patched_scope(raw,code,all),
        goto_words(a,b,p.site.level as int,p.site.pc as int), prefix(b.code,raw),
        forall |q:(String,kernels::Label),k:usize| #[trigger] all.contains(q) && #[trigger] q.1.jumps@.contains(k)
            ==> tag(raw[k as int])==56,
        leave_jump(p.site.level as int,p.live).is_some(),
        if p.site.level<a.top {crate::aliasing::released(p.cells,detached,p.site.level as int,p.cells.ids().len() as int)}
            else {detached==p.cells},
        forall |j:int| 0<=j<held.len() ==> p.cells.heap().dom().contains(#[trigger] held[j]),
    ensures ({
        let (o,s)=leave_jump(p.site.level as int,p.live).unwrap();
        &&& reaches(x.l,code,p.frame,d) && d.3==if o is Raised {-1int} else {label.1.pc as int}
        &&& (d.0.take(p.site.level as int),heap(x.l,d),super::statement::held_cells(detached,held))
            ==(s.locals,store_heap(s),super::statement::held_cells(p.cells,held))
        &&& detached.ids().take(p.site.level as int)==p.cells.ids().take(p.site.level as int)
        &&& forall |i:int| 0<=i<bs.len() ==> ({let u=#[trigger] bs[i];
            super::statement::block_run(u.body,u.scope,x,u.entry)
                ==Some((Outcome::Goto(p.site.name,p.live),super::statement::clip(p.live,u.entry.locals.len() as int)))
        })
    }),
{
    let q=pending_scope_exits(p,bs,x);
    let pc=q.site.pc;
    let level=q.site.level;
    let c=q.frame;
    let target=label.1.pc as int;
    scoped_goto_words(a,b,pc,label,all,raw,code);
    assert(c.3==a.code.len());
    assert(store(a,x,c)==q.live);
    super::statement::leave_jump_view(level,q.live);
    if level<a.top {
        goto_leaves_scope(a,b,q.site.name,level,pc as int,target,code,x,c,q.cells,detached,held)
    } else {
        jump_at(x.l,code,c,target);
        (c.0,c.1,c.2,target)
    }
}

// Goto arm of walk_edges. An inner statement may leave a pending goto;
// only its declaring block binds it to a successor in the source layout.
#[verifier::spinoff_prover]
proof fn pending_goto_edge<R:crate::aliasing::Detach>(a:Gen,b:Gen,p:PendingGoto<R>,bs:Seq<GotoBoundary>,
    ast:Block,layout:LayoutBlock,path:Seq<int>,entry:Scope,base:int,repeat:bool,at:int,to:int,g:Scope,s:Store,h:Scope,t:Store,fuel:nat,
    label:(String,kernels::Label),all:Set<(String,kernels::Label)>,raw:Seq<u32>,code:Seq<u32>,
    x:Ctx,from:Snapshot,detached:R,held:Seq<int>) -> (d:Snapshot)
    requires pending_frame(p,x), escape_chain(p,bs,x), p.site.top==a.top,
        reaches(x.l,code,from,p.frame),
        0<=at<ast.len(), fuel>0,
        super::statement::step_in(ast@[at],g,x,s,true)==Some((h,Outcome::Goto(p.site.name,p.live),t)),
        layout_block(ast,layout), path.len()>0 && path[0]==at,
        source_at(ast,path).is_some(), source_at(ast,path).unwrap() is Goto,
        source_at(ast,path).unwrap()->Goto_0@==p.site.name,
        layout_map(layout)[path]==p.frame.3,
        bs.len()==enclosing_blocks(ast,path).len(),
        forall |i:int| 0<=i<bs.len() ==> (#[trigger] bs[i]).body==enclosing_blocks(ast,path)[i],
        label_index(ast@,p.site.name)==Some(to), 0<=to<ast.len(), ast@[to] is Label,
        all.contains(label), label.0@==p.site.name, label.1.level==p.site.level,
        label.1.level==base+declared_slots(ast@,label_frontier(ast@,to,repeat)),
        layout.sites[to].mark.is_some(), label.1.pc==layout.sites[to].mark.unwrap().1.pc,
        label.1.jumps@.contains(p.site.pc), label.1.pc<code.len(), patched_scope(raw,code,all),
        goto_words(a,b,p.site.level as int,p.site.pc as int), prefix(b.code,raw),
        forall |q:(String,kernels::Label),k:usize| #[trigger] all.contains(q) && #[trigger] q.1.jumps@.contains(k)
            ==> tag(raw[k as int])==56,
        leave_jump(p.site.level as int,p.live).is_some(),
        if p.site.level<a.top {crate::aliasing::released(p.cells,detached,p.site.level as int,p.cells.ids().len() as int)}
            else {detached==p.cells},
        forall |j:int| 0<=j<held.len() ==> p.cells.heap().dom().contains(#[trigger] held[j]),
    ensures ({
        let (o,u)=leave_jump(p.site.level as int,p.live).unwrap();
        let target=super::statement::lexical_prefix(ast@,label_frontier(ast@,to,repeat),entry,base);
        &&& reaches(x.l,code,from,d)
        &&& d.3==if o is Raised {-1int} else if to+1==ast.len() {layout.right} else {layout.sites[to+1].left}
        &&& (d.0.take(p.site.level as int),heap(x.l,d),super::statement::held_cells(detached,held))
            ==(u.locals,store_heap(u),super::statement::held_cells(p.cells,held))
        &&& detached.ids().take(p.site.level as int)==p.cells.ids().take(p.site.level as int)
        &&& super::statement::label_walk(ast,entry,base,repeat,at,g,x,s,fuel)==
            if o is Normal {super::statement::label_walk(ast,entry,base,repeat,to+1,target,x,u,(fuel-1) as nat)}
            else {Some((target,o,u))}
    }),
{
    layout_lookup(ast,layout,path);
    source_at_root(ast,to);
    let mark=layout_mark(ast,layout,seq![to]);
    label_resume_pc(ast,layout,to);
    assert(mark.1.pc==label.1.pc);
    super::statement::walk_jump(ast,entry,base,repeat,at,g,x,s,fuel,h,p.site.name,p.live,t,to);
    let d=resolve_pending(a,b,p,bs,label,all,raw,code,x,detached,held);
    join(x.l,code,from,p.frame,d);
    d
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
    let p=PendingGoto{site:origin,frame:c,cells:before,live:s,visible:a.top};
    resolve_pending(a,b,p,Seq::empty(),label,all,raw,code,x,detached,held)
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
