//! Executed flat statement edges, including the source aliases of a fused LOADNIL.
use super::*;
use super::super::goto_lowering::{SiteOrigin, goto_entry};

verus! {

pub(super) struct ImageCase {
    pub body: Block,
    pub layout: LayoutBlock,
    pub done: Gen,
    pub x: Ctx,
    pub code: Seq<u32>,
    pub initial: Snapshot,
    pub break_to: int,
}

pub(super) closed spec fn strict_compiled(p:ImageCase) -> bool {
    let m=p.layout.image.unwrap();
    &&& layout_block(p.body,p.layout) && p.layout.closed==Some(p.done)
    &&& !m.repeat && sane(m.entry)
    &&& prefix(m.patched,p.done.code)
    &&& (p.body.len()==0 ==> p.done==m.entry)
    &&& halts(m.entry,p.done,p.x,p.code,p.initial,p.break_to)
}

pub(super) closed spec fn compiled(p:ImageCase) -> bool {
    let m=p.layout.image.unwrap();
    &&& layout_block(p.body,p.layout) && p.layout.closed==Some(p.done)
    &&& !m.repeat && sane(m.entry)
    &&& prefix(m.patched,p.done.code)
    &&& (p.body.len()==0 ==> p.done==m.entry)
    &&& masked_halts(p)
}

// An enclosing label owner may change only the JMP word of a pending
// origin. Leave the preceding CLOSE, covered local jumps and BREAK holes
// under their own certificates.
closed spec fn outward_word(l:LayoutBlock,pc:int) -> bool {
    exists |o:SiteOrigin| #[trigger] l.pending.contains(o) && o.pc==pc
}

closed spec fn masked_done(p:ImageCase) -> Gen {
    Gen{code:Seq::new(p.done.code.len(),|pc:int|
        if outward_word(p.layout,pc) {p.code[pc]} else {p.done.code[pc]}),..p.done}
}

closed spec fn masked_halts(p:ImageCase) -> bool {
    halts(p.layout.image.unwrap().entry,masked_done(p),p.x,p.code,p.initial,p.break_to)
}

#[verifier::spinoff_prover]
proof fn mask_accepts_root(p:ImageCase)
    requires strict_compiled(p),
    ensures compiled(p),
{
    hide(layout_block);
    let a=p.layout.image.unwrap().entry;
    let b=p.done;
    let v=masked_done(p);
    let original=aim(a,b,p.code);
    let masked=aim(a,v,p.code);
    assert(halts(a,b,p.x,p.code,p.initial,p.break_to)) by { reveal(strict_compiled); }
    assert(v.code.len()==b.code.len() && v.exits==b.exits);
    assert forall |pc:int| a.code.len()<=pc<b.code.len() implies #[trigger] masked.code[pc]==p.code[pc] by {
        reveal(halts); reveal(begins); reveal(starts); reveal(wired); reveal(aim); reveal(stopped); reveal(masked_done);
        assert(stopped(a,v,pc)==stopped(a,b,pc));
        assert(p.code[pc]==original.code[pc]);
    }
    reveal(halts); reveal(begins); reveal(starts); reveal(wired); reveal(aim); reveal(serves);
    assert(begins(a.code.len() as int,masked,p.x,p.code,p.initial));
    assert(halts(a,v,p.x,p.code,p.initial,p.break_to));
    reveal(strict_compiled);
}

proof fn masked_entry_bounds(p:ImageCase)
    requires compiled(p),
    ensures p.initial.3==p.layout.left, 0<=p.layout.image.unwrap().entry.top<=p.x.l.regs.len()<=p.initial.0.len(),
{
    hide(layout_block);
    let l=p.layout;
    let a=l.image.unwrap().entry;
    assert(layout_block(p.body,l) && l.closed==Some(p.done) && sane(a) && masked_halts(p)) by { reveal(compiled); }
    layout_emitted(p.body,l);
    assert(p.done.top==a.top) by { reveal(widened); }
    reveal(masked_halts); reveal(masked_done); reveal(halts); reveal(aim); reveal(begins); reveal(starts); reveal(wired); reveal(sane);
}

proof fn masked_nonoutward_word(p:ImageCase,pc:int)
    requires masked_halts(p), p.layout.left==p.layout.image.unwrap().entry.code.len(),
        p.layout.left<=pc<p.done.code.len(), !outward_word(p.layout,pc),
        !stopped(p.layout.image.unwrap().entry,p.done,pc),
    ensures p.code[pc]==p.done.code[pc],
{
    reveal(masked_halts); reveal(masked_done); reveal(halts); reveal(aim); reveal(stopped);
    reveal(begins); reveal(starts); reveal(wired);
}

closed spec fn input(p:ImageCase) -> Store {
    store(p.layout.image.unwrap().entry,p.x,p.initial)
}

closed spec fn bank(x:Ctx,s:Store,d:Snapshot) -> bool {
    s.locals.len()<=x.l.regs.len()<=d.0.len()
    && d.0.take(s.locals.len() as int)==s.locals && heap(x.l,d)==store_heap(s)
}

closed spec fn quiet_when_no_close(p:ImageCase,s:Store) -> bool {
    p.body.len()==0 || p.layout.right<p.done.code.len() || !close_pending(s.log,input(p).locals.len() as int)
}

closed spec fn terminal_labels(p:ImageCase,i:int) -> bool {
    forall |j:int| i<=j<p.body.len() ==> #[trigger] p.body@[j] is Label
}

closed spec fn group_mapped(p:ImageCase,i:int,g:Scope,s:Store,d:Snapshot) -> bool {
    let r=p.layout.runs[group_index(p.layout.runs,i)];
    &&& d.3==r.pre.code.len() && 0<=r.pre.top<=p.x.l.regs.len()<=d.0.len()
    &&& span(p.body@,r.from,i,r.pre.scope)(p.x,store(r.pre,p.x,d))==Some((g,Outcome::Normal,s))
}

// After a jump to a trailing label, source locals have already been
// dropped; the following zero-width labels still have their emission Gen.
closed spec fn cut_mapped(p:ImageCase,i:int,g:Scope,s:Store,d:Snapshot) -> bool {
    &&& terminal_labels(p,i) && g==p.layout.image.unwrap().entry.scope
    &&& s.locals.len()==input(p).locals.len() && bank(p.x,s,d)
}

pub(super) closed spec fn mapped(p:ImageCase,i:int,g:Scope,s:Store,d:Snapshot) -> bool {
    &&& 0<=i<=p.body.len() && quiet_when_no_close(p,s)
    &&& d.0.len()==p.initial.0.len() && reaches(p.x.l,p.code,p.initial,d)
    &&& if i==p.body.len() { d.3==p.layout.right && input(p).locals.len()<=s.locals.len() && bank(p.x,s,d) } else {
        d.3==p.layout.sites[i].left && (group_mapped(p,i,g,s,d) || cut_mapped(p,i,g,s,d))
    }
}

closed spec fn parked(p:ImageCase,name:Seq<char>,live:Store,o:SiteOrigin,d:Snapshot) -> bool {
    &&& o.name==name && o.level<=o.top==live.locals.len()
    &&& 0<=d.3<p.code.len() && d.3==goto_entry(o) && bank(p.x,live,d)
}

// The closed walk stops at an anchor, before any open result suffix.
// The actual return word and its open top are still observed by return_trace.
closed spec fn result_suffix(p:ImageCase,anchor:Snapshot,values:Seq<Value>,regs:Seq<Value>,s:Store) -> bool {
    exists |last:Snapshot| p.layout.left<=last.3<p.layout.right
        && #[trigger] return_trace(p.x.l,p.code,anchor,last,values,store_heap(s))
        && last.0.take(regs.len() as int)==regs
}

closed spec fn body_out(p:ImageCase,o:Outcome,s:Store,d:Snapshot) -> bool {
    match o {
        Outcome::Normal => d.3==p.layout.right && bank(p.x,s,d) && quiet_when_no_close(p,s)
            && input(p).locals.len()<=s.locals.len() && d.0.len()==p.initial.0.len(),
        Outcome::Goto(name,live) => exists |o:SiteOrigin| #[trigger] p.layout.pending.contains(o)
            && parked(p,name,live,o,d) && bank(p.x,s,d),
        Outcome::Broke(regs) => p.layout.image.unwrap().entry.exits.len()<p.done.exits.len()
            && d.3==p.break_to && bank(p.x,s,d) && regs.len()<=p.x.l.regs.len() && d.0.take(regs.len() as int)==regs,
        Outcome::Raised(err) => d.3 == -1 && bank(p.x,clip(s,input(p).locals.len() as int),d)
            && d.1.last()==Entry::CloseError(err),
        Outcome::Returned(values,regs) => result_suffix(p,d,values,regs,s),
        Outcome::LoopDone(_) => false,
    }
}

closed spec fn owned_at(l:LayoutBlock,k:int) -> bool { goto_lowering::owns_site(l.labels,k as usize) }

closed spec fn patched_at(l:LayoutBlock,k:int) -> bool { owned_at(l,k) || outward_word(l,k) }

pub(super) closed spec fn patch_frame(p:ImageCase) -> bool {
    let a=p.layout.image.unwrap().entry;
    let raw=layout_image(p.layout,a);
    forall |i:int| p.layout.left<=i<p.layout.right && !patched_at(p.layout,i) && !stopped(a,p.done,i)
        ==> #[trigger] p.code[i]==raw.code[i]
}

closed spec fn first_park(l:LayoutBlock,x:Ctx,code:Seq<u32>,i:int,c:Snapshot,n:nat) -> bool {
    forall |k:nat,o:SiteOrigin| k<n && #[trigger] world_trace(x.l,c,code,k).is_some()
        && #[trigger] site_goto(l.sites[i],o) ==> world_trace(x.l,c,code,k).unwrap().3!=goto_entry(o)
}

closed spec fn prefix_of_route(l:LayoutBlock,i:int,name:Seq<char>,o:SiteOrigin,path:Seq<int>) -> bool {
    &&& path==l.routes[o] && path.len()>0 && path[0]==i && o.name==name
    &&& layout_at(l,path).is_some() && layout_at(l,path).unwrap().jump==Some(o)
    &&& (l.pending.contains(o) || bound_goto(l.labels,o))
}

pub(super) struct Entered {
    pub body: Block,
    pub pc: int,
    pub scope: Scope,
    pub store: Store,
    pub frame: Snapshot,
    pub repeat: bool,
    pub tick: nat,
}

closed spec fn escapes_from(e:Entered,x:Ctx,name:Seq<char>,live:Store) -> bool {
    if e.repeat {
        exists |g:Scope,s:Store| #[trigger] block_steps(e.body,e.scope,x,e.store,true)==Some((g,Outcome::Goto(name,live),s))
            && clip(s,e.store.locals.len() as int)==clip(live,e.store.locals.len() as int)
    } else {
        block_run(e.body,e.scope,x,e.store)==Some((Outcome::Goto(name,live),clip(live,e.store.locals.len() as int)))
    }
}

closed spec fn reached_entry(x:Ctx,code:Seq<u32>,c:Snapshot,e:Entered,l:LayoutBlock,name:Seq<char>,live:Store) -> bool {
    let m=l.image.unwrap();
    &&& l.image.is_some() && e.scope==m.entry.scope && e.repeat==m.repeat && e.store.locals.len()==m.entry.top
    &&& e.frame.3==e.pc && bank(x,e.store,e.frame) && escapes_from(e,x,name,live)
    &&& world_trace(x.l,c,code,e.tick)==Some(e.frame)
}

closed spec fn entered_frames(p:ImageCase,path:Seq<int>,name:Seq<char>,live:Store,c:Snapshot,n:nat,rows:Seq<Entered>) -> bool {
    let images=scope_path_with(p.body,p.layout,path,|_:ScopeId,image:LayoutBlock| image);
    &&& rows.len()==images.len()
    &&& rows.map_values(|e:Entered| ScopeId{body:e.body,pc:e.pc})==scope_path(p.body,p.layout,path)
    &&& forall |j:int| 0<=j<rows.len() ==> ({ let e=#[trigger] rows[j];
        &&& reached_entry(p.x,p.code,c,e,images[j],name,live)
        &&& e.tick<=n && (j>0 ==> rows[j-1].tick<=e.tick)
    })
}

proof fn scope_input_width(p:ImageCase)
    requires compiled(p),
    ensures input(p).locals.len()==p.layout.image.unwrap().entry.top,
{
    hide(layout_block);
    let a=p.layout.image.unwrap().entry;
    assert(layout_block(p.body,p.layout) && p.layout.closed==Some(p.done) && sane(a) && masked_halts(p)) by { reveal(compiled); }
    layout_emitted(p.body,p.layout);
    assert(p.done.top==a.top) by { reveal(widened); }
    assert(0<=a.top<=p.initial.0.len()) by {
        reveal(masked_halts); reveal(masked_done); reveal(halts); reveal(aim); reveal(begins); reveal(starts); reveal(wired); reveal(sane);
    }
    reveal(input); reveal(store);
}

// A normally entered statement may register slots at or above its entry
// width, but not below it. Preserve the whole old registration sequence.
closed spec fn preserves_registrations(s:Store,t:Store) -> bool {
    let a=registrations(s);
    let b=registrations(t);
    !close_pending(s.log,s.locals.len() as int) ==> prefix(a,b) &&
        (forall |k:int| a.len()<=k<b.len() ==> s.locals.len()<=#[trigger] b[k]<t.locals.len()) &&
        (forall |j:int,k:int| a.len()<=j<k<b.len() ==> #[trigger] b[j]<#[trigger] b[k])
}

// All ordinary nondeclarations already preserve the registration list
// in the source semantics. A successful <close> declaration can append
// only its new slot, after evaluating the initializer under the same list.
#[verifier::spinoff_prover]
proof fn given_keeps_registrations(es:Seq<Expr>,count:int,g:Scope,x:Ctx,s:Store,t:Store,vs:Seq<Value>)
    requires given(es,count,g,x,s)==Some((vs,t)),
    ensures registrations(t)==registrations(s),
{
    reveal(given);
    if tail_open(es) {
        let pre=es.drop_last();
        let args=evals(pre,g,x,s).unwrap().1;
        evals_locals(pre,g,x,s);
        let last=es.last();
        reveal(fixed_values);
        if !(last is Vararg) {
            assert(window(last,g,x,args)==call_window(last,g,x,args)) by { reveal(window); }
            call_window_locals(last,g,x,args);
            reveal(fixed_reply); reveal(ask); reveal(response); reveal(registrations); reveal(store_heap);
        }
    } else { evals_locals(es,g,x,s); }
}

#[verifier::spinoff_prover]
proof fn close_local_keeps_registrations(names:Seq<String>,es:Seq<Expr>,index:usize,g:Scope,x:Ctx,s:Store,h:Scope,t:Store)
    requires close_init(names,es,g,index)(x,s)==Some((h,Outcome::Normal,t)), t.locals.len()<=usize::MAX,
    ensures preserves_registrations(s,t),
{
    reveal(close_init); reveal(declaration); reveal(preserves_registrations);
    let (vs,u)=given(es,names.len() as int,g,x,s).unwrap();
    given_keeps_registrations(es,names.len() as int,g,x,s,u,vs);
    let d=declaration(names,es,g)(x,s).unwrap();
    assert((s.locals.len()+index)<t.locals.len());
    let slot=(s.locals.len()+index) as usize;
    let reply=admit_closer(slot,d.locals,store_heap(d)).unwrap();
    assert(d.locals.take(d.locals.len() as int) =~= d.locals);
    admission_prefix(slot,d.locals,d.locals,store_heap(d),reply);
    reveal(registrations); reveal(store_heap); reveal(prefix);
    assert(s.locals.len()<=slot<t.locals.len());
}

proof fn normal_keeps_registrations(st:Stmt,g:Scope,x:Ctx,s:Store,h:Scope,t:Store)
    requires step_in(st,g,x,s,true)==Some((h,Outcome::Normal,t)), st is CloseLocal ==> t.locals.len()<=usize::MAX,
    ensures preserves_registrations(s,t), !(st is CloseLocal) ==> registrations(s)==registrations(t),
{
    step_mode_view(st,g,x,s);
    reveal_with_fuel(step_direct,1);
    reveal(checked_step);
    if let Stmt::CloseLocal(names,es,k)=st {
        close_local_keeps_registrations(names@,es@,k,g,x,s,h,t);
    } else {
        reveal(no_live_exit); reveal(preserves_registrations); reveal(prefix);
        assert(registrations(t)==registrations(s));
    }
}

proof fn target_bank_width(es:Seq<Expr>,g:Scope,x:Ctx,s:Store,rs:Seq<Ref>,u:Store)
    requires places_of(es,g,x,s)==Some((rs,u)),
    ensures s.locals.len()==u.locals.len(),
    decreases es.len(),
{
    reveal_with_fuel(places_of,1);
    if es.len()>0 {
        let (prefix,t)=places_of(es.drop_last(),g,x,s).unwrap();
        target_bank_width(es.drop_last(),g,x,s,prefix,t);
        if let Expr::Index(table,key)=es.last() {
            eval_locals(*table,g,x,t);
            if let Some((_,v))=eval(*table,g,x,t) { eval_locals(*key,g,x,v); }
            eval_locals(*key,g,x,t);
        }
        reveal(place_of);
    }
}

proof fn stores_bank_width(x:Ctx,s:Store,rs:Seq<Ref>,vs:Seq<Value>,i:int,u:Store)
    requires puts(x,s,rs,vs,i)==Some(u),
    ensures s.locals.len()==u.locals.len(),
    decreases rs.len()-i,
{
    reveal_with_fuel(puts,1);
    if i<rs.len() {
        let t=puts(x,s,rs,vs,i+1).unwrap();
        stores_bank_width(x,s,rs,vs,i+1,t);
        reveal(put_ref); reveal(put);
    }
}

#[verifier::spinoff_prover]
proof fn assignment_bank_width(targets:Seq<Expr>,values:Seq<Expr>,g:Scope,x:Ctx,s:Store,u:Store)
    requires assignment(targets,values,g)(x,s)==Some(u),
    ensures s.locals.len()==u.locals.len(),
{
    reveal(assignment); reveal(assign_values); reveal(assignment_values);
    let (rs,t)=places_of(targets,g,x,s).unwrap();
    target_bank_width(targets,g,x,s,rs,t);
    let (vs,m)=assignment_values(rs,values,g,x,t).unwrap();
    evals_locals(values,g,x,t);
    given_locals(values,rs.len() as int,g,x,t);
    stores_bank_width(x,m,rs,padded(vs,rs.len() as int),0,u);
}

#[verifier::spinoff_prover]
proof fn flat_normal_width(st:Stmt,g:Scope,x:Ctx,s:Store,h:Scope,t:Store)
    requires flat_returns::flat_statement(st), step_in(st,g,x,s,true)==Some((h,Outcome::Normal,t)),
    ensures s.locals.len()<=t.locals.len(),
{
    hide(step_in); hide(run_block);
    step_mode_view(st,g,x,s);
    reveal_with_fuel(step_direct,1);
    reveal(checked_step); reveal(kept); reveal(normal);
    match st {
        Stmt::Local(ns,es) | Stmt::CloseLocal(ns,es,_) => {
            given_locals(es@,ns.len() as int,g,x,s);
            reveal(close_init); reveal(declaration);
        },
        Stmt::Assign(targets,values) => assignment_bank_width(targets@,values@,g,x,s,t),
        Stmt::Global(names,values) => super::super::global_declaration::globals_keep_locals(names@,values@,g,x,s),
        Stmt::LocalFunction(name,e) => local_functions::local_preserves_closing(name,e,g,x,s),
        Stmt::Call(e) => { reveal(called); reveal(window); call_window_locals(e,g,x,s); },
        _=>{},
    }
}

pub(super) struct NamedRun {
    pub site: SiteOrigin,
    pub route: Seq<int>,
    pub frames: Seq<Entered>,
}

pub(super) struct StatementRun {
    pub end: Snapshot,
    pub ticks: nat,
    pub named: Option<NamedRun>,
}

pub(super) closed spec fn statement_execution(p:ImageCase,i:int,s:Store,c:Snapshot,h:Scope,o:Outcome,t:Store,w:StatementRun) -> bool {
    let d=w.end;
    &&& world_trace(p.x.l,c,p.code,w.ticks)==Some(d) && d.0.len()==c.0.len()
    &&& first_park(p.layout,p.x,p.code,i,c,w.ticks)
    &&& match o {
        Outcome::Normal => w.named.is_none() && mapped(p,i+1,h,t,d) && preserves_registrations(s,t),
        Outcome::Goto(name,live) => w.named.is_some() && ({let r=w.named.unwrap();
            &&& parked(p,name,live,r.site,d)
            &&& site_goto(p.layout.sites[i],r.site)
            &&& prefix_of_route(p.layout,i,name,r.site,r.route)
            &&& entered_frames(p,r.route,name,live,c,w.ticks,r.frames)
            &&& t==clip(live,s.locals.len() as int) && preserves_registrations(s,live)
        }),
        Outcome::Broke(regs) => w.named.is_none() && body_out(p,o,t,d) && s.locals.len()<=regs.len()
            && preserves_registrations(s,Store{locals:regs,..t}),
        _ => w.named.is_none() && body_out(p,o,t,d),
    }
}

proof fn nil_alias_step(st:Stmt,g:Scope,x:Ctx,s:Store,h:Scope,o:Outcome,t:Store)
    requires st is Local || st is Assign, step_in(st,g,x,s,true)==Some((h,o,t)),
    ensures o is Normal, stmt_step(st,g,x,s)==Some((h,o,t)), registrations(s)==registrations(t),
{
    step_mode_view(st,g,x,s);
    reveal_with_fuel(step_direct,1);
    reveal(checked_step);
    reveal(no_live_exit);
}

#[verifier::spinoff_prover]
proof fn mapped_alias_successor(p:ImageCase,i:int,g:Scope,s:Store,c:Snapshot,h:Scope,t:Store)
    requires compiled(p), 0<=i<p.body.len(), mapped(p,i,g,s,c),
        i+1<p.layout.runs[group_index(p.layout.runs,i)].to,
        stmt_step(p.body@[i],g,p.x,s)==Some((h,Outcome::Normal,t)), registrations(s)==registrations(t),
    ensures mapped(p,i+1,h,t,c),
{
    hide(layout_block);
    let l=p.layout;
    let ast=p.body;
    assert(layout_block(ast,l)) by { reveal(compiled); }
    let k=group_at(ast,l,i);
    let r=l.runs[k];
    assert(!terminal_labels(p,i)) by { reveal(terminal_labels); }
    assert(group_mapped(p,i,g,s,c)) by { reveal(mapped); reveal(cut_mapped); }
    let start=store(r.pre,p.x,c);
    assert(span(ast@,r.from,i,r.pre.scope)(p.x,start)==Some((g,Outcome::Normal,s))) by { reveal(group_mapped); }
    advance_group_span(ast@,r.from,i,r.pre.scope,p.x,start,g,s,h,t);
    assert(quiet_when_no_close(p,t)) by {
        reveal(quiet_when_no_close); reveal(mapped); reveal(close_pending); reveal(registrations);
    }
    assert(mapped(p,i+1,h,t,c)) by { reveal(mapped); reveal(group_mapped); }
}

// The first source statements in a fused LOADNIL advance the source alias
// but do not advance the machine. Only the last alias dispatches the word.
#[verifier::spinoff_prover]
proof fn fused_alias_run(p:ImageCase,i:int,g:Scope,s:Store,c:Snapshot,h:Scope,o:Outcome,t:Store) -> (w:StatementRun)
    requires compiled(p), 0<=i<p.body.len(), mapped(p,i,g,s,c),
        i+1<p.layout.runs[group_index(p.layout.runs,i)].to,
        step_in(p.body@[i],g,p.x,s,true)==Some((h,o,t)),
    ensures statement_execution(p,i,s,c,h,o,t,w), w.ticks==0,
{
    hide(layout_block);
    assert(layout_block(p.body,p.layout)) by { reveal(compiled); }
    group_at(p.body,p.layout,i);
    nil_alias_step(p.body@[i],g,p.x,s,h,o,t);
    mapped_alias_successor(p,i,g,s,c,h,t);
    assert(preserves_registrations(s,t)) by { reveal(preserves_registrations); reveal(prefix); }
    assert(world_trace(p.x.l,c,p.code,0)==Some(c));
    StatementRun{end:c,ticks:0,named:None}
}

proof fn image_extent(p:ImageCase)
    requires compiled(p),
    ensures p.layout.right<=p.done.code.len()<p.code.len(),
{
    hide(layout_block);
    let l=p.layout;
    let m=l.image.unwrap();
    assert(layout_block(p.body,l) && prefix(m.patched,p.done.code) && masked_halts(p)) by { reveal(compiled); }
    layout_emitted(p.body,l);
    let ab=aim(m.entry,masked_done(p),p.code);
    assert(ab.code.len()==p.done.code.len()) by { reveal(aim); }
    reveal(masked_halts); reveal(prefix); reveal(halts); reveal(begins); reveal(starts); reveal(wired);
}

#[verifier::spinoff_prover]
proof fn direct_goto_run(p:ImageCase,i:int,g:Scope,s:Store,c:Snapshot) -> (w:StatementRun)
    requires compiled(p), 0<=i<p.body.len(), p.body@[i] is Goto, mapped(p,i,g,s,c),
    ensures statement_execution(p,i,s,c,g,Outcome::Goto(p.body@[i]->Goto_0@,s),s,w), w.ticks==0,
{
    hide(layout_block);
    hide(compiled);
    hide(statement_execution);
    let l=p.layout;
    let st=p.body@[i];
    assert(layout_block(p.body,l)) by { reveal(compiled); }
    assert(!terminal_labels(p,i)) by { reveal(terminal_labels); }
    assert(group_mapped(p,i,g,s,c) && c.3==l.sites[i].left) by { reveal(mapped); reveal(cut_mapped); }
    image_extent(p);
    let (o,pos)=reached_direct_goto(p.body,l,i,p.x,p.code,c,g,s);
    direct_goto(st,g,p.x,s);
    assert(o.name==st->Goto_0@);
    assert(bank(p.x,s,c));
    assert(parked(p,o.name,s,o,c));
    assert(prefix_of_route(l,i,o.name,o,pos));
    scope_path_root(p.body,l,pos,|_:ScopeId,image:LayoutBlock| image);
    scope_path_root(p.body,l,pos,|id:ScopeId,_:LayoutBlock| id);
    let rows=Seq::<Entered>::empty();
    assert(rows.map_values(|e:Entered| ScopeId{body:e.body,pc:e.pc}) =~= Seq::<ScopeId>::empty());
    assert(entered_frames(p,pos,o.name,s,c,0,rows)) by { reveal(entered_frames); }
    let w=StatementRun{end:c,ticks:0,named:Some(NamedRun{site:o,route:pos,frames:rows})};
    assert(world_trace(p.x.l,c,p.code,0)==Some(c));
    assert(clip(s,s.locals.len() as int)==s) by { reveal(clip); assert(s.locals.take(s.locals.len() as int) =~= s.locals); }
    assert(preserves_registrations(s,s)) by { reveal(preserves_registrations); reveal(prefix); }
    assert(statement_execution(p,i,s,c,g,Outcome::Goto(o.name,s),s,w)) by { reveal(statement_execution); }
    w
}

#[verifier::spinoff_prover]
proof fn raw_group_word(p:ImageCase,pre:Gen,post:Gen,pc:int)
    requires patch_frame(p), !patched_at(p.layout,pc), pre.code.len()<=pc<post.code.len(),
        ({let l=p.layout; let a=l.image.unwrap().entry; let raw=layout_image(l,a);
            l.left==a.code.len() && l.right==raw.code.len() && p.done.exits==raw.exits
                && entered(a,pre) && entered(pre,post) && entered(pre,raw) && entered(post,raw)
        }),
    ensures p.code[pc]==aim(pre,post,p.code).code[pc],
{
    let l=p.layout;
    let a=l.image.unwrap().entry;
    let raw=layout_image(l,a);
    reveal(aim);
    if !stopped(pre,post,pc) {
        stopped_split(a,pre,raw,pc);
        stopped_split(pre,post,raw,pc);
        assert(!stopped(a,pre,pc) && !stopped(post,raw,pc)) by { reveal(stopped); reveal(entered); }
        assert(!stopped(a,p.done,pc)) by { reveal(stopped); }
        assert(p.code[pc]==raw.code[pc]) by { reveal(patch_frame); reveal(entered); }
        assert(raw.code[pc]==post.code[pc]) by { reveal(entered); }
    } else { reveal(stopped); }
}

// Reuse the source group's frame with its patched instruction image.
#[verifier::spinoff_prover]
proof fn rebased_group_halts(p:ImageCase,i:int,c:Snapshot,v:Gen)
    requires compiled(p), 0<=i<p.body.len(), reaches(p.x.l,p.code,p.initial,c),
        ({let r=p.layout.runs[group_index(p.layout.runs,i)]; let aimed=aim(r.pre,v,p.code);
            &&& c.3==r.pre.code.len() && c.0.len()==p.initial.0.len()
            &&& v==(Gen { code:v.code,..r.post }) && v.code.len()==r.post.code.len()
            &&& forall |pc:int| r.pre.code.len()<=pc<r.post.code.len() ==> #[trigger] p.code[pc]==aimed.code[pc]
        }),
    ensures halts(p.layout.runs[group_index(p.layout.runs,i)].pre,v,p.x,p.code,c,p.break_to),
{
    hide(layout_block);
    let l=p.layout;
    let a=l.image.unwrap().entry;
    let raw=layout_image(l,a);
    assert(layout_block(p.body,l) && sane(a) && l.closed==Some(p.done)
        && prefix(l.image.unwrap().patched,p.done.code) && masked_halts(p)) by { reveal(compiled); }
    let k=group_at(p.body,l,i);
    let r=l.runs[k];
    group_frames(p.body,l,k);
    layout_emitted(p.body,l);
    goto_lowering::label_patch_width(raw.code,l.image.unwrap().patched,l.labels);
    assert(raw.exits==p.done.exits && l.left==a.code.len() && l.right==raw.code.len() && scope_storage(a,raw,p.done));
    let ab=aim(a,masked_done(p),p.code);
    let rb=aim(r.pre,v,p.code);
    reveal(masked_halts); reveal(masked_done); reveal(halts); reveal(begins); reveal(starts); reveal(wired);
    assert(ab.code.len()==p.done.code.len() && rb.code.len()==r.post.code.len()
        && rb.top==r.post.top && rb.scope==r.post.scope && ab.scope==p.done.scope) by { reveal(aim); }
    assert(r.post.top<=raw.top && raw.scope.flags==r.post.scope.flags==a.scope.flags) by { reveal(entered); }
    assert(p.done.scope.flags==a.scope.flags && p.done.top==a.top) by { reveal(widened); }
    assert(r.post.top<=p.x.l.regs.len()) by { reveal(serves); }
    served(p.x,raw,ab);
    assert(prefix(r.post.constants,raw.constants) && prefix(r.post.captured,raw.captured)
        && r.post.outer==raw.outer && r.post.stack<=raw.stack) by { reveal(entered); }
    assert(rb.constants==r.post.constants && rb.captured==r.post.captured && rb.stack==r.post.stack && rb.outer==r.post.outer) by { reveal(aim); }
    served(p.x,rb,raw);
    allocation_schedule_reached(p.x,p.code,p.initial,c);
    assert(a.exits.len()<=r.pre.exits.len()<=r.post.exits.len()<=p.done.exits.len()) by { reveal(entered); reveal(prefix); }
    assert forall |j:int| r.pre.exits.len()<=j<r.post.exits.len() implies jumps_to(p.code,#[trigger] r.post.exits[j] as int,p.break_to) by {
        assert(r.post.exits[j]==p.done.exits[j]) by { reveal(entered); reveal(prefix); }
    }
}

#[verifier::spinoff_prover]
proof fn raw_group_frame(p:ImageCase,i:int) -> (r:RunGroup)
    requires compiled(p), 0<=i<p.body.len(),
    ensures ({let l=p.layout; let a=l.image.unwrap().entry; let raw=layout_image(l,a);
        &&& r==l.runs[group_index(l.runs,i)]
        &&& l.left==a.code.len() && l.right==raw.code.len() && p.done.exits==raw.exits
        &&& entered(a,r.pre) && entered(r.pre,r.post) && entered(r.pre,raw) && entered(r.post,raw)
    }),
{
    hide(layout_block);
    let l=p.layout;
    let a=l.image.unwrap().entry;
    let raw=layout_image(l,a);
    assert(layout_block(p.body,l) && sane(a) && l.closed==Some(p.done)) by { reveal(compiled); }
    let k=group_at(p.body,l,i);
    group_frames(p.body,l,k);
    layout_emitted(p.body,l);
    goto_lowering::label_patch_width(raw.code,l.image.unwrap().patched,l.labels);
    l.runs[k]
}

#[verifier::spinoff_prover]
proof fn group_halts(p:ImageCase,i:int,c:Snapshot)
    requires compiled(p), patch_frame(p), 0<=i<p.body.len(),
        ({let r=p.layout.runs[group_index(p.layout.runs,i)];
            c.3==r.pre.code.len() && c.0.len()==p.initial.0.len()
                && (forall |pc:int| r.pre.code.len()<=pc<r.post.code.len() ==> !#[trigger] patched_at(p.layout,pc))
        }),
        reaches(p.x.l,p.code,p.initial,c),
    ensures ({let r=p.layout.runs[group_index(p.layout.runs,i)]; halts(r.pre,r.post,p.x,p.code,c,p.break_to)}),
{
    let r=raw_group_frame(p,i);
    let rb=aim(r.pre,r.post,p.code);
    assert forall |pc:int| r.pre.code.len()<=pc<r.post.code.len() implies #[trigger] p.code[pc]==rb.code[pc] by {
        raw_group_word(p,r.pre,r.post,pc);
    }
    rebased_group_halts(p,i,c,r.post);
}

#[verifier::spinoff_prover]
proof fn flat_physical_arrival(p:ImageCase,i:int,g:Scope,s:Store,c:Snapshot,h:Scope,o:Outcome,t:Store) -> (d:Snapshot)
    requires compiled(p), patch_frame(p), 0<=i<p.body.len(), flat_returns::flat_statement(p.body@[i]), mapped(p,i,g,s,c),
        step_in(p.body@[i],g,p.x,s,true)==Some((h,o,t)),
        ({let r=p.layout.runs[group_index(p.layout.runs,i)];
            r.to==i+1 && (forall |pc:int| r.pre.code.len()<=pc<r.post.code.len() ==> !#[trigger] patched_at(p.layout,pc))
        }),
    ensures ({let r=p.layout.runs[group_index(p.layout.runs,i)];
        halts(r.pre,r.post,p.x,p.code,c,p.break_to)
            && arrived(r.pre,r.post,p.x,p.code,c,d,o,t,p.break_to) && (o is Normal ==> h==r.post.scope)
    }),
{
    hide(layout_block);
    let ast=p.body;
    let l=p.layout;
    assert(layout_block(ast,l)) by { reveal(compiled); }
    let k=group_at(ast,l,i);
    let r=l.runs[k];
    assert(!(ast@[i] is Label));
    assert(!terminal_labels(p,i)) by { reveal(terminal_labels); }
    assert(group_mapped(p,i,g,s,c) && c.0.len()==p.initial.0.len() && reaches(p.x.l,p.code,p.initial,c)) by {
        reveal(mapped); reveal(cut_mapped);
    }
    assert(c.3==r.pre.code.len() && span(ast@,r.from,i,r.pre.scope)(p.x,store(r.pre,p.x,c))==Some((g,Outcome::Normal,s))) by { reveal(group_mapped); }
    group_halts(p,i,c);
    ready_group_entry(ast,l,i,p.x,p.code,c,p.break_to,g,s);
    flat_returns::flat_step(ast@[i],g,p.x,s);
    span_one(ast@,i,g);
    run_from_group_position(ast,l,i,p.x,p.code,c,p.break_to,g,s)
}

#[verifier::spinoff_prover]
proof fn flat_step_shape(st:Stmt,g:Scope,x:Ctx,s:Store,h:Scope,o:Outcome,t:Store)
    requires flat_returns::flat_statement(st), step_in(st,g,x,s,true)==Some((h,o,t)),
    ensures !(o is Goto || o is LoopDone), o is Broke ==> st is Break && t==s && o->Broke_0==s.locals,
{
    hide(step_in);
    step_mode_view(st,g,x,s);
    reveal_with_fuel(step_direct,1);
    reveal(checked_step);
    match st {
        Stmt::Global(names,es) => super::super::global_declaration::globals_keep_locals(names@,es@,g,x,s),
        Stmt::LocalFunction(name,rhs) => local_functions::local_preserves_closing(name,rhs,g,x,s),
        Stmt::CloseLocal(..) => { reveal(close_init); },
        _ => {},
    }
}

proof fn group_live_bounds(p:ImageCase,r:RunGroup,c:Snapshot,d:Snapshot)
    requires halts(r.pre,r.post,p.x,p.code,c,p.break_to), entered(r.pre,r.post), d.0.len()==c.0.len(),
    ensures r.pre.top<=r.post.top<=p.x.l.regs.len()<=d.0.len(), p.x.l.regs.len()<=255,
{
    reveal(halts); reveal(begins); reveal(starts); reveal(wired); reveal(aim); reveal(serves); reveal(entered); reveal(sane);
}

#[verifier::spinoff_prover]
proof fn quiet_after_flat(p:ImageCase,i:int,s:Store,t:Store)
    requires compiled(p), 0<=i<p.body.len(), quiet_when_no_close(p,s),
        !(p.body@[i] is CloseLocal) ==> registrations(s)==registrations(t),
    ensures quiet_when_no_close(p,t),
{
    hide(layout_block);
    reveal(quiet_when_no_close);
    if p.body@[i] is CloseLocal {
        assert(declares_closer(p.body@,p.body.len() as int));
        assert(layout_block(p.body,p.layout) && p.layout.closed==Some(p.done)) by { reveal(compiled); }
        layout_emitted(p.body,p.layout);
        assert(p.layout.right<p.done.code.len());
    } else { reveal(close_pending); reveal(registrations); }
}

#[verifier::spinoff_prover]
proof fn mapped_group_end(p:ImageCase,i:int,h:Scope,t:Store,d:Snapshot)
    requires compiled(p), 0<=i<p.body.len(), reaches(p.x.l,p.code,p.initial,d), d.0.len()==p.initial.0.len(),
        quiet_when_no_close(p,t), bank(p.x,t,d),
        ({let r=p.layout.runs[group_index(p.layout.runs,i)];
            r.to==i+1 && d.3==r.post.code.len() && h==r.post.scope && t==store(r.post,p.x,d) && t.locals.len()==r.post.top
        }),
    ensures mapped(p,i+1,h,t,d),
{
    hide(layout_block);
    let l=p.layout;
    let ast=p.body;
    assert(layout_block(ast,l)) by { reveal(compiled); }
    let k=group_at(ast,l,i);
    let r=l.runs[k];
    if i+1==ast.len() {
        group_base(p,i,k);
        assert(r.pre.top<=r.post.top) by { reveal(entered); }
    } else {
        let q=l.runs[group_index(l.runs,i+1)];
        assert(q.pre==r.post && q.from==i+1 && d.3==l.sites[i+1].left);
        span_empty(ast@,i+1,h,p.x,t);
        assert(group_mapped(p,i+1,h,t,d)) by { reveal(group_mapped); reveal(bank); }
    }
}

#[verifier::spinoff_prover]
proof fn normal_group_landing(p:ImageCase,i:int,g:Scope,s:Store,c:Snapshot,h:Scope,t:Store,d:Snapshot)
    requires compiled(p), 0<=i<p.body.len(), mapped(p,i,g,s,c),
        step_in(p.body@[i],g,p.x,s,true)==Some((h,Outcome::Normal,t)),
        ({let r=p.layout.runs[group_index(p.layout.runs,i)];
            r.to==i+1 && h==r.post.scope && halts(r.pre,r.post,p.x,p.code,c,p.break_to) && ended(r.post,p.x,p.code,c,d,t)
        }),
    ensures mapped(p,i+1,h,t,d), preserves_registrations(s,t),
{
    hide(layout_block);
    let l=p.layout;
    let ast=p.body;
    assert(layout_block(ast,l)) by { reveal(compiled); }
    let k=group_at(ast,l,i);
    let r=l.runs[k];
    ended_at(r.post,p.x,p.code,c,d,t);
    group_live_bounds(p,r,c,d);
    entered_sane(r.pre,r.post);
    assert(0<=r.post.top) by { reveal(sane); }
    assert(t.locals.len()==r.post.top && bank(p.x,t,d)) by { reveal(bank); reveal(store); reveal(store_heap); reveal(heap); }
    normal_keeps_registrations(ast@[i],g,p.x,s,h,t);
    assert(quiet_when_no_close(p,s) && reaches(p.x.l,p.code,p.initial,c) && c.0.len()==p.initial.0.len()) by { reveal(mapped); }
    quiet_after_flat(p,i,s,t);
    join(p.x.l,p.code,p.initial,c,d);
    mapped_group_end(p,i,h,t,d);
}

proof fn group_base(p:ImageCase,i:int,k:int)
    requires compiled(p), 0<=i<p.body.len(), k==group_index(p.layout.runs,i), 0<=k<p.layout.runs.len(),
    ensures 0<=input(p).locals.len()<=p.layout.runs[k].pre.top,
{
    hide(layout_block);
    let l=p.layout;
    let a=l.image.unwrap().entry;
    assert(layout_block(p.body,l) && sane(a)) by { reveal(compiled); }
    group_frames(p.body,l,k);
    assert(a.top<=l.runs[k].pre.top) by { reveal(entered); }
    scope_input_width(p);
}

#[verifier::spinoff_prover]
proof fn group_error(p:ImageCase,r:RunGroup,c:Snapshot,d:Snapshot,t:Store,err:Value)
    requires entered(r.pre,r.post), halts(r.pre,r.post,p.x,p.code,c,p.break_to),
        arrived(r.pre,r.post,p.x,p.code,c,d,Outcome::Raised(err),t,p.break_to),
        input(p).locals.len()<=r.pre.top,
    ensures body_out(p,Outcome::Raised(err),t,d), reaches(p.x.l,p.code,c,d), d.0.len()==c.0.len(),
{
    reveal(arrived);
    group_live_bounds(p,r,c,d);
    let u=store(r.pre,p.x,d);
    assert(bank(p.x,u,d)) by { reveal(bank); reveal(store); reveal(store_heap); reveal(heap); }
    let base=input(p).locals.len() as int;
    clipped_bank(p.x,u,d,base);
    clip_twice(t,base,r.pre.top);
}

#[verifier::spinoff_prover]
proof fn group_break(p:ImageCase,r:RunGroup,c:Snapshot,d:Snapshot,t:Store,regs:Seq<Value>)
    requires entered(r.pre,r.post), halts(r.pre,r.post,p.x,p.code,c,p.break_to),
        arrived(r.pre,r.post,p.x,p.code,c,d,Outcome::Broke(regs),t,p.break_to), t.locals.len()==r.pre.top,
        p.layout.image.unwrap().entry.exits.len()<=r.pre.exits.len() && r.post.exits.len()<=p.done.exits.len(),
    ensures body_out(p,Outcome::Broke(regs),t,d), reaches(p.x.l,p.code,c,d), d.0.len()==c.0.len(),
{
    reveal(arrived); reveal(reached_with_locals);
    group_live_bounds(p,r,c,d);
    let u=store(r.pre,p.x,d);
    assert(bank(p.x,u,d)) by { reveal(bank); reveal(store); reveal(store_heap); reveal(heap); }
    assert(u==t) by { reveal(clip); assert(t.locals.take(r.pre.top) =~= t.locals); }
}

#[verifier::spinoff_prover]
proof fn break_group_store(p:ImageCase,i:int,r:RunGroup,g:Scope,s:Store,c:Snapshot)
    requires 0<=i<p.body.len(), p.body@[i] is Break, mapped(p,i,g,s,c),
        r==p.layout.runs[group_index(p.layout.runs,i)], r.from==i,
        0<=r.pre.top<=c.0.len(),
    ensures s.locals.len()==r.pre.top,
{
    assert(!terminal_labels(p,i)) by { reveal(terminal_labels); }
    assert(group_mapped(p,i,g,s,c)) by { reveal(mapped); reveal(cut_mapped); }
    span_empty(p.body@,i,r.pre.scope,p.x,store(r.pre,p.x,c));
    assert(s==store(r.pre,p.x,c)) by { reveal(group_mapped); }
    reveal(store);
}

proof fn return_group_anchor(p:ImageCase,r:RunGroup,c:Snapshot,d:Snapshot,t:Store,vs:Seq<Value>,regs:Seq<Value>)
    requires p.layout.left<=r.pre.code.len()<=r.post.code.len()<=p.layout.right,
        arrived(r.pre,r.post,p.x,p.code,c,d,Outcome::Returned(vs,regs),t,p.break_to),
    ensures body_out(p,Outcome::Returned(vs,regs),t,c), reaches(p.x.l,p.code,c,c),
{
    reveal(arrived);
    assert(result_suffix(p,c,vs,regs,t));
    stay(p.x.l,p.code,c);
}

#[verifier::spinoff_prover]
proof fn abrupt_flat_landing(p:ImageCase,i:int,g:Scope,s:Store,c:Snapshot,h:Scope,o:Outcome,t:Store,d:Snapshot)
    -> (anchor:Snapshot)
    requires compiled(p), 0<=i<p.body.len(), flat_returns::flat_statement(p.body@[i]), mapped(p,i,g,s,c),
        !(o is Normal), step_in(p.body@[i],g,p.x,s,true)==Some((h,o,t)),
        ({let r=p.layout.runs[group_index(p.layout.runs,i)];
            r.to==i+1 && halts(r.pre,r.post,p.x,p.code,c,p.break_to) && arrived(r.pre,r.post,p.x,p.code,c,d,o,t,p.break_to)
        }),
    ensures body_out(p,o,t,anchor), reaches(p.x.l,p.code,c,anchor), anchor.0.len()==c.0.len(),
        anchor==if o is Returned {c} else {d},
{
    hide(layout_block);
    let ast=p.body;
    let l=p.layout;
    assert(layout_block(ast,l)) by { reveal(compiled); }
    let k=group_at(ast,l,i);
    let r=l.runs[k];
    flat_step_shape(ast@[i],g,p.x,s,h,o,t);
    match o {
        Outcome::Returned(vs,regs) => {
            assert(l.left<=l.sites[i].left<=l.sites[i].right<=l.right) by { reveal(layout_block); }
            return_group_anchor(p,r,c,d,t,vs,regs);
            c
        },
        Outcome::Raised(err) => {
            group_base(p,i,k);
            group_error(p,r,c,d,t,err);
            d
        },
        Outcome::Broke(regs) => {
            assert(r.from==i && t==s);
            group_live_bounds(p,r,c,c);
            group_base(p,i,k);
            break_group_store(p,i,r,g,s,c);
            raw_group_frame(p,i);
            assert(p.layout.image.unwrap().entry.exits.len()<=r.pre.exits.len() && r.post.exits.len()<=p.done.exits.len())
                by { reveal(entered); reveal(prefix); }
            group_break(p,r,c,d,t,regs);
            d
        },
        _ => { assert(false); c },
    }
}

#[verifier::spinoff_prover]
proof fn flat_group_unpatched(ast:Block,l:LayoutBlock,i:int)
    requires layout_block(ast,l), 0<=i<ast.len(), flat_returns::flat_statement(ast@[i]),
    ensures ({let r=l.runs[group_index(l.runs,i)];
        forall |k:int| r.pre.code.len()<=k<r.post.code.len() ==> !#[trigger] patched_at(l,k)
    }),
{
    hide(layout_block);
    let j=group_at(ast,l,i);
    let r=l.runs[j];
    root_layout_site(ast,l,i);
    let site=l.sites[i];
    assert(site.jump.is_none() && site.blocks.len()==0);
    assert forall |k:int| r.pre.code.len()<=k<r.post.code.len() implies !#[trigger] patched_at(l,k) by {
        leaf_has_no_patch(ast,l,i,k);
        if outward_word(l,k) {
            let o=choose |o:SiteOrigin| #[trigger] l.pending.contains(o) && o.pc==k;
            pending_patch_at_site(ast,l,i,o);
            empty_site_no_goto(site,o);
        }
    }
}

#[verifier::spinoff_prover]
proof fn flat_word_run(p:ImageCase,i:int,g:Scope,s:Store,c:Snapshot,h:Scope,o:Outcome,t:Store) -> (w:StatementRun)
    requires compiled(p), patch_frame(p), 0<=i<p.body.len(), flat_returns::flat_statement(p.body@[i]), mapped(p,i,g,s,c),
        step_in(p.body@[i],g,p.x,s,true)==Some((h,o,t)),
        p.layout.runs[group_index(p.layout.runs,i)].to==i+1,
    ensures statement_execution(p,i,s,c,h,o,t,w),
{
    hide(layout_block);
    hide(statement_execution);
    assert(layout_block(p.body,p.layout)) by { reveal(compiled); }
    flat_group_unpatched(p.body,p.layout,i);
    let d=flat_physical_arrival(p,i,g,s,c,h,o,t);
    let end=if o is Normal {
        let r=p.layout.runs[group_index(p.layout.runs,i)];
        assert(ended(r.post,p.x,p.code,c,d,t)) by { reveal(arrived); }
        ended_at(r.post,p.x,p.code,c,d,t);
        normal_group_landing(p,i,g,s,c,h,t,d);
        d
    } else { abrupt_flat_landing(p,i,g,s,c,h,o,t,d) };
    flat_step_shape(p.body@[i],g,p.x,s,h,o,t);
    assert(preserves_registrations(s,s)) by { reveal(preserves_registrations); reveal(prefix); }
    let ticks=choose |n:nat| #[trigger] world_trace(p.x.l,c,p.code,n)==Some(end);
    assert(first_park(p.layout,p.x,p.code,i,c,ticks)) by {
        assert(layout_block(p.body,p.layout)) by { reveal(compiled); }
        root_layout_site(p.body,p.layout,i);
        let site=p.layout.sites[i];
        assert(site.jump.is_none() && site.blocks.len()==0);
        assert forall |o:SiteOrigin| !#[trigger] site_goto(site,o) by { empty_site_no_goto(site,o); }
    }
    let w=StatementRun{end,ticks,named:None};
    assert(statement_execution(p,i,s,c,h,o,t,w)) by { reveal(statement_execution); }
    w
}

#[verifier::spinoff_prover]
pub(super) proof fn statement_flat(p:ImageCase,i:int,g:Scope,s:Store,c:Snapshot,h:Scope,o:Outcome,t:Store) -> (w:StatementRun)
    requires compiled(p), patch_frame(p), 0<=i<p.body.len(), mapped(p,i,g,s,c),
        flat_returns::flat_statement(p.body@[i]) || p.body@[i] is Goto,
        step_in(p.body@[i],g,p.x,s,true)==Some((h,o,t)),
    ensures statement_execution(p,i,s,c,h,o,t,w),
{
    hide(layout_block);
    hide(statement_execution);
    let st=p.body@[i];
    if st is Goto {
        direct_goto(st,g,p.x,s);
        direct_goto_run(p,i,g,s,c)
    } else {
        assert(layout_block(p.body,p.layout)) by { reveal(compiled); }
        let k=group_at(p.body,p.layout,i);
        if i+1<p.layout.runs[k].to { fused_alias_run(p,i,g,s,c,h,o,t) }
        else { flat_word_run(p,i,g,s,c,h,o,t) }
    }
}

proof fn clip_twice(s:Store,lo:int,hi:int)
    requires 0<=lo<=hi,
    ensures clip(clip(s,hi),lo)==clip(s,lo),
{
    reveal(clip);
    if hi<=s.locals.len() { assert(s.locals.take(hi).take(lo) =~= s.locals.take(lo)); }
}

proof fn clipped_bank(x:Ctx,s:Store,d:Snapshot,n:int)
    requires bank(x,s,d), 0<=n,
    ensures bank(x,clip(s,n),d),
{
    reveal(clip);
    reveal(store_heap);
    if n<=s.locals.len() { assert(d.0.take(s.locals.len() as int).take(n) =~= d.0.take(n)); }
}

} // verus!

#[path = "goto_closure.rs"]
mod goto_closure;
