//! Scope walks and named-edge replay, including repeated While turns.
use super::*;
#[path = "goto_cells.rs"]
mod detach_projection;

verus! {

closed spec fn machine_result(p:ImageCase,o:Outcome,s:Store,d:Snapshot) -> bool {
    match o {
        Outcome::Normal => d.3==p.done.code.len() && bank(p.x,s,d) && s.locals.len()==p.done.top,
        _ => body_out(p,o,s,d),
    }
}

type CellView = RegisterCells;

closed spec fn cell_view(x:Ctx,d:Snapshot,v:CellView) -> bool { register_cell_view(x,d,v) }

closed spec fn live_cells(x:Ctx,d:Snapshot,rows:Seq<Entered>,park:CellView,entries:Seq<CellView>) -> bool {
    &&& cell_view(x,d,park) && entries.len()==rows.len()
    &&& forall |j:int| 0<=j<rows.len() ==> ({let e=#[trigger] rows[j];
        &&& cell_view(x,e.frame,entries[j])
        &&& entries[j].ids.take(e.store.locals.len() as int)==park.ids.take(e.store.locals.len() as int)
    })
}

closed spec fn after_detach(before:CellView,after:CellView,lo:int,hi:int) -> bool {
    &&& after.ids.len()==before.ids.len()
    &&& forall |a:int| #[trigger] before.values.dom().contains(a) ==> after.values.dom().contains(a) && after.values[a]==before.values[a]
    &&& forall |i:int| 0<=i<before.ids.len() ==> ({let id=#[trigger] after.ids[i];
        if lo<=i<hi { !before.values.dom().contains(id) && after.values[id]==before.values[before.ids[i]] }
        else { id==before.ids[i] }
    })
}

// G1: compare the raw group image, the owner's patch and the executing code.
proof fn frame(p:ImageCase)
    requires compiled(p),
    ensures patch_frame(p),
{
    hide(layout_block);
    let l=p.layout;
    let m=l.image.unwrap();
    let raw=layout_image(l,m.entry);
    assert(layout_block(p.body,l) && prefix(m.patched,p.done.code) && masked_halts(p)) by { reveal(compiled); }
    layout_emitted(p.body,l);
    assert forall |k:int| l.left<=k<l.right && !owned_at(l,k) && !outward_word(l,k) && !stopped(m.entry,p.done,k)
        implies #[trigger] p.code[k]==raw.code[k] by {
        assert(k<p.done.code.len() && m.patched[k]==p.done.code[k]) by { reveal(prefix); }
        masked_nonoutward_word(p,k);
        goto_lowering::unowned_patch_word(raw.code,m.patched,l.labels,k);
    }
}

#[verifier::spinoff_prover]
proof fn root_pending_parks(p:ImageCase)
    requires strict_compiled(p),
    ensures pending_parks(p.layout,p.code),
{
    hide(layout_block);
    let l=p.layout;
    let m=l.image.unwrap();
    assert(layout_block(p.body,l) && l.closed==Some(p.done) && prefix(m.patched,p.done.code)
        && halts(m.entry,p.done,p.x,p.code,p.initial,p.break_to)) by { reveal(strict_compiled); }
    layout_emitted(p.body,l);
    assert forall |o:SiteOrigin| #[trigger] l.pending.contains(o) implies park_in(p.code,l.left,l.right,o) by {
        assert(block_goto(l.sites,o)) by { reveal(layout_block); }
        let i=goto_site_index(l.sites,o);
        let pos=select_route(p.body,l,o);
        executing_park_words(p.body,l,p.done,p.x,p.code,p.initial,p.break_to,i,o,pos);
    }
    pending_parks_from_words(l,p.code);
}

// G2: initial group (or the end of an empty block).
proof fn seed(p:ImageCase)
    requires compiled(p), quiet_when_no_close(p,input(p)),
    ensures mapped(p,0,p.layout.image.unwrap().entry.scope,input(p),p.initial),
        p.body.len()==0 ==> machine_result(p,Outcome::Normal,input(p),p.initial),
{
    hide(layout_block);
    let l=p.layout;
    let a=l.image.unwrap().entry;
    let s=input(p);
    let c=p.initial;
    assert(layout_block(p.body,l) && (p.body.len()==0 ==> p.done==a)) by { reveal(compiled); }
    masked_entry_bounds(p);
    stay(p.x.l,p.code,c);
    if p.body.len()==0 {
        assert(l.left==l.right==a.code.len()) by { reveal(layout_block); reveal(emitted_block); }
        assert(bank(p.x,s,c)) by { reveal(bank); reveal(input); reveal(store); reveal(store_heap); reveal(heap); }
    } else {
        first_group_source(p.body,l,p.x,s);
        assert(group_mapped(p,0,a.scope,s,c)) by { reveal(group_mapped); reveal(input); }
    }
}

// G3: zero-width label, including a terminal label and a following LOADNIL group.
proof fn label_edge(p:ImageCase,i:int,g:Scope,s:Store,c:Snapshot)
    requires compiled(p), 0<=i<p.body.len(), p.body@[i] is Label, mapped(p,i,g,s,c),
    ensures mapped(p,i+1,g,s,c),
{
    hide(layout_block);
    hide(compiled);
    reveal(mapped);
    assert(layout_block(p.body,p.layout)) by { reveal(compiled); }
    let r=p.layout.runs[group_index(p.layout.runs,i)];
    let at=store(r.pre,p.x,c);
    label_group_successor(p.body,p.layout,i,p.x,at);
    if cut_mapped(p,i,g,s,c) {
        assert(terminal_labels(p,i+1)) by { reveal(terminal_labels); }
        return;
    }
    reveal(group_mapped);
    assert(g==r.pre.scope && s==at);
    assert(r.pre.top<=p.x.l.regs.len()<=c.0.len());
    if i+1==p.body.len() {
        label_lexical(p.body,p.layout,i);
        scope_input_width(p);
        assert(s.locals.len()==r.pre.top && c.0.take(r.pre.top)==s.locals) by { reveal(store); }
        assert(heap(p.x.l,c)==store_heap(s)) by { reveal(store); reveal(heap); reveal(store_heap); }
        assert(bank(p.x,s,c));
    } else {
        let q=p.layout.runs[group_index(p.layout.runs,i+1)];
        assert(q.pre==r.pre && q.from==i+1 && p.layout.sites[i+1].left==c.3);
        assert(span(p.body@,q.from,i+1,q.pre.scope)(p.x,store(q.pre,p.x,c))==Some((g,Outcome::Normal,s)));
    }
}

#[verifier::spinoff_prover]
proof fn do_source_step(st:Stmt,g:Scope,x:Ctx,s:Store,h:Scope,o:Outcome,t:Store)
    requires st is Do, step_in(st,g,x,s,true)==Some((h,o,t)),
    ensures h==g, block_run(st->Do_0,g,x,s)==Some((o,t)),
{
    hide(run_block);
    hide(block_steps);
    hide(stmt_run);
    hide(step_direct);
    hide(step_in);
    step_mode_view(st,g,x,s);
    let body=st->Do_0;
    let linear=step_direct(st,g,x,s,false).is_some();
    flat_returns::direct_do(body,g,x,s,!linear);
    assert(kept(g,run_block(body,g,x,s,!linear))==Some((h,o,t))) by { reveal(checked_step); }
    assert(h==g && run_block(body,g,x,s,!linear)==Some((o,t))) by { reveal(kept); }
    if linear {
        assert(linear_block_run(body,g,x,s)==Some((o,t))) by { reveal(linear_block_run); }
        linear_agrees(body,g,x,s);
    } else { reveal(block_run); }
}

#[verifier::spinoff_prover]
proof fn if_source_step(st:Stmt,g:Scope,x:Ctx,s:Store,h:Scope,o:Outcome,t:Store) -> (arm:(int,Store))
    requires st is If, step_in(st,g,x,s,true)==Some((h,o,t)),
    ensures ({let bs=st->If_0@; let (i,u)=arm;
        &&& h==g && 0<=i<=bs.len() && first_true(bs,g,x,s)==Some(arm)
        &&& block_run(if i<bs.len() {bs[i].1} else {st->If_1},g,x,u)==Some((o,t))
    }),
{
    hide(run_block); hide(block_steps); hide(stmt_run); hide(step_direct); hide(step_in); hide(first_true);
    step_mode_view(st,g,x,s);
    let bs=st->If_0@;
    let linear=step_direct(st,g,x,s,false).is_some();
    assert(st==Stmt::If(st->If_0,st->If_1));
    flat_returns::direct_if(st->If_0,st->If_1,g,x,s,!linear);
    assert(first_true(bs,g,x,s).is_some()) by { reveal(checked_step); }
    let (i,u)=first_true(bs,g,x,s).unwrap();
    first_true_frame(bs,g,x,s,i,u);
    let b=if i<bs.len() {bs[i].1} else {st->If_1};
    assert(kept(g,run_block(b,g,x,u,!linear))==Some((h,o,t))) by { reveal(checked_step); }
    assert(h==g && run_block(b,g,x,u,!linear)==Some((o,t))) by { reveal(kept); }
    if linear {
        assert(linear_block_run(b,g,x,u)==Some((o,t))) by { reveal(linear_block_run); }
        linear_agrees(b,g,x,u);
    } else { reveal(block_run); }
    (i,u)
}

proof fn first_true_frame(bs:Seq<(Expr,Block)>,g:Scope,x:Ctx,s:Store,i:int,u:Store)
    requires first_true(bs,g,x,s)==Some((i,u)),
    ensures 0<=i<=bs.len(), u.locals==s.locals, registrations(u)==registrations(s),
    decreases bs.len(),
{
    reveal_with_fuel(first_true,1);
    if bs.len()>0 {
        let e=bs[0].0;
        let (v,t)=meaning(e,g)(x,s).unwrap();
        eval_locals(e,g,x,s);
        reveal(meaning);
        if !live(v) { first_true_frame(bs.skip(1),g,x,t,i-1,u); }
    }
}

#[verifier::spinoff_prover]
proof fn while_source_step(st:Stmt,g:Scope,x:Ctx,s:Store,h:Scope,o:Outcome,t:Store) -> (turn:(bool,nat,Outcome,Store))
    requires st is While, step_in(st,g,x,s,true)==Some((h,o,t)),
    ensures ({let (resolve,n,exit,u)=turn;
        &&& h==g && !close_pending(s.log,s.locals.len() as int)
        &&& whirl(st->While_0,g,rounds_in(st->While_1,g,x,resolve),n,x,s)==Some((exit,u))
        &&& while_leave(s,Some((exit,u)))==Some((o,t))
    }),
{
    hide(run_block); hide(step_in); hide(step_direct); hide(whirl); hide(while_leave);
    step_mode_view(st,g,x,s);
    let resolve=!step_direct(st,g,x,s,false).is_some();
    let test=st->While_0;
    let body=st->While_1;
    let round=rounds_in(body,g,x,resolve);
    assert(st==Stmt::While(test,body));
    flat_returns::direct_while(test,body,g,x,s,resolve);
    assert(settle(test,g,round,x,s)==Some((o,t)) && h==g) by { reveal(checked_step); reveal(kept); }
    reveal(settle);
    let n=choose |n:nat| #[trigger] whirl(test,g,round,n,x,s).is_some();
    let (exit,u)=whirl(test,g,round,n,x,s).unwrap();
    assert(!close_pending(s.log,s.locals.len() as int)) by { reveal(while_leave); }
    (resolve,n,exit,u)
}

#[verifier::spinoff_prover]
proof fn successful_whirl_head(test:Expr,g:Scope,x:Ctx,s:Store,round:spec_fn(Store)->Run,n:nat,o:Outcome,t:Store)
    requires whirl(test,g,round,n,x,s)==Some((o,t)),
    ensures n>0, meaning(test,g)(x,s).is_some(), ({let (v,u)=meaning(test,g)(x,s).unwrap();
        if live(v) {
            let r=round(u);
            &&& r.is_some()
            &&& if r.unwrap().0 is Normal { whirl(test,g,round,(n-1) as nat,x,r.unwrap().1)==Some((o,t)) }
                else { r==Some((o,t)) }
        } else { o is Normal && t==u }
    }),
{
    reveal_with_fuel(whirl,1);
}

#[verifier::spinoff_prover]
proof fn completed_scope_mode(b:Block,g:Scope,x:Ctx,s:Store,resolve:bool)
    requires run_block(b,g,x,s,resolve).is_some(),
    ensures run_block(b,g,x,s,resolve)==block_run(b,g,x,s),
{
    hide(run_block);
    if !resolve {
        assert(linear_block_run(b,g,x,s).is_some()) by { reveal(linear_block_run); }
        linear_agrees(b,g,x,s);
        reveal(linear_block_run);
    } else { reveal(block_run); }
}

proof fn test_store_frame(e:Expr,g:Scope,x:Ctx,s:Store,v:Value,t:Store)
    requires meaning(e,g)(x,s)==Some((v,t)),
    ensures t.locals==s.locals, registrations(t)==registrations(s),
{
    eval_locals(e,g,x,s);
    reveal(meaning);
}

proof fn while_round_view(b:Block,g:Scope,x:Ctx,s:Store,resolve:bool)
    ensures rounds_in(b,g,x,resolve)(s)==run_block(b,g,x,s,resolve),
{ reveal(rounds_in); }

#[verifier::spinoff_prover]
proof fn while_head_source(test:Expr,body:Block,g:Scope,x:Ctx,s:Store,resolve:bool,n:nat,o:Outcome,t:Store)
    requires whirl(test,g,rounds_in(body,g,x,resolve),n,x,s)==Some((o,t)),
    ensures n>0, meaning(test,g)(x,s).is_some(), ({let (v,u)=meaning(test,g)(x,s).unwrap();
        &&& u.locals==s.locals && registrations(u)==registrations(s)
        &&& if live(v) {
            let r=run_block(body,g,x,u,resolve);
            &&& r.is_some() && r==block_run(body,g,x,u)
            &&& if r.unwrap().0 is Normal {
                whirl(test,g,rounds_in(body,g,x,resolve),(n-1) as nat,x,r.unwrap().1)==Some((o,t))
            } else { r==Some((o,t)) }
        } else { o is Normal && t==u }
    }),
{
    hide(whirl); hide(run_block); hide(rounds_in); hide(meaning); hide(block_run);
    let round=rounds_in(body,g,x,resolve);
    successful_whirl_head(test,g,x,s,round,n,o,t);
    let (v,u)=meaning(test,g)(x,s).unwrap();
    test_store_frame(test,g,x,s,v,u);
    if live(v) {
        while_round_view(body,g,x,u,resolve);
        completed_scope_mode(body,g,x,u,resolve);
    }
}

// A Do enters its child at the statement's own dispatch tick.
#[verifier::spinoff_prover]
proof fn do_child_entry(p:ImageCase,i:int,g:Scope,s:Store,c:Snapshot) -> (q:ImageCase)
    requires compiled(p), 0<=i<p.body.len(), mapped(p,i,g,s,c), p.body@[i] is Do,
    ensures ({let r=p.layout.runs[group_index(p.layout.runs,i)];
        &&& q.body==p.body@[i]->Do_0 && q.layout==p.layout.sites[i].blocks[0]
        &&& layout_block(q.body,q.layout) && q.layout.closed==Some(q.done) && q.layout.image.is_some()
        &&& q.done==r.post && q.layout.image.unwrap().entry==r.pre && !q.layout.image.unwrap().repeat
        &&& q.x==p.x && q.code==p.code && q.break_to==p.break_to && q.initial==c
        &&& g==r.pre.scope && s==input(q) && bank(q.x,s,c) && c.3==q.layout.left
    }),
{
    hide(layout_block);
    let ast=p.body;
    let l=p.layout;
    assert(layout_block(ast,l)) by { reveal(compiled); }
    root_layout_site(ast,l,i);
    let k=group_at(ast,l,i);
    let r=l.runs[k];
    let child=l.sites[i].blocks[0];
    do_layout(ast,l,i);
    assert(r.from==i && r.to==i+1);
    assert(!terminal_labels(p,i)) by { reveal(terminal_labels); }
    assert(group_mapped(p,i,g,s,c)) by { reveal(mapped); reveal(cut_mapped); }
    span_empty(ast@,i,r.pre.scope,p.x,store(r.pre,p.x,c));
    assert(g==r.pre.scope && s==store(r.pre,p.x,c) && 0<=r.pre.top<=p.x.l.regs.len()<=c.0.len()
        && c.3==r.pre.code.len()) by { reveal(group_mapped); }
    let q=ImageCase{body:ast@[i]->Do_0,layout:child,done:r.post,x:p.x,code:p.code,initial:c,break_to:p.break_to};
    assert(q.layout.left==r.pre.code.len()) by { layout_emitted(q.body,q.layout); }
    assert(bank(q.x,s,c) && s==input(q)) by { reveal(bank); reveal(input); reveal(store); reveal(heap); reveal(store_heap); }
    q
}

proof fn do_patch_is_outward(p:ImageCase,i:int,q:ImageCase,pc:int)
    requires layout_block(p.body,p.layout), 0<=i<p.body.len(), p.body@[i] is Do,
        q.layout==p.layout.sites[i].blocks[0], p.layout.sites[i].left<=pc<p.layout.sites[i].right,
        owned_at(p.layout,pc) || outward_word(p.layout,pc),
    ensures outward_word(q.layout,pc),
{
    hide(layout_block);
    root_layout_site(p.body,p.layout,i);
    let o=if owned_at(p.layout,pc) { named_patch_at_site(p.body,p.layout,i,pc) } else {
        let o=choose |o:SiteOrigin| #[trigger] p.layout.pending.contains(o) && o.pc==pc;
        pending_patch_at_site(p.body,p.layout,i,o);
        o
    };
    only_child_pending(p.layout.sites[i],o);
}

#[verifier::spinoff_prover]
proof fn do_group_halts(p:ImageCase,i:int,g:Scope,s:Store,c:Snapshot) -> (q:ImageCase)
    requires compiled(p), patch_frame(p), 0<=i<p.body.len(), mapped(p,i,g,s,c), p.body@[i] is Do,
    ensures ({let r=p.layout.runs[group_index(p.layout.runs,i)];
        &&& q.body==p.body@[i]->Do_0 && q.layout==p.layout.sites[i].blocks[0]
        &&& layout_block(q.body,q.layout) && q.layout.closed==Some(q.done) && q.layout.image.is_some()
        &&& q.done==r.post && q.layout.image.unwrap().entry==r.pre && !q.layout.image.unwrap().repeat
        &&& q.x==p.x && q.code==p.code && q.break_to==p.break_to && q.initial==c
        &&& g==r.pre.scope && s==input(q) && bank(q.x,s,c) && c.3==q.layout.left
        &&& compiled(q)
    }),
{
    hide(layout_block);
    let q=do_child_entry(p,i,g,s,c);
    let r=raw_group_frame(p,i);
    assert(layout_block(p.body,p.layout)) by { reveal(compiled); }
    group_at(p.body,p.layout,i);
    let v=masked_done(q);
    let aimed=aim(r.pre,v,p.code);
    assert(v==(Gen{code:v.code,..r.post}) && v.code.len()==r.post.code.len());
    assert forall |pc:int| r.pre.code.len()<=pc<r.post.code.len() implies #[trigger] p.code[pc]==aimed.code[pc] by {
        if !outward_word(q.layout,pc) {
            if owned_at(p.layout,pc) || outward_word(p.layout,pc) {
                assert(p.layout.sites[i].left<=pc<p.layout.sites[i].right);
                do_patch_is_outward(p,i,q,pc);
            }
            raw_group_word(p,r.pre,r.post,pc);
            assert(v.code[pc]==r.post.code[pc]);
        } else { assert(v.code[pc]==p.code[pc]); }
        reveal(aim); reveal(stopped);
        assert(stopped(r.pre,v,pc)==stopped(r.pre,r.post,pc));
    }
    assert(reaches(p.x.l,p.code,p.initial,c) && c.0.len()==p.initial.0.len()) by { reveal(mapped); }
    assert(c.3==r.pre.code.len()) by { layout_emitted(q.body,q.layout); }
    rebased_group_halts(p,i,c,v);
    layout_emitted(p.body,p.layout);
    let a=p.layout.image.unwrap().entry;
    let k=group_at(p.body,p.layout,i);
    assert(sane(a)) by { reveal(compiled); }
    group_frames(p.body,p.layout,k);
    assert(sane(r.pre)) by {
        entered_sane(a,r.pre);
    }
    assert(compiled(q)) by { reveal(compiled); reveal(masked_halts); layout_emitted(q.body,q.layout); }
    q
}

// Express the same entries relative to an earlier trace start. This
// shifts their ticks without choosing any new entry snapshots.
#[verifier::spinoff_prover]
proof fn shift_entered_frames(p:ImageCase,path:Seq<int>,c:Snapshot,d:Snapshot,prefix:nat,n:nat,name:Seq<char>,live:Store,rows:Seq<Entered>)
    -> (shifted:Seq<Entered>)
    requires world_trace(p.x.l,c,p.code,prefix)==Some(d), entered_frames(p,path,name,live,d,n,rows),
    ensures entered_frames(p,path,name,live,c,prefix+n,shifted),
        shifted==rows.map_values(|e:Entered| Entered{tick:prefix+e.tick,..e}),
{
    let ids=|e:Entered| ScopeId{body:e.body,pc:e.pc};
    let images=scope_path_with(p.body,p.layout,path,|_:ScopeId,x:LayoutBlock| x);
    let r=rows.map_values(|e:Entered| Entered{tick:prefix+e.tick,..e});
    assert(r.map_values(ids) =~= rows.map_values(ids));
    assert forall |j:int| 0<=j<r.len() implies ({let e=#[trigger] r[j];
        reached_entry(p.x,p.code,c,e,images[j],name,live)
            && e.tick<=prefix+n && (j>0 ==> r[j-1].tick<=e.tick)
    }) by {
        let before=rows[j];
        let after=r[j];
        assert(after==Entered{tick:prefix+before.tick,..before});
        assert(world_trace(p.x.l,d,p.code,before.tick)==Some(before.frame)) by { reveal(reached_entry); }
        split(p.x.l,p.code,c,prefix,before.tick);
        assert(reached_entry(p.x,p.code,c,after,images[j],name,live)) by { reveal(reached_entry); reveal(escapes_from); }
    }
    r
}

proof fn registration_transitive(s:Store,t:Store,u:Store)
    requires s.locals.len()<=t.locals.len(), preserves_registrations(s,t), preserves_registrations(t,u),
        t.locals.len()<=u.locals.len(),
    ensures preserves_registrations(s,u),
{
    reveal(preserves_registrations); reveal(registrations); reveal(close_pending); reveal(prefix);
    if !close_pending(s.log,s.locals.len() as int) {
        let a=bind::close_slots(s.log);
        let b=bind::close_slots(t.log);
        let d=bind::close_slots(u.log);
        if b.len()>0 { assert(b.last()==b[b.len()-1]); }
        if b.len()==a.len() { assert(a =~= b); }
        assert(!close_pending(t.log,t.locals.len() as int));
        assert forall |k:int| a.len()<=k<d.len() implies s.locals.len()<=#[trigger] d[k]<u.locals.len() by {
            if k<b.len() { assert(d[k]==b[k]); }
        }
        assert forall |j:int,k:int| a.len()<=j<k<d.len() implies #[trigger] d[j]<#[trigger] d[k] by {
            if k<b.len() { assert(d[j]==b[j] && d[k]==b[k]); }
            else if j<b.len() { assert(d[j]==b[j] && b[j]<t.locals.len()<=d[k]); }
        }
        assert(d.take(a.len() as int) =~= a);
    }
}

#[verifier::spinoff_prover]
proof fn cut_keeps_registrations(s:Store,live:Store,level:usize,u:Store)
    requires preserves_registrations(s,live), s.locals.len()<=level,
        leave_jump(level as int,live)==Some((Outcome::Normal,u)),
    ensures preserves_registrations(s,u), u.locals.len()==level,
{
    reveal(preserves_registrations); reveal(close_pending); reveal(registrations); reveal(prefix);
    leave_jump_view(level,live);
    let a=bind::close_slots(s.log);
    let b=bind::close_slots(live.log);
    if level==live.locals.len() { return; }
    if !close_pending(live.log,level as int) {
        assert(u.log==live.log) by { reveal(drain_scope); reveal(store_heap); }
        if !close_pending(s.log,s.locals.len() as int) {
            assert forall |k:int| a.len()<=k<b.len() implies #[trigger] b[k]<level by {
                assert(b.last()==b[b.len()-1]);
                if k<b.len()-1 { assert(b[k]<b[b.len()-1]); }
            }
        }
    } else {
        assert(drain_scope(level,live.locals,store_heap(live),None).is_some());
        assert(exists |n:int| #[trigger] closing::cut_at(b,level,n)) by { reveal(drain_scope); reveal(store_heap); }
        let n=choose |n:int| #[trigger] closing::cut_at(b,level,n);
        let v=b.map_values(|slot:usize| live.locals[slot as int]);
        let log=ask(Request::Close(level,b,None),closing::newest_first(v),store_heap(live)).unwrap().1.log;
        assert(u.log==log.push(Entry::Closers(Ghost(b.take(n))))) by { reveal(drain_scope); reveal(store_heap); }
        bind::close_slots_after(log,Entry::Closers(Ghost(b.take(n))));
        if !close_pending(s.log,s.locals.len() as int) {
            if n<a.len() {
                let k=a.len()-1;
                assert(a[k]==a.last() && b.take(a.len() as int)[k]==b[k]);
                assert(b[k]>=level);
            }
            assert(b.take(n).take(a.len() as int) =~= a);
            assert forall |k:int| a.len()<=k<n implies s.locals.len()<=#[trigger] b.take(n)[k]<level by {
                assert(b.take(n)[k]==b[k]);
            }
            assert forall |j:int,k:int| a.len()<=j<k<n implies #[trigger] b.take(n)[j]<#[trigger] b.take(n)[k] by {
                assert(b.take(n)[j]==b[j] && b.take(n)[k]==b[k]);
            }
        }
    }
}

// The unassigned tag is a proof-only stop word, not an emitted instruction.
#[verifier::spinoff_prover]
proof fn trace_stops_at_unassigned_tag(l:Layout,d:Snapshot,code:Seq<u32>)
    requires 0<=d.3<code.len(), tag(code[d.3])==127,
    ensures !world_enabled(l,d,code),
{
    hide(drain_calls); hide(open_step); hide(close_open);
    assert(!valid(&l,d.0,d.1,d.2,d.3,code)) by {
        reveal(valid); reveal(crate::valid);
        reveal(super::super::super::super::super::numeric::supported);
        reveal(super::super::super::super::super::calls::continuing);
        reveal(super::super::super::super::super::constructor::supported);
        reveal(super::super::super::super::super::variadic::supported);
        reveal(bind::supported);
    }
    assert(!asks(l,d,code) && math_answer(l,d,code).is_none()) by {
        reveal(asks); reveal(arithmetic_packet); reveal(math_answer); reveal(unary_tag); reveal(numeric_answer);
    }
    assert(concat_answer(l,d,code).is_none() && compare_answer(l,d,code).is_none()) by {
        reveal(concat_answer); reveal(compare_answer); reveal(compare_packet);
    }
    assert(forall |n:nat| #[trigger] drain_calls(l,d,code,None,n).is_none()) by {
        assert(open_step(l,d,code,None).is_none()) by { reveal(open_step); }
        reveal_with_fuel(drain_calls,1);
    }
    assert(indexed_answer(l,d,code).is_none() && iterator_answer(l,d,code).is_none()) by {
        reveal(indexed_answer); reveal(iterator_answer);
    }
    let n=(code.len()-d.3) as nat;
    assert(drain_calls(l,d,code,None,n).is_none());
    assert(drained(l,d,code).is_none()) by { reveal(drained); }
    reveal(world_enabled);
}

closed spec fn park_barrier(code:Seq<u32>,fenced:Seq<u32>) -> bool {
    &&& code.len()==fenced.len()
    &&& forall |pc:int| 0<=pc<code.len() && code[pc]!=#[trigger] fenced[pc]
        ==> (tag(code[pc])==54 || tag(code[pc])==56) && tag(fenced[pc])==127
}

proof fn fence_park_words(code:Seq<u32>,stop:ISet<int>) -> (fenced:Seq<u32>)
    requires forall |pc:int| #[trigger] stop.contains(pc) ==> 0<=pc<code.len() && (tag(code[pc])==54 || tag(code[pc])==56),
    ensures park_barrier(code,fenced),
        forall |pc:int| 0<=pc<code.len() ==> #[trigger] fenced[pc]==if stop.contains(pc) {127u32} else {code[pc]},
{
    let fenced=Seq::new(code.len(),|pc:int| if stop.contains(pc) {127u32} else {code[pc]});
    assert(tag(127u32)==127) by (compute_only);
    reveal(park_barrier);
    assert forall |pc:int| 0<=pc<code.len() && code[pc]!=#[trigger] fenced[pc]
        implies (tag(code[pc])==54 || tag(code[pc])==56) && tag(fenced[pc])==127 by { assert(stop.contains(pc)); }
    fenced
}

proof fn barrier_open_word(l:Layout,d:Snapshot,code:Seq<u32>,fenced:Seq<u32>,top:Option<OpenTop>)
    requires park_barrier(code,fenced),
    ensures open_step(l,d,fenced,top)==open_step(l,d,code,top),
        return_at(l,d,fenced,top)==return_at(l,d,code,top),
{
    reveal(park_barrier);
    reveal(open_step); reveal(return_at); reveal(call_args);
    if 0<=d.3<code.len() {
        if tag(code[0])==83 || tag(fenced[0])==83 { assert(code[0]==fenced[0]); }
        if code[d.3]!=fenced[d.3] { assert(tag(fenced[d.3])==127); }
    }
}

proof fn barrier_open_run(l:Layout,d:Snapshot,code:Seq<u32>,fenced:Seq<u32>,top:Option<OpenTop>,n:nat)
    requires park_barrier(code,fenced),
    ensures open_run(l,d,fenced,top,n)==open_run(l,d,code,top,n),
    decreases n,
{
    reveal_with_fuel(open_run,1);
    if n>0 {
        barrier_open_word(l,d,code,fenced,top);
        if let Some((next,hi))=open_step(l,d,fenced,top) {
            barrier_open_run(l,next,code,fenced,Some(hi),(n-1) as nat);
        }
    }
}

proof fn barrier_close_open(l:Layout,d:Snapshot,code:Seq<u32>,fenced:Seq<u32>,top:OpenTop)
    requires park_barrier(code,fenced),
    ensures close_open(l,d,fenced,top)==close_open(l,d,code,top),
{
    reveal(park_barrier); reveal(close_open); reveal(call_args);
    if 0<=d.3<code.len() && tag(code[d.3])==78 {
        assert(code[d.3]==fenced[d.3]);
        table_lowering::settle_same_fetch(l,d,code,fenced,top);
    }
}

proof fn barrier_drain_calls(l:Layout,d:Snapshot,code:Seq<u32>,fenced:Seq<u32>,top:Option<OpenTop>,n:nat)
    requires park_barrier(code,fenced),
    ensures drain_calls(l,d,code,top,n)==drain_calls(l,d,fenced,top,n),
    decreases n,
{
    reveal_with_fuel(drain_calls,1);
    if n>0 {
        barrier_open_word(l,d,code,fenced,top);
        if let Some((next,hi))=open_step(l,d,code,top) {
            barrier_drain_calls(l,next,code,fenced,Some(hi),(n-1) as nat);
        } else if let Some(hi)=top { barrier_close_open(l,d,code,fenced,hi); }
    }
}

proof fn barrier_drained(l:Layout,d:Snapshot,code:Seq<u32>,fenced:Seq<u32>)
    requires park_barrier(code,fenced),
    ensures drained(l,d,code)==drained(l,d,fenced),
{
    reveal(park_barrier); reveal(drained);
    barrier_drain_calls(l,d,code,fenced,None,(code.len()-d.3) as nat);
}

#[verifier::spinoff_prover]
proof fn barrier_direct_word(l:Layout,d:Snapshot,code:Seq<u32>,fenced:Seq<u32>)
    requires park_barrier(code,fenced), valid(&l,d.0,d.1,d.2,d.3,fenced),
    ensures valid(&l,d.0,d.1,d.2,d.3,code),
        transition(&l,d.0,d.1,d.2,d.3,code)==transition(&l,d.0,d.1,d.2,d.3,fenced),
{
    hide(valid); hide(transition);
    reveal(park_barrier);
    let pc=d.3;
    let w=fenced[pc];
    let op=tag(w);
    assert(0<=pc<fenced.len() && l.regs.len()<=d.0.len()) by { reveal(valid); }
    if op==127 {
        assert(!valid(&l,d.0,d.1,d.2,pc,fenced)) by {
            reveal(valid); reveal(crate::valid);
            reveal(super::super::super::super::super::numeric::supported);
            reveal(bind::supported);
        }
    }
    assert(code[pc]==w);
    assert((tag(code[0])==83)==(tag(fenced[0])==83));
    if op==75 {
        let q=pc+1+bx_of(w);
        assert(0<=q<fenced.len() && tag(fenced[q])==76) by { reveal(valid); reveal(crate::valid); }
        assert(code[q]==fenced[q]);
    }
    if op==4 || 57<=op<=67 || super::super::super::super::super::numeric::supported(w)
        || (super::super::super::super::super::constructor::supported(w) && super::super::super::super::super::constructor::extended(w)) {
        assert(pc+1<fenced.len() && tag(fenced[pc+1])!=127) by { reveal(valid); reveal(crate::valid); }
        assert(code[pc+1]==fenced[pc+1]);
    }
    reveal(valid); reveal(transition); reveal(crate::valid); reveal(crate::next_pc); reveal(crate::update);
}

#[verifier::spinoff_prover]
proof fn barrier_math(l:Layout,d:Snapshot,code:Seq<u32>,fenced:Seq<u32>)
    requires park_barrier(code,fenced), 0<=d.3<code.len(), code[d.3]==fenced[d.3],
    ensures numeric_answer(l,d,code)==numeric_answer(l,d,fenced), math_answer(l,d,code)==math_answer(l,d,fenced),
{
    reveal(park_barrier);
    reveal(arithmetic_packet); reveal(unary_packet); reveal(numeric_answer); reveal(math_answer);
    let pc=d.3;
    if pc+1<code.len() && code[pc+1]!=fenced[pc+1] {
        assert(!(46<=tag(code[pc+1])<=48) && !(46<=tag(fenced[pc+1])<=48));
    }
}

#[verifier::spinoff_prover]
proof fn barrier_compare(l:Layout,d:Snapshot,code:Seq<u32>,fenced:Seq<u32>)
    requires park_barrier(code,fenced), 0<=d.3<code.len(), code[d.3]==fenced[d.3],
    ensures compare_answer(l,d,fenced).is_some() ==> compare_answer(l,d,fenced)==compare_answer(l,d,code),
{
    reveal(park_barrier); reveal(compare_answer); reveal(comparison_end);
    if compare_answer(l,d,fenced).is_some() {
        assert(d.3+1<fenced.len() && tag(fenced[d.3+1])==56);
        assert(code[d.3+1]==fenced[d.3+1]);
    }
}

#[verifier::spinoff_prover]
proof fn barrier_valid_back(l:Layout,d:Snapshot,code:Seq<u32>,fenced:Seq<u32>)
    requires park_barrier(code,fenced), valid(&l,d.0,d.1,d.2,d.3,code), code[d.3]==fenced[d.3],
        57<=tag(code[d.3])<=67 ==> code[d.3+1]==fenced[d.3+1],
    ensures valid(&l,d.0,d.1,d.2,d.3,fenced),
{
    hide(valid);
    reveal(park_barrier);
    let pc=d.3;
    let w=code[pc];
    let op=tag(w);
    assert(0<=pc<code.len()) by { reveal(valid); }
    assert((tag(code[0])==83)==(tag(fenced[0])==83));
    if op==75 {
        let q=pc+1+bx_of(w);
        assert(0<=q<code.len() && tag(code[q])==76) by { reveal(valid); reveal(crate::valid); }
        assert(code[q]==fenced[q]);
    }
    if op==4 || super::super::super::super::super::numeric::supported(w)
        || (super::super::super::super::super::constructor::supported(w) && super::super::super::super::super::constructor::extended(w)) {
        assert(pc+1<code.len() && tag(code[pc+1])!=54 && tag(code[pc+1])!=56) by { reveal(valid); reveal(crate::valid); }
        assert(code[pc+1]==fenced[pc+1]);
    }
    reveal(valid); reveal(crate::valid);
}

#[verifier::spinoff_prover]
proof fn barrier_compare_needs_jump(l:Layout,d:Snapshot,code:Seq<u32>)
    requires world_enabled(l,d,code), 57<=tag(code[d.3])<=67,
    ensures 0<=d.3 && d.3+1<code.len() && tag(code[d.3+1])==56,
{
    hide(valid); hide(world_enabled);
    assert(valid(&l,d.0,d.1,d.2,d.3,code) || compare_answer(l,d,code).is_some()) by {
        assert(!asks(l,d,code) && indexed_answer(l,d,code).is_none() && iterator_answer(l,d,code).is_none()
            && concat_answer(l,d,code).is_none()) by { reveal(asks); reveal(indexed_answer); reveal(iterator_answer); reveal(concat_answer); }
        assert(math_answer(l,d,code).is_none()) by { reveal(math_answer); reveal(numeric_answer); reveal(unary_tag); reveal(arithmetic_packet); }
        assert(drained(l,d,code).is_none()) by { reveal(drained); reveal_with_fuel(drain_calls,1); reveal(open_step); }
        reveal(world_enabled);
    }
    reveal(valid); reveal(crate::valid); reveal(compare_answer);
}

#[verifier::spinoff_prover]
proof fn barrier_dispatch(l:Layout,d:Snapshot,code:Seq<u32>,fenced:Seq<u32>)
    requires park_barrier(code,fenced), world_enabled(l,d,fenced),
    ensures world_enabled(l,d,code), world_step(l,d,fenced)==world_step(l,d,code),
{
    hide(world_enabled); hide(world_step); hide(valid);
    reveal(park_barrier);
    let pc=d.3;
    assert(0<=pc<fenced.len()) by {
        if !(0<=pc<fenced.len()) {
            assert(drained(l,d,fenced).is_none()) by { reveal(drained); reveal_with_fuel(drain_calls,1); reveal(open_step); }
        }
        reveal(world_enabled); reveal(valid); reveal(asks); reveal(concat_answer); reveal(compare_answer);
        reveal(math_answer); reveal(numeric_answer); reveal(arithmetic_packet); reveal(unary_packet);
        reveal(indexed_answer); reveal(iterator_answer);
    }
    if code[pc]!=fenced[pc] { trace_stops_at_unassigned_tag(l,d,fenced); }
    let op=tag(code[pc]);
    if 57<=op<=67 {
        barrier_compare_needs_jump(l,d,fenced);
        assert(code[pc+1]==fenced[pc+1]);
    }
    if valid(&l,d.0,d.1,d.2,pc,fenced) { barrier_direct_word(l,d,code,fenced); }
    if valid(&l,d.0,d.1,d.2,pc,code) { barrier_valid_back(l,d,code,fenced); }
    assert(iterator_prep_answer(l,d,code)==iterator_prep_answer(l,d,fenced)) by {
        let q=pc+1+bx_of(code[pc]);
        if 0<=q<code.len() && (tag(code[q])==76 || tag(fenced[q])==76) { assert(code[q]==fenced[q]); }
        reveal(iterator_prep_answer);
    }
    assert(!needs_index_reply(l,d,code[pc])==!needs_index_reply(l,d,fenced[pc]));
    barrier_math(l,d,code,fenced);
    barrier_compare(l,d,code,fenced);
    barrier_drained(l,d,code,fenced);
    assert(asks(l,d,code)==asks(l,d,fenced) && answered(l,d,code)==answered(l,d,fenced)) by { reveal(asks); reveal(answered); }
    assert(concat_answer(l,d,code)==concat_answer(l,d,fenced) && concat_answered(l,d,code)==concat_answered(l,d,fenced)) by { reveal(concat_answer); reveal(concat_answered); }
    assert(indexed_answer(l,d,code)==indexed_answer(l,d,fenced) && iterator_answer(l,d,code)==iterator_answer(l,d,fenced)) by { reveal(indexed_answer); reveal(iterator_answer); }
    assert(math_answered(l,d,code)==math_answered(l,d,fenced)) by { reveal(math_answered); }
    reveal(world_enabled); reveal(world_step);
}

proof fn barrier_trace(l:Layout,d:Snapshot,code:Seq<u32>,fenced:Seq<u32>,n:nat)
    requires park_barrier(code,fenced), world_trace(l,d,fenced,n).is_some(),
    ensures world_trace(l,d,code,n)==world_trace(l,d,fenced,n),
    decreases n,
{
    reveal_with_fuel(world_trace,1);
    if n>0 {
        barrier_dispatch(l,d,code,fenced);
        barrier_trace(l,world_step(l,d,fenced),code,fenced,(n-1) as nat);
    }
}

#[verifier::spinoff_prover]
proof fn barrier_return_trace(l:Layout,code:Seq<u32>,fenced:Seq<u32>,c:Snapshot,d:Snapshot,vs:Seq<Value>,h:Heap)
    requires park_barrier(code,fenced), return_trace(l,fenced,c,d,vs,h),
    ensures return_trace(l,code,c,d,vs,h),
{
    reveal(return_trace);
    let (first,top,k)=choose |first:Snapshot,top:Option<OpenTop>,k:nat|
        #![trigger open_run(l,first,fenced,None,k), return_at(l,d,fenced,top)]
        reaches(l,fenced,c,first) && open_run(l,first,fenced,None,k)==Some((d,top)) && return_at(l,d,fenced,top)==Some((vs,h));
    let n=choose |n:nat| #[trigger] world_trace(l,c,fenced,n)==Some(first);
    barrier_trace(l,c,code,fenced,n);
    assert(reaches(l,code,c,first));
    barrier_open_run(l,first,code,fenced,None,k);
    barrier_open_word(l,d,code,fenced,top);
    assert(open_run(l,first,code,None,k)==Some((d,top)) && return_at(l,d,code,top)==Some((vs,h)));
}

#[verifier::spinoff_prover]
proof fn barrier_allocations(x:Ctx,code:Seq<u32>,fenced:Seq<u32>,c:Snapshot)
    requires park_barrier(code,fenced), allocation_schedule(x,code,c),
    ensures allocation_schedule(x,fenced,c),
{
    reveal(park_barrier); reveal(allocation_schedule);
    assert forall |d:Snapshot| #[trigger] reaches(x.l,fenced,c,d) && x.l.regs.len()<=d.0.len()
        && 0<=d.3<fenced.len() implies allocation_word(x,fenced,d) by {
        let n=choose |n:nat| #[trigger] world_trace(x.l,c,fenced,n)==Some(d);
        barrier_trace(x.l,c,code,fenced,n);
        assert(reaches(x.l,code,c,d));
        assert(allocation_word(x,code,d));
        let tag0=tag(fenced[d.3]);
        if tag0==79 || tag0==19 {
            assert(fenced[d.3]==code[d.3]);
            if tag0==79 {
                assert(valid(&x.l,d.0,d.1,d.2,d.3,code)) by { reveal(allocation_word); }
                barrier_valid_back(x.l,d,code,fenced);
            }
        }
        reveal(allocation_word);
    }
}

#[verifier::spinoff_prover]
proof fn barrier_halts(a:Gen,b:Gen,x:Ctx,code:Seq<u32>,fenced:Seq<u32>,c:Snapshot,to:int)
    requires park_barrier(code,fenced), halts(a,b,x,code,c,to),
        forall |pc:int| a.code.len()<=pc<b.code.len() ==> #[trigger] fenced[pc]==code[pc],
        forall |i:int| a.exits.len()<=i<b.exits.len() ==> a.code.len()<=#[trigger] b.exits[i]<b.code.len(),
    ensures halts(a,b,x,fenced,c,to),
{
    reveal(park_barrier); reveal(halts); reveal(aim); reveal(begins); reveal(starts); reveal(wired);
    let f=aim(a,b,fenced);
    let original=aim(a,b,code);
    assert(f.code.len()==b.code.len() && original==(Gen{code:original.code,..f}));
    assert(serves(x,f)) by { reveal(serves); }
    assert((tag(code[0])==83)==(tag(fenced[0])==83));
    assert forall |pc:int| a.code.len()<=pc<b.code.len() implies #[trigger] fenced[pc]==f.code[pc] by {
        assert(original.code[pc]==code[pc]);
    }
    assert forall |i:int| a.exits.len()<=i<b.exits.len() implies jumps_to(fenced,#[trigger] b.exits[i] as int,to) by {
        let pc=b.exits[i] as int;
        assert(fenced[pc]==code[pc]);
    }
    barrier_allocations(x,code,fenced,c);
}

#[verifier::spinoff_prover]
proof fn barrier_arrived(a:Gen,b:Gen,x:Ctx,code:Seq<u32>,fenced:Seq<u32>,c:Snapshot,d:Snapshot,o:Outcome,t:Store,to:int)
    requires park_barrier(code,fenced), arrived(a,b,x,fenced,c,d,o,t,to), !(o is Goto),
    ensures arrived(a,b,x,code,c,d,o,t,to),
{
    reveal(arrived); reveal(ended); reveal(reached_with_locals);
    if let Outcome::Returned(vs,_)=o {
        barrier_return_trace(x.l,code,fenced,c,d,vs,store_heap(t));
    } else {
        let n=choose |n:nat| #[trigger] world_trace(x.l,c,fenced,n)==Some(d);
        barrier_trace(x.l,c,code,fenced,n);
        assert(reaches(x.l,code,c,d));
    }
}

#[verifier::spinoff_prover]
proof fn fenced_flat_word(p:ImageCase,i:int,g:Scope,s:Store,c:Snapshot,h:Scope,o:Outcome,t:Store,fenced:Seq<u32>)
    -> (w:StatementRun)
    requires compiled(p), patch_frame(p), 0<=i<p.body.len(), flat_returns::flat_statement(p.body@[i]), mapped(p,i,g,s,c),
        step_in(p.body@[i],g,p.x,s,true)==Some((h,o,t)), park_barrier(p.code,fenced),
        ({let r=p.layout.runs[group_index(p.layout.runs,i)];
            r.to==i+1 && (forall |pc:int| r.pre.code.len()<=pc<r.post.code.len() ==> #[trigger] fenced[pc]==p.code[pc])
        }),
    ensures statement_execution(p,i,s,c,h,o,t,w), world_trace(p.x.l,c,fenced,w.ticks)==Some(w.end),
{
    hide(layout_block); hide(statement_execution);
    let l=p.layout;
    let b=p.body;
    assert(layout_block(b,l)) by { reveal(compiled); }
    let r=raw_group_frame(p,i);
    let k=group_at(b,l,i);
    assert(l.runs[k]==r && !terminal_labels(p,i)) by { reveal(terminal_labels); }
    assert(group_mapped(p,i,g,s,c) && reaches(p.x.l,p.code,p.initial,c) && c.0.len()==p.initial.0.len()) by { reveal(mapped); reveal(cut_mapped); }
    assert(c.3==r.pre.code.len() && span(b@,r.from,i,r.pre.scope)(p.x,store(r.pre,p.x,c))==Some((g,Outcome::Normal,s))) by { reveal(group_mapped); }
    flat_group_unpatched(b,l,i);
    group_halts(p,i,c);
    assert(forall |j:int| r.pre.exits.len()<=j<r.post.exits.len() ==> r.pre.code.len()<=#[trigger] r.post.exits[j]<r.post.code.len()) by { reveal(entered); }
    barrier_halts(r.pre,r.post,p.x,p.code,fenced,c,p.break_to);
    ready_group_entry(b,l,i,p.x,fenced,c,p.break_to,g,s);
    flat_returns::flat_step(b@[i],g,p.x,s);
    span_one(b@,i,g);
    let end=run_from_group_position(b,l,i,p.x,fenced,c,p.break_to,g,s);
    flat_step_shape(b@[i],g,p.x,s,h,o,t);
    assert(preserves_registrations(s,s)) by { reveal(preserves_registrations); reveal(prefix); }
    barrier_arrived(r.pre,r.post,p.x,p.code,fenced,c,end,o,t,p.break_to);
    let d=if o is Normal {
        ended_at(r.post,p.x,p.code,c,end,t);
        normal_group_landing(p,i,g,s,c,h,t,end);
        end
    } else { abrupt_flat_landing(p,i,g,s,c,h,o,t,end) };
    assert(reaches(p.x.l,fenced,c,d)) by {
        if o is Returned { stay(p.x.l,fenced,c); } else { reveal(arrived); reveal(ended); reveal(reached_with_locals); }
    }
    let n=choose |n:nat| #[trigger] world_trace(p.x.l,c,fenced,n)==Some(d);
    barrier_trace(p.x.l,c,p.code,fenced,n);
    assert(first_park(l,p.x,p.code,i,c,n)) by {
        root_layout_site(b,l,i);
        let site=l.sites[i];
        assert forall |o:SiteOrigin| !#[trigger] site_goto(site,o) by { empty_site_no_goto(site,o); }
    }
    let w=StatementRun{end:d,ticks:n,named:None};
    assert(statement_execution(p,i,s,c,h,o,t,w)) by { reveal(statement_execution); }
    w
}

// A block may cross locally owned jumps, but an outward edge remains
// parked. The endpoint of a segment is deliberately excluded.
closed spec fn avoids_pending(l:LayoutBlock,x:Ctx,code:Seq<u32>,c:Snapshot,n:nat) -> bool {
    forall |k:nat,o:SiteOrigin| k<n && #[trigger] world_trace(x.l,c,code,k).is_some()
        && #[trigger] l.pending.contains(o) ==> world_trace(x.l,c,code,k).unwrap().3!=goto_entry(o)
}

// Inherited stops belong to ancestor statements, never this scope's body.
closed spec fn foreign_parks(p:ImageCase,stop:ISet<int>) -> bool {
    forall |pc:int| #[trigger] stop.contains(pc) ==> 0<=pc<p.code.len()
        && (pc<p.layout.left || p.layout.right<=pc)
        && (tag(p.code[pc])==54 || tag(p.code[pc])==56)
}

closed spec fn skips(x:Ctx,code:Seq<u32>,c:Snapshot,n:nat,stop:ISet<int>) -> bool {
    forall |k:nat| k<n && #[trigger] world_trace(x.l,c,code,k).is_some()
        ==> !stop.contains(world_trace(x.l,c,code,k).unwrap().3)
}

proof fn join_skips(x:Ctx,code:Seq<u32>,c:Snapshot,d:Snapshot,n:nat,m:nat,stop:ISet<int>)
    requires world_trace(x.l,c,code,n)==Some(d), skips(x,code,c,n,stop), skips(x,code,d,m,stop),
    ensures skips(x,code,c,n+m,stop),
{
    assert forall |k:nat| k<n+m && #[trigger] world_trace(x.l,c,code,k).is_some()
        implies !stop.contains(world_trace(x.l,c,code,k).unwrap().3) by {
        if n<=k { split(x.l,code,c,n,(k-n) as nat); }
    }
}

#[verifier::spinoff_prover]
proof fn trace_before_barrier(l:Layout,c:Snapshot,d:Snapshot,code:Seq<u32>,n:nat,k:nat,pc:int)
    requires world_trace(l,c,code,n)==Some(d), k<n,
        world_trace(l,c,code,k).is_some(), world_trace(l,c,code,k).unwrap().3==pc,
        0<=pc<code.len(), tag(code[pc])==127,
    ensures false,
{
    let at=world_trace(l,c,code,k).unwrap();
    trace_stops_at_unassigned_tag(l,at,code);
    split(l,code,c,k,(n-k) as nat);
    assert(world_trace(l,at,code,(n-k) as nat).is_none()) by { reveal_with_fuel(world_trace,1); }
}

proof fn trace_has_prefix(l:Layout,c:Snapshot,code:Seq<u32>,n:nat,k:nat)
    requires k<=n, world_trace(l,c,code,n).is_some(),
    ensures world_trace(l,c,code,k).is_some(),
    decreases k,
{
    reveal_with_fuel(world_trace,1);
    if k>0 { trace_has_prefix(l,world_step(l,c,code),code,(n-1) as nat,(k-1) as nat); }
}

#[verifier::spinoff_prover]
proof fn barrier_trace_avoids(l:Layout,c:Snapshot,d:Snapshot,code:Seq<u32>,fenced:Seq<u32>,n:nat,pc:int)
    requires park_barrier(code,fenced), world_trace(l,c,fenced,n)==Some(d), 0<=pc<fenced.len(), tag(fenced[pc])==127,
    ensures forall |k:nat| k<n && #[trigger] world_trace(l,c,code,k).is_some() ==> world_trace(l,c,code,k).unwrap().3!=pc,
{
    assert forall |k:nat| k<n && #[trigger] world_trace(l,c,code,k).is_some() implies world_trace(l,c,code,k).unwrap().3!=pc by {
        trace_has_prefix(l,c,fenced,n,k);
        barrier_trace(l,c,code,fenced,k);
        if world_trace(l,c,code,k).unwrap().3==pc { trace_before_barrier(l,c,d,fenced,n,k,pc); }
    }
}

#[verifier::spinoff_prover]
proof fn execute_if_test(t:IfTest,e:Expr,x:Ctx,code:Seq<u32>,c:Snapshot,v:Value,u:Store) -> (r:(Snapshot,nat))
    requires 0<=t.before.top==t.tested.top, t.next<code.len(), t.tested.code.len()<code.len(),
        if_test_words(t,code), chooses(t.before,t.tested,meaning(e,t.before.scope)),
        starts(t.before.code.len() as int,open(t.tested),x,code,c),
        meaning(e,t.before.scope)(x,store(t.tested,x,c))==Some((v,u)),
    ensures world_trace(x.l,c,code,r.1)==Some(r.0), r.0.0.len()==c.0.len(), bank(x,u,r.0),
        r.0.3==if live(v) {t.tested.code.len() as int} else {t.next},
{
    assert(jumps(t.tested,code)) by { reveal(jumps); }
    assert(exists |d:Snapshot| #[trigger] forked(t.tested,x,code,c,v,d,t.before.top)
        && reflects(t.tested,x,c,d,u)) by { reveal(chooses); }
    let d=choose |d:Snapshot| #[trigger] forked(t.tested,x,code,c,v,d,t.before.top) && reflects(t.tested,x,c,d,u);
    reveal(forked); reveal(moved); reveal(super::super::super::frame); reveal(reflects); reveal(starts); reveal(wired); reveal(open);
    assert forall |i:int| 0<=i<t.tested.top implies #[trigger] d.0[i]==c.0[i] by {};
    assert(d.0.take(t.tested.top) =~= c.0.take(t.tested.top));
    assert(bank(x,u,d)) by { reveal(bank); reveal(store_heap); reveal(heap); }
    let n=choose |n:nat| #[trigger] world_trace(x.l,c,code,n)==Some(d);
    (d,n)
}

#[verifier::spinoff_prover]
proof fn if_test_excludes_park(p:ImageCase,i:int,j:int,o:SiteOrigin)
    requires compiled(p), 0<=i<p.body.len(), p.body@[i] is If,
        0<=j<p.body@[i]->If_0.len(), site_goto(p.layout.sites[i],o),
    ensures ({let t=p.layout.sites[i].tests[j]; o.pc<t.before.code.len() || t.tested.code.len()<=goto_entry(o)}),
{
    hide(layout_block); hide(compiled);
    let l=p.layout;
    let st=p.body@[i];
    let bs=st->If_0@;
    assert(layout_block(p.body,l)) by { reveal(compiled); }
    let k=group_at(p.body,l,i);
    let r=l.runs[k];
    root_layout_site(p.body,l,i);
    let site=l.sites[i];
    assert(site.jump.is_none());
    let arm=site_pending_child(site,o);
    site_child(st,site,arm);
    pending_entry_pc(source_child(st,arm).unwrap(),site.blocks[arm],o);
    if_test_disjoint_arm(r.pre,r.post,bs,site.blocks,site.tests,j,arm);
}

#[verifier::spinoff_prover]
proof fn if_test_code_word(p:ImageCase,i:int,j:int,pc:int)
    requires compiled(p), patch_frame(p), 0<=i<p.body.len(), p.body@[i] is If, 0<=j<p.body@[i]->If_0.len(),
        ({let t=p.layout.sites[i].tests[j]; t.before.code.len()<=pc<t.tested.code.len()}),
    ensures p.code[pc]==p.layout.runs[group_index(p.layout.runs,i)].post.code[pc],
{
    hide(layout_block); hide(compiled);
    let l=p.layout;
    let st=p.body@[i];
    let bs=st->If_0@;
    let r=raw_group_frame(p,i);
    assert(layout_block(p.body,l)) by { reveal(compiled); }
    group_at(p.body,l,i);
    root_layout_site(p.body,l,i);
    let site=l.sites[i];
    let t=site.tests[j];
    if_arm_at(r.pre,r.post,bs,site.blocks,site.tests,j);
    if_test_bounds(r.pre,r.post,bs,site.blocks,site.tests,j);
    if owned_at(l,pc) {
        let o=named_patch_at_site(p.body,l,i,pc);
        if_test_excludes_park(p,i,j,o);
    }
    if outward_word(l,pc) {
        let o=choose |o:SiteOrigin| #[trigger] l.pending.contains(o) && o.pc==pc;
        pending_patch_at_site(p.body,l,i,o);
        if_test_excludes_park(p,i,j,o);
    }
    assert(!stopped(r.pre,r.post,pc)) by { reveal(stopped); }
    raw_group_word(p,r.pre,r.post,pc);
    reveal(aim); reveal(stopped);
}

#[verifier::spinoff_prover]
proof fn arm_served(p:ImageCase,i:int,b:Gen)
    requires compiled(p), 0<=i<p.body.len(),
        ({let r=p.layout.runs[group_index(p.layout.runs,i)];
            prefix(b.constants,r.post.constants) && prefix(b.captured,r.post.captured) && b.outer==r.post.outer && b.stack<=r.post.stack
        }),
    ensures serves(p.x,b),
{
    hide(layout_block); hide(compiled);
    let l=p.layout;
    let a=l.image.unwrap().entry;
    let raw=layout_image(l,a);
    let r=raw_group_frame(p,i);
    assert(layout_block(p.body,l) && l.closed==Some(p.done) && masked_halts(p)) by { reveal(compiled); }
    layout_emitted(p.body,l);
    assert(scope_storage(a,raw,p.done));
    let top=aim(a,masked_done(p),p.code);
    assert(serves(p.x,top)) by { reveal(masked_halts); reveal(halts); reveal(begins); reveal(starts); reveal(wired); }
    reveal(aim); reveal(masked_done); reveal(entered);
    served(p.x,raw,top);
    served(p.x,r.post,raw);
    served(p.x,b,r.post);
}

#[verifier::spinoff_prover]
proof fn starts_in_scope(p:ImageCase,b:Gen,c:Snapshot)
    requires compiled(p), serves(p.x,b), reaches(p.x.l,p.code,p.initial,c), c.0.len()==p.initial.0.len(),
        b.scope.flags==p.layout.image.unwrap().entry.scope.flags, 0<=c.3<=b.code.len()<p.code.len(), b.top<=p.x.l.regs.len(),
        forall |pc:int| c.3<=pc<b.code.len() ==> #[trigger] p.code[pc]==b.code[pc],
    ensures starts(c.3,b,p.x,p.code,c),
{
    hide(compiled); hide(layout_block);
    let l=p.layout;
    let a=l.image.unwrap().entry;
    assert(masked_halts(p) && layout_block(p.body,l) && l.closed==Some(p.done)) by { reveal(compiled); }
    assert(p.done.scope==a.scope) by { layout_emitted(p.body,l); reveal(widened); }
    reveal(masked_halts); reveal(masked_done); reveal(aim); reveal(halts); reveal(begins); reveal(starts); reveal(wired);
    allocation_schedule_reached(p.x,p.code,p.initial,c);
}

#[verifier::spinoff_prover]
proof fn if_test_starts(p:ImageCase,i:int,j:int,c:Snapshot,s:Store)
    requires compiled(p), patch_frame(p), 0<=i<p.body.len(), p.body@[i] is If, 0<=j<p.body@[i]->If_0.len(),
        ({let t=p.layout.sites[i].tests[j]; let r=p.layout.runs[group_index(p.layout.runs,i)];
            c.3==t.before.code.len() && s.locals.len()==r.pre.top
        }),
        reaches(p.x.l,p.code,p.initial,c), c.0.len()==p.initial.0.len(), bank(p.x,s,c),
    ensures ({let t=p.layout.sites[i].tests[j];
        &&& if_test_words(t,p.code) && t.next<p.code.len() && t.tested.code.len()<p.code.len()
        &&& starts(t.before.code.len() as int,open(t.tested),p.x,p.code,c) && store(t.tested,p.x,c)==s
    }),
{
    hide(layout_block); hide(compiled);
    let b=p.body;
    let l=p.layout;
    let st=b@[i];
    let bs=st->If_0@;
    let r=raw_group_frame(p,i);
    assert(layout_block(b,l)) by { reveal(compiled); }
    group_at(b,l,i);
    root_layout_site(b,l,i);
    let site=l.sites[i];
    let t=site.tests[j];
    let child=site.blocks[j];
    if_arm_at(r.pre,r.post,bs,site.blocks,site.tests,j);
    site_child(st,site,j);
    if_source_child(st,j);
    layout_emitted(bs[j].1,child);
    image_extent(p);
    let g=open(t.tested);
    assert(widened(t.tested,child.closed.unwrap()));
    assert(prefix(g.constants,r.post.constants) && prefix(g.captured,r.post.captured)
        && g.outer==r.post.outer && g.stack<=r.post.stack) by { reveal(widened); reveal(entered); reveal(prefix); reveal(open); }
    arm_served(p,i,g);
    assert forall |pc:int| t.before.code.len()<=pc<t.tested.code.len() implies #[trigger] p.code[pc]==r.post.code[pc] by {
        if_test_code_word(p,i,j,pc);
    }
    assert(g.scope.flags==l.image.unwrap().entry.scope.flags && g.top<=p.x.l.regs.len()) by { reveal(open); reveal(entered); reveal(bank); }
    starts_in_scope(p,g,c);
    assert(if_test_words(t,p.code)) by { assert(p.code[t.tested.code.len()-1]==r.post.code[t.tested.code.len()-1]); }
    assert(store(t.tested,p.x,c)==s) by { reveal(bank); reveal(store); reveal(heap); reveal(store_heap); }
}

closed spec fn while_child(p:ImageCase,i:int,d:Snapshot) -> ImageCase {
    let s=p.layout.sites[i];
    let l=s.blocks[0];
    ImageCase{body:p.body@[i]->While_1,layout:l,done:l.closed.unwrap(),x:p.x,code:p.code,initial:d,
        break_to:s.loop_finish.unwrap().words.code.len() as int}
}

#[verifier::spinoff_prover]
proof fn while_group(p:ImageCase,i:int) -> (r:RunGroup)
    requires compiled(p), 0<=i<p.body.len(), p.body@[i] is While,
    ensures ({let s=p.layout.sites[i]; let f=s.loop_finish.unwrap(); let st=p.body@[i]; let l=s.blocks[0];
        &&& r==p.layout.runs[group_index(p.layout.runs,i)] && r.from==i && r.to==i+1
        &&& r.pre.code.len()==s.left && r.post.code.len()==s.right
        &&& s.blocks.len()==1 && s.jump.is_none() && s.loop_finish.is_some()
        &&& layout_block(st->While_1,l) && while_layout(r.pre,r.post,st->While_0,st->While_1,l,f)
        &&& r.pre.top==r.post.top && r.pre.scope==r.post.scope && r.pre.exits==r.post.exits
        &&& p.layout.left<=s.left<=l.left<=l.right<=l.closed.unwrap().code.len()<f.words.code.len()<=s.right<=p.layout.right
    }),
{
    hide(layout_block);
    let b=p.body;
    let l=p.layout;
    let st=b@[i];
    let s=l.sites[i];
    let f=s.loop_finish.unwrap();
    let child=s.blocks[0];
    assert(layout_block(b,l)) by { reveal(compiled); }
    let k=group_at(b,l,i);
    let r=l.runs[k];
    root_layout_site(b,l,i);
    site_child(st,s,0);
    while_source_child(st);
    assert(layout_block(st->While_1,child));
    layout_emitted(st->While_1,child);
    assert(l.left<=s.left && s.right<=l.right) by { reveal(layout_block); }
    reveal(while_layout); reveal(loop_parts); reveal(loop_finish_frame); reveal(widened); reveal(entered); reveal(grows);
    reveal(emitted); reveal(pushed);
    r
}

#[verifier::spinoff_prover]
proof fn while_control_word(p:ImageCase,i:int,pc:int)
    requires compiled(p), patch_frame(p), 0<=i<p.body.len(), p.body@[i] is While,
        ({let s=p.layout.sites[i]; s.left<=pc<s.right && !outward_word(s.blocks[0],pc)}),
    ensures p.code[pc]==p.layout.runs[group_index(p.layout.runs,i)].post.code[pc],
{
    hide(layout_block);
    let b=p.body;
    let l=p.layout;
    let s=l.sites[i];
    let r=while_group(p,i);
    assert(layout_block(b,l)) by { reveal(compiled); }
    raw_group_frame(p,i);
    if owned_at(l,pc) {
        let o=named_patch_at_site(b,l,i,pc);
        only_child_pending(s,o);
        pending_entry_pc(b@[i]->While_1,s.blocks[0],o);
    }
    if outward_word(l,pc) {
        let o=choose |o:SiteOrigin| #[trigger] l.pending.contains(o) && o.pc==pc;
        pending_patch_at_site(b,l,i,o);
        only_child_pending(s,o);
        pending_entry_pc(b@[i]->While_1,s.blocks[0],o);
    }
    raw_group_word(p,r.pre,r.post,pc);
    reveal(aim); reveal(stopped);
}

proof fn while_outside_child(l:LayoutBlock,b:Block,pc:int)
    requires layout_block(b,l), pc<l.left || l.right<=pc,
    ensures !outward_word(l,pc),
{
    hide(layout_block);
    if outward_word(l,pc) {
        let o=choose |o:SiteOrigin| #[trigger] l.pending.contains(o) && o.pc==pc;
        pending_entry_pc(b,l,o);
    }
}

#[verifier::spinoff_prover]
proof fn while_control_targets(p:ImageCase,i:int)
    requires compiled(p), patch_frame(p), 0<=i<p.body.len(), p.body@[i] is While,
    ensures ({let s=p.layout.sites[i]; let l=s.blocks[0]; let w=s.loop_finish.unwrap().words; let back=l.closed.unwrap().code.len() as int;
        &&& jumps_to(p.code,back,s.left) && s.right<p.code.len()
        &&& (w.code.len()<s.right ==> s.right==w.code.len()+1 && word(p.code[w.code.len() as int],54,l.image.unwrap().entry.top,0,0,false))
    }),
{
    let r=while_group(p,i);
    let s=p.layout.sites[i];
    let l=s.blocks[0];
    let f=s.loop_finish.unwrap();
    let w=f.words;
    let back=l.closed.unwrap().code.len() as int;
    image_extent(p);
    reveal(while_layout); reveal(loop_parts); reveal(loop_finish_frame); reveal(widened); reveal(entered);
    reveal(emitted); reveal(pushed); reveal(stopped); reveal(jumps_to);
    let t=l.image.unwrap().entry;
    let h=l.closed.unwrap();
    goto_lowering::break_ownership_bounds(r.pre,t);
    assert(!stopped(r.pre,w,back)) by {
        assert forall |k:int| r.pre.exits.len()<=k<w.exits.len() implies #[trigger] w.exits[k]<back by {
            assert(w.exits[k]==h.exits[k]);
            if k<t.exits.len() { assert(h.exits[k]==t.exits[k]) by { reveal(prefix); } }
        }
    }
    while_outside_child(l,p.body@[i]->While_1,back);
    while_control_word(p,i,back);
    if w.code.len()<s.right {
        while_outside_child(l,p.body@[i]->While_1,w.code.len() as int);
        while_control_word(p,i,w.code.len() as int);
    }
}

#[verifier::spinoff_prover]
proof fn while_backedge(p:ImageCase,i:int,q:ImageCase,c:Snapshot,s:Store,outer:ISet<int>) -> (d:Snapshot)
    requires compiled(p), compiled(q), patch_frame(p), pending_parks(p.layout,p.code), foreign_parks(p,outer),
        0<=i<p.body.len(), p.body@[i] is While, q==while_child(p,i,q.initial), machine_result(q,Outcome::Normal,s,c),
    ensures d.3==p.layout.sites[i].left && bank(p.x,s,d) && d.0.len()==c.0.len(),
        world_trace(p.x.l,c,p.code,1)==Some(d), skips(p.x,p.code,c,1,if_test_parks(p.layout,i,outer)),
{
    let r=while_group(p,i);
    while_control_targets(p,i);
    while_parks(p,i,outer);
    assert(c.3==q.done.code.len() && p.x.l.regs.len()<=c.0.len()) by { reveal(machine_result); reveal(bank); }
    let start=r.pre.code.len() as int;
    goto_lowering::jump_at(p.x.l,p.code,c,start);
    let d=(c.0,c.1,c.2,start);
    assert(bank(p.x,s,d)) by { reveal(bank); reveal(heap); }
    let stop=if_test_parks(p.layout,i,outer);
    assert(!stop.contains(c.3));
    assert forall |k:nat| k<1 && #[trigger] world_trace(p.x.l,c,p.code,k).is_some()
        implies !stop.contains(world_trace(p.x.l,c,p.code,k).unwrap().3) by { assert(k==0); }
    d
}

#[verifier::spinoff_prover]
proof fn while_exit_close(p:ImageCase,i:int,d:Snapshot,live:Store,o:Outcome,t:Store) -> (out:(Snapshot,nat))
    requires compiled(p), patch_frame(p), 0<=i<p.body.len(), p.body@[i] is While, bank(p.x,live,d),
        ({let site=p.layout.sites[i]; let r=p.layout.runs[group_index(p.layout.runs,i)];
            &&& d.3==site.loop_finish.unwrap().words.code.len() && 0<=r.pre.top<=live.locals.len()
            &&& leave_store(r.pre.top as usize,live)==Some((o,t))
            &&& (d.3==site.right ==> !close_pending(live.log,r.pre.top))
        }),
    ensures ({let site=p.layout.sites[i]; let r=p.layout.runs[group_index(p.layout.runs,i)]; let (e,n)=out;
        &&& n<=1 && n==site.right-d.3 && e.0.len()==d.0.len() && world_trace(p.x.l,d,p.code,n)==Some(e)
        &&& bank(p.x,t,e) && t.locals.len()==r.pre.top
        &&& if o is Normal { e.3==site.right } else { o is Raised && e.3== -1 && e.1.last()==Entry::CloseError(o->Raised_0) }
    }),
{
    let r=while_group(p,i);
    let site=p.layout.sites[i];
    while_control_targets(p,i);
    if d.3<site.right {
        let a=r.pre;
        stay(p.x.l,p.code,d);
        assert(tag(p.code[d.3])==54 && a_of(p.code[d.3])==a.top) by { reveal(word); reveal(while_layout); reveal(loop_parts); reveal(grows); }
        reveal(bank);
        let e=lexical_close(a,p.x,p.code,d,d,live);
        assert(bank(p.x,t,e) && t.locals.len()==a.top) by { reveal(store); reveal(heap); reveal(store_heap); }
        assert(o is Normal || o is Raised) by { reveal(leave_store); }
        (e,1nat)
    } else {
        assert(o is Normal && t==clip(live,r.pre.top)) by { reveal(leave_store); reveal(drain_scope); reveal(clip); }
        clipped_bank(p.x,live,d,r.pre.top);
        assert(t.locals.len()==r.pre.top) by { reveal(clip); }
        (d,0nat)
    }
}

#[verifier::spinoff_prover]
proof fn while_test_start(p:ImageCase,i:int,c:Snapshot,s:Store)
    requires compiled(p), patch_frame(p), 0<=i<p.body.len(), p.body@[i] is While,
        ({let r=p.layout.runs[group_index(p.layout.runs,i)]; c.3==r.pre.code.len() && s.locals.len()==r.pre.top}),
        reaches(p.x.l,p.code,p.initial,c), c.0.len()==p.initial.0.len(), bank(p.x,s,c),
    ensures ({let site=p.layout.sites[i]; let r=p.layout.runs[group_index(p.layout.runs,i)];
        let t=site.blocks[0].image.unwrap().entry;
        let test=IfTest{before:r.pre,tested:t,next:site.loop_finish.unwrap().words.code.len() as int};
        &&& if t==r.pre { known_truth(p.body@[i]->While_0,true) } else {
            &&& chooses(r.pre,t,meaning(p.body@[i]->While_0,r.pre.scope)) && if_test_words(test,p.code)
            &&& starts(r.pre.code.len() as int,open(t),p.x,p.code,c) && store(t,p.x,c)==s
            &&& t.code.len()<p.code.len() && test.next<p.code.len()
        }
    }),
{
    let r=while_group(p,i);
    let site=p.layout.sites[i];
    let l=site.blocks[0];
    let t=l.image.unwrap().entry;
    if t==r.pre {
        reveal(while_layout); reveal(loop_parts);
    } else {
        let f=site.loop_finish.unwrap();
        let w=f.words;
        let h=l.closed.unwrap();
        let test=IfTest{before:r.pre,tested:t,next:w.code.len() as int};
        let open_t=open(t);
        reveal(while_layout); reveal(loop_parts); reveal(loop_finish_frame); reveal(emitted); reveal(pushed);
        assert(widened(t,h));
        assert(prefix(open_t.constants,r.post.constants) && prefix(open_t.captured,r.post.captured)
            && open_t.outer==r.post.outer && open_t.stack<=r.post.stack) by { reveal(entered); reveal(widened); reveal(prefix); reveal(open); }
        arm_served(p,i,open_t);
        assert forall |pc:int| r.pre.code.len()<=pc<t.code.len() implies #[trigger] p.code[pc]==w.code[pc] by {
            while_outside_child(l,p.body@[i]->While_1,pc);
            while_control_word(p,i,pc);
            goto_lowering::break_ownership_bounds(r.pre,t);
            assert(!stopped(r.pre,w,pc)) by {
                reveal(stopped); reveal(grows); reveal(widened); reveal(entered);
                if stopped(r.pre,w,pc) {
                    let j=choose |j:int| r.pre.exits.len()<=j<w.exits.len() && #[trigger] w.exits[j]==pc;
                    assert(h.exits[j]==pc && j>=t.exits.len());
                }
            }
        }
        assert(if_test_words(test,p.code)) by { assert(p.code[t.code.len()-1]==w.code[t.code.len()-1]); }
        assert(open_t.scope.flags==p.layout.image.unwrap().entry.scope.flags && open_t.top<=p.x.l.regs.len()) by {
            raw_group_frame(p,i);
            reveal(entered); reveal(open); reveal(grows); reveal(bank);
        }
        image_extent(p);
        starts_in_scope(p,open_t,c);
        assert(store(t,p.x,c)==s) by { reveal(store); reveal(bank); reveal(heap); reveal(store_heap); reveal(grows); }
    }
}

#[verifier::spinoff_prover]
proof fn while_body_word(p:ImageCase,i:int,pc:int)
    requires compiled(p), patch_frame(p), 0<=i<p.body.len(), p.body@[i] is While,
        ({let l=p.layout.sites[i].blocks[0]; l.left<=pc<l.closed.unwrap().code.len()}),
    ensures ({let site=p.layout.sites[i]; let l=site.blocks[0]; let t=l.image.unwrap().entry; let h=l.closed.unwrap();
        &&& stopped(t,h,pc) ==> jumps_to(p.code,pc,site.loop_finish.unwrap().words.code.len() as int)
        &&& !stopped(t,h,pc) && !outward_word(l,pc) ==> p.code[pc]==h.code[pc]
    }),
{
    hide(layout_block);
    let b=p.body;
    let st=b@[i];
    let r=while_group(p,i);
    let site=p.layout.sites[i];
    let l=site.blocks[0];
    let t=l.image.unwrap().entry;
    let h=l.closed.unwrap();
    let f=site.loop_finish.unwrap();
    let w=f.words;
    reveal(while_layout); reveal(loop_parts); reveal(loop_finish_frame);
    goto_lowering::break_ownership_bounds(r.pre,t);
    if stopped(t,h,pc) {
        let j=choose |j:int| t.exits.len()<=j<h.exits.len() && #[trigger] h.exits[j]==pc;
        assert(r.pre.exits.len()<=j<w.exits.len() && w.exits[j]==pc) by { reveal(prefix); }
        if outward_word(l,pc) {
            let o=choose |o:SiteOrigin| #[trigger] l.pending.contains(o) && o.pc==pc;
            assert(block_goto(l.sites,o)) by { reveal(layout_block); }
            let path=select_route(st->While_1,l,o);
            layout_named_not_break(st->While_1,l,path,o);
        }
        while_control_word(p,i,pc);
        assert(r.post.code[pc]==f.patched.code[pc]) by { reveal(emitted); reveal(pushed); }
        reveal(jumps_to);
    } else if !outward_word(l,pc) {
        while_control_word(p,i,pc);
        assert(!stopped(r.pre,w,pc)) by {
            reveal(stopped); reveal(prefix); reveal(widened); reveal(entered);
            if stopped(r.pre,w,pc) {
                let j=choose |j:int| r.pre.exits.len()<=j<w.exits.len() && #[trigger] w.exits[j]==pc;
                assert(h.exits[j]==pc);
                if j<t.exits.len() { assert(t.exits[j]==pc); }
            }
        }
        assert(r.post.code[pc]==f.patched.code[pc]==w.code[pc]==h.code[pc]) by { reveal(emitted); reveal(pushed); }
    }
}

closed spec fn if_arm_case(p:ImageCase,i:int,j:int,c:Snapshot) -> ImageCase {
    let st=p.body@[i];
    let l=p.layout.sites[i].blocks[j];
    ImageCase{body:if j<st->If_0.len() {st->If_0@[j].1} else {st->If_1},layout:l,done:l.closed.unwrap(),
        x:p.x,code:p.code,initial:c,break_to:p.break_to}
}

#[verifier::spinoff_prover]
proof fn if_arm_origin(p:ImageCase,i:int,j:int,o:SiteOrigin,pc:int)
    requires compiled(p), 0<=i<p.body.len(), p.body@[i] is If, 0<=j<=p.body@[i]->If_0.len(),
        site_goto(p.layout.sites[i],o), goto_entry(o)<=pc<=o.pc,
        ({let l=p.layout.sites[i].blocks[j]; l.left<=pc<l.closed.unwrap().code.len()}),
    ensures p.layout.sites[i].blocks[j].pending.contains(o),
{
    hide(layout_block); hide(compiled);
    let b=p.body;
    let l=p.layout;
    let st=b@[i];
    let bs=st->If_0@;
    let site=l.sites[i];
    assert(layout_block(b,l)) by { reveal(compiled); }
    root_layout_site(b,l,i);
    let k=group_at(b,l,i);
    let r=l.runs[k];
    assert(site.jump.is_none()) by { reveal(layout_site); }
    let m=site_pending_child(site,o);
    site_child(st,site,m);
    pending_entry_pc(source_child(st,m).unwrap(),site.blocks[m],o);
    if_arm_at(r.pre,r.post,bs,site.blocks,site.tests,m);
    if m<j { ordered_if_children(r.pre,r.post,bs,site.blocks,site.tests,m,j); }
    if j<m { ordered_if_children(r.pre,r.post,bs,site.blocks,site.tests,j,m); }
}

#[verifier::spinoff_prover]
proof fn if_arm_breaks(p:ImageCase,i:int,j:int,pc:int)
    requires compiled(p), 0<=i<p.body.len(), p.body@[i] is If, 0<=j<=p.body@[i]->If_0.len(),
        ({let l=p.layout.sites[i].blocks[j]; l.left<=pc<l.closed.unwrap().code.len()}),
    ensures ({let l=p.layout.sites[i].blocks[j]; let a=p.layout.image.unwrap().entry;
        stopped(a,p.done,pc)==stopped(l.image.unwrap().entry,l.closed.unwrap(),pc)
    }),
{
    hide(layout_block); hide(compiled); hide(stopped);
    let l=p.layout;
    let a=l.image.unwrap().entry;
    let raw=layout_image(l,a);
    let st=p.body@[i];
    let site=l.sites[i];
    let arm=site.blocks[j];
    let start=arm.image.unwrap().entry;
    let done=arm.closed.unwrap();
    let r=raw_group_frame(p,i);
    assert(layout_block(p.body,l)) by { reveal(compiled); }
    group_at(p.body,l,i);
    root_layout_site(p.body,l,i);
    if_arm_at(r.pre,r.post,st->If_0@,site.blocks,site.tests,j);
    site_child(st,site,j);
    layout_emitted(source_child(st,j).unwrap(),arm);
    goto_lowering::break_ownership_bounds(r.pre,start);
    goto_lowering::break_ownership_bounds(start,done);
    goto_lowering::break_ownership_bounds(done,r.post);
    if stopped(a,p.done,pc) {
        assert(stopped(r.pre,r.post,pc)) by {
            stopped_split(a,r.pre,raw,pc);
            stopped_split(r.pre,r.post,raw,pc);
            reveal(stopped);
        }
        reveal(stopped);
        let h=choose |h:int| r.pre.exits.len()<=h<r.post.exits.len() && #[trigger] r.post.exits[h]==pc;
        assert(h<done.exits.len());
        assert(done.exits[h]==pc) by { reveal(prefix); }
        if h<start.exits.len() {
            assert(start.exits[h]==pc) by { reveal(prefix); }
            assert(pc<start.code.len());
        }
        assert(start.exits.len()<=h);
        assert(stopped(start,done,pc)) by { reveal(stopped); }
    } else if stopped(start,done,pc) {
        reveal(stopped);
        let h=choose |h:int| start.exits.len()<=h<done.exits.len() && #[trigger] done.exits[h]==pc;
        assert(a.exits.len()<=h<p.done.exits.len() && p.done.exits[h]==pc) by { reveal(entered); reveal(prefix); }
        assert(stopped(a,p.done,pc)) by { reveal(stopped); }
    }
}

#[verifier::spinoff_prover]
proof fn if_arm_code_word(p:ImageCase,i:int,j:int,pc:int)
    requires compiled(p), patch_frame(p), 0<=i<p.body.len(), p.body@[i] is If, 0<=j<=p.body@[i]->If_0.len(),
        ({let l=p.layout.sites[i].blocks[j]; l.left<=pc<l.closed.unwrap().code.len()
            && !outward_word(l,pc) && !stopped(l.image.unwrap().entry,l.closed.unwrap(),pc)
        }),
    ensures p.code[pc]==p.layout.sites[i].blocks[j].closed.unwrap().code[pc],
{
    hide(layout_block); hide(compiled);
    let l=p.layout;
    let a=l.image.unwrap().entry;
    let raw=layout_image(l,a);
    let st=p.body@[i];
    let site=l.sites[i];
    let r=raw_group_frame(p,i);
    assert(layout_block(p.body,l)) by { reveal(compiled); }
    group_at(p.body,l,i);
    root_layout_site(p.body,l,i);
    if_arm_at(r.pre,r.post,st->If_0@,site.blocks,site.tests,j);
    if owned_at(l,pc) {
        let o=named_patch_at_site(p.body,l,i,pc);
        if_arm_origin(p,i,j,o,pc);
    }
    if outward_word(l,pc) {
        let o=choose |o:SiteOrigin| #[trigger] l.pending.contains(o) && o.pc==pc;
        pending_patch_at_site(p.body,l,i,o);
        if_arm_origin(p,i,j,o,pc);
    }
    if_arm_breaks(p,i,j,pc);
    assert(p.code[pc]==raw.code[pc]) by { reveal(patch_frame); reveal(patched_at); }
    assert(raw.code[pc]==r.post.code[pc]) by { reveal(entered); }
}

#[verifier::spinoff_prover]
proof fn nested_image(p:ImageCase,q:ImageCase,i:int,s:Store)
    requires compiled(p), 0<=i<p.body.len(), layout_block(q.body,q.layout), q.x==p.x && q.code==p.code,
        q.layout.closed==Some(q.done) && !q.layout.image.unwrap().repeat && sane(q.layout.image.unwrap().entry),
        q.initial.3==q.layout.left && q.initial.0.len()==p.initial.0.len(), reaches(p.x.l,p.code,p.initial,q.initial),
        bank(q.x,s,q.initial), s.locals.len()==q.layout.image.unwrap().entry.top,
        ({let a=q.layout.image.unwrap().entry; let r=p.layout.runs[group_index(p.layout.runs,i)];
            &&& a.scope.flags==p.layout.image.unwrap().entry.scope.flags
            &&& prefix(q.done.constants,r.post.constants) && prefix(q.done.captured,r.post.captured)
            &&& q.done.outer==r.post.outer && q.done.stack<=r.post.stack && q.done.code.len()<p.code.len()
            &&& a.exits.len()<q.done.exits.len() ==> q.done.code.len()<=q.break_to<p.code.len()
        }),
        forall |pc:int| q.layout.left<=pc<q.done.code.len() && !outward_word(q.layout,pc)
            && !stopped(q.layout.image.unwrap().entry,q.done,pc) ==> #[trigger] q.code[pc]==q.done.code[pc],
        forall |j:int| q.layout.image.unwrap().entry.exits.len()<=j<q.done.exits.len()
            ==> jumps_to(q.code,#[trigger] q.done.exits[j] as int,q.break_to),
    ensures compiled(q), input(q)==s,
{
    hide(layout_block); hide(compiled);
    layout_emitted(q.body,q.layout);
    let a=q.layout.image.unwrap().entry;
    let v=masked_done(q);
    let aimed=aim(a,v,p.code);
    assert(aimed.code.len()==q.done.code.len() && v.exits==q.done.exits) by { reveal(masked_done); reveal(aim); }
    arm_served(p,i,aimed);
    assert forall |pc:int| a.code.len()<=pc<aimed.code.len() implies #[trigger] p.code[pc]==aimed.code[pc] by {
        reveal(aim); reveal(masked_done); reveal(stopped);
    }
    assert(aimed.scope.flags==a.scope.flags && aimed.top==a.top<=p.x.l.regs.len()) by {
        reveal(aim); reveal(masked_done); reveal(widened); reveal(bank);
    }
    starts_in_scope(p,aimed,q.initial);
    assert(begins(a.code.len() as int,aimed,q.x,q.code,q.initial)) by {
        reveal(compiled); reveal(masked_halts); reveal(halts); reveal(begins);
    }
    assert(compiled(q)) by { reveal(compiled); reveal(masked_halts); reveal(halts); }
    assert(input(q)==s) by { reveal(input); reveal(bank); reveal(store); reveal(heap); reveal(store_heap); }
}

#[verifier::spinoff_prover]
proof fn compile_if_arm(p:ImageCase,i:int,j:int,c:Snapshot,s:Store) -> (q:ImageCase)
    requires compiled(p), patch_frame(p), 0<=i<p.body.len(), p.body@[i] is If, 0<=j<=p.body@[i]->If_0.len(),
        ({let r=p.layout.runs[group_index(p.layout.runs,i)]; c.3==p.layout.sites[i].blocks[j].left && s.locals.len()==r.pre.top}),
        reaches(p.x.l,p.code,p.initial,c), c.0.len()==p.initial.0.len(), bank(p.x,s,c),
    ensures q==if_arm_case(p,i,j,c), compiled(q), input(q)==s, q.layout.image.unwrap().entry.scope==p.layout.runs[group_index(p.layout.runs,i)].pre.scope,
{
    hide(layout_block); hide(compiled);
    let q=if_arm_case(p,i,j,c);
    let l=p.layout;
    let a=l.image.unwrap().entry;
    let raw=layout_image(l,a);
    let r=raw_group_frame(p,i);
    let m=q.layout.image.unwrap();
    let q0=m.entry;
    let st=p.body@[i];
    assert(layout_block(p.body,l) && masked_halts(p)) by { reveal(compiled); }
    group_at(p.body,l,i);
    root_layout_site(p.body,l,i);
    let site=l.sites[i];
    if_arm_at(r.pre,r.post,st->If_0@,site.blocks,site.tests,j);
    site_child(st,site,j);
    if_source_child(st,j);
    assert(layout_block(q.body,q.layout));
    layout_emitted(q.body,q.layout);
    image_extent(p);
    assert forall |pc:int| q.layout.left<=pc<q.done.code.len() && !outward_word(q.layout,pc) && !stopped(q0,q.done,pc)
        implies #[trigger] p.code[pc]==q.done.code[pc] by { if_arm_code_word(p,i,j,pc); }
    goto_lowering::break_ownership_bounds(r.pre,q0);
    goto_lowering::break_ownership_bounds(q0,q.done);
    goto_lowering::break_ownership_bounds(q.done,r.post);
    assert(prefix(q.done.exits,p.done.exits)) by { reveal(prefix); reveal(entered); }
    assert forall |h:int| q0.exits.len()<=h<q.done.exits.len() implies jumps_to(q.code,#[trigger] q.done.exits[h] as int,q.break_to) by {
        reveal(masked_halts); reveal(halts); reveal(prefix); reveal(masked_done); reveal(entered);
        assert(a.exits.len()<=h<p.done.exits.len() && p.done.exits[h]==q.done.exits[h]);
    }
    reveal(masked_halts); reveal(halts); reveal(masked_done); reveal(entered); reveal(prefix);
    nested_image(p,q,i,s);
    q
}

#[verifier::spinoff_prover]
proof fn while_child_without_tbc(p:ImageCase,q:ImageCase,i:int)
    requires compiled(p), compiled(q), patch_frame(p), 0<=i<p.body.len(), p.body@[i] is While,
        q==while_child(p,i,q.initial), pending_parks(q.layout,q.code),
        ({let site=p.layout.sites[i]; let r=p.layout.runs[group_index(p.layout.runs,i)]; let w=site.loop_finish.unwrap().words;
            r.pre.exits.len()<w.exits.len() && w.code.len()==site.right}),
    ensures forall |pc:int| q.layout.left<=pc<q.done.code.len() ==> tag(#[trigger] q.code[pc])!=55 && tag(q.code[pc])!=75,
{
    hide(layout_block); hide(compiled);
    let r=while_group(p,i);
    let f=p.layout.sites[i].loop_finish.unwrap();
    let w=f.words;
    let l=q.layout;
    let t=l.image.unwrap().entry;
    let h=q.done;
    reveal(while_layout); reveal(loop_finish_frame); reveal(loop_parts); reveal(emitted); reveal(pushed);
    assert(r.post==f.patched && no_tbc_words(r.pre,w,l.left));
    goto_lowering::break_ownership_bounds(r.pre,t);
    assert forall |pc:int| l.left<=pc<h.code.len() implies tag(#[trigger] q.code[pc])!=55 && tag(q.code[pc])!=75 by {
        if stopped(t,h,pc) {
            while_body_word(p,i,pc);
            reveal(jumps_to);
        } else if outward_word(l,pc) {
            let o=choose |o:SiteOrigin| #[trigger] l.pending.contains(o) && o.pc==pc;
            pending_park_words(l,q.code,o);
        } else {
            while_body_word(p,i,pc);
            assert(!stopped(r.pre,w,pc)) by {
                reveal(stopped); reveal(prefix);
                if stopped(r.pre,w,pc) {
                    let j=choose |j:int| r.pre.exits.len()<=j<w.exits.len() && #[trigger] w.exits[j]==pc;
                    assert(h.exits[j]==pc);
                    if j<t.exits.len() { assert(t.exits[j]==pc); }
                }
            }
            assert(q.code[pc]==h.code[pc]==w.code[pc]);
            reveal(no_tbc_words);
        }
    }
}

#[verifier::spinoff_prover]
proof fn compile_while_child(p:ImageCase,i:int,c:Snapshot,s:Store) -> (q:ImageCase)
    requires compiled(p), patch_frame(p), 0<=i<p.body.len(), p.body@[i] is While,
        ({let r=p.layout.runs[group_index(p.layout.runs,i)]; c.3==p.layout.sites[i].blocks[0].left && s.locals.len()==r.pre.top}),
        reaches(p.x.l,p.code,p.initial,c), c.0.len()==p.initial.0.len(), bank(p.x,s,c),
    ensures q==while_child(p,i,c), compiled(q), input(q)==s, q.layout.image.unwrap().entry.scope==p.layout.runs[group_index(p.layout.runs,i)].pre.scope,
{
    hide(layout_block); hide(compiled);
    let r=while_group(p,i);
    let q=while_child(p,i,c);
    let t=q.layout.image.unwrap().entry;
    let w=p.layout.sites[i].loop_finish.unwrap().words;
    reveal(while_layout); reveal(loop_parts); reveal(loop_finish_frame);
    assert(sane(t) && t.scope==r.pre.scope && t.top==r.pre.top) by { reveal(grows); reveal(widened); reveal(entered); }
    assert(t.scope.flags==p.layout.image.unwrap().entry.scope.flags) by { raw_group_frame(p,i); reveal(entered); }
    assert(prefix(q.done.constants,r.post.constants) && prefix(q.done.captured,r.post.captured)
        && q.done.outer==r.post.outer && q.done.stack<=r.post.stack) by { reveal(emitted); reveal(pushed); }
    assert forall |pc:int| q.layout.left<=pc<q.done.code.len() && !outward_word(q.layout,pc) && !stopped(t,q.done,pc)
        implies #[trigger] q.code[pc]==q.done.code[pc] by { while_body_word(p,i,pc); }
    assert forall |j:int| t.exits.len()<=j<q.done.exits.len() implies jumps_to(q.code,#[trigger] q.done.exits[j] as int,q.break_to) by {
        let pc=q.done.exits[j] as int;
        assert(q.layout.left<=pc<q.done.code.len() && stopped(t,q.done,pc)) by { reveal(widened); reveal(entered); }
        while_body_word(p,i,pc);
    }
    image_extent(p);
    nested_image(p,q,i,s);
    q
}

#[verifier::spinoff_prover]
proof fn barrier_starts(start:int,g:Gen,x:Ctx,code:Seq<u32>,fenced:Seq<u32>,c:Snapshot)
    requires park_barrier(code,fenced), starts(start,g,x,code,c),
        forall |pc:int| start<=pc<g.code.len() ==> #[trigger] fenced[pc]==code[pc],
    ensures starts(start,g,x,fenced,c),
{
    reveal(park_barrier);
    reveal(starts); reveal(wired);
    assert((tag(code[0])==83)==(tag(fenced[0])==83));
    barrier_allocations(x,code,fenced,c);
}

#[verifier::spinoff_prover]
proof fn execute_if_test_skipping(t:IfTest,e:Expr,x:Ctx,code:Seq<u32>,c:Snapshot,v:Value,u:Store,stop:ISet<int>) -> (r:(Snapshot,nat))
    requires 0<=t.before.top==t.tested.top, t.next<code.len(), t.tested.code.len()<code.len(),
        if_test_words(t,code), chooses(t.before,t.tested,meaning(e,t.before.scope)),
        starts(t.before.code.len() as int,open(t.tested),x,code,c),
        meaning(e,t.before.scope)(x,store(t.tested,x,c))==Some((v,u)),
        forall |pc:int| #[trigger] stop.contains(pc) ==> 0<=pc<code.len()
            && (pc<t.before.code.len() || t.tested.code.len()<=pc) && (tag(code[pc])==54 || tag(code[pc])==56),
    ensures world_trace(x.l,c,code,r.1)==Some(r.0), r.0.0.len()==c.0.len(), bank(x,u,r.0),
        r.0.3==if live(v) {t.tested.code.len() as int} else {t.next}, skips(x,code,c,r.1,stop),
{
    let fenced=fence_park_words(code,stop);
    assert(fenced.len()==code.len()) by { reveal(park_barrier); }
    assert forall |pc:int| t.before.code.len()<=pc<t.tested.code.len() implies #[trigger] fenced[pc]==code[pc] by {
        assert(!stop.contains(pc));
    }
    barrier_starts(t.before.code.len() as int,open(t.tested),x,code,fenced,c);
    assert(if_test_words(t,fenced)) by { assert(fenced[t.tested.code.len()-1]==code[t.tested.code.len()-1]); }
    let (d,n)=execute_if_test(t,e,x,fenced,c,v,u);
    barrier_trace(x.l,c,code,fenced,n);
    assert forall |k:nat| k<n && #[trigger] world_trace(x.l,c,code,k).is_some()
        implies !stop.contains(world_trace(x.l,c,code,k).unwrap().3) by {
        let pc=world_trace(x.l,c,code,k).unwrap().3;
        if stop.contains(pc) {
            assert(fenced[pc]==127u32);
            assert(tag(127u32)==127) by (compute_only);
            barrier_trace_avoids(x.l,c,d,code,fenced,n,pc);
        }
    }
    (d,n)
}

closed spec fn if_park_origin(l:LayoutBlock,i:int,o:SiteOrigin) -> bool {
    l.pending.contains(o) || site_goto(l.sites[i],o)
}

closed spec fn if_test_parks(l:LayoutBlock,i:int,outer:ISet<int>) -> ISet<int> {
    outer.union(ISet::new(|pc:int| exists |o:SiteOrigin| #[trigger] if_park_origin(l,i,o) && pc==goto_entry(o)))
}

#[verifier::spinoff_prover]
proof fn if_test_stops(p:ImageCase,i:int,j:int,outer:ISet<int>)
    requires compiled(p), pending_parks(p.layout,p.code), foreign_parks(p,outer),
        0<=i<p.body.len(), p.body@[i] is If, 0<=j<p.body@[i]->If_0.len(),
    ensures ({let t=p.layout.sites[i].tests[j];
        let stop=if_test_parks(p.layout,i,outer);
        forall |pc:int| #[trigger] stop.contains(pc) ==> 0<=pc<p.code.len()
            && (pc<t.before.code.len() || t.tested.code.len()<=pc) && (tag(p.code[pc])==54 || tag(p.code[pc])==56)
    }),
{
    hide(layout_block); hide(compiled);
    let l=p.layout;
    let b=p.body;
    let bs=b@[i]->If_0@;
    assert(layout_block(b,l)) by { reveal(compiled); }
    let k=group_at(b,l,i);
    root_layout_site(b,l,i);
    let r=l.runs[k];
    let site=l.sites[i];
    let t=site.tests[j];
    if_test_bounds(r.pre,r.post,bs,site.blocks,site.tests,j);
    assert(l.left<=site.left<=t.before.code.len()<=t.tested.code.len()<=site.right<=l.right) by { reveal(layout_block); }
    let stop=if_test_parks(l,i,outer);
    assert forall |pc:int| #[trigger] stop.contains(pc) implies 0<=pc<p.code.len()
        && (pc<t.before.code.len() || t.tested.code.len()<=pc) && (tag(p.code[pc])==54 || tag(p.code[pc])==56) by {
        if !outer.contains(pc) {
            let o=choose |o:SiteOrigin| #[trigger] if_park_origin(l,i,o) && pc==goto_entry(o);
            assert(l.pending.contains(o) || site_goto(site,o)) by { reveal(if_park_origin); }
            if site_goto(site,o) { executing_site_park(p,i,o); }
            else { pending_park_words(l,p.code,o); }
            if t.before.code.len()<=pc<t.tested.code.len() {
                assert(block_goto(l.sites,o)) by {
                    reveal(layout_block);
                    if site_goto(site,o) { goto_in_block(l.sites,i,o); }
                }
                park_at_site(b,l,i,o);
                if_test_excludes_park(p,i,j,o);
            }
            if o.level<o.top { assert(tag(p.code[pc])==54) by { reveal(word); } }
        }
    }
}

#[verifier::spinoff_prover]
proof fn while_parks(p:ImageCase,i:int,outer:ISet<int>)
    requires compiled(p), pending_parks(p.layout,p.code), foreign_parks(p,outer), 0<=i<p.body.len(), p.body@[i] is While,
    ensures ({let l=p.layout.sites[i].blocks[0]; let stop=if_test_parks(p.layout,i,outer);
        forall |pc:int| #[trigger] stop.contains(pc) ==> 0<=pc<p.code.len()
            && (tag(p.code[pc])==54 || tag(p.code[pc])==56)
            && (p.layout.sites[i].left<=pc<p.layout.sites[i].right ==> l.left<=pc<l.right)
    }),
{
    hide(layout_block); hide(compiled);
    let b=p.body;
    let l=p.layout;
    let site=l.sites[i];
    let child=site.blocks[0];
    let stop=if_test_parks(l,i,outer);
    let r=while_group(p,i);
    assert(layout_block(b,l)) by { reveal(compiled); }
    assert forall |pc:int| #[trigger] stop.contains(pc) implies 0<=pc<p.code.len()
        && (tag(p.code[pc])==54 || tag(p.code[pc])==56) && (site.left<=pc<site.right ==> child.left<=pc<child.right) by {
        if !outer.contains(pc) {
            let o=choose |o:SiteOrigin| #[trigger] if_park_origin(l,i,o) && pc==goto_entry(o);
            assert(l.pending.contains(o) || site_goto(site,o)) by { reveal(if_park_origin); }
            if site_goto(site,o) { executing_site_park(p,i,o); }
            else { pending_park_words(l,p.code,o); }
            if site.left<=pc<site.right {
                assert(block_goto(l.sites,o)) by {
                    reveal(layout_block);
                    if site_goto(site,o) { goto_in_block(l.sites,i,o); }
                }
                park_at_site(b,l,i,o);
                only_child_pending(site,o);
                pending_entry_pc(b@[i]->While_1,child,o);
            }
            if o.level<o.top { assert(tag(p.code[pc])==54) by { reveal(word); } }
        }
    }
}

#[verifier::spinoff_prover]
proof fn run_while_test(p:ImageCase,i:int,g:Scope,s:Store,c:Snapshot,v:Value,u:Store,outer:ISet<int>) -> (out:(Snapshot,nat))
    requires compiled(p), patch_frame(p), pending_parks(p.layout,p.code), foreign_parks(p,outer),
        0<=i<p.body.len(), p.body@[i] is While, meaning(p.body@[i]->While_0,g)(p.x,s)==Some((v,u)),
        ({let r=p.layout.runs[group_index(p.layout.runs,i)]; g==r.pre.scope && s.locals.len()==r.pre.top && c.3==r.pre.code.len()}),
        reaches(p.x.l,p.code,p.initial,c), c.0.len()==p.initial.0.len(), bank(p.x,s,c),
    ensures ({let site=p.layout.sites[i]; let l=site.blocks[0];
        &&& out.0.3==if live(v) { l.left } else { site.loop_finish.unwrap().words.code.len() as int }
        &&& world_trace(p.x.l,c,p.code,out.1)==Some(out.0) && out.0.0.len()==c.0.len() && bank(p.x,u,out.0)
        &&& skips(p.x,p.code,c,out.1,if_test_parks(p.layout,i,outer))
    }),
{
    let r=while_group(p,i);
    let site=p.layout.sites[i];
    let l=site.blocks[0];
    let t=l.image.unwrap().entry;
    let e=p.body@[i]->While_0;
    while_test_start(p,i,c,s);
    if t==r.pre {
        assert(live(v) && u==s) by { reveal(known_truth); reveal(meaning); }
        (c,0nat)
    } else {
        while_parks(p,i,outer);
        let w=site.loop_finish.unwrap().words;
        let test=IfTest{before:r.pre,tested:t,next:w.code.len() as int};
        let stop=if_test_parks(p.layout,i,outer);
        assert(l.left==t.code.len() && t.scope==r.pre.scope && t.top==r.pre.top) by { reveal(while_layout); reveal(loop_parts); reveal(grows); }
        let out=execute_if_test_skipping(test,e,p.x,p.code,c,v,u,stop);
        out
    }
}

proof fn next_source_test(bs:Seq<(Expr,Block)>,g:Scope,x:Ctx,s:Store,i:int,u:Store)
    requires bs.len()>0, first_true(bs,g,x,s)==Some((i,u)),
    ensures meaning(bs[0].0,g)(x,s).is_some(), ({let (v,t)=meaning(bs[0].0,g)(x,s).unwrap();
        if live(v) { i==0 && u==t } else { i>0 && first_true(bs.skip(1),g,x,t)==Some((i-1,u)) }
    }),
{
    reveal_with_fuel(first_true,1);
    if !live(meaning(bs[0].0,g)(x,s).unwrap().0) {
        let t=meaning(bs[0].0,g)(x,s).unwrap().1;
        let (j,w)=first_true(bs.skip(1),g,x,t).unwrap();
        assert(i==j+1 && u==w);
        first_true_frame(bs.skip(1),g,x,t,j,w);
    }
}

#[verifier::spinoff_prover]
proof fn run_if_tests(p:ImageCase,i:int,g:Scope,s:Store,c:Snapshot,k:int,j:int,u:Store,outer:ISet<int>) -> (r:(Snapshot,nat))
    requires compiled(p), patch_frame(p), pending_parks(p.layout,p.code), foreign_parks(p,outer),
        0<=i<p.body.len(), p.body@[i] is If, 0<=k<=j<=p.body@[i]->If_0.len(),
        first_true(p.body@[i]->If_0@.skip(k),g,p.x,s)==Some((j-k,u)),
        ({let site=p.layout.sites[i]; let run=p.layout.runs[group_index(p.layout.runs,i)];
            &&& g==run.pre.scope && s.locals.len()==run.pre.top
            &&& c.3==if k==p.body@[i]->If_0.len() {site.blocks[k].left} else {site.tests[k].before.code.len() as int}
        }),
        bank(p.x,s,c), reaches(p.x.l,p.code,p.initial,c), c.0.len()==p.initial.0.len(),
    ensures world_trace(p.x.l,c,p.code,r.1)==Some(r.0), r.0.0.len()==c.0.len(),
        bank(p.x,u,r.0), r.0.3==p.layout.sites[i].blocks[j].left,
        skips(p.x,p.code,c,r.1,if_test_parks(p.layout,i,outer)),
    decreases p.body@[i]->If_0.len()-k,
{
    hide(layout_block); hide(compiled); hide(first_true);
    let b=p.body;
    let l=p.layout;
    let bs=b@[i]->If_0@;
    let site=l.sites[i];
    let stop=if_test_parks(l,i,outer);
    if k==bs.len() {
        assert(u==s) by { reveal_with_fuel(first_true,1); }
        assert(world_trace(p.x.l,c,p.code,0)==Some(c));
        return (c,0nat);
    }
    let e=bs[k].0;
    let t=site.tests[k];
    assert(bs.skip(k)[0]==bs[k]);
    assert(bs.skip(k).skip(1) =~= bs.skip(k+1));
    assert(bs.skip(k).skip(1)==bs.skip(k+1));
    next_source_test(bs.skip(k),g,p.x,s,j-k,u);
    let (v,m)=meaning(e,g)(p.x,s).unwrap();
    assert(layout_block(b,l)) by { reveal(compiled); }
    let h=group_at(b,l,i);
    let run=l.runs[h];
    if_arm_at(run.pre,run.post,bs,site.blocks,site.tests,k);
    if_test_starts(p,i,k,c,s);
    if_test_stops(p,i,k,outer);
    let (d,n)=execute_if_test_skipping(t,e,p.x,p.code,c,v,m,stop);
    if live(v) {
        assert(j==k && u==m);
        (d,n)
    } else {
        assert(first_true(bs.skip(k+1),g,p.x,m)==Some((j-k-1,u)) && k<j);
        if_arm_at(run.pre,run.post,bs,site.blocks,site.tests,k+1);
        assert(m.locals==s.locals) by { reveal(meaning); eval_locals(e,g,p.x,s); }
        assert(reaches(p.x.l,p.code,c,d));
        join(p.x.l,p.code,p.initial,c,d);
        let (end,suffix)=run_if_tests(p,i,g,m,d,k+1,j,u,outer);
        split(p.x.l,p.code,c,n,suffix);
        join_skips(p.x,p.code,c,d,n,suffix,stop);
        (end,n+suffix)
    }
}

#[verifier::spinoff_prover]
proof fn if_exit_excludes_park(p:ImageCase,i:int,j:int,o:SiteOrigin)
    requires compiled(p), 0<=i<p.body.len(), p.body@[i] is If,
        0<=j<p.body@[i]->If_0.len(), site_goto(p.layout.sites[i],o),
        ({ let site=p.layout.sites[i]; let pc=site.blocks[j].closed.unwrap().code.len(); site.tests[j].next==pc+1 }),
    ensures ({let pc=p.layout.sites[i].blocks[j].closed.unwrap().code.len(); !(goto_entry(o)<=pc<=o.pc)}),
{
    hide(layout_block); hide(compiled);
    let l=p.layout;
    let st=p.body@[i];
    let bs=st->If_0@;
    assert(layout_block(p.body,l)) by { reveal(compiled); }
    let k=group_at(p.body,l,i);
    let r=l.runs[k];
    root_layout_site(p.body,l,i);
    let site=l.sites[i];
    assert(site.jump.is_none()) by { reveal(layout_site); }
    let m=site_pending_child(site,o);
    site_child(st,site,m);
    pending_entry_pc(source_child(st,m).unwrap(),site.blocks[m],o);
    if_arm_at(r.pre,r.post,bs,site.blocks,site.tests,j);
    if_arm_at(r.pre,r.post,bs,site.blocks,site.tests,m);
    if m<j { ordered_if_children(r.pre,r.post,bs,site.blocks,site.tests,m,j); }
    if j<m { ordered_if_children(r.pre,r.post,bs,site.blocks,site.tests,j,m); }
}

#[verifier::spinoff_prover]
proof fn if_arm_exit_words(p:ImageCase,i:int,j:int)
    requires compiled(p), patch_frame(p), 0<=i<p.body.len(), p.body@[i] is If, 0<=j<=p.body@[i]->If_0.len(),
    ensures ({let pc=p.layout.sites[i].blocks[j].closed.unwrap().code.len();
        let end=p.layout.runs[group_index(p.layout.runs,i)].post.code.len();
        &&& pc<=end<p.code.len()
        &&& pc<end ==> jumps_to(p.code,pc as int,end as int)
    }),
{
    hide(layout_block); hide(compiled);
    let l=p.layout;
    let st=p.body@[i];
    let bs=st->If_0@;
    let r=raw_group_frame(p,i);
    assert(layout_block(p.body,l)) by { reveal(compiled); }
    group_at(p.body,l,i);
    root_layout_site(p.body,l,i);
    let site=l.sites[i];
    let pc=site.blocks[j].closed.unwrap().code.len() as int;
    if_arm_at(r.pre,r.post,bs,site.blocks,site.tests,j);
    image_extent(p);
    assert(r.post.code.len()<=l.right) by { reveal(entered); }
    if pc<r.post.code.len() {
        assert(j<bs.len() && site.tests[j].next==pc+1);
        if owned_at(l,pc) {
            let o=named_patch_at_site(p.body,l,i,pc);
            if_exit_excludes_park(p,i,j,o);
        }
        if outward_word(l,pc) {
            let o=choose |o:SiteOrigin| #[trigger] l.pending.contains(o) && o.pc==pc;
            pending_patch_at_site(p.body,l,i,o);
            if_exit_excludes_park(p,i,j,o);
        }
        raw_group_word(p,r.pre,r.post,pc);
        reveal(aim); reveal(jumps_to);
    }
}

#[verifier::spinoff_prover]
proof fn exit_if_arm(p:ImageCase,q:ImageCase,i:int,j:int,c:Snapshot,s:Store) -> (r:(Snapshot,nat))
    requires compiled(p), compiled(q), patch_frame(p), 0<=i<p.body.len(), p.body@[i] is If, 0<=j<=p.body@[i]->If_0.len(),
        q==if_arm_case(p,i,j,q.initial), machine_result(q,Outcome::Normal,s,c),
    ensures ({let end=p.layout.runs[group_index(p.layout.runs,i)].post.code.len();
        &&& r.0.3==end && bank(p.x,s,r.0) && r.0.0.len()==c.0.len()
        &&& world_trace(p.x.l,c,p.code,r.1)==Some(r.0)
        &&& r.1<=1 && (r.1==1 ==> c.3==q.done.code.len()<end)
    }),
{
    hide(machine_result);
    let end=p.layout.runs[group_index(p.layout.runs,i)].post.code.len() as int;
    assert(c.3==q.done.code.len() && bank(p.x,s,c)) by { reveal(machine_result); }
    if_arm_exit_words(p,i,j);
    if c.3<end {
        assert(p.x.l.regs.len()<=c.0.len()) by { reveal(bank); }
        goto_lowering::jump_at(p.x.l,p.code,c,end);
        let d=(c.0,c.1,c.2,end);
        assert(bank(p.x,s,d)) by { reveal(bank); reveal(heap); }
        (d,1nat)
    } else {
        assert(world_trace(p.x.l,c,p.code,0)==Some(c));
        (c,0nat)
    }
}

closed spec fn if_arm_parks(p:ImageCase,i:int,j:int,outer:ISet<int>) -> ISet<int> {
    outer.union(ISet::new(|pc:int| exists |o:SiteOrigin| #[trigger] if_park_origin(p.layout,i,o)
        && !p.layout.sites[i].blocks[j].pending.contains(o) && pc==goto_entry(o)))
}

#[verifier::spinoff_prover]
proof fn child_pending_words(p:ImageCase,i:int,j:int,q:ImageCase)
    requires compiled(p), compiled(q), pending_parks(p.layout,p.code),
        0<=i<p.body.len(), 0<=j<p.layout.sites[i].blocks.len(), q.layout==p.layout.sites[i].blocks[j], q.code==p.code,
    ensures pending_parks(q.layout,q.code),
{
    hide(layout_block); hide(compiled);
    assert(layout_block(p.body,p.layout) && layout_block(q.body,q.layout)) by { reveal(compiled); }
    image_extent(q);
    let l=q.layout;
    assert(0<=l.left) by { layout_emitted(q.body,l); }
    assert forall |o:SiteOrigin| #[trigger] l.pending.contains(o) implies park_in(q.code,l.left,l.right,o) by {
        goto_in_site(p.layout.sites[i],o,j);
        executing_site_park(p,i,o);
        pending_entry_pc(q.body,l,o);
    }
    pending_parks_from_words(l,q.code);
}

#[verifier::spinoff_prover]
proof fn if_arm_foreign(p:ImageCase,i:int,j:int,q:ImageCase,outer:ISet<int>)
    requires compiled(p), compiled(q), pending_parks(p.layout,p.code), foreign_parks(p,outer),
        0<=i<p.body.len(), p.body@[i] is If, 0<=j<=p.body@[i]->If_0.len(), q==if_arm_case(p,i,j,q.initial),
    ensures foreign_parks(q,if_arm_parks(p,i,j,outer)),
        forall |pc:int| #[trigger] if_arm_parks(p,i,j,outer).contains(pc) ==> pc<q.layout.left || q.done.code.len()<=pc,
{
    hide(layout_block); hide(compiled);
    let l=p.layout;
    let b=p.body;
    let st=b@[i];
    let site=l.sites[i];
    let stop=if_arm_parks(p,i,j,outer);
    assert(layout_block(b,l)) by { reveal(compiled); }
    let k=group_at(b,l,i);
    root_layout_site(b,l,i);
    let r=l.runs[k];
    if_arm_at(r.pre,r.post,st->If_0@,site.blocks,site.tests,j);
    assert(l.left<=q.layout.left<=q.layout.right<=q.done.code.len()<=site.right<=l.right) by { reveal(layout_block); }
    assert forall |pc:int| #[trigger] stop.contains(pc) implies 0<=pc<q.code.len()
        && (pc<q.layout.left || q.done.code.len()<=pc) && (tag(q.code[pc])==54 || tag(q.code[pc])==56) by {
        if !outer.contains(pc) {
            let o=choose |o:SiteOrigin| #[trigger] if_park_origin(l,i,o) && !q.layout.pending.contains(o) && pc==goto_entry(o);
            assert(l.pending.contains(o) || site_goto(site,o)) by { reveal(if_park_origin); }
            if site_goto(site,o) { executing_site_park(p,i,o); }
            else { pending_park_words(l,p.code,o); }
            if q.layout.left<=pc<q.done.code.len() {
                assert(block_goto(l.sites,o)) by {
                    reveal(layout_block);
                    if site_goto(site,o) { goto_in_block(l.sites,i,o); }
                }
                park_at_site(b,l,i,o);
                if_arm_origin(p,i,j,o,pc);
            }
            if o.level<o.top { assert(tag(p.code[pc])==54) by { reveal(word); } }
        }
    }
}

#[verifier::spinoff_prover]
proof fn while_child_foreign(p:ImageCase,q:ImageCase,i:int,outer:ISet<int>)
    requires compiled(p), compiled(q), pending_parks(p.layout,p.code), foreign_parks(p,outer),
        0<=i<p.body.len(), p.body@[i] is While, q==while_child(p,i,q.initial),
    ensures foreign_parks(q,if_arm_parks(p,i,0,outer)),
{
    hide(layout_block); hide(compiled);
    let r=while_group(p,i);
    let l=p.layout;
    let site=l.sites[i];
    let stop=if_arm_parks(p,i,0,outer);
    let full=if_test_parks(l,i,outer);
    while_parks(p,i,outer);
    assert(layout_block(p.body,l)) by { reveal(compiled); }
    assert forall |pc:int| #[trigger] stop.contains(pc) implies 0<=pc<q.code.len()
        && (pc<q.layout.left || q.layout.right<=pc) && (tag(q.code[pc])==54 || tag(q.code[pc])==56) by {
        if !outer.contains(pc) {
            let o=choose |o:SiteOrigin| #[trigger] if_park_origin(l,i,o) && !q.layout.pending.contains(o) && pc==goto_entry(o);
            assert(full.contains(pc));
            assert(!site_goto(site,o)) by { if site_goto(site,o) { only_child_pending(site,o); } }
            assert(l.pending.contains(o)) by { reveal(if_park_origin); }
            if q.layout.left<=pc<q.layout.right {
                assert(block_goto(l.sites,o)) by { reveal(layout_block); }
                park_at_site(p.body,l,i,o);
            }
        }
    }
}

#[verifier::spinoff_prover]
proof fn without_tbc_image(q:ImageCase,outer:ISet<int>) -> (p:ImageCase)
    requires compiled(q), pending_parks(q.layout,q.code), foreign_parks(q,outer),
        forall |pc:int| q.layout.left<=pc<q.done.code.len() ==> tag(#[trigger] q.code[pc])!=55 && tag(q.code[pc])!=75,
    ensures p==(ImageCase{code:p.code,..q}), world_threading::masked_registrations(q.code,p.code),
        compiled(p), input(p)==input(q), pending_parks(p.layout,p.code), foreign_parks(p,outer),
        forall |pc:int| 0<=pc<p.code.len() ==> tag(#[trigger] p.code[pc])!=55 && tag(p.code[pc])!=75,
{
    hide(layout_block); hide(compiled);
    let a=q.layout.image.unwrap().entry;
    let code=Seq::new(q.code.len(),|pc:int| world_threading::without_registration(q.code[pc]));
    let p=ImageCase{code,..q};
    assert(world_threading::masked_registrations(q.code,code));
    assert forall |pc:int| 0<=pc<code.len() implies tag(#[trigger] code[pc])!=55 && tag(code[pc])!=75 by {
        assert(tag(127u32)==127) by (bit_vector);
    }
    assert(layout_block(q.body,q.layout) && q.layout.closed==Some(q.done) && masked_halts(q)) by { reveal(compiled); }
    layout_emitted(q.body,q.layout);
    image_extent(q);
    let old=aim(a,masked_done(q),q.code);
    let new=aim(a,masked_done(p),code);
    assert forall |pc:int| q.layout.left<=pc<q.done.code.len() implies #[trigger] code[pc]==q.code[pc] by {};
    assert(allocation_schedule(q.x,q.code,q.initial)) by { reveal(masked_halts); reveal(halts); reveal(begins); reveal(starts); }
    world_threading::masked_allocations(q.x,q.code,code,q.initial);
    assert forall |pc:int| a.code.len()<=pc<new.code.len() implies #[trigger] code[pc]==new.code[pc] by {
        assert(q.code[pc]==old.code[pc]) by { reveal(masked_halts); reveal(halts); reveal(begins); reveal(starts); reveal(wired); }
        assert(new.code[pc]==old.code[pc]) by { reveal(masked_done); reveal(aim); reveal(stopped); }
    }
    assert(begins(a.code.len() as int,new,q.x,code,q.initial)) by {
        reveal(masked_halts); reveal(halts); reveal(begins); reveal(starts); reveal(wired); reveal(masked_done); reveal(aim);
        if tag(q.code[0])==83 { assert(code[0]==q.code[0]); }
    }
    assert(masked_halts(p)) by {
        reveal(masked_halts); reveal(halts); reveal(masked_done); reveal(stopped);
        assert forall |j:int| a.exits.len()<=j<q.done.exits.len() implies jumps_to(code,#[trigger] q.done.exits[j] as int,q.break_to) by {
            let pc=q.done.exits[j] as int;
            assert(jumps_to(q.code,pc,q.break_to));
            assert(tag(q.code[pc])==56) by { reveal(jumps_to); }
            assert(0<=pc<code.len()) by { reveal(widened); reveal(entered); }
            assert(code[pc]==q.code[pc]);
            reveal(jumps_to);
        }
    }
    assert(compiled(p)) by { reveal(compiled); }
    pending_parks_slice(q.layout,q.code,code);
    assert forall |pc:int| #[trigger] outer.contains(pc) implies 0<=pc<code.len()
        && (pc<q.layout.left || q.layout.right<=pc) && (tag(code[pc])==54 || tag(code[pc])==56) by { assert(code[pc]==q.code[pc]); }
    p
}

#[verifier::spinoff_prover]
proof fn flat_skips_foreign_parks(p:ImageCase,i:int,g:Scope,s:Store,c:Snapshot,h:Scope,o:Outcome,t:Store,stop:ISet<int>) -> (w:StatementRun)
    requires compiled(p), patch_frame(p), 0<=i<p.body.len(), flat_returns::flat_statement(p.body@[i]), mapped(p,i,g,s,c),
        step_in(p.body@[i],g,p.x,s,true)==Some((h,o,t)),
        ({let r=p.layout.runs[group_index(p.layout.runs,i)];
            r.to==i+1 && (forall |pc:int| #[trigger] stop.contains(pc) ==> 0<=pc<p.code.len()
                && (pc<r.pre.code.len() || r.post.code.len()<=pc) && (tag(p.code[pc])==54 || tag(p.code[pc])==56))
        }),
    ensures statement_execution(p,i,s,c,h,o,t,w), skips(p.x,p.code,c,w.ticks,stop),
{
    hide(compiled); hide(mapped); hide(statement_execution); hide(step_in); hide(layout_block);
    let r=raw_group_frame(p,i);
    image_extent(p);
    assert(r.post.code.len()<=p.layout.right) by { reveal(entered); }
    let fenced=fence_park_words(p.code,stop);
    assert forall |pc:int| r.pre.code.len()<=pc<r.post.code.len() implies #[trigger] fenced[pc]==p.code[pc] by {
        assert(!stop.contains(pc));
    }
    let w=fenced_flat_word(p,i,g,s,c,h,o,t,fenced);
    assert forall |k:nat| k<w.ticks && #[trigger] world_trace(p.x.l,c,p.code,k).is_some()
        implies !stop.contains(world_trace(p.x.l,c,p.code,k).unwrap().3) by {
        let pc=world_trace(p.x.l,c,p.code,k).unwrap().3;
        if stop.contains(pc) {
            assert(fenced[pc]==127u32);
            assert(tag(127u32)==127) by (compute_only);
            barrier_trace_avoids(p.x.l,c,w.end,p.code,fenced,w.ticks,pc);
        }
    }
    w
}

#[verifier::spinoff_prover]
proof fn flat_pending_word_run(p:ImageCase,i:int,g:Scope,s:Store,c:Snapshot,h:Scope,o:Outcome,t:Store,outer:ISet<int>) -> (w:StatementRun)
    requires compiled(p), patch_frame(p), 0<=i<p.body.len(), flat_returns::flat_statement(p.body@[i]), mapped(p,i,g,s,c),
        step_in(p.body@[i],g,p.x,s,true)==Some((h,o,t)), pending_parks(p.layout,p.code), foreign_parks(p,outer),
        p.layout.runs[group_index(p.layout.runs,i)].to==i+1,
    ensures statement_execution(p,i,s,c,h,o,t,w), avoids_pending(p.layout,p.x,p.code,c,w.ticks), skips(p.x,p.code,c,w.ticks,outer),
{
    hide(layout_block); hide(compiled); hide(mapped); hide(step_in);
    let l=p.layout;
    let ast=p.body;
    assert(layout_block(ast,l)) by { reveal(compiled); }
    let k=group_at(ast,l,i);
    let r=l.runs[k];
    root_layout_site(ast,l,i);
    let stop=outer.union(ISet::new(|pc:int| exists |site:SiteOrigin| #[trigger] l.pending.contains(site) && pc==goto_entry(site)));
    assert(l.left<=r.pre.code.len()<=r.post.code.len()<=l.right) by { reveal(layout_site); reveal(layout_block); }
    assert forall |pc:int| #[trigger] stop.contains(pc) implies 0<=pc<p.code.len()
        && (pc<r.pre.code.len() || r.post.code.len()<=pc) && (tag(p.code[pc])==54 || tag(p.code[pc])==56) by {
        if !outer.contains(pc) {
            let site=choose |site:SiteOrigin| #[trigger] l.pending.contains(site) && pc==goto_entry(site);
            pending_park_words(l,p.code,site);
            if r.pre.code.len()<=pc<r.post.code.len() {
                assert(block_goto(l.sites,site)) by { reveal(layout_block); }
                park_at_site(ast,l,i,site);
                empty_site_no_goto(l.sites[i],site);
            }
            if site.level<site.top { assert(tag(p.code[pc])==54) by { reveal(word); } }
        }
    }
    let w=flat_skips_foreign_parks(p,i,g,s,c,h,o,t,stop);
    assert forall |j:nat,site:SiteOrigin| j<w.ticks && #[trigger] world_trace(p.x.l,c,p.code,j).is_some()
        && #[trigger] l.pending.contains(site) implies world_trace(p.x.l,c,p.code,j).unwrap().3!=goto_entry(site) by {
        assert(stop.contains(goto_entry(site)));
    }
    assert forall |j:nat| j<w.ticks && #[trigger] world_trace(p.x.l,c,p.code,j).is_some()
        implies !outer.contains(world_trace(p.x.l,c,p.code,j).unwrap().3) by {};
    w
}

#[verifier::spinoff_prover]
proof fn flat_or_direct_run(p:ImageCase,i:int,g:Scope,s:Store,c:Snapshot,h:Scope,o:Outcome,t:Store,stop:ISet<int>) -> (w:StatementRun)
    requires compiled(p), patch_frame(p), 0<=i<p.body.len(), mapped(p,i,g,s,c),
        flat_returns::flat_statement(p.body@[i]) || p.body@[i] is Goto,
        step_in(p.body@[i],g,p.x,s,true)==Some((h,o,t)), pending_parks(p.layout,p.code), foreign_parks(p,stop),
    ensures statement_execution(p,i,s,c,h,o,t,w), avoids_pending(p.layout,p.x,p.code,c,w.ticks), skips(p.x,p.code,c,w.ticks,stop),
        o is Normal ==> s.locals.len()<=t.locals.len(), o is Goto ==> s.locals.len()<=o->Goto_1.locals.len(),
{
    hide(layout_block); hide(compiled); hide(mapped); hide(step_in); hide(statement_execution);
    let b=p.body;
    let st=b@[i];
    if st is Goto {
        direct_goto(st,g,p.x,s);
        return direct_goto_run(p,i,g,s,c);
    }
    if o is Normal { flat_normal_width(st,g,p.x,s,h,t); }
    flat_step_shape(st,g,p.x,s,h,o,t);
    assert(layout_block(b,p.layout)) by { reveal(compiled); }
    let k=group_at(b,p.layout,i);
    if i+1<p.layout.runs[k].to { fused_alias_run(p,i,g,s,c,h,o,t) }
    else { flat_pending_word_run(p,i,g,s,c,h,o,t,stop) }
}

proof fn join_pending_prefix(l:LayoutBlock,x:Ctx,code:Seq<u32>,c:Snapshot,d:Snapshot,e:Snapshot,n:nat,m:nat)
    requires world_trace(x.l,c,code,n)==Some(d), world_trace(x.l,d,code,m)==Some(e),
        avoids_pending(l,x,code,c,n), avoids_pending(l,x,code,d,m),
    ensures world_trace(x.l,c,code,n+m)==Some(e), avoids_pending(l,x,code,c,n+m),
{
    split(x.l,code,c,n,m);
    assert forall |k:nat,o:SiteOrigin| k<n+m && #[trigger] world_trace(x.l,c,code,k).is_some()
        && #[trigger] l.pending.contains(o) implies world_trace(x.l,c,code,k).unwrap().3!=goto_entry(o) by {
        if n<=k { split(x.l,code,c,n,(k-n) as nat); }
    }
}

#[verifier::spinoff_prover]
proof fn prepend_entered_frames(p:ImageCase,q:ImageCase,path:Seq<int>,tail:Seq<int>,c:Snapshot,h:Entered,rows:Seq<Entered>,name:Seq<char>,live:Store,n:nat)
    requires q.x==p.x, q.code==p.code, h.tick==0,
        scope_path(p.body,p.layout,path)==seq![ScopeId{body:h.body,pc:h.pc}]+scope_path(q.body,q.layout,tail),
        scope_path_with(p.body,p.layout,path,|_:ScopeId,x:LayoutBlock| x)==seq![q.layout]+scope_path_with(q.body,q.layout,tail,|_:ScopeId,x:LayoutBlock| x),
        reached_entry(p.x,p.code,c,h,q.layout,name,live), entered_frames(q,tail,name,live,c,n,rows),
    ensures entered_frames(p,path,name,live,c,n,seq![h]+rows),
{
    let ids=|e:Entered| ScopeId{body:e.body,pc:e.pc};
    let image=|_:ScopeId,x:LayoutBlock| x;
    let images=scope_path_with(p.body,p.layout,path,image);
    let sub=scope_path_with(q.body,q.layout,tail,image);
    let all=seq![h]+rows;
    assert(all.map_values(ids) =~= seq![ids(h)]+rows.map_values(ids));
    assert(all.len()==images.len());
    assert forall |j:int| 0<=j<all.len() implies ({let e=#[trigger] all[j];
        reached_entry(p.x,p.code,c,e,images[j],name,live)
            && e.tick<=n && (j>0 ==> all[j-1].tick<=e.tick)
    }) by {
        if j==0 { assert(all[j]==h && images[j]==q.layout); }
        else {
            assert(all[j]==rows[j-1] && images[j]==sub[j-1]);
            if j==1 { assert(all[j-1]==h); } else { assert(all[j-1]==rows[j-2]); }
        }
    }
}

#[verifier::spinoff_prover]
proof fn do_route_frames(p:ImageCase,q:ImageCase,i:int,r:NamedRun) -> (pos:Seq<int>)
    requires layout_block(p.body,p.layout), 0<=i<p.body.len(), p.body@[i] is Do,
        q.body==p.body@[i]->Do_0, q.layout==p.layout.sites[i].blocks[0], q.layout.pending.contains(r.site),
        r.route==q.layout.routes[r.site],
    ensures prefix_of_route(p.layout,i,r.site.name,r.site,pos),
        scope_path(p.body,p.layout,pos)==seq![ScopeId{body:q.body,pc:q.layout.left}]+scope_path(q.body,q.layout,r.route),
        scope_path_with(p.body,p.layout,pos,|_:ScopeId,x:LayoutBlock| x)==seq![q.layout]+scope_path_with(q.body,q.layout,r.route,|_:ScopeId,x:LayoutBlock| x),
{
    hide(layout_block);
    hide(scope_path_with);
    let pos=seq![i,0int]+r.route;
    do_pending_route(p.body,p.layout,i,r.site);
    let selected=route_from_site(p.body,p.layout,i,r.site);
    assert(pos==selected && prefix_of_route(p.layout,i,r.site.name,r.site,pos));
    assert(pos.skip(2) =~= r.route && pos[0]==i && pos[1]==0);
    root_layout_site(p.body,p.layout,i);
    do_layout(p.body,p.layout,i);
    scope_path_step(p.body,p.layout,pos,|id:ScopeId,_:LayoutBlock| id);
    scope_path_step(p.body,p.layout,pos,|_:ScopeId,x:LayoutBlock| x);
    pos
}

// Use the selected child run's tick numbering: Do itself dispatches no
// entry instruction, so the new parent route starts with the same tick zero.
#[verifier::spinoff_prover]
proof fn do_prepend_entry(p:ImageCase,q:ImageCase,i:int,c:Snapshot,s:Store,name:Seq<char>,live:Store,n:nat,r:NamedRun)
    -> (outer:NamedRun)
    requires layout_block(p.body,p.layout), 0<=i<p.body.len(), p.body@[i] is Do,
        q.body==p.body@[i]->Do_0, q.layout==p.layout.sites[i].blocks[0], q.x==p.x && q.code==p.code,
        q.layout.image.is_some(), !q.layout.image.unwrap().repeat, s.locals.len()==q.layout.image.unwrap().entry.top,
        q.layout.left==c.3, bank(q.x,s,c), q.layout.pending.contains(r.site), r.site.name==name,
        r.route==q.layout.routes[r.site],
        block_run(q.body,q.layout.image.unwrap().entry.scope,q.x,s)==Some((Outcome::Goto(name,live),clip(live,s.locals.len() as int))),
        entered_frames(q,r.route,name,live,c,n,r.frames),
    ensures outer.site==r.site, prefix_of_route(p.layout,i,name,outer.site,outer.route),
        entered_frames(p,outer.route,name,live,c,n,outer.frames),
{
    hide(layout_block);
    let path=do_route_frames(p,q,i,r);
    let entry=Entered{body:q.body,pc:c.3,scope:q.layout.image.unwrap().entry.scope,store:s,frame:c,repeat:false,tick:0};
    assert(world_trace(p.x.l,c,p.code,0)==Some(c));
    assert(reached_entry(p.x,p.code,c,entry,q.layout,name,live));
    prepend_entered_frames(p,q,path,r.route,c,entry,r.frames,name,live,n);
    NamedRun{site:r.site,route:path,frames:seq![entry]+r.frames}
}

#[verifier::spinoff_prover]
proof fn do_nongoto_result(p:ImageCase,q:ImageCase,i:int,g:Scope,s:Store,c:Snapshot,h:Scope,o:Outcome,t:Store,d:Snapshot)
    requires compiled(p), compiled(q), 0<=i<p.body.len(), mapped(p,i,g,s,c), p.body@[i] is Do,
        step_in(p.body@[i],g,p.x,s,true)==Some((h,o,t)), !(o is Goto),
        q.body==p.body@[i]->Do_0, q.layout==p.layout.sites[i].blocks[0], q.initial==c,
        q.x==p.x, q.code==p.code, q.break_to==p.break_to, input(q)==s,
        reaches(q.x.l,q.code,c,d), d.0.len()==c.0.len(), machine_result(q,o,t,d),
    ensures if o is Normal { mapped(p,i+1,h,t,d) && preserves_registrations(s,t) && t.locals.len()==s.locals.len() } else { body_out(p,o,t,d) },
{
    hide(layout_block);
    let l=p.layout;
    assert(layout_block(p.body,l)) by { reveal(compiled); }
    let k=group_at(p.body,l,i);
    let r=l.runs[k];
    do_layout(p.body,l,i);
    assert(r.from==i && r.to==i+1);
    assert(h==g && s==store(r.pre,p.x,c)) by {
        do_source_step(p.body@[i],g,p.x,s,h,o,t);
        reveal(input);
    }
    assert(!terminal_labels(p,i)) by { reveal(terminal_labels); }
    assert(group_mapped(p,i,g,s,c)) by { reveal(mapped); reveal(cut_mapped); }
    span_empty(p.body@,i,r.pre.scope,p.x,s);
    assert(g==r.pre.scope && r.pre.scope==r.post.scope) by {
        assert(group_child(p.body@[i],r,l.sites[i]));
        assert(layout_block(q.body,q.layout) && q.layout.closed==Some(q.done)) by { reveal(compiled); }
        layout_emitted(q.body,q.layout);
        reveal(widened);
    }
    reveal(machine_result);
    match o {
        Outcome::Normal => {
            assert(q.done==r.post && h==r.post.scope);
            scope_input_width(q);
            assert(bank(p.x,t,d) && t.locals.len()==r.post.top && d.3==r.post.code.len());
            assert(store(r.post,p.x,d)==t) by { reveal(bank); reveal(store); reveal(store_heap); reveal(heap); }
            assert(quiet_when_no_close(p,s) && reaches(p.x.l,p.code,p.initial,c) && c.0.len()==p.initial.0.len()) by { reveal(mapped); }
            normal_keeps_registrations(p.body@[i],g,p.x,s,h,t);
            quiet_after_flat(p,i,s,t);
            join(p.x.l,p.code,p.initial,c,d);
            mapped_group_end(p,i,h,t,d);
        },
        Outcome::Raised(err) => {
            group_base(p,i,k);
            assert(s.locals.len()==r.pre.top) by { reveal(group_mapped); reveal(store); }
            clipped_bank(p.x,clip(t,s.locals.len() as int),d,input(p).locals.len() as int);
            clip_twice(t,input(p).locals.len() as int,s.locals.len() as int);
        },
        Outcome::Returned(vs,regs) => {
            assert(l.left<=q.layout.left && q.layout.right<=l.right) by { reveal(layout_block); reveal(layout_site); }
            reveal(result_suffix);
        },
        Outcome::Broke(_) => {
            raw_group_frame(p,i);
            assert(q.done==r.post) by { reveal(compiled); }
            reveal(body_out); reveal(entered); reveal(prefix);
        },
        _=>{},
    }
}

proof fn if_start(p:ImageCase,i:int,g:Scope,s:Store,c:Snapshot)
    requires compiled(p), 0<=i<p.body.len(), p.body@[i] is If, mapped(p,i,g,s,c),
    ensures ({let r=p.layout.runs[group_index(p.layout.runs,i)]; let site=p.layout.sites[i];
        &&& r.from==i && r.to==i+1 && r.pre.top==r.post.top && r.pre.scope==r.post.scope
        &&& g==r.pre.scope && s.locals.len()==r.pre.top && bank(p.x,s,c)
        &&& c.3==if p.body@[i]->If_0.len()==0 {site.blocks[0].left} else {site.tests[0].before.code.len() as int}
        &&& reaches(p.x.l,p.code,p.initial,c) && c.0.len()==p.initial.0.len()
    }),
{
    hide(layout_block); hide(mapped);
    let l=p.layout;
    let b=p.body;
    let st=b@[i];
    assert(layout_block(b,l)) by { reveal(compiled); }
    let k=group_at(b,l,i);
    let r=l.runs[k];
    let site=l.sites[i];
    root_layout_site(b,l,i);
    if_arm_at(r.pre,r.post,st->If_0@,site.blocks,site.tests,0);
    assert(!terminal_labels(p,i)) by { reveal(terminal_labels); }
    assert(group_mapped(p,i,g,s,c)) by { reveal(mapped); reveal(cut_mapped); }
    span_empty(b@,i,r.pre.scope,p.x,store(r.pre,p.x,c));
    assert(s==store(r.pre,p.x,c) && g==r.pre.scope) by { reveal(group_mapped); }
    assert(bank(p.x,s,c) && s.locals.len()==r.pre.top) by {
        reveal(group_mapped); reveal(store); reveal(bank); reveal(heap); reveal(store_heap);
    }
    // The final fallback is an ordinary scope, so its closed generator restores the entry frontier.
    let j=st->If_0.len() as int;
    if_arm_at(r.pre,r.post,st->If_0@,site.blocks,site.tests,j);
    site_child(st,site,j);
    layout_emitted(source_child(st,j).unwrap(),site.blocks[j]);
    assert(r.pre.top==r.post.top && r.pre.scope==r.post.scope) by { reveal(if_arm_frame); reveal(widened); }
    reveal(mapped); reveal(group_mapped);
}

proof fn while_start(p:ImageCase,i:int,g:Scope,s:Store,c:Snapshot)
    requires compiled(p), 0<=i<p.body.len(), p.body@[i] is While, mapped(p,i,g,s,c),
    ensures ({let r=p.layout.runs[group_index(p.layout.runs,i)];
        &&& c.3==r.pre.code.len() && g==r.pre.scope && s.locals.len()==r.pre.top && bank(p.x,s,c)
        &&& reaches(p.x.l,p.code,p.initial,c) && c.0.len()==p.initial.0.len()
    }),
{
    let r=while_group(p,i);
    assert(!terminal_labels(p,i)) by { reveal(terminal_labels); }
    reveal(mapped); reveal(cut_mapped); reveal(group_mapped);
    span_empty(p.body@,i,r.pre.scope,p.x,store(r.pre,p.x,c));
    reveal(store); reveal(bank); reveal(heap); reveal(store_heap);
}

#[verifier::spinoff_prover]
proof fn while_again_mapped(p:ImageCase,i:int,g:Scope,s:Store,c:Snapshot,t:Store,d:Snapshot)
    requires compiled(p), 0<=i<p.body.len(), p.body@[i] is While, mapped(p,i,g,s,c),
        d.3==p.layout.sites[i].left && d.0.len()==c.0.len() && bank(p.x,t,d), reaches(p.x.l,p.code,c,d),
        t.locals.len()==s.locals.len() && registrations(t)==registrations(s),
    ensures mapped(p,i,g,t,d),
{
    let r=while_group(p,i);
    while_start(p,i,g,s,c);
    assert(store(r.pre,p.x,d)==t) by { reveal(store); reveal(bank); reveal(heap); reveal(store_heap); }
    span_empty(p.body@,i,g,p.x,t);
    join(p.x.l,p.code,p.initial,c,d);
    reveal(mapped); reveal(group_mapped);
    assert(quiet_when_no_close(p,t)) by { reveal(quiet_when_no_close); reveal(close_pending); reveal(registrations); }
}

#[verifier::spinoff_prover]
proof fn while_exit_landing(p:ImageCase,i:int,g:Scope,s:Store,c:Snapshot,d:Snapshot,live:Store,outer:ISet<int>,o:Outcome,t:Store)
    -> (out:(Snapshot,nat))
    requires compiled(p), patch_frame(p), pending_parks(p.layout,p.code), foreign_parks(p,outer),
        0<=i<p.body.len(), p.body@[i] is While, mapped(p,i,g,s,c), reaches(p.x.l,p.code,c,d), d.0.len()==c.0.len(),
        !close_pending(s.log,s.locals.len() as int), preserves_registrations(s,live), s.locals.len()<=live.locals.len(), bank(p.x,live,d),
        ({let site=p.layout.sites[i];
            &&& d.3==site.loop_finish.unwrap().words.code.len() && leave_store(s.locals.len() as usize,live)==Some((o,t))
            &&& (d.3==site.right ==> !close_pending(live.log,s.locals.len() as int))
        }),
    ensures world_trace(p.x.l,d,p.code,out.1)==Some(out.0), out.0.0.len()==d.0.len(),
        skips(p.x,p.code,d,out.1,if_test_parks(p.layout,i,outer)),
        if o is Normal { mapped(p,i+1,g,t,out.0) && preserves_registrations(s,t) && s.locals.len()==t.locals.len() }
        else { body_out(p,o,t,out.0) && o is Raised },
{
    hide(layout_block);
    let r=while_group(p,i);
    while_start(p,i,g,s,c);
    let (e,n)=while_exit_close(p,i,d,live,o,t);
    let stop=if_test_parks(p.layout,i,outer);
    if n==1 {
        while_parks(p,i,outer);
        assert(!stop.contains(d.3));
    }
    assert forall |j:nat| j<n && #[trigger] world_trace(p.x.l,d,p.code,j).is_some()
        implies !stop.contains(world_trace(p.x.l,d,p.code,j).unwrap().3) by { assert(j==0); }
    if o is Normal {
        assert(s.locals.len()<=usize::MAX) by { reveal(bank); masked_entry_bounds(p); arm_served(p,i,r.post); reveal(serves); }
        normal_scope_registration(s,live,t);
        assert(preserves_registrations(s,t)) by { reveal(preserves_registrations); reveal(prefix); }
        assert(t==store(r.post,p.x,e)) by { reveal(store); reveal(heap); reveal(store_heap); reveal(bank); }
        quiet_after_flat(p,i,s,t);
        assert(reaches(p.x.l,p.code,d,e));
        join(p.x.l,p.code,c,d,e);
        join(p.x.l,p.code,p.initial,c,e);
        mapped_group_end(p,i,g,t,e);
    } else {
        let l=p.layout;
        assert(layout_block(p.body,l)) by { reveal(compiled); }
        let k=group_at(p.body,l,i);
        group_base(p,i,k);
        clipped_bank(p.x,t,e,input(p).locals.len() as int);
        reveal(body_out);
    }
    (e,n)
}

#[verifier::spinoff_prover]
proof fn while_abrupt_landing(p:ImageCase,q:ImageCase,i:int,o:Outcome,t:Store,d:Snapshot)
    requires compiled(p), compiled(q), 0<=i<p.body.len(), p.body@[i] is While, q==while_child(p,i,q.initial),
        machine_result(q,o,t,d), o is Raised || o is Returned,
    ensures body_out(p,o,t,d),
{
    let r=while_group(p,i);
    reveal(machine_result); reveal(body_out); reveal(result_suffix);
    if o is Raised {
        scope_input_width(q);
        reveal(while_layout); reveal(loop_parts); reveal(grows);
        assert(layout_block(p.body,p.layout)) by { reveal(compiled); }
        let k=group_at(p.body,p.layout,i);
        group_base(p,i,k);
        clipped_bank(p.x,clip(t,input(q).locals.len() as int),d,input(p).locals.len() as int);
        clip_twice(t,input(p).locals.len() as int,input(q).locals.len() as int);
    }
}

// This case fragment excludes the compound forms whose induction cases
// have not yet been added. It is a syntax classification, not a run premise.
closed spec fn covered_block(b:Block) -> bool {
    forall |pos:Seq<int>| ({
        let found=#[trigger] source_at(b,pos);
        let st=found.unwrap();
        found.is_some() ==> flat_returns::flat_statement(st) || st is Label || st is Goto || st is Do || st is If || st is While
    })
}

proof fn covered_statement(b:Block,i:int)
    requires covered_block(b), 0<=i<b.len(),
    ensures ({let st=b@[i]; flat_returns::flat_statement(st) || st is Label || st is Goto || st is Do || st is If || st is While}),
{
    source_root(b,i);
}

proof fn covered_child(b:Block,i:int,j:int,child:Block)
    requires covered_block(b), 0<=i<b.len(), source_child(b@[i],j)==Some(child),
    ensures covered_block(child),
{
    assert forall |pos:Seq<int>| #[trigger] source_at(child,pos).is_some() implies ({
        let st=source_at(child,pos).unwrap(); flat_returns::flat_statement(st) || st is Label || st is Goto || st is Do || st is If || st is While
    }) by { source_descend(b,i,j,child,pos); }
}

// One witness per source step. The block walk uses its remaining fuel on
// the same AST; entering a lexical child uses a smaller AST.
proof fn statement_witness(p:ImageCase,i:int,g:Scope,s:Store,c:Snapshot,h:Scope,o:Outcome,t:Store,stop:ISet<int>) -> (w:StatementRun)
    requires compiled(p), patch_frame(p), covered_block(p.body), 0<=i<p.body.len(), !(p.body@[i] is Label), mapped(p,i,g,s,c),
        step_in(p.body@[i],g,p.x,s,true)==Some((h,o,t)), pending_parks(p.layout,p.code), foreign_parks(p,stop),
    ensures statement_execution(p,i,s,c,h,o,t,w), avoids_pending(p.layout,p.x,p.code,c,w.ticks), skips(p.x,p.code,c,w.ticks,stop),
        o is Normal ==> s.locals.len()<=t.locals.len(), o is Goto ==> s.locals.len()<=o->Goto_1.locals.len(),
    decreases p.body, 1nat, 0nat,
{
    hide(statement_execution); hide(mapped); hide(compiled); hide(patch_frame); hide(step_in);
    let st=p.body@[i];
    if flat_returns::flat_statement(st) || st is Goto {
        return flat_or_direct_run(p,i,g,s,c,h,o,t,stop);
    }
    covered_statement(p.body,i);
    if st is If { statement_if(p,i,g,s,c,h,o,t,stop) }
    else if st is While {
        let (resolve,n,exit,u)=while_source_step(st,g,p.x,s,h,o,t);
        let w=statement_while(p,i,g,s,c,resolve,n,exit,u,o,t,stop);
        if_skip_projections(p,i,c,w.ticks,stop);
        w
    } else { do_induction(p,i,g,s,c,h,o,t,stop) }
}

// G4: the ordinary outcome and machine endpoint are from the same run.
proof fn ordinary_edge(p:ImageCase,i:int,s:Store,c:Snapshot,h:Scope,o:Outcome,t:Store,w:StatementRun)
    requires statement_execution(p,i,s,c,h,o,t,w), !(o is Goto),
    ensures reaches(p.x.l,p.code,c,w.end),
        if o is Normal { mapped(p,i+1,h,t,w.end) } else { body_out(p,o,t,w.end) },
{}

// G5: stop before the first eligible named edge, with its live bank.
proof fn park(p:ImageCase,i:int,s:Store,c:Snapshot,h:Scope,name:Seq<char>,live:Store,t:Store,w:StatementRun)
    -> (r:NamedRun)
    requires statement_execution(p,i,s,c,h,Outcome::Goto(name,live),t,w),
    ensures r==w.named.unwrap(), parked(p,name,live,r.site,w.end), world_trace(p.x.l,c,p.code,w.ticks)==Some(w.end),
        first_park(p.layout,p.x,p.code,i,c,w.ticks), site_goto(p.layout.sites[i],r.site),
{ w.named.unwrap() }

// G6: recover exactly the emitted path. No entry frame or cell identities here.
proof fn path(body:Block,l:LayoutBlock,i:int,name:Seq<char>,o:SiteOrigin) -> (pos:Seq<int>)
    requires layout_block(body,l), 0<=i<body.len(), o.name==name, site_goto(l.sites[i],o),
    ensures prefix_of_route(l,i,name,o,pos),
{ route_from_site(body,l,i,o) }

proof fn trace_segment(l:Layout,code:Seq<u32>,c:Snapshot,lo:nat,hi:nat,start:Snapshot,end:Snapshot)
    requires lo<=hi, world_trace(l,c,code,lo)==Some(start), world_trace(l,c,code,hi)==Some(end),
    ensures reaches(l,code,start,end),
{
    split(l,code,c,lo,(hi-lo) as nat);
}

// G7: do not search for another visit to an entry PC. The statement run
// selects the occurrence, with the store and frame from that occurrence.
proof fn child_frames(p:ImageCase,i:int,s:Store,c:Snapshot,h:Scope,name:Seq<char>,live:Store,t:Store,w:StatementRun)
    requires statement_execution(p,i,s,c,h,Outcome::Goto(name,live),t,w),
    ensures ({let r=w.named.unwrap();
        &&& prefix_of_route(p.layout,i,name,r.site,r.route) && entered_frames(p,r.route,name,live,c,w.ticks,r.frames)
        &&& forall |j:int| 0<=j<r.frames.len() ==> ({let e=#[trigger] r.frames[j];
            &&& reaches(p.x.l,p.code,if j==0 {c} else {r.frames[j-1].frame},e.frame)
            &&& reaches(p.x.l,p.code,e.frame,w.end)
        })
    }),
{
    let rows=w.named.unwrap().frames;
    assert forall |j:int| 0<=j<rows.len() implies ({let e=#[trigger] rows[j];
        reaches(p.x.l,p.code,if j==0 {c} else {rows[j-1].frame},e.frame)
            && reaches(p.x.l,p.code,e.frame,w.end)
    }) by {
        let e=rows[j];
        trace_segment(p.x.l,p.code,c,e.tick,w.ticks,e.frame,w.end);
        if j==0 {
            assert(world_trace(p.x.l,c,p.code,0)==Some(c));
            trace_segment(p.x.l,p.code,c,0,e.tick,c,e.frame);
        } else {
            let previous=rows[j-1];
            trace_segment(p.x.l,p.code,c,previous.tick,e.tick,previous.frame,e.frame);
        }
    }
}

// G8: cell identities at the separately obtained child entries and park.
proof fn child_cells(p:ImageCase,pos:Seq<int>,name:Seq<char>,live:Store,c:Snapshot,d:Snapshot,n:nat,rows:Seq<Entered>)
    -> (cells:(CellView,Seq<CellView>))
    requires compiled(p), bank(p.x,live,d), entered_frames(p,pos,name,live,c,n,rows),
    ensures live_cells(p.x,d,rows,cells.0,cells.1),
{
    let b=aim(p.layout.image.unwrap().entry,masked_done(p),p.code);
    assert(serves(p.x,b)) by { reveal(compiled); reveal(masked_halts); reveal(halts); reveal(begins); reveal(starts); reveal(wired); }
    let frames=rows.map_values(|e:Entered| e.frame);
    let limits=rows.map_values(|e:Entered| e.store.locals.len() as int);
    assert forall |j:int| 0<=j<frames.len() implies p.x.l.regs.len()<=(#[trigger] frames[j]).0.len() by {
        assert(bank(p.x,rows[j].store,rows[j].frame));
    }
    let (park,entries)=scope_cell_prefixes(p.x,b,d,frames,limits);
    assert forall |j:int| 0<=j<rows.len() implies ({let e=#[trigger] rows[j];
        cell_view(p.x,e.frame,entries[j]) && entries[j].ids.take(e.store.locals.len() as int)==park.ids.take(e.store.locals.len() as int)
    }) by { assert(frames[j]==rows[j].frame && limits[j]==rows[j].store.locals.len()); }
    (park,entries)
}

// Outward masks never hide a locally owned JMP or its adjacent CLOSE.
#[verifier::spinoff_prover]
proof fn local_pair_is_unmasked(b:Block,l:LayoutBlock,o:SiteOrigin,pos:Seq<int>,pc:int)
    requires layout_block(b,l), label_index(b@,o.name).is_some(),
        layout_at(l,pos).is_some(), layout_at(l,pos).unwrap().jump==Some(o), goto_entry(o)<=pc<=o.pc,
    ensures !outward_word(l,pc),
{
    hide(layout_block);
    if outward_word(l,pc) {
        let t=choose |t:SiteOrigin| #[trigger] l.pending.contains(t) && t.pc==pc;
        if o==t { pending_has_outer_owner(b,l,o); }
        assert(block_goto(l.sites,t)) by { reveal(layout_block); }
        let tail=select_route(b,l,t);
        layout_route_history(b,l,pos,o);
        layout_route_history(b,l,tail,t);
        separate_layout_origins(b,l,o,t);
    }
}

// The frontier bounds a named landing by the width the source walk has
// reached, which is the static half of the G9 landing condition.
#[verifier::spinoff_prover]
proof fn landing_width(p:ImageCase,i:int,g:Scope,s:Store,c:Snapshot,o:SiteOrigin)
    requires compiled(p), 0<=i<p.body.len(), mapped(p,i,g,s,c), site_goto(p.layout.sites[i],o),
        label_index(p.body@,o.name).is_some(),
    ensures o.level<=s.locals.len(),
{
    hide(layout_block);
    hide(compiled);
    assert(layout_block(p.body,p.layout)) by { reveal(compiled); }
    layout_emitted(p.body,p.layout);
    root_layout_site(p.body,p.layout,i);
    named_landing_width(p.body,p.layout,i,o);
    assert(!(p.body@[i] is Label)) by {
        if p.body@[i] is Label { label_site_no_goto(p.body@[i],p.layout.sites[i],o); }
    }
    assert(!terminal_labels(p,i)) by { reveal(terminal_labels); }
    assert(group_mapped(p,i,g,s,c)) by { reveal(mapped); reveal(cut_mapped); }
    let r=p.layout.runs[group_index(p.layout.runs,i)];
    let at=store(r.pre,p.x,c);
    goto_group_entry(p.body,p.layout,i,o,p.x,at);
    assert(s==at && at.locals.len()==r.pre.top) by { reveal(group_mapped); reveal(store); }
}

// Landing uses the lexical scope at the mark, not the scope that jumped.
#[verifier::spinoff_prover]
proof fn mapped_after_jump(p:ImageCase,j:int,u:Store,e:Snapshot)
    requires compiled(p), 0<=j<p.body.len(), p.body@[j] is Label,
        reaches(p.x.l,p.code,p.initial,e), e.3==p.layout.sites[j].left,
        quiet_when_no_close(p,u), bank(p.x,u,e), e.0.len()==p.initial.0.len(),
        u.locals.len()==input(p).locals.len()+goto_lowering::declared_slots(p.body@,label_frontier(p.body@,j,false)),
    ensures mapped(p,j+1,lexical_prefix(p.body@,label_frontier(p.body@,j,false),p.layout.image.unwrap().entry.scope,input(p).locals.len() as int),u,e),
{
    let a=p.layout.image.unwrap().entry;
    assert(layout_block(p.body,p.layout) && sane(a)) by { reveal(compiled); }
    scope_input_width(p);
    let r=p.layout.runs[group_index(p.layout.runs,j)];
    label_group_successor(p.body,p.layout,j,p.x,u);
    label_lexical(p.body,p.layout,j);
    reveal(mapped);
    if j+1<p.body.len() {
        if terminal_labels(p,j+1) {
            assert(label_frontier(p.body@,j,false)==0);
            assert(cut_mapped(p,j+1,a.scope,u,e)) by {
                reveal(cut_mapped); reveal(lexical_prefix); goto_lowering::no_declared_slots(p.body@);
            }
            assert(lexical_prefix(p.body@,0,a.scope,a.top)==a.scope) by { reveal(lexical_prefix); }
        } else {
            assert(label_frontier(p.body@,j,false)==j as nat) by { reveal(terminal_labels); }
            assert(lexical_at(p.body@,j as nat,a,r.pre));
            assert(store(r.pre,p.x,e)==u) by { reveal(store); reveal(bank); reveal(heap); reveal(store_heap); }
            assert(group_mapped(p,j+1,r.pre.scope,u,e)) by { reveal(group_mapped); }
        }
    }
}

// The recorded CLOSE (if present) is the only effectful word in this edge.
spec fn park_steps(o:SiteOrigin,r:Outcome) -> nat { if o.level==o.top || r is Raised {1} else {2} }

#[verifier::spinoff_prover]
proof fn replay_park_words(x:Ctx,code:Seq<u32>,o:SiteOrigin,live:Store,d:Snapshot,to:int) -> (e:Snapshot)
    requires o.level<=o.top==live.locals.len(), bank(x,live,d), d.3==goto_entry(o),
        0<=d.3<code.len(), 0<=o.pc<code.len(), 0<=to<code.len(),
        tag(code[o.pc as int])==56 && o.pc+1+delta(code[o.pc as int])==to,
        o.level<o.top ==> word(code[d.3],54,o.level as int,0,0,false),
        leave_jump(o.level as int,live).is_some(),
    ensures ({let (r,u)=leave_jump(o.level as int,live).unwrap();
        &&& reaches(x.l,code,d,e) && e.0.len()==d.0.len() && bank(x,u,e) && u.locals.len()==o.level
        &&& world_trace(x.l,d,code,park_steps(o,r))==Some(e)
        &&& park_steps(o,r)==2 ==> world_trace(x.l,d,code,1).is_some() && world_trace(x.l,d,code,1).unwrap().3==o.pc
        &&& r is Normal || r is Raised
        &&& e.3==if r is Normal {to} else {-1int}
        &&& r is Raised ==> e.1.last()==Entry::CloseError(r->Raised_0)
    }),
{
    leave_jump_view(o.level,live);
    reveal(bank);
    let mut q=d;
    if o.level<o.top {
        let regs=d.0.take(x.l.regs.len() as int);
        let answer=drain_scope(o.level,live.locals,store_heap(live),None).unwrap();
        assert(regs.take(o.top as int) =~= live.locals);
        drain_prefix(o.level,regs,live.locals,store_heap(live),None,answer);
        q=drained_step(x.l,code,d,o.level as int,answer);
        assert(q.0.take(o.level as int) =~= live.locals.take(o.level as int));
        if answer.0.is_some() {
            let (r,u)=leave_jump(o.level as int,live).unwrap();
            assert(r==Outcome::Raised(answer.0.unwrap()));
            assert(world_trace(x.l,d,code,park_steps(o,r))==Some(q));
            assert(heap(x.l,q)==answer.1) by { reveal(heap); }
            assert(store_heap(u)==answer.1) by { reveal(store_heap); }
            return q;
        }
    } else { stay(x.l,code,d); }
    assert(q.3==o.pc);
    goto_lowering::jump_at(x.l,code,q,to);
    let e=(q.0,q.1,q.2,to);
    assert(heap(x.l,e)==heap(x.l,q)) by { reveal(heap); }
    assert(heap(x.l,e)==store_heap(leave_jump(o.level as int,live).unwrap().1)) by { reveal(store_heap); }
    join(x.l,code,d,q,e);
    if o.level<o.top { split(x.l,code,d,1,1); }
    e
}

// A successful cut to a level between the quiet base and the entry width
// cannot keep any new registration. This also covers the no-CLOSE case.
#[verifier::spinoff_prover]
proof fn quiet_after_named_leave(s:Store,live:Store,base:int,level:usize,u:Store)
    requires preserves_registrations(s,live), !close_pending(s.log,base),
        0<=base<=level<=s.locals.len(), leave_jump(level as int,live)==Some((Outcome::Normal,u)),
    ensures !close_pending(u.log,base),
{
    reveal(preserves_registrations);
    reveal(close_pending);
    reveal(registrations);
    reveal(prefix);
    let old=bind::close_slots(s.log);
    let active=bind::close_slots(live.log);
    assert(!close_pending(s.log,s.locals.len() as int));
    leave_jump_view(level,live);
    if level==live.locals.len() || !close_pending(live.log,level as int) {
        if level!=live.locals.len() {
            reveal(drain_scope);
            reveal(store_heap);
            assert(u.log==live.log);
        }
        if old.len()<active.len() {
            assert(active.last()==active[active.len()-1] && active.last()>=s.locals.len());
            if level==live.locals.len() {
                assert(active.last()<live.locals.len());
                assert(active.last()>=level);
            }
            assert(close_pending(live.log,level as int));
        }
        assert(old =~= active);
    } else {
        assert(level<live.locals.len());
        let h=store_heap(live);
        let n=choose |n:int| #[trigger] closing::cut_at(active,level,n);
        let values=active.map_values(|slot:usize| live.locals[slot as int]);
        let next=ask(Request::Close(level,active,None),closing::newest_first(values),h).unwrap().1;
        assert(closing::cut_at(active,level,n) && u.log==next.log.push(Entry::Closers(Ghost(active.take(n))))) by {
            reveal(drain_scope);
            reveal(store_heap);
        }
        bind::close_slots_after(next.log,Entry::Closers(Ghost(active.take(n))));
        assert(n==old.len()) by {
            if n<old.len() {
                assert(active[old.len()-1]==old.last());
                assert(active[old.len()-1]>=level);
            } else if old.len()<n {
                assert(active[old.len() as int]<level && active[old.len() as int]>=s.locals.len());
            }
        }
        assert(active.take(n) =~= old);
    }
}

#[verifier::spinoff_prover]
proof fn actual_named_words(p:ImageCase,i:int,o:SiteOrigin,pos:Seq<int>,j:int) -> (at:int)
    requires compiled(p), 0<=i<p.body.len(), pos.len()>0 && pos[0]==i,
        prefix_of_route(p.layout,i,o.name,o,pos), site_goto(p.layout.sites[i],o),
        label_index(p.body@,o.name)==Some(j),
    ensures 0<=j<p.body.len() && p.body@[j] is Label && at==p.layout.sites[j].left && 0<=at<p.code.len(),
        park_in(p.code,p.layout.left,p.layout.right,o),
        o.pc+1+delta(p.code[o.pc as int])==at,
        o.level==input(p).locals.len()+goto_lowering::declared_slots(p.body@,label_frontier(p.body@,j,false)),
{
    hide(layout_block);
    let l=p.layout;
    let m=l.image.unwrap();
    assert(layout_block(p.body,l) && l.closed==Some(p.done) && !m.repeat
        && masked_halts(p) && prefix(m.patched,p.done.code)) by { reveal(compiled); }
    assert(layout_at(l,pos).is_some() && layout_at(l,pos).unwrap().jump==Some(o)) by { reveal(prefix_of_route); }
    layout_emitted(p.body,l);
    label_index_view(p.body@,o.name);
    root_layout_site(p.body,l,j);
    assert(bound_goto(l.labels,o)) by {
        reveal(prefix_of_route);
        if l.pending.contains(o) { pending_has_outer_owner(p.body,l,o); }
    }
    let mark=goto_lowering::layout_patch_target(p.body,l,o,j);
    let e=goto_entry(o);
    let pc=o.pc as int;
    park_in_image(p.body,l,i,o);
    image_extent(p);
    scope_input_width(p);
    layout_named_not_break(p.body,l,pos,o);
    local_pair_is_unmasked(p.body,l,o,pos,e);
    local_pair_is_unmasked(p.body,l,o,pos,pc);
    masked_nonoutward_word(p,e);
    masked_nonoutward_word(p,pc);
    assert(p.code[e]==m.patched[e] && p.code[pc]==m.patched[pc]) by { reveal(prefix); }
    assert(l.left<=mark.1.pc<=l.right) by { reveal(layout_block); }
    mark.1.pc as int
}

#[verifier::spinoff_prover]
proof fn executing_site_park(p:ImageCase,i:int,o:SiteOrigin)
    requires compiled(p), pending_parks(p.layout,p.code), 0<=i<p.body.len(), site_goto(p.layout.sites[i],o),
    ensures park_in(p.code,p.layout.left,p.layout.right,o),
{
    hide(layout_block); hide(compiled);
    assert(layout_block(p.body,p.layout)) by { reveal(compiled); }
    if let Some(j)=label_index(p.body@,o.name) {
        let pos=route_from_site(p.body,p.layout,i,o);
        assert(prefix_of_route(p.layout,i,o.name,o,pos));
        actual_named_words(p,i,o,pos,j);
    } else {
        outward_origin(p.body,p.layout,i,o);
        pending_park_words(p.layout,p.code,o);
    }
}

#[verifier::spinoff_prover]
proof fn quiet_named_landing(p:ImageCase,i:int,g:Scope,s:Store,c:Snapshot,o:SiteOrigin,live:Store,u:Store)
    requires compiled(p), 0<=i<p.body.len(), mapped(p,i,g,s,c), site_goto(p.layout.sites[i],o),
        label_index(p.body@,o.name).is_some(), input(p).locals.len()<=o.level,
        preserves_registrations(s,live), leave_jump(o.level as int,live)==Some((Outcome::Normal,u)),
    ensures quiet_when_no_close(p,u),
{
    if !quiet_when_no_close(p,u) {
        assert(quiet_when_no_close(p,s)) by { reveal(mapped); }
        assert(!close_pending(s.log,input(p).locals.len() as int)) by { reveal(quiet_when_no_close); }
        landing_width(p,i,g,s,c,o);
        quiet_after_named_leave(s,live,input(p).locals.len() as int,o.level,u);
    }
}

proof fn release_named(p:ImageCase,d:Snapshot,o:SiteOrigin,cells:CellView) -> (result:CellView)
    requires cell_view(p.x,d,cells), o.level<=o.top<=p.x.l.regs.len(),
    ensures after_detach(cells,result,o.level as int,if o.level<o.top {cells.ids.len() as int} else {o.level as int}),
{
    if o.level<o.top {
        reveal(cell_view);
        detach_projection::release_view(cells,o.level as int)
    } else { cells }
}

#[verifier::spinoff_prover]
proof fn avoid_pending_park_words(p:ImageCase,pos:Seq<int>,o:SiteOrigin,d:Snapshot,r:Outcome)
    requires compiled(p), layout_at(p.layout,pos).is_some(), layout_at(p.layout,pos).unwrap().jump==Some(o),
        label_index(p.body@,o.name).is_some(), d.3==goto_entry(o),
        park_steps(o,r)==2 ==> world_trace(p.x.l,d,p.code,1).is_some() && world_trace(p.x.l,d,p.code,1).unwrap().3==o.pc,
    ensures avoids_pending(p.layout,p.x,p.code,d,park_steps(o,r)),
{
    hide(layout_block);
    let l=p.layout;
    assert(layout_block(p.body,l)) by { reveal(compiled); }
    layout_route_history(p.body,l,pos,o);
    assert forall |k:nat,t:SiteOrigin| k<park_steps(o,r) && #[trigger] world_trace(p.x.l,d,p.code,k).is_some()
        && #[trigger] l.pending.contains(t) implies world_trace(p.x.l,d,p.code,k).unwrap().3!=goto_entry(t) by {
        if o==t { pending_has_outer_owner(p.body,l,t); }
        assert(block_goto(l.sites,t)) by { reveal(layout_block); }
        let tail=select_route(p.body,l,t);
        layout_route_history(p.body,l,tail,t);
        separate_layout_origins(p.body,l,o,t);
        if k==0 { assert(world_trace(p.x.l,d,p.code,k)==Some(d)); }
    }
}

proof fn outward_origin(body:Block,l:LayoutBlock,i:int,o:SiteOrigin)
    requires layout_block(body,l), 0<=i<body.len(), site_goto(l.sites[i],o), label_index(body@,o.name).is_none(),
    ensures l.pending.contains(o),
{
    goto_in_block(l.sites,i,o);
}

proof fn replay_skips_foreign(p:ImageCase,o:SiteOrigin,d:Snapshot,r:Outcome,stop:ISet<int>)
    requires foreign_parks(p,stop), park_in(p.code,p.layout.left,p.layout.right,o), d.3==goto_entry(o),
        park_steps(o,r)==2 ==> world_trace(p.x.l,d,p.code,1).is_some() && world_trace(p.x.l,d,p.code,1).unwrap().3==o.pc,
    ensures skips(p.x,p.code,d,park_steps(o,r),stop),
{
    assert forall |k:nat| k<park_steps(o,r) && #[trigger] world_trace(p.x.l,d,p.code,k).is_some()
        implies !stop.contains(world_trace(p.x.l,d,p.code,k).unwrap().3) by {
        if k==0 { assert(world_trace(p.x.l,d,p.code,k)==Some(d)); }
    }
}

// G9: actual CLOSE/JMP. An outer-owned park executes neither word here.
#[verifier::spinoff_prover]
proof fn replay(p:ImageCase,i:int,g:Scope,s:Store,c:Snapshot,h:Scope,name:Seq<char>,live:Store,t:Store,
    w:StatementRun,o:SiteOrigin,pos:Seq<int>,rows:Seq<Entered>,cells:CellView,entries:Seq<CellView>,stop:ISet<int>) -> (e:(Snapshot,CellView,nat))
    requires compiled(p), 0<=i<p.body.len(), mapped(p,i,g,s,c), foreign_parks(p,stop),
        statement_execution(p,i,s,c,h,Outcome::Goto(name,live),t,w),
        ({let r=w.named.unwrap(); o==r.site && pos==r.route && rows==r.frames}),
        live_cells(p.x,w.end,rows,cells,entries),
    ensures ({
        let d=w.end;
        &&& reaches(p.x.l,p.code,c,e.0) && e.0.0.len()==c.0.len()
        &&& world_trace(p.x.l,d,p.code,e.2)==Some(e.0) && avoids_pending(p.layout,p.x,p.code,d,e.2)
        &&& skips(p.x,p.code,d,e.2,stop)
        &&& match label_index(p.body@,name) {
            None => e.0==d && e.1==cells && body_out(p,Outcome::Goto(name,live),t,e.0),
            Some(j) => {
                let a=p.layout.image.unwrap().entry;
                let k=label_frontier(p.body@,j,false);
                let level=input(p).locals.len() as int+goto_lowering::declared_slots(p.body@,k);
                &&& o.level==level && after_detach(cells,e.1,level,if level<o.top {cells.ids.len() as int} else {level})
                &&& match leave_jump(level,live) {
                    Some((Outcome::Normal,u)) => mapped(p,j+1,lexical_prefix(p.body@,k,a.scope,input(p).locals.len() as int),u,e.0),
                    Some((exit,u)) => body_out(p,exit,u,e.0),
                    None => true,
                }
            }
        }
    }),
{
    hide(layout_block);
    hide(statement_execution);
    let d=w.end;
    assert(parked(p,name,live,o,d) && world_trace(p.x.l,c,p.code,w.ticks)==Some(d) && d.0.len()==c.0.len()
        && site_goto(p.layout.sites[i],o) && prefix_of_route(p.layout,i,name,o,pos)
        && t==clip(live,s.locals.len() as int) && preserves_registrations(s,live)) by { reveal(statement_execution); }
    assert(reaches(p.x.l,p.code,c,d));
    assert(o.name==name && o.level<=o.top==live.locals.len() && d.3==goto_entry(o)
        && 0<=d.3<p.code.len() && bank(p.x,live,d)) by { reveal(parked); }
    if let Some(j)=label_index(p.body@,name) {
        assert(pos.len()>0 && pos[0]==i) by { reveal(prefix_of_route); }
        let at=actual_named_words(p,i,o,pos,j);
        assert(cell_view(p.x,d,cells)) by { reveal(live_cells); }
        assert(o.top<=p.x.l.regs.len()) by { reveal(bank); }
        let cells_after=release_named(p,d,o,cells);
        if let Some((r,u))=leave_jump(o.level as int,live) {
            let end=replay_park_words(p.x,p.code,o,live,d,at);
            assert(layout_at(p.layout,pos).is_some() && layout_at(p.layout,pos).unwrap().jump==Some(o)) by { reveal(prefix_of_route); }
            avoid_pending_park_words(p,pos,o,d,r);
            replay_skips_foreign(p,o,d,r,stop);
            join(p.x.l,p.code,c,d,end);
            if r is Normal {
                assert(reaches(p.x.l,p.code,p.initial,c) && c.0.len()==p.initial.0.len()) by { reveal(mapped); }
                join(p.x.l,p.code,p.initial,c,end);
                quiet_named_landing(p,i,g,s,c,o,live,u);
                mapped_after_jump(p,j,u,end);
            } else {
                clipped_bank(p.x,u,end,input(p).locals.len() as int);
                assert(body_out(p,r,u,end)) by { reveal(body_out); }
            }
            (end,cells_after,park_steps(o,r))
        } else { stay(p.x.l,p.code,d); (d,cells_after,0nat) }
    } else {
        assert(layout_block(p.body,p.layout)) by { reveal(compiled); }
        outward_origin(p.body,p.layout,i,o);
        clipped_bank(p.x,live,d,s.locals.len() as int);
        assert(body_out(p,Outcome::Goto(name,live),t,d)) by { reveal(body_out); }
        stay(p.x.l,p.code,d);
        (d,cells,0nat)
    }
}

proof fn outward_word_in_body(b:Block,l:LayoutBlock,pc:int)
    requires layout_block(b,l), outward_word(l,pc),
    ensures l.left<=pc<l.right,
{
    let o=choose |o:SiteOrigin| #[trigger] l.pending.contains(o) && o.pc==pc;
    assert(block_goto(l.sites,o));
    let i=goto_site_index(l.sites,o);
    park_in_image(b,l,i,o);
}

proof fn masked_scope_ending(p:ImageCase)
    requires compiled(p),
    ensures scope_ending(p.layout.image.unwrap().entry,p.layout.right,masked_done(p)),
{
    hide(layout_block);
    let l=p.layout;
    assert(layout_block(p.body,l) && l.closed==Some(p.done)) by { reveal(compiled); }
    layout_emitted(p.body,l);
    if outward_word(l,l.right) { outward_word_in_body(p.body,l,l.right); }
    reveal(masked_done); reveal(stopped);
}

#[verifier::spinoff_prover]
proof fn normal_epilogue(p:ImageCase,s:Store,d:Snapshot) -> (e:Snapshot)
    requires compiled(p), p.body.len()>0, body_out(p,Outcome::Normal,s,d), leave_store(input(p).locals.len() as usize,s).is_some(),
    ensures reaches(p.x.l,p.code,d,e), e.0.len()==d.0.len(), 0<=p.done.code.len()-p.layout.right<=1,
        world_trace(p.x.l,d,p.code,(p.done.code.len()-p.layout.right) as nat)==Some(e),
        ({let (o,u)=leave_store(input(p).locals.len() as usize,s).unwrap(); machine_result(p,o,u,e)}),
{
    hide(layout_block);
    hide(leave_store);
    hide(clip);
    hide(compiled);
    hide(body_out);
    hide(machine_result);
    let a=p.layout.image.unwrap().entry;
    assert(layout_block(p.body,p.layout) && p.layout.closed==Some(p.done) && sane(a)
        && masked_halts(p)) by { reveal(compiled); }
    masked_entry_bounds(p);
    scope_input_width(p);
    layout_emitted(p.body,p.layout);
    assert(scope_ending(a,p.layout.right,p.done));
    assert(0<=p.done.code.len()-p.layout.right<=1) by { reveal(scope_ending); }
    assert(a.code.len()<=p.layout.right) by { reveal(layout_block); reveal(emitted_block); }
    assert(bank(p.x,s,d) && d.3==p.layout.right && d.0.len()==p.initial.0.len()
        && quiet_when_no_close(p,s) && a.top<=s.locals.len()) by { reveal(body_out); }
    assert(s.locals.len()<=p.x.l.regs.len()<=d.0.len() && d.0.take(s.locals.len() as int)==s.locals
        && heap(p.x.l,d)==store_heap(s)) by { reveal(bank); }
    assert(p.done.code.len()==p.layout.right ==> !close_pending(s.log,a.top)) by { reveal(quiet_when_no_close); }
    masked_scope_ending(p);
    let v=masked_done(p);
    assert(v.code.len()==p.done.code.len());
    assert(halts(a,v,p.x,p.code,p.initial,p.break_to)) by { reveal(masked_halts); }
    let e=scope_fallthrough(a,v,p.layout.right,p.x,p.code,p.initial,d,s,p.break_to);
    let (exit,u)=leave_store(a.top as usize,s).unwrap();
    assert(u.locals==e.0.take(a.top) && heap(p.x.l,e)==store_heap(u)) by { reveal(store); reveal(heap); reveal(store_heap); }
    assert(bank(p.x,u,e)) by { reveal(bank); }
    assert(exit is Normal || exit is Raised);
    if exit is Raised {
        clipped_bank(p.x,u,e,a.top);
        assert(body_out(p,exit,u,e)) by { reveal(body_out); }
    }
    assert(machine_result(p,exit,u,e)) by {
        reveal(machine_result);
        assert(p.done.top==a.top) by { reveal(widened); }
    }
    e
}

#[verifier::spinoff_prover]
proof fn abrupt_epilogue(p:ImageCase,o:Outcome,s:Store,d:Snapshot)
    requires !(o is Normal), body_out(p,o,s,d),
    ensures machine_result(p,o,clip(s,input(p).locals.len() as int),d),
{
    let base=input(p).locals.len() as int;
    if !(o is Returned || o is Raised) { clipped_bank(p.x,s,d,base); }
    clip_twice(s,base,base);
    assert(store_heap(clip(s,base))==store_heap(s)) by { reveal(clip); reveal(store_heap); }
    reveal(body_out);
    reveal(machine_result);
}

// G10: fallthrough CLOSE vs abrupt exit. No re-closing an outer goto.
proof fn epilogue(p:ImageCase,o:Outcome,s:Store,d:Snapshot) -> (e:Snapshot)
    requires compiled(p), p.body.len()>0, body_out(p,o,s,d),
        (if o is Normal {leave_store(input(p).locals.len() as usize,s)} else {Some((o,clip(s,input(p).locals.len() as int)))}).is_some(),
    ensures reaches(p.x.l,p.code,d,e), ({
        let r=if o is Normal {leave_store(input(p).locals.len() as usize,s)} else {Some((o,clip(s,input(p).locals.len() as int)))};
        machine_result(p,r.unwrap().0,r.unwrap().1,e)
    }),
{
    if o is Normal { normal_epilogue(p,s,d) } else {
        abrupt_epilogue(p,o,s,d);
        stay(p.x.l,p.code,d);
        d
    }
}

// Scope-walk counterpart of a statement run. Locally owned jumps have
// been replayed; an outward jump keeps the original statement witness.
closed spec fn walk_execution(p:ImageCase,c:Snapshot,o:Outcome,t:Store,w:StatementRun) -> bool {
    &&& world_trace(p.x.l,c,p.code,w.ticks)==Some(w.end)
    &&& avoids_pending(p.layout,p.x,p.code,c,w.ticks)
    &&& w.end.0.len()==c.0.len() && body_out(p,o,t,w.end)
    &&& match o {
        Outcome::Goto(name,live) => w.named.is_some() && ({let r=w.named.unwrap();
            &&& r.route.len()>0 && prefix_of_route(p.layout,r.route[0],name,r.site,r.route)
            &&& p.layout.pending.contains(r.site) && parked(p,name,live,r.site,w.end)
            &&& preserves_registrations(input(p),live) && input(p).locals.len()<=live.locals.len()
            &&& clip(t,input(p).locals.len() as int)==clip(live,input(p).locals.len() as int)
            &&& entered_frames(p,r.route,name,live,c,w.ticks,r.frames)
        }),
        Outcome::Normal => w.named.is_none() && preserves_registrations(input(p),t),
        Outcome::Broke(regs) => w.named.is_none() && input(p).locals.len()<=regs.len()
            && preserves_registrations(input(p),Store{locals:regs,..t}),
        _ => w.named.is_none(),
    }
}

#[verifier::spinoff_prover]
proof fn unmask_break_walk(q:ImageCase,p:ImageCase,regs:Seq<Value>,t:Store,w:StatementRun,outer:ISet<int>)
    requires p==(ImageCase{code:p.code,..q}), world_threading::masked_registrations(q.code,p.code),
        walk_execution(p,p.initial,Outcome::Broke(regs),t,w), skips(p.x,p.code,p.initial,w.ticks,outer),
        !close_pending(q.initial.1,input(q).locals.len() as int),
        forall |pc:int| 0<=pc<p.code.len() ==> tag(#[trigger] p.code[pc])!=55 && tag(p.code[pc])!=75,
    ensures walk_execution(q,q.initial,Outcome::Broke(regs),t,w), skips(q.x,q.code,q.initial,w.ticks,outer),
        !close_pending(w.end.1,input(q).locals.len() as int),
{
    let d=q.initial;
    assert forall |k:nat| k<=w.ticks implies #[trigger] world_trace(q.x.l,d,q.code,k)==world_trace(p.x.l,d,p.code,k) by {
        trace_has_prefix(p.x.l,d,p.code,w.ticks,k);
        world_threading::masked_trace(q.x.l,q.code,p.code,d,world_trace(p.x.l,d,p.code,k).unwrap(),k);
    }
    trace_without_tbc(p.x.l,p.code,d,w.end,w.ticks,input(q).locals.len() as int);
    reveal(body_out); reveal(input);
}

#[verifier::spinoff_prover]
proof fn prepend_walk(p:ImageCase,c:Snapshot,d:Snapshot,n:nat,o:Outcome,t:Store,w:StatementRun) -> (out:StatementRun)
    requires world_trace(p.x.l,c,p.code,n)==Some(d), d.0.len()==c.0.len(), walk_execution(p,d,o,t,w),
        avoids_pending(p.layout,p.x,p.code,c,n),
    ensures walk_execution(p,c,o,t,out), out.ticks==n+w.ticks,
{
    join_pending_prefix(p.layout,p.x,p.code,c,d,w.end,n,w.ticks);
    let named=if let Outcome::Goto(name,live)=o {
        let r=w.named.unwrap();
        let shifted=shift_entered_frames(p,r.route,c,d,n,w.ticks,name,live,r.frames);
        Some(NamedRun{frames:shifted,..r})
    } else { None };
    StatementRun{end:w.end,ticks:n+w.ticks,named}
}

#[verifier::spinoff_prover]
proof fn do_pending_words(p:ImageCase,q:ImageCase,i:int)
    requires compiled(p), compiled(q), pending_parks(p.layout,p.code), 0<=i<p.body.len(), p.body@[i] is Do,
        q.body==p.body@[i]->Do_0, q.layout==p.layout.sites[i].blocks[0], q.code==p.code,
    ensures pending_parks(q.layout,q.code),
{
    hide(layout_block); hide(compiled);
    let l=p.layout;
    let m=q.layout;
    assert(layout_block(p.body,l) && layout_block(q.body,m)) by { reveal(compiled); }
    root_layout_site(p.body,l,i);
    layout_emitted(q.body,m);
    image_extent(q);
    assert forall |o:SiteOrigin| #[trigger] m.pending.contains(o) implies park_in(q.code,m.left,m.right,o) by {
        if let Some(j)=label_index(p.body@,o.name) {
            do_pending_route(p.body,l,i,o);
            let pos=route_from_site(p.body,l,i,o);
            assert(prefix_of_route(l,i,o.name,o,pos));
            actual_named_words(p,i,o,pos,j);
        } else {
            do_pending_route(p.body,l,i,o);
            outward_origin(p.body,l,i,o);
            pending_park_words(l,p.code,o);
        }
        assert(block_goto(m.sites,o)) by { reveal(layout_block); }
        let k=goto_site_index(m.sites,o);
        park_in_image(q.body,m,k,o);
    }
    pending_parks_from_words(m,q.code);
}

closed spec fn other_parks(l:LayoutBlock,i:int) -> ISet<int> {
    ISet::new(|pc:int| exists |o:SiteOrigin| #[trigger] l.pending.contains(o) && !site_goto(l.sites[i],o) && pc==goto_entry(o))
}

#[verifier::spinoff_prover]
proof fn do_foreign_words(p:ImageCase,q:ImageCase,i:int,stop:ISet<int>)
    requires compiled(p), compiled(q), pending_parks(p.layout,p.code), foreign_parks(p,stop),
        0<=i<p.body.len(), p.body@[i] is Do, q.body==p.body@[i]->Do_0,
        q.layout==p.layout.sites[i].blocks[0], q.code==p.code,
    ensures foreign_parks(q,stop.union(other_parks(p.layout,i))),
{
    hide(layout_block); hide(compiled);
    let l=p.layout;
    assert(layout_block(p.body,l)) by { reveal(compiled); }
    root_layout_site(p.body,l,i);
    let site=l.sites[i];
    assert(l.left<=site.left<=q.layout.left<=q.layout.right<=site.right<=l.right) by { reveal(layout_block); reveal(layout_site); }
    let all=stop.union(other_parks(l,i));
    assert forall |pc:int| #[trigger] all.contains(pc) implies 0<=pc<q.code.len()
        && (pc<q.layout.left || q.layout.right<=pc) && (tag(q.code[pc])==54 || tag(q.code[pc])==56) by {
        if !stop.contains(pc) {
            let o=choose |o:SiteOrigin| #[trigger] l.pending.contains(o) && !site_goto(site,o) && pc==goto_entry(o);
            pending_park_words(l,p.code,o);
            if site.left<=pc<site.right {
                assert(block_goto(l.sites,o)) by { reveal(layout_block); }
                park_at_site(p.body,l,i,o);
            }
            if o.level<o.top { assert(tag(q.code[pc])==54) by { reveal(word); } }
        }
    }
}

#[verifier::spinoff_prover]
proof fn do_first_park(p:ImageCase,q:ImageCase,i:int,c:Snapshot,d:Snapshot,n:nat,m:nat)
    requires layout_block(p.body,p.layout), 0<=i<p.body.len(), p.body@[i] is Do,
        q.body==p.body@[i]->Do_0, q.layout==p.layout.sites[i].blocks[0], layout_block(q.body,q.layout),
        q.x==p.x, q.code==p.code, avoids_pending(q.layout,p.x,p.code,c,n),
        world_trace(p.x.l,c,p.code,n)==Some(d), m<=1, m==1 ==> d.3==q.layout.right,
    ensures first_park(p.layout,p.x,p.code,i,c,n+m),
{
    hide(layout_block);
    root_layout_site(p.body,p.layout,i);
    do_layout(p.body,p.layout,i);
    assert forall |k:nat,o:SiteOrigin| k<n+m && #[trigger] world_trace(p.x.l,c,p.code,k).is_some()
        && #[trigger] site_goto(p.layout.sites[i],o) implies world_trace(p.x.l,c,p.code,k).unwrap().3!=goto_entry(o) by {
        only_child_pending(p.layout.sites[i],o);
        if n<=k {
            assert(k==n && m==1);
            assert(block_goto(q.layout.sites,o)) by { reveal(layout_block); }
            let j=goto_site_index(q.layout.sites,o);
            park_in_image(q.body,q.layout,j,o);
        }
    }
}

#[verifier::spinoff_prover]
proof fn do_park_origin(p:ImageCase,q:ImageCase,i:int,name:Seq<char>,live:Store,d:Snapshot,o:SiteOrigin)
    requires layout_block(p.body,p.layout), 0<=i<p.body.len(), p.body@[i] is Do,
        q.layout==p.layout.sites[i].blocks[0], q.x==p.x, q.code==p.code,
        q.layout.pending.contains(o), parked(q,name,live,o,d),
    ensures parked(p,name,live,o,d), site_goto(p.layout.sites[i],o),
{
    hide(layout_block);
    do_pending_route(p.body,p.layout,i,o);
    reveal(parked);
}

#[verifier::spinoff_prover]
proof fn prepend_compound_entry(p:ImageCase,q:ImageCase,i:int,j:int,s:Store,c:Snapshot,n:nat,m:nat,name:Seq<char>,live:Store,r:NamedRun)
    -> (out:NamedRun)
    requires compiled(p), compiled(q), 0<=i<p.body.len(),
        ({let st=p.body@[i]; if st is If { 0<=j<=st->If_0.len() && q==if_arm_case(p,i,j,q.initial) }
            else { st is While && j==0 && q==while_child(p,i,q.initial) }}),
        input(q)==s, bank(q.x,s,q.initial),
        q.layout.pending.contains(r.site), r.site.name==name, r.route==q.layout.routes[r.site],
        block_run(q.body,q.layout.image.unwrap().entry.scope,q.x,s)==Some((Outcome::Goto(name,live),clip(live,s.locals.len() as int))),
        world_trace(p.x.l,c,p.code,n)==Some(q.initial), entered_frames(q,r.route,name,live,q.initial,m,r.frames),
    ensures out.site==r.site, site_goto(p.layout.sites[i],r.site), prefix_of_route(p.layout,i,name,r.site,out.route),
        entered_frames(p,out.route,name,live,c,n+m,out.frames),
{
    hide(layout_block); hide(compiled);
    let l=p.layout;
    let start=q.layout.image.unwrap().entry;
    assert(layout_block(p.body,l) && layout_block(q.body,q.layout) && !q.layout.image.unwrap().repeat) by { reveal(compiled); }
    root_layout_site(p.body,l,i);
    if p.body@[i] is If {
        if_source_child(p.body@[i],j);
        if_pending_route(p.body,l,i,j,r.site);
    } else {
        while_group(p,i);
        while_source_child(p.body@[i]);
        single_pending_route(p.body,l,i,r.site);
    }
    let pos=route_from_site(p.body,l,i,r.site);
    assert(pos==seq![i,j]+r.route && pos.skip(2) =~= r.route);
    scope_path_step(p.body,l,pos,|id:ScopeId,_:LayoutBlock| id);
    scope_path_step(p.body,l,pos,|_:ScopeId,x:LayoutBlock| x);
    scope_input_width(q);
    let d=q.initial;
    let entry=Entered{body:q.body,pc:d.3,scope:start.scope,store:s,frame:d,repeat:false,tick:0};
    masked_entry_bounds(q);
    assert(reached_entry(p.x,p.code,d,entry,q.layout,name,live));
    prepend_entered_frames(p,q,pos,r.route,d,entry,r.frames,name,live,m);
    let rows=shift_entered_frames(p,pos,c,d,n,m,name,live,seq![entry]+r.frames);
    NamedRun{site:r.site,route:pos,frames:rows}
}

proof fn named_statement_run(p:ImageCase,i:int,s:Store,c:Snapshot,h:Scope,name:Seq<char>,live:Store,t:Store,d:Snapshot,n:nat,r:NamedRun)
    -> (v:StatementRun)
    requires world_trace(p.x.l,c,p.code,n)==Some(d), d.0.len()==c.0.len(), first_park(p.layout,p.x,p.code,i,c,n),
        parked(p,name,live,r.site,d), site_goto(p.layout.sites[i],r.site), prefix_of_route(p.layout,i,name,r.site,r.route),
        entered_frames(p,r.route,name,live,c,n,r.frames), t==clip(live,s.locals.len() as int), preserves_registrations(s,live),
    ensures statement_execution(p,i,s,c,h,Outcome::Goto(name,live),t,v), v.ticks==n,
{
    StatementRun{end:d,ticks:n,named:Some(r)}
}

#[verifier::spinoff_prover]
proof fn do_goto_result(p:ImageCase,q:ImageCase,i:int,g:Scope,s:Store,c:Snapshot,h:Scope,name:Seq<char>,live:Store,t:Store,u:Store,w:StatementRun)
    -> (v:StatementRun)
    requires compiled(p), compiled(q), 0<=i<p.body.len(), mapped(p,i,g,s,c), p.body@[i] is Do,
        q.body==p.body@[i]->Do_0, q.layout==p.layout.sites[i].blocks[0], q.initial==c,
        q.x==p.x, q.code==p.code, input(q)==s, c.3==q.layout.left, bank(q.x,s,c),
        g==q.layout.image.unwrap().entry.scope, block_run(q.body,g,q.x,s)==Some((Outcome::Goto(name,live),t)),
        walk_execution(q,c,Outcome::Goto(name,live),u,w), t==clip(u,s.locals.len() as int),
    ensures statement_execution(p,i,s,c,h,Outcome::Goto(name,live),t,v), v.ticks==w.ticks,
{
    hide(layout_block);
    hide(statement_execution); hide(walk_execution); hide(entered_frames);
    hide(compiled); hide(mapped); hide(prefix_of_route); hide(body_out); hide(clip);
    hide(block_run); hide(bank); hide(first_park); hide(preserves_registrations); hide(parked); hide(reached_entry);
    assert(layout_block(p.body,p.layout) && layout_block(q.body,q.layout) && !q.layout.image.unwrap().repeat) by { reveal(compiled); }
    layout_emitted(q.body,q.layout);
    scope_input_width(q);
    assert(preserves_registrations(s,live) && t==clip(live,s.locals.len() as int)
        && w.end.0.len()==c.0.len() && world_trace(p.x.l,c,p.code,w.ticks)==Some(w.end)) by { reveal(walk_execution); }
    let r=w.named.unwrap();
    assert(w.named.is_some() && q.layout.pending.contains(r.site) && parked(q,name,live,r.site,w.end)
        && prefix_of_route(q.layout,r.route[0],name,r.site,r.route)
        && entered_frames(q,r.route,name,live,c,w.ticks,r.frames)
        && avoids_pending(q.layout,q.x,q.code,c,w.ticks)) by { reveal(walk_execution); }
    assert(r.route==q.layout.routes[r.site] && r.site.name==name) by { reveal(prefix_of_route); }
    let outer=do_prepend_entry(p,q,i,c,s,name,live,w.ticks,r);
    do_park_origin(p,q,i,name,live,w.end,r.site);
    do_first_park(p,q,i,c,w.end,w.ticks,0);
    named_statement_run(p,i,s,c,h,name,live,t,w.end,w.ticks,outer)
}

#[verifier::spinoff_prover]
proof fn statement_do(p:ImageCase,q:ImageCase,i:int,g:Scope,s:Store,c:Snapshot,h:Scope,o:Outcome,t:Store,
    exit:Outcome,u:Store,w:StatementRun) -> (v:StatementRun)
    requires compiled(p), compiled(q), 0<=i<p.body.len(), mapped(p,i,g,s,c), p.body@[i] is Do,
        step_in(p.body@[i],g,p.x,s,true)==Some((h,o,t)), q.body.len()>0,
        q.body==p.body@[i]->Do_0, q.layout==p.layout.sites[i].blocks[0], q.initial==c,
        q.x==p.x, q.code==p.code, q.break_to==p.break_to, input(q)==s, c.3==q.layout.left, bank(q.x,s,c),
        g==q.layout.image.unwrap().entry.scope, block_steps(q.body,g,q.x,s,false).is_some(),
        block_steps(q.body,g,q.x,s,false).unwrap().1==exit && block_steps(q.body,g,q.x,s,false).unwrap().2==u,
        walk_execution(q,c,exit,u,w),
    ensures statement_execution(p,i,s,c,h,o,t,v),
        w.ticks<=v.ticks<=w.ticks+1, v.ticks>w.ticks ==> w.end.3==q.layout.right<q.done.code.len(),
        o is Normal ==> s.locals.len()<=t.locals.len(), o is Goto ==> s.locals.len()<=o->Goto_1.locals.len(),
{
    hide(block_steps);
    hide(layout_block);
    hide(step_in);
    do_source_step(p.body@[i],g,p.x,s,h,o,t);
    assert(layout_block(p.body,p.layout) && layout_block(q.body,q.layout)) by { reveal(compiled); }
    let result=if exit is Normal { leave_store(s.locals.len() as usize,u) } else { Some((exit,clip(u,s.locals.len() as int))) };
    assert(result==Some((o,t))) by { reveal(block_run); reveal(run_block); }
    if let Outcome::Goto(name,live)=exit {
        return do_goto_result(p,q,i,g,s,c,h,name,live,t,u,w);
    }
    let m=if exit is Normal {(q.done.code.len()-q.layout.right) as nat} else {0nat};
    let d=if exit is Normal { normal_epilogue(q,u,w.end) } else {
        abrupt_epilogue(q,exit,u,w.end);
        w.end
    };
    assert(world_trace(p.x.l,w.end,p.code,m)==Some(d) && d.0.len()==w.end.0.len());
    split(p.x.l,p.code,c,w.ticks,m);
    do_first_park(p,q,i,c,w.end,w.ticks,m);
    do_nongoto_result(p,q,i,g,s,c,h,o,t,d);
    if let Outcome::Broke(regs)=o {
        assert(exit==o && Store{locals:regs,..t}==Store{locals:regs,..u}) by { reveal(leave_store); reveal(clip); }
    }
    StatementRun{end:d,ticks:w.ticks+m,named:None}
}

proof fn completed_source_fuel(b:Block,g:Scope,x:Ctx,s:Store) -> (n:nat)
    requires block_steps(b,g,x,s,false).is_some(),
    ensures label_walk(b,g,s.locals.len() as int,false,0,g,x,s,n).is_some(),
        label_walk(b,g,s.locals.len() as int,false,0,g,x,s,n)==block_steps(b,g,x,s,false),
{
    hide(label_walk);
    reveal(block_steps);
    choose |n:nat| #[trigger] label_walk(b,g,s.locals.len() as int,false,0,g,x,s,n).is_some()
}

#[verifier::spinoff_prover]
proof fn selected_scope_fuel(b:Block,g:Scope,x:Ctx,s:Store,o:Outcome,t:Store) -> (n:nat)
    requires b.len()>0, block_run(b,g,x,s)==Some((o,t)),
    ensures !close_pending(s.log,s.locals.len() as int),
        label_walk(b,g,s.locals.len() as int,false,0,g,x,s,n).is_some(),
        label_walk(b,g,s.locals.len() as int,false,0,g,x,s,n)==block_steps(b,g,x,s,false),
{
    hide(label_walk); hide(block_steps); hide(leave_store);
    assert(!close_pending(s.log,s.locals.len() as int) && block_steps(b,g,x,s,false).is_some()) by { reveal(block_run); reveal(run_block); }
    completed_source_fuel(b,g,x,s)
}

#[verifier::spinoff_prover]
proof fn do_skip_words(p:ImageCase,q:ImageCase,i:int,c:Snapshot,w:StatementRun,v:StatementRun,stop:ISet<int>)
    requires compiled(p), compiled(q), 0<=i<p.body.len(), p.body@[i] is Do,
        q.body==p.body@[i]->Do_0, q.layout==p.layout.sites[i].blocks[0], q.code==p.code, q.x==p.x,
        foreign_parks(p,stop), avoids_pending(q.layout,q.x,q.code,c,w.ticks),
        skips(q.x,q.code,c,w.ticks,stop.union(other_parks(p.layout,i))),
        world_trace(q.x.l,c,q.code,w.ticks)==Some(w.end), w.ticks<=v.ticks<=w.ticks+1,
        v.ticks>w.ticks ==> w.end.3==q.layout.right<q.done.code.len(),
    ensures avoids_pending(p.layout,p.x,p.code,c,v.ticks), skips(p.x,p.code,c,v.ticks,stop),
{
    hide(layout_block); hide(compiled);
    let l=p.layout;
    assert(layout_block(p.body,l) && layout_block(q.body,q.layout) && q.layout.closed==Some(q.done)) by { reveal(compiled); }
    root_layout_site(p.body,l,i);
    let k=group_at(p.body,l,i);
    let site=l.sites[i];
    assert(l.left<=site.left<=q.layout.right<=q.done.code.len()==site.right<=l.right) by { reveal(layout_block); reveal(layout_site); }
    assert forall |k:nat| k<v.ticks && #[trigger] world_trace(p.x.l,c,p.code,k).is_some()
        implies !stop.contains(world_trace(p.x.l,c,p.code,k).unwrap().3) by {
        if w.ticks<=k { assert(k==w.ticks); }
    }
    assert forall |k:nat,o:SiteOrigin| k<v.ticks && #[trigger] world_trace(p.x.l,c,p.code,k).is_some()
        && #[trigger] l.pending.contains(o) implies world_trace(p.x.l,c,p.code,k).unwrap().3!=goto_entry(o) by {
        if w.ticks<=k {
            assert(k==w.ticks);
            if goto_entry(o)==q.layout.right {
                assert(block_goto(l.sites,o)) by { reveal(layout_block); }
                park_at_site(p.body,l,i,o);
            }
        }
        if site_goto(site,o) {
            only_child_pending(site,o);
            if w.ticks<=k {
                assert(block_goto(q.layout.sites,o)) by { reveal(layout_block); }
                let j=goto_site_index(q.layout.sites,o);
                park_in_image(q.body,q.layout,j,o);
            }
        } else {
            assert(other_parks(l,i).contains(goto_entry(o)));
        }
    }
}

#[verifier::spinoff_prover]
proof fn skip_child_parks(p:ImageCase,q:ImageCase,i:int,j:int,c:Snapshot,n:nat,outer:ISet<int>)
    requires q.layout==p.layout.sites[i].blocks[j], q.x==p.x && q.code==p.code, avoids_pending(q.layout,q.x,q.code,c,n),
        skips(q.x,q.code,c,n,if_arm_parks(p,i,j,outer)),
    ensures skips(p.x,p.code,c,n,if_test_parks(p.layout,i,outer)),
{
    let stop=if_test_parks(p.layout,i,outer);
    assert forall |k:nat| k<n && #[trigger] world_trace(p.x.l,c,p.code,k).is_some()
        implies !stop.contains(world_trace(p.x.l,c,p.code,k).unwrap().3) by {
        let pc=world_trace(p.x.l,c,p.code,k).unwrap().3;
        if stop.contains(pc) && !outer.contains(pc) {
            let o=choose |o:SiteOrigin| #[trigger] if_park_origin(p.layout,i,o) && pc==goto_entry(o);
            if !q.layout.pending.contains(o) {
                assert(if_arm_parks(p,i,j,outer).contains(pc));
            }
        }
    }
}

proof fn if_park_contains(l:LayoutBlock,i:int,outer:ISet<int>,o:SiteOrigin)
    requires l.pending.contains(o) || site_goto(l.sites[i],o),
    ensures if_test_parks(l,i,outer).contains(goto_entry(o)),
{
    let pc=goto_entry(o);
    assert(if_park_origin(l,i,o)) by { reveal(if_park_origin); }
    assert(exists |a:SiteOrigin| #[trigger] if_park_origin(l,i,a) && pc==goto_entry(a));
    reveal(if_test_parks);
}

#[verifier::spinoff_prover]
proof fn if_skip_projections(p:ImageCase,i:int,c:Snapshot,n:nat,outer:ISet<int>)
    requires skips(p.x,p.code,c,n,if_test_parks(p.layout,i,outer)),
    ensures avoids_pending(p.layout,p.x,p.code,c,n), skips(p.x,p.code,c,n,outer), first_park(p.layout,p.x,p.code,i,c,n),
{
    let l=p.layout;
    assert forall |k:nat,o:SiteOrigin| k<n && #[trigger] world_trace(p.x.l,c,p.code,k).is_some()
        && #[trigger] l.pending.contains(o) implies world_trace(p.x.l,c,p.code,k).unwrap().3!=goto_entry(o) by {
        if_park_contains(l,i,outer,o);
    }
    assert forall |k:nat,o:SiteOrigin| k<n && #[trigger] world_trace(p.x.l,c,p.code,k).is_some()
        && #[trigger] site_goto(l.sites[i],o) implies world_trace(p.x.l,c,p.code,k).unwrap().3!=goto_entry(o) by {
        if_park_contains(l,i,outer,o);
    }
}

#[verifier::spinoff_prover]
proof fn if_arm_exit_skips(p:ImageCase,q:ImageCase,i:int,j:int,outer:ISet<int>,c:Snapshot,d:Snapshot,m:nat,n:nat)
    requires compiled(p), compiled(q), patch_frame(p), foreign_parks(p,outer),
        0<=i<p.body.len(), p.body@[i] is If, 0<=j<=p.body@[i]->If_0.len(), q==if_arm_case(p,i,j,q.initial),
        forall |pc:int| #[trigger] if_arm_parks(p,i,j,outer).contains(pc) ==> pc<q.layout.left || q.done.code.len()<=pc,
        m<=1 && (m==1 ==> c.3==q.layout.right<q.done.code.len()), world_trace(p.x.l,c,p.code,m)==Some(d),
        n<=1 && (n==1 ==> d.3==q.done.code.len()<p.layout.runs[group_index(p.layout.runs,i)].post.code.len()),
    ensures skips(p.x,p.code,c,m,if_test_parks(p.layout,i,outer)), skips(p.x,p.code,d,n,if_test_parks(p.layout,i,outer)),
{
    hide(layout_block); hide(compiled);
    let l=p.layout;
    let stop=if_test_parks(l,i,outer);
    assert(layout_block(q.body,q.layout)) by { reveal(compiled); }
    assert(q.layout.left<=q.layout.right) by { reveal(layout_block); }
    assert(m==1 ==> !stop.contains(c.3)) by {
        if m==1 && stop.contains(c.3) {
            if !outer.contains(c.3) {
                let o=choose |o:SiteOrigin| #[trigger] if_park_origin(l,i,o) && c.3==goto_entry(o);
                if q.layout.pending.contains(o) {
                    pending_entry_pc(q.body,q.layout,o);
                } else { assert(if_arm_parks(p,i,j,outer).contains(c.3)); }
            } else { assert(if_arm_parks(p,i,j,outer).contains(c.3)); }
        }
    }
    assert forall |k:nat| k<m && #[trigger] world_trace(p.x.l,c,p.code,k).is_some()
        implies !stop.contains(world_trace(p.x.l,c,p.code,k).unwrap().3) by {
        assert(k==0 && m==1 && world_trace(p.x.l,c,p.code,0)==Some(c));
    }
    if n==1 && stop.contains(d.3) {
        let b=p.body;
        let st=b@[i];
        let site=l.sites[i];
        assert(layout_block(b,l)) by { reveal(compiled); }
        let k=group_at(b,l,i);
        root_layout_site(b,l,i);
        let r=l.runs[k];
        if_arm_at(r.pre,r.post,st->If_0@,site.blocks,site.tests,j);
        assert(l.left<=d.3<site.right<=l.right) by { reveal(layout_block); reveal(group_site); }
        assert(j<st->If_0.len() && site.tests[j].next==d.3+1);
        assert(!outer.contains(d.3));
        let o=choose |o:SiteOrigin| #[trigger] if_park_origin(l,i,o) && d.3==goto_entry(o);
        assert(l.pending.contains(o) || site_goto(site,o)) by { reveal(if_park_origin); }
        if !site_goto(site,o) {
            assert(block_goto(l.sites,o)) by { reveal(layout_block); }
            park_at_site(b,l,i,o);
        }
        if_exit_excludes_park(p,i,j,o);
    }
    assert forall |k:nat| k<n && #[trigger] world_trace(p.x.l,d,p.code,k).is_some()
        implies !stop.contains(world_trace(p.x.l,d,p.code,k).unwrap().3) by {
        assert(k==0 && n==1 && world_trace(p.x.l,d,p.code,0)==Some(d));
    }
}

#[verifier::spinoff_prover]
proof fn if_nongoto_landing(p:ImageCase,q:ImageCase,i:int,j:int,g:Scope,s:Store,c:Snapshot,h:Scope,o:Outcome,t:Store,d:Snapshot,e:Snapshot)
    requires compiled(p), compiled(q), 0<=i<p.body.len(), p.body@[i] is If, 0<=j<=p.body@[i]->If_0.len(),
        q==if_arm_case(p,i,j,q.initial), mapped(p,i,g,s,c), step_in(p.body@[i],g,p.x,s,true)==Some((h,o,t)),
        h==g, !(o is Goto), machine_result(q,o,t,d), reaches(p.x.l,p.code,c,e), e.0.len()==c.0.len(),
        o is Normal ==> bank(p.x,t,e) && e.3==p.layout.runs[group_index(p.layout.runs,i)].post.code.len(),
        !(o is Normal) ==> d==e,
    ensures if o is Normal { mapped(p,i+1,h,t,e) && preserves_registrations(s,t) && t.locals.len()==s.locals.len() }
        else { body_out(p,o,t,e) },
{
    hide(layout_block); hide(machine_result);
    if_start(p,i,g,s,c);
    let b=p.body;
    let l=p.layout;
    let st=b@[i];
    let site=l.sites[i];
    assert(layout_block(b,l)) by { reveal(compiled); }
    let k=group_at(b,l,i);
    root_layout_site(b,l,i);
    let r=l.runs[k];
    if_arm_at(r.pre,r.post,st->If_0@,site.blocks,site.tests,j);
    assert(q.done.top==r.post.top) by { reveal(if_arm_frame); }
    reveal(machine_result); reveal(body_out);
    match o {
        Outcome::Normal => {
            assert(t==store(r.post,p.x,e)) by { reveal(store); reveal(bank); reveal(heap); reveal(store_heap); }
            assert(quiet_when_no_close(p,s)) by { reveal(mapped); }
            normal_keeps_registrations(st,g,p.x,s,h,t);
            quiet_after_flat(p,i,s,t);
            join(p.x.l,p.code,p.initial,c,e);
            mapped_group_end(p,i,h,t,e);
        },
        Outcome::Raised(_) => {
            scope_input_width(q);
            group_base(p,i,k);
            let base=input(p).locals.len() as int;
            let width=input(q).locals.len() as int;
            assert(width==r.pre.top) by { reveal(if_arm_entry); }
            clipped_bank(p.x,clip(t,width),d,base);
            clip_twice(t,base,width);
        },
        Outcome::Returned(_,_) => {
            assert(l.left<=q.layout.left && q.layout.right<=l.right) by { reveal(layout_block); reveal(layout_site); }
            reveal(result_suffix);
        },
        Outcome::Broke(_) => {
            raw_group_frame(p,i);
            goto_lowering::break_ownership_bounds(r.pre,q.layout.image.unwrap().entry);
            goto_lowering::break_ownership_bounds(q.done,r.post);
            reveal(entered); reveal(prefix);
        },
        _ => {},
    }
}

#[verifier::spinoff_prover]
proof fn do_induction(p:ImageCase,i:int,g:Scope,s:Store,c:Snapshot,h:Scope,o:Outcome,t:Store,stop:ISet<int>) -> (w:StatementRun)
    requires compiled(p), patch_frame(p), covered_block(p.body), 0<=i<p.body.len(), p.body@[i] is Do, mapped(p,i,g,s,c),
        step_in(p.body@[i],g,p.x,s,true)==Some((h,o,t)), pending_parks(p.layout,p.code), foreign_parks(p,stop),
    ensures statement_execution(p,i,s,c,h,o,t,w), avoids_pending(p.layout,p.x,p.code,c,w.ticks), skips(p.x,p.code,c,w.ticks,stop),
        o is Normal ==> s.locals.len()<=t.locals.len(), o is Goto ==> s.locals.len()<=o->Goto_1.locals.len(),
    decreases p.body,0nat,0nat,
{
    hide(layout_block);
    hide(step_in);
    let q=do_group_halts(p,i,g,s,c);
    do_source_step(p.body@[i],g,p.x,s,h,o,t);
    if q.body.len()==0 {
        assert(o is Normal && t==s) by { reveal(block_run); reveal(run_block); }
        assert(quiet_when_no_close(q,s)) by { reveal(quiet_when_no_close); }
        seed(q);
        stay(p.x.l,p.code,c);
        do_nongoto_result(p,q,i,g,s,c,h,o,t,c);
        return StatementRun{end:c,ticks:0,named:None};
    }
    let fuel=selected_scope_fuel(q.body,g,q.x,s,o,t);
    assert(quiet_when_no_close(q,s)) by { reveal(quiet_when_no_close); }
    seed(q);
    frame(q);
    let (_,exit,u)=block_steps(q.body,g,q.x,s,false).unwrap();
    assert(decreases_to!(p.body => p.body@));
    assert(decreases_to!(p.body@ => p.body@[i]));
    assert(decreases_to!(p.body@[i] => q.body));
    assert(preserves_registrations(s,s)) by { reveal(preserves_registrations); reveal(prefix); }
    do_pending_words(p,q,i);
    do_foreign_words(p,q,i,stop);
    do_source_child(p.body,i);
    covered_child(p.body,i,0,q.body);
    let foreign=stop.union(other_parks(p.layout,i));
    let run=walk_trace_fuel(q,0,g,s,c,fuel,foreign);
    let w=statement_do(p,q,i,g,s,c,h,o,t,exit,u,run);
    do_skip_words(p,q,i,c,run,w,stop);
    w
}

#[verifier::spinoff_prover]
proof fn compound_finish_goto(p:ImageCase,q:ImageCase,i:int,j:int,s:Store,u:Store,c:Snapshot,h:Scope,name:Seq<char>,live:Store,t:Store,
    n:nat,post:Store,w:StatementRun) -> (out:StatementRun)
    requires compiled(p), compiled(q), 0<=i<p.body.len(),
        ({let st=p.body@[i]; if st is If { 0<=j<=st->If_0.len() && q==if_arm_case(p,i,j,q.initial) }
            else { st is While && j==0 && q==while_child(p,i,q.initial) }}),
        input(q)==u, bank(q.x,u,q.initial), s.locals.len()==u.locals.len(),
        registrations(s)==registrations(u), t==clip(live,s.locals.len() as int),
        block_run(q.body,q.layout.image.unwrap().entry.scope,q.x,u)==Some((Outcome::Goto(name,live),t)),
        walk_execution(q,q.initial,Outcome::Goto(name,live),post,w),
        world_trace(p.x.l,c,p.code,n)==Some(q.initial), c.0.len()==q.initial.0.len(), first_park(p.layout,p.x,p.code,i,c,n+w.ticks),
    ensures statement_execution(p,i,s,c,h,Outcome::Goto(name,live),t,out), out.ticks==n+w.ticks,
        s.locals.len()<=live.locals.len(),
{
    hide(compiled); hide(walk_execution); hide(entered_frames);
    let d=q.initial;
    let r=w.named.unwrap();
    assert(r.site.name==name) by { reveal(walk_execution); reveal(parked); }
    assert(r.route==q.layout.routes[r.site]) by { reveal(walk_execution); reveal(prefix_of_route); }
    reveal(walk_execution);
    let r=prepend_compound_entry(p,q,i,j,u,c,n,w.ticks,name,live,r);
    assert(parked(p,name,live,r.site,w.end)) by { reveal(parked); }
    assert(preserves_registrations(s,live)) by { reveal(preserves_registrations); }
    split(p.x.l,p.code,c,n,w.ticks);
    named_statement_run(p,i,s,c,h,name,live,t,w.end,n+w.ticks,r)
}

#[verifier::spinoff_prover]
proof fn statement_if(p:ImageCase,i:int,g:Scope,s:Store,c:Snapshot,h:Scope,o:Outcome,t:Store,stop:ISet<int>) -> (out:StatementRun)
    requires compiled(p), patch_frame(p), covered_block(p.body), 0<=i<p.body.len(), p.body@[i] is If, mapped(p,i,g,s,c),
        step_in(p.body@[i],g,p.x,s,true)==Some((h,o,t)), pending_parks(p.layout,p.code), foreign_parks(p,stop),
    ensures statement_execution(p,i,s,c,h,o,t,out), avoids_pending(p.layout,p.x,p.code,c,out.ticks), skips(p.x,p.code,c,out.ticks,stop),
        o is Normal ==> s.locals.len()<=t.locals.len(), o is Goto ==> s.locals.len()<=o->Goto_1.locals.len(),
    decreases p.body,0nat,0nat,
{
    hide(layout_block); hide(compiled); hide(mapped); hide(block_steps); hide(walk_execution); hide(step_in);
    let st=p.body@[i];
    let bs=st->If_0@;
    let (j,u)=if_source_step(st,g,p.x,s,h,o,t);
    first_true_frame(bs,g,p.x,s,j,u);
    if_start(p,i,g,s,c);
    assert(bs.skip(0) =~= bs);
    let (d,n)=run_if_tests(p,i,g,s,c,0,j,u,stop);
    join(p.x.l,p.code,p.initial,c,d);
    let q=compile_if_arm(p,i,j,d,u);
    if_source_child(st,j);
    covered_child(p.body,i,j,q.body);
    let foreign=if_arm_parks(p,i,j,stop);
    let all=if_test_parks(p.layout,i,stop);
    assert(j<p.layout.sites[i].blocks.len()) by {
        assert(layout_block(p.body,p.layout)) by { reveal(compiled); }
        let index=group_at(p.body,p.layout,i);
        let r=p.layout.runs[index];
        let site=p.layout.sites[i];
        if_arm_at(r.pre,r.post,bs,site.blocks,site.tests,j);
    }
    child_pending_words(p,i,j,q);
    if_arm_foreign(p,i,j,q,stop);
    let (e,m,suffix)=if q.body.len()==0 {
        empty_result(q);
        assert(o is Normal && t==u);
        (d,0nat,None)
    } else {
        let fuel=selected_scope_fuel(q.body,g,q.x,u,o,t);
        assert(quiet_when_no_close(q,u)) by { reveal(quiet_when_no_close); }
        seed(q);
        frame(q);
        assert(decreases_to!(p.body => p.body@));
        assert(decreases_to!(p.body@ => st));
        if j<bs.len() {
            let branches=st->If_0;
            assert(decreases_to!(st => branches));
            assert(decreases_to!(branches => bs));
            assert(decreases_to!(bs => bs[j]));
            assert(decreases_to!(bs[j] => q.body));
        } else { assert(decreases_to!(st => q.body)); }
        let run=walk_trace_fuel(q,0,g,u,d,fuel,foreign);
        let (scope,exit,post)=block_steps(q.body,g,q.x,u,false).unwrap();
        ordinary_exit(q.body,g,q.x,u,scope,exit,post);
        assert(avoids_pending(q.layout,q.x,q.code,d,run.ticks) && body_out(q,exit,post,run.end)) by { reveal(walk_execution); }
        skip_child_parks(p,q,i,j,d,run.ticks,stop);
        join_skips(p.x,p.code,c,d,n,run.ticks,all);
        if let Outcome::Broke(regs)=o {
            assert(exit==o && Store{locals:regs,..t}==Store{locals:regs,..post}) by { reveal(leave_store); reveal(clip); }
            assert(s.locals.len()<=regs.len() && preserves_registrations(u,Store{locals:regs,..t})) by { reveal(walk_execution); }
            assert(preserves_registrations(s,Store{locals:regs,..t})) by { reveal(preserves_registrations); }
        }
        if let Outcome::Goto(name,live)=o {
            assert(exit==o) by { reveal(leave_store); }
            assert(t==clip(live,s.locals.len() as int)) by { reveal(walk_execution); }
            if_skip_projections(p,i,c,n+run.ticks,stop);
            return compound_finish_goto(p,q,i,j,s,u,c,h,name,live,t,n,post,run);
        }
        let (end,k)=if exit is Normal {
            let e=normal_epilogue(q,post,run.end);
            (e,(q.done.code.len()-q.layout.right) as nat)
        } else {
            abrupt_epilogue(q,exit,post,run.end);
            (run.end,0nat)
        };
        assert(world_trace(p.x.l,d,p.code,run.ticks)==Some(run.end) && run.end.0.len()==d.0.len()) by { reveal(walk_execution); }
        assert(k==1 ==> run.end.3==q.layout.right<q.done.code.len()) by { reveal(walk_execution); reveal(body_out); }
        split(p.x.l,p.code,d,run.ticks,k);
        (end,run.ticks+k,Some((run.end,run.ticks,k)))
    };
    let (f,k)=if o is Normal { exit_if_arm(p,q,i,j,e,t) } else { (e,0nat) };
    assert(world_trace(p.x.l,e,p.code,k)==Some(f));
    if let Some((body_end,body_ticks,close_ticks))=suffix {
        if_arm_exit_skips(p,q,i,j,stop,body_end,e,close_ticks,k);
        let start_ticks=n+body_ticks;
        split(p.x.l,p.code,c,n,body_ticks);
        join_skips(p.x,p.code,c,body_end,start_ticks,close_ticks,all);
    } else {
        if_arm_exit_skips(p,q,i,j,stop,e,e,0,k);
    }
    split(p.x.l,p.code,c,n,m);
    join_skips(p.x,p.code,c,e,n+m,k,all);
    split(p.x.l,p.code,c,n+m,k);
    if_skip_projections(p,i,c,n+m+k,stop);
    if_nongoto_landing(p,q,i,j,g,s,c,h,o,t,e,f);
    StatementRun{end:f,ticks:n+m+k,named:None}
}

#[verifier::spinoff_prover]
proof fn normal_scope_registration(s:Store,post:Store,t:Store)
    requires !close_pending(s.log,s.locals.len() as int), s.locals.len()<=post.locals.len(), s.locals.len()<=usize::MAX,
        preserves_registrations(s,post), leave_store(s.locals.len() as usize,post)==Some((Outcome::Normal,t)),
    ensures registrations(t)==registrations(s), t.locals.len()==s.locals.len(), !close_pending(t.log,t.locals.len() as int),
{
    let level=s.locals.len() as usize;
    reveal(preserves_registrations); reveal(registrations); reveal(close_pending); reveal(prefix);
    if level==post.locals.len() {
        if registrations(s).len()<registrations(post).len() {
            let i=registrations(s).len() as int;
            assert(level<=registrations(post)[i]<post.locals.len());
        }
        assert(registrations(s) =~= registrations(post));
        assert(!close_pending(post.log,level as int));
        assert(post.locals.take(level as int) =~= post.locals);
        assert(t==post) by { reveal(leave_store); reveal(drain_scope); reveal(clip); reveal(store_heap); }
    } else {
        leave_jump_view(level,post);
        cut_keeps_registrations(s,post,level,t);
        if registrations(s).len()<registrations(t).len() {
            let i=registrations(s).len() as int;
            assert(level<=registrations(t)[i]<t.locals.len());
        }
        assert(registrations(s) =~= registrations(t));
    }
}

#[verifier::spinoff_prover]
proof fn while_break_has_word(p:ImageCase,q:ImageCase,i:int,o:Outcome,t:Store,d:Snapshot)
    requires compiled(p), compiled(q), 0<=i<p.body.len(), p.body@[i] is While, q==while_child(p,i,q.initial),
        o is Broke, body_out(q,o,t,d),
    ensures p.layout.runs[group_index(p.layout.runs,i)].pre.exits.len()<p.layout.sites[i].loop_finish.unwrap().words.exits.len(),
{
    let r=while_group(p,i);
    reveal(body_out); reveal(while_layout); reveal(loop_parts);
    goto_lowering::break_ownership_bounds(r.pre,q.layout.image.unwrap().entry);
    reveal(prefix);
}

#[verifier::spinoff_prover]
proof fn walk_while_child(p:ImageCase,q:ImageCase,i:int,u:Store,g:Scope,o:Outcome,t:Store,outer:ISet<int>) -> (run:StatementRun)
    requires compiled(p), compiled(q), patch_frame(p), covered_block(q.body),
        0<=i<p.body.len(), p.body@[i] is While, q==while_child(p,i,q.initial), q.body.len()>0,
        input(q)==u && g==q.layout.image.unwrap().entry.scope,
        block_run(q.body,g,q.x,u)==Some((o,t)), pending_parks(p.layout,p.code), foreign_parks(p,outer),
    ensures ({let (_,exit,post)=block_steps(q.body,g,q.x,u,false).unwrap();
        &&& block_steps(q.body,g,q.x,u,false).is_some() && !close_pending(u.log,u.locals.len() as int)
        &&& walk_execution(q,q.initial,exit,post,run) && skips(q.x,q.code,q.initial,run.ticks,if_test_parks(p.layout,i,outer))
        &&& (exit is Broke && q.break_to==p.layout.sites[i].right ==> !close_pending(run.end.1,u.locals.len() as int))
    }),
    decreases p.body,0nat,0nat,0nat,
{
    hide(layout_block); hide(compiled); hide(walk_execution); hide(block_steps);
    let r=while_group(p,i);
    let site=p.layout.sites[i];
    let st=p.body@[i];
    let d=q.initial;
    let fuel=selected_scope_fuel(q.body,g,q.x,u,o,t);
    let (_,exit,post)=block_steps(q.body,g,q.x,u,false).unwrap();
    assert(decreases_to!(p.body => p.body@));
    assert(decreases_to!(p.body@ => st));
    assert(decreases_to!(st => q.body));
    child_pending_words(p,i,0,q);
    while_child_foreign(p,q,i,outer);
    let stop=if_arm_parks(p,i,0,outer);
    let no_close=q.break_to==site.right && exit is Broke;
    let has_break=r.pre.exits.len()<site.loop_finish.unwrap().words.exits.len();
    let child=if no_close && has_break {
        while_child_without_tbc(p,q,i);
        without_tbc_image(q,stop)
    } else { q };
    assert(compiled(child) && input(child)==u && child==(ImageCase{code:child.code,..q}));
    assert(quiet_when_no_close(child,u)) by { reveal(quiet_when_no_close); }
    seed(child);
    frame(child);
    let run=walk_trace_fuel(child,0,g,u,d,fuel,stop);
    if no_close && has_break {
        assert(!close_pending(d.1,u.locals.len() as int)) by { reveal(input); reveal(store); }
        unmask_break_walk(q,child,exit->Broke_0,post,run,stop);
    } else if no_close {
        assert(body_out(q,exit,post,run.end)) by { reveal(walk_execution); }
        while_break_has_word(p,q,i,exit,post,run.end);
    }
    assert(avoids_pending(q.layout,q.x,q.code,d,run.ticks)) by { reveal(walk_execution); }
    skip_child_parks(p,q,i,0,d,run.ticks,outer);
    run
}

#[verifier::spinoff_prover]
proof fn finish_while_child(p:ImageCase,q:ImageCase,i:int,u:Store,g:Scope,o:Outcome,t:Store,outer:ISet<int>,run:StatementRun) -> (out:StatementRun)
    requires compiled(p), compiled(q), pending_parks(p.layout,p.code), foreign_parks(p,outer),
        0<=i<p.body.len(), p.body@[i] is While, q==while_child(p,i,q.initial), q.body.len()>0,
        input(q)==u && g==q.layout.image.unwrap().entry.scope && !close_pending(u.log,u.locals.len() as int),
        block_run(q.body,g,q.x,u)==Some((o,t)),
        ({let r=block_steps(q.body,g,q.x,u,false);
            r.is_some() && walk_execution(q,q.initial,r.unwrap().1,r.unwrap().2,run)
        }),
        skips(q.x,q.code,q.initial,run.ticks,if_test_parks(p.layout,i,outer)),
    ensures world_trace(p.x.l,q.initial,p.code,out.ticks)==Some(out.end), out.end.0.len()==q.initial.0.len(),
        machine_result(q,o,t,out.end), skips(p.x,p.code,q.initial,out.ticks,if_test_parks(p.layout,i,outer)),
        o is Normal ==> registrations(t)==registrations(u) && t.locals.len()==u.locals.len(),
        o is Broke ==> u.locals.len()<=o->Broke_0.len() && preserves_registrations(u,Store{locals:o->Broke_0,..t}),
        !(o is Normal || o is Raised) ==> out==run,
{
    hide(layout_block); hide(block_steps); hide(walk_execution);
    let (h,exit,post)=block_steps(q.body,g,q.x,u,false).unwrap();
    ordinary_exit(q.body,g,q.x,u,h,exit,post);
    assert(body_out(q,exit,post,run.end) && world_trace(q.x.l,q.initial,q.code,run.ticks)==Some(run.end)
        && run.end.0.len()==q.initial.0.len()) by { reveal(walk_execution); }
    if exit is Normal {
        let e=normal_epilogue(q,post,run.end);
        let k=(q.done.code.len()-q.layout.right) as nat;
        assert(k<=1 && run.end.3==q.layout.right) by { reveal(body_out); }
        let stop=if_test_parks(p.layout,i,outer);
        if k==1 {
            while_parks(p,i,outer);
            while_group(p,i);
            assert(p.layout.sites[i].left<=run.end.3<p.layout.sites[i].right);
            assert(!stop.contains(run.end.3));
        }
        assert forall |j:nat| j<k && #[trigger] world_trace(p.x.l,run.end,p.code,j).is_some()
            implies !stop.contains(world_trace(p.x.l,run.end,p.code,j).unwrap().3) by { assert(j==0); }
        join_skips(p.x,p.code,q.initial,run.end,run.ticks,k,stop);
        split(p.x.l,p.code,q.initial,run.ticks,k);
        assert(o is Normal || o is Raised) by { reveal(leave_store); }
        if o is Normal {
            assert(u.locals.len()<=post.locals.len() && preserves_registrations(u,post)) by { reveal(walk_execution); reveal(body_out); }
            masked_entry_bounds(q);
            scope_input_width(q);
            normal_scope_registration(u,post,t);
        }
        StatementRun{end:e,ticks:run.ticks+k,named:None}
    } else {
        abrupt_epilogue(q,exit,post,run.end);
        if let Outcome::Broke(regs)=o {
            assert(exit==o && Store{locals:regs,..t}==Store{locals:regs,..post}) by { reveal(clip); }
            reveal(walk_execution);
        }
        run
    }
}

proof fn while_ordinary_run(p:ImageCase,i:int,g:Scope,s:Store,c:Snapshot,o:Outcome,t:Store,d:Snapshot,n:nat,outer:ISet<int>) -> (w:StatementRun)
    requires world_trace(p.x.l,c,p.code,n)==Some(d), d.0.len()==c.0.len(), skips(p.x,p.code,c,n,if_test_parks(p.layout,i,outer)),
        !(o is Goto || o is Broke),
        if o is Normal { mapped(p,i+1,g,t,d) && preserves_registrations(s,t) && t.locals.len()==s.locals.len() }
        else { body_out(p,o,t,d) },
    ensures statement_execution(p,i,s,c,g,o,t,w), avoids_pending(p.layout,p.x,p.code,c,n), skips(p.x,p.code,c,n,outer),
        w.ticks==n, o is Normal ==> t.locals.len()==s.locals.len(),
{
    if_skip_projections(p,i,c,n,outer);
    StatementRun{end:d,ticks:n,named:None}
}

#[verifier::spinoff_prover]
proof fn extend_while_turn(p:ImageCase,i:int,g:Scope,s:Store,c:Snapshot,u:Store,d:Snapshot,o:Outcome,t:Store,
    n:nat,tail:StatementRun,outer:ISet<int>) -> (w:StatementRun)
    requires world_trace(p.x.l,c,p.code,n)==Some(d), d.0.len()==c.0.len(),
        s.locals.len()==u.locals.len() && registrations(s)==registrations(u),
        statement_execution(p,i,u,d,g,o,t,tail), !(o is Broke),
        skips(p.x,p.code,c,n,if_test_parks(p.layout,i,outer)), skips(p.x,p.code,d,tail.ticks,if_test_parks(p.layout,i,outer)),
    ensures statement_execution(p,i,s,c,g,o,t,w), skips(p.x,p.code,c,w.ticks,if_test_parks(p.layout,i,outer)), w.ticks==n+tail.ticks,
{
    let m=tail.ticks;
    split(p.x.l,p.code,c,n,m);
    join_skips(p.x,p.code,c,d,n,m,if_test_parks(p.layout,i,outer));
    if_skip_projections(p,i,c,n+m,outer);
    if let Outcome::Goto(name,live)=o {
        let r=tail.named.unwrap();
        let rows=shift_entered_frames(p,r.route,c,d,n,m,name,live,r.frames);
        assert(preserves_registrations(s,live)) by { reveal(preserves_registrations); }
        named_statement_run(p,i,s,c,g,name,live,t,tail.end,n+m,NamedRun{frames:rows,..r})
    } else {
        if o is Normal { assert(preserves_registrations(s,t)) by { reveal(preserves_registrations); } }
        StatementRun{end:tail.end,ticks:n+m,named:None}
    }
}

#[verifier::spinoff_prover]
proof fn finish_while_turn(p:ImageCase,q:ImageCase,i:int,g:Scope,s:Store,c:Snapshot,u:Store,e:Snapshot,k:nat,ex:Outcome,tu:Store,
    o:Outcome,t:Store,outer:ISet<int>) -> (out:StatementRun)
    requires compiled(p), compiled(q), patch_frame(p), pending_parks(p.layout,p.code), foreign_parks(p,outer),
        0<=i<p.body.len(), p.body@[i] is While, q==while_child(p,i,q.initial), mapped(p,i,g,s,c),
        input(q)==u && s.locals.len()==u.locals.len() && registrations(s)==registrations(u), !close_pending(s.log,s.locals.len() as int),
        world_trace(p.x.l,c,p.code,k)==Some(e) && e.0.len()==c.0.len(), skips(p.x,p.code,c,k,if_test_parks(p.layout,i,outer)),
        machine_result(q,ex,tu,e), !(ex is Normal || ex is Goto), while_leave(s,Some((ex,tu)))==Some((o,t)),
        ({if let Outcome::Broke(regs)=ex {
            &&& u.locals.len()<=regs.len() && preserves_registrations(u,Store{locals:regs,..tu})
            &&& (q.break_to==p.layout.sites[i].right ==> !close_pending(e.1,u.locals.len() as int))
        } else { true }}),
    ensures statement_execution(p,i,s,c,g,o,t,out), skips(p.x,p.code,c,out.ticks,if_test_parks(p.layout,i,outer)),
        o is Normal ==> t.locals.len()==s.locals.len(), !(o is Goto),
{
    let all=if_test_parks(p.layout,i,outer);
    if let Outcome::Broke(regs)=ex {
        let live=Store{locals:regs,..tu};
        assert(bank(p.x,live,e) && q.break_to==e.3) by { reveal(machine_result); reveal(body_out); reveal(bank); reveal(store_heap); }
        assert(preserves_registrations(s,live)) by { reveal(preserves_registrations); }
        assert(leave_store(s.locals.len() as usize,live)==Some((o,t))) by { reveal(while_leave); }
        assert(q.break_to==p.layout.sites[i].right ==> !close_pending(live.log,s.locals.len() as int)) by {
            reveal(machine_result); reveal(body_out); reveal(bank); reveal(heap); reveal(store_heap);
        }
        assert(reaches(p.x.l,p.code,c,e));
        let (last,close)=while_exit_landing(p,i,g,s,c,e,live,outer,o,t);
        split(p.x.l,p.code,c,k,close);
        join_skips(p.x,p.code,c,e,k,close,all);
        while_ordinary_run(p,i,g,s,c,o,t,last,k+close,outer)
    } else {
        assert(o==ex && t==tu) by { reveal(while_leave); }
        assert(o is Raised || o is Returned) by { reveal(machine_result); reveal(body_out); }
        while_abrupt_landing(p,q,i,o,t,e);
        while_ordinary_run(p,i,g,s,c,o,t,e,k,outer)
    }
}

#[verifier::spinoff_prover]
proof fn finish_while_false(p:ImageCase,i:int,g:Scope,s:Store,c:Snapshot,u:Store,d:Snapshot,m:nat,o:Outcome,t:Store,outer:ISet<int>) -> (out:StatementRun)
    requires compiled(p), patch_frame(p), pending_parks(p.layout,p.code), foreign_parks(p,outer),
        0<=i<p.body.len(), p.body@[i] is While, mapped(p,i,g,s,c),
        world_trace(p.x.l,c,p.code,m)==Some(d), d.0.len()==c.0.len(), skips(p.x,p.code,c,m,if_test_parks(p.layout,i,outer)),
        d.3==p.layout.sites[i].loop_finish.unwrap().words.code.len(), bank(p.x,u,d),
        s.locals.len()==u.locals.len() && registrations(s)==registrations(u), !close_pending(s.log,s.locals.len() as int),
        while_leave(s,Some((Outcome::Normal,u)))==Some((o,t)),
    ensures statement_execution(p,i,s,c,g,o,t,out), skips(p.x,p.code,c,out.ticks,if_test_parks(p.layout,i,outer)),
        o is Normal ==> t.locals.len()==s.locals.len(), !(o is Goto),
{
    assert(leave_store(s.locals.len() as usize,u)==Some((o,t))) by { reveal(while_leave); }
    assert(!close_pending(u.log,s.locals.len() as int)) by { reveal(close_pending); reveal(registrations); }
    assert(preserves_registrations(s,u)) by { reveal(preserves_registrations); reveal(prefix); }
    assert(reaches(p.x.l,p.code,c,d));
    let (e,k)=while_exit_landing(p,i,g,s,c,d,u,outer,o,t);
    split(p.x.l,p.code,c,m,k);
    join_skips(p.x,p.code,c,d,m,k,if_test_parks(p.layout,i,outer));
    while_ordinary_run(p,i,g,s,c,o,t,e,m+k,outer)
}

#[verifier::spinoff_prover]
proof fn finish_while_named(p:ImageCase,q:ImageCase,i:int,g:Scope,s:Store,c:Snapshot,u:Store,m:nat,name:Seq<char>,live:Store,tu:Store,
    o:Outcome,t:Store,outer:ISet<int>,run:StatementRun) -> (out:StatementRun)
    requires compiled(p), compiled(q), 0<=i<p.body.len(), p.body@[i] is While, q==while_child(p,i,q.initial), q.body.len()>0,
        input(q)==u && q.layout.image.unwrap().entry.scope==g && bank(q.x,u,q.initial),
        s.locals.len()==u.locals.len() && registrations(s)==registrations(u), !close_pending(u.log,u.locals.len() as int),
        world_trace(p.x.l,c,p.code,m)==Some(q.initial), c.0.len()==q.initial.0.len(),
        skips(p.x,p.code,c,m,if_test_parks(p.layout,i,outer)), skips(p.x,p.code,q.initial,run.ticks,if_test_parks(p.layout,i,outer)),
        block_run(q.body,g,q.x,u)==Some((Outcome::Goto(name,live),tu)),
        ({let step=block_steps(q.body,g,q.x,u,false); step.is_some() && walk_execution(q,q.initial,step.unwrap().1,step.unwrap().2,run)}),
        while_leave(s,Some((Outcome::Goto(name,live),tu)))==Some((o,t)),
    ensures statement_execution(p,i,s,c,g,o,t,out), skips(p.x,p.code,c,out.ticks,if_test_parks(p.layout,i,outer)),
        o==Outcome::Goto(name,live), s.locals.len()<=live.locals.len(),
{
    hide(block_steps); hide(walk_execution);
    let d=q.initial;
    let (h,sub,store)=block_steps(q.body,g,q.x,u,false).unwrap();
    assert(o==Outcome::Goto(name,live) && t==tu) by { reveal(while_leave); }
    ordinary_exit(q.body,g,q.x,u,h,sub,store);
    assert(sub==o && s.locals.len()<=live.locals.len() && t==clip(live,s.locals.len() as int)) by { reveal(walk_execution); }
    join_skips(p.x,p.code,c,d,m,run.ticks,if_test_parks(p.layout,i,outer));
    if_skip_projections(p,i,c,m+run.ticks,outer);
    compound_finish_goto(p,q,i,0,s,u,c,g,name,live,t,m,store,run)
}

#[verifier::spinoff_prover]
proof fn while_ordinary_body(p:ImageCase,q:ImageCase,i:int,g:Scope,u:Store,ex:Outcome,t:Store,outer:ISet<int>) -> (out:StatementRun)
    requires compiled(p), compiled(q), patch_frame(p), covered_block(q.body),
        0<=i<p.body.len(), p.body@[i] is While, q==while_child(p,i,q.initial), input(q)==u, q.layout.image.unwrap().entry.scope==g,
        pending_parks(p.layout,p.code), foreign_parks(p,outer), block_run(q.body,g,q.x,u)==Some((ex,t)), !(ex is Goto),
    ensures world_trace(q.x.l,q.initial,q.code,out.ticks)==Some(out.end), out.end.0.len()==q.initial.0.len(),
        machine_result(q,ex,t,out.end), skips(q.x,q.code,q.initial,out.ticks,if_test_parks(p.layout,i,outer)),
        ex is Normal ==> registrations(t)==registrations(u) && t.locals.len()==u.locals.len(),
        ex is Broke ==> u.locals.len()<=ex->Broke_0.len() && preserves_registrations(u,Store{locals:ex->Broke_0,..t}),
        ex is Broke && q.break_to==p.layout.sites[i].right ==> !close_pending(out.end.1,u.locals.len() as int),
    decreases p.body,0nat,0nat,1nat,
{
    if q.body.len()==0 {
        empty_result(q);
        StatementRun{end:q.initial,ticks:0,named:None}
    } else {
        let run=walk_while_child(p,q,i,u,g,ex,t,outer);
        let body=finish_while_child(p,q,i,u,g,ex,t,outer,run);
        if ex is Broke {
            assert(block_steps(q.body,g,q.x,u,false).unwrap().1==ex) by {
                let (h,o,post)=block_steps(q.body,g,q.x,u,false).unwrap();
                ordinary_exit(q.body,g,q.x,u,h,o,post);
                reveal(leave_store);
            }
        }
        body
    }
}

#[verifier::spinoff_prover]
proof fn statement_while(p:ImageCase,i:int,g:Scope,s:Store,c:Snapshot,resolve:bool,n:nat,exit:Outcome,post:Store,o:Outcome,t:Store,
    outer:ISet<int>) -> (out:StatementRun)
    requires compiled(p), patch_frame(p), covered_block(p.body), mapped(p,i,g,s,c),
        0<=i<p.body.len(), p.body@[i] is While, pending_parks(p.layout,p.code), foreign_parks(p,outer),
        !close_pending(s.log,s.locals.len() as int),
        whirl(p.body@[i]->While_0,g,rounds_in(p.body@[i]->While_1,g,p.x,resolve),n,p.x,s)==Some((exit,post)),
        while_leave(s,Some((exit,post)))==Some((o,t)),
    ensures statement_execution(p,i,s,c,g,o,t,out), skips(p.x,p.code,c,out.ticks,if_test_parks(p.layout,i,outer)),
        o is Normal ==> t.locals.len()==s.locals.len(), o is Goto ==> s.locals.len()<=o->Goto_1.locals.len(),
    decreases p.body,0nat,n,0nat,
{
    hide(layout_block); hide(compiled); hide(block_steps); hide(whirl); hide(walk_execution); hide(while_leave);
    assert(!(o is Broke)) by { reveal(while_leave); reveal(leave_store); }
    let st=p.body@[i];
    let test=st->While_0;
    let b=st->While_1;
    let all=if_test_parks(p.layout,i,outer);
    while_start(p,i,g,s,c);
    while_head_source(test,b,g,p.x,s,resolve,n,exit,post);
    let (v,u)=meaning(test,g)(p.x,s).unwrap();
    let (d,m)=run_while_test(p,i,g,s,c,v,u,outer);
    assert(reaches(p.x.l,p.code,c,d));
    if !live(v) { return finish_while_false(p,i,g,s,c,u,d,m,o,t,outer); }
    join(p.x.l,p.code,p.initial,c,d);
    let q=compile_while_child(p,i,d,u);
    while_source_child(st);
    covered_child(p.body,i,0,q.body);
    let (ex,tu)=block_run(q.body,g,q.x,u).unwrap();
    if let Outcome::Goto(name,live)=ex {
        assert(q.body.len()>0) by { if q.body.len()==0 { empty_result(q); } }
        let run=walk_while_child(p,q,i,u,g,ex,tu,outer);
        return finish_while_named(p,q,i,g,s,c,u,m,name,live,tu,o,t,outer,run);
    }
    let body=while_ordinary_body(p,q,i,g,u,ex,tu,outer);
    let e=body.end;
    let k=m+body.ticks;
    split(p.x.l,p.code,c,m,body.ticks);
    join_skips(p.x,p.code,c,d,m,body.ticks,all);
    if ex is Normal {
        let again=while_backedge(p,i,q,e,tu,outer);
        split(p.x.l,p.code,c,k,1);
        join_skips(p.x,p.code,c,e,k,1,all);
        assert(reaches(p.x.l,p.code,c,again));
        while_again_mapped(p,i,g,s,c,tu,again);
        assert(!close_pending(tu.log,tu.locals.len() as int) && while_leave(tu,Some((exit,post)))==Some((o,t))) by {
            reveal(while_leave); reveal(close_pending); reveal(registrations);
        }
        let w=statement_while(p,i,g,tu,again,resolve,(n-1) as nat,exit,post,o,t,outer);
        return extend_while_turn(p,i,g,s,c,tu,again,o,t,k+1,w,outer);
    }
    finish_while_turn(p,q,i,g,s,c,u,e,k,ex,tu,o,t,outer)
}

closed spec fn source_walk(p:ImageCase,i:int,g:Scope,s:Store,n:nat) -> Step {
    label_walk(p.body,p.layout.image.unwrap().entry.scope,input(p).locals.len() as int,false,i,g,p.x,s,n)
}

closed spec fn walk_finished(p:ImageCase,i:int,g:Scope,s:Store,c:Snapshot,n:nat,stop:ISet<int>,w:StatementRun) -> bool {
    let (_,o,t)=source_walk(p,i,g,s,n).unwrap();
    walk_execution(p,c,o,t,w) && skips(p.x,p.code,c,w.ticks,stop)
}

#[verifier::spinoff_prover]
proof fn walk_normal_head(p:ImageCase,i:int,g:Scope,s:Store,c:Snapshot,n:nat,stop:ISet<int>,h:Scope,t:Store,head:StatementRun)
    -> (w:StatementRun)
    requires compiled(p), patch_frame(p), covered_block(p.body), mapped(p,i,g,s,c), pending_parks(p.layout,p.code), foreign_parks(p,stop),
        input(p).locals.len()<=s.locals.len()<=t.locals.len(), preserves_registrations(input(p),s),
        source_walk(p,i,g,s,n).is_some(), 0<=i<p.body.len(),
        step_in(p.body@[i],g,p.x,s,true)==Some((h,Outcome::Normal,t)),
        statement_execution(p,i,s,c,h,Outcome::Normal,t,head), avoids_pending(p.layout,p.x,p.code,c,head.ticks),
        skips(p.x,p.code,c,head.ticks,stop),
    ensures walk_finished(p,i,g,s,c,n,stop,w),
    decreases p.body,2nat,n,0nat,
{
    hide(step_in); hide(label_walk); hide(mapped); hide(walk_execution);
    let a=p.layout.image.unwrap().entry;
    let base=input(p).locals.len() as int;
    walk_first(p.body,a.scope,base,false,i,g,p.x,s,n);
    walk_next(p.body,a.scope,base,false,i,g,p.x,s,n,h,t);
    ordinary_edge(p,i,s,c,h,Outcome::Normal,t,head);
    assert(preserves_registrations(s,t) && head.end.0.len()==c.0.len()
        && world_trace(p.x.l,c,p.code,head.ticks)==Some(head.end)) by { reveal(statement_execution); }
    registration_transitive(input(p),s,t);
    let rest=(n-1) as nat;
    let next=walk_trace_fuel(p,i+1,h,t,head.end,rest,stop);
    let (_,exit,v)=source_walk(p,i+1,h,t,rest).unwrap();
    assert(walk_execution(p,head.end,exit,v,next) && skips(p.x,p.code,head.end,next.ticks,stop)) by { reveal(walk_finished); }
    join_skips(p.x,p.code,c,head.end,head.ticks,next.ticks,stop);
    prepend_walk(p,c,head.end,head.ticks,exit,v,next)
}

// Compose the exact replay segment with the selected park before recursing.
#[verifier::spinoff_prover]
proof fn jump_prefix(p:ImageCase,i:int,g:Scope,s:Store,c:Snapshot,h:Scope,name:Seq<char>,live:Store,t:Store,head:StatementRun,stop:ISet<int>)
    -> (prefix:(Snapshot,nat))
    requires compiled(p), mapped(p,i,g,s,c), 0<=i<p.body.len(), foreign_parks(p,stop),
        input(p).locals.len()<=s.locals.len()<=live.locals.len(), preserves_registrations(input(p),s),
        statement_execution(p,i,s,c,h,Outcome::Goto(name,live),t,head),
        avoids_pending(p.layout,p.x,p.code,c,head.ticks), skips(p.x,p.code,c,head.ticks,stop),
    ensures ({
        let base=input(p).locals.len() as int;
        let (d,n)=prefix;
        &&& world_trace(p.x.l,c,p.code,n)==Some(d) && d.0.len()==c.0.len()
        &&& avoids_pending(p.layout,p.x,p.code,c,n) && skips(p.x,p.code,c,n,stop)
        &&& match label_index(p.body@,name) {
            None => prefix==(head.end,head.ticks) && walk_execution(p,c,Outcome::Goto(name,live),t,head),
            Some(j) => {
                let k=label_frontier(p.body@,j,false);
                let a=p.layout.image.unwrap().entry;
                let level=base+goto_lowering::declared_slots(p.body@,k);
                match leave_jump(level,live) {
                    Some((Outcome::Normal,u)) => base<=u.locals.len() && preserves_registrations(input(p),u)
                        && mapped(p,j+1,lexical_prefix(p.body@,k,a.scope,base),u,d),
                    Some((exit,u)) => body_out(p,exit,u,d),
                    None => true,
                }
            },
        }
    }),
{
    hide(layout_block); hide(walk_execution); hide(statement_execution); hide(mapped);
    let o=Outcome::Goto(name,live);
    let r=park(p,i,s,c,h,name,live,t,head);
    child_frames(p,i,s,c,h,name,live,t,head);
    assert(bank(p.x,live,head.end)) by { reveal(parked); }
    let (cells,entries)=child_cells(p,r.route,name,live,c,head.end,head.ticks,r.frames);
    let result=replay(p,i,g,s,c,h,name,live,t,head,r.site,r.route,r.frames,cells,entries,stop);
    assert(preserves_registrations(s,live) && t==clip(live,s.locals.len() as int)) by { reveal(statement_execution); }
    registration_transitive(input(p),s,live);
    let (d,_,m)=result;
    join_pending_prefix(p.layout,p.x,p.code,c,head.end,d,head.ticks,m);
    join_skips(p.x,p.code,c,head.end,head.ticks,m,stop);
    if let Some(j)=label_index(p.body@,name) {
        let k=label_frontier(p.body@,j,false);
        let level=input(p).locals.len() as int+goto_lowering::declared_slots(p.body@,k);
        if let Some((Outcome::Normal,u))=leave_jump(level,live) { cut_keeps_registrations(input(p),live,r.site.level,u); }
        (d,head.ticks+m)
    } else {
        assert(layout_block(p.body,p.layout)) by { reveal(compiled); }
        outward_origin(p.body,p.layout,i,r.site);
        clip_twice(live,input(p).locals.len() as int,s.locals.len() as int);
        assert(walk_execution(p,c,o,t,head)) by { reveal(walk_execution); reveal(statement_execution); }
        (head.end,head.ticks)
    }
}

#[verifier::spinoff_prover]
proof fn walk_goto_head(p:ImageCase,i:int,g:Scope,s:Store,c:Snapshot,n:nat,stop:ISet<int>,h:Scope,name:Seq<char>,live:Store,t:Store,head:StatementRun)
    -> (w:StatementRun)
    requires compiled(p), patch_frame(p), covered_block(p.body), mapped(p,i,g,s,c), pending_parks(p.layout,p.code), foreign_parks(p,stop),
        input(p).locals.len()<=s.locals.len()<=live.locals.len(), preserves_registrations(input(p),s),
        source_walk(p,i,g,s,n).is_some(), 0<=i<p.body.len(),
        step_in(p.body@[i],g,p.x,s,true)==Some((h,Outcome::Goto(name,live),t)),
        statement_execution(p,i,s,c,h,Outcome::Goto(name,live),t,head), avoids_pending(p.layout,p.x,p.code,c,head.ticks),
        skips(p.x,p.code,c,head.ticks,stop),
    ensures walk_finished(p,i,g,s,c,n,stop,w),
    decreases p.body,2nat,n,0nat,
{
    hide(layout_block); hide(step_in); hide(label_walk); hide(mapped); hide(walk_execution);
    let b=p.body;
    let a=p.layout.image.unwrap().entry;
    let base=input(p).locals.len() as int;
    let o=Outcome::Goto(name,live);
    walk_first(b,a.scope,base,false,i,g,p.x,s,n);
    let (after,ticks)=jump_prefix(p,i,g,s,c,h,name,live,t,head,stop);
    if let Some(j)=label_index(b@,name) {
        walk_jump(b,a.scope,base,false,i,g,p.x,s,n,h,name,live,t,j);
        let k=label_frontier(b@,j,false);
        let target=lexical_prefix(b@,k,a.scope,base);
        let (exit,u)=leave_jump(base+goto_lowering::declared_slots(b@,k),live).unwrap();
        if exit is Normal {
            let rest=(n-1) as nat;
            let next=walk_trace_fuel(p,j+1,target,u,after,rest,stop);
            let (_,last,v)=source_walk(p,j+1,target,u,rest).unwrap();
            assert(walk_execution(p,after,last,v,next) && skips(p.x,p.code,after,next.ticks,stop)) by { reveal(walk_finished); }
            join_skips(p.x,p.code,c,after,ticks,next.ticks,stop);
            prepend_walk(p,c,after,ticks,last,v,next)
        } else {
            let w=StatementRun{end:after,ticks,named:None};
            assert(walk_execution(p,c,exit,u,w)) by { reveal(walk_execution); }
            w
        }
    } else {
        walk_stops(b,a.scope,base,false,i,g,p.x,s,n,h,o,t);
        head
    }
}

#[verifier::spinoff_prover]
proof fn walk_trace_fuel(p:ImageCase,i:int,g:Scope,s:Store,c:Snapshot,n:nat,stop:ISet<int>) -> (w:StatementRun)
    requires compiled(p), patch_frame(p), covered_block(p.body), mapped(p,i,g,s,c), pending_parks(p.layout,p.code), foreign_parks(p,stop),
        input(p).locals.len()<=s.locals.len(), preserves_registrations(input(p),s),
        source_walk(p,i,g,s,n).is_some(),
    ensures walk_finished(p,i,g,s,c,n,stop,w),
    decreases p.body,2nat,n,1nat,
{
    hide(layout_block); hide(step_in); hide(label_walk); hide(walk_execution);
    let b=p.body;
    let a=p.layout.image.unwrap().entry;
    let base=input(p).locals.len() as int;
    let rest=(n-1) as nat;
    if i==b.len() {
        walk_end(b,a.scope,base,false,g,p.x,s,n);
        assert(body_out(p,Outcome::Normal,s,c)) by { reveal(mapped); reveal(body_out); }
        assert(world_trace(p.x.l,c,p.code,0)==Some(c));
        let w=StatementRun{end:c,ticks:0,named:None};
        assert(walk_execution(p,c,Outcome::Normal,s,w)) by { reveal(walk_execution); }
        return w;
    }
    walk_first(b,a.scope,base,false,i,g,p.x,s,n);
    if b@[i] is Label {
        label_edge(p,i,g,s,c);
        source_label(b,a.scope,base,false,i,g,p.x,s,n);
        return walk_trace_fuel(p,i+1,g,s,c,rest,stop);
    }
    let (h,o,t)=step_in(b@[i],g,p.x,s,true).unwrap();
    let head=statement_witness(p,i,g,s,c,h,o,t,stop);
    match o {
        Outcome::Normal => walk_normal_head(p,i,g,s,c,n,stop,h,t,head),
        Outcome::Goto(name,live) => walk_goto_head(p,i,g,s,c,n,stop,h,name,live,t,head),
        _ => {
            walk_stops(b,a.scope,base,false,i,g,p.x,s,n,h,o,t);
            ordinary_edge(p,i,s,c,h,o,t,head);
            if let Outcome::Broke(regs)=o {
                assert(s.locals.len()<=regs.len() && preserves_registrations(s,Store{locals:regs,..t})) by { reveal(statement_execution); }
                registration_transitive(input(p),s,Store{locals:regs,..t});
            }
            assert(walk_execution(p,c,o,t,head)) by { reveal(walk_execution); reveal(statement_execution); }
            head
        },
    }
}

#[verifier::spinoff_prover]
proof fn empty_result(p:ImageCase)
    requires compiled(p), p.body.len()==0,
    ensures block_run(p.body,p.layout.image.unwrap().entry.scope,p.x,input(p))==Some((Outcome::Normal,input(p))),
        reaches(p.x.l,p.code,p.initial,p.initial), machine_result(p,Outcome::Normal,input(p),p.initial),
{
    seed(p);
    reveal(block_run);
    reveal_with_fuel(run_block,1);
    stay(p.x.l,p.code,p.initial);
}

// A successful production scope, including a park for an unresolved outer goto.
#[verifier::spinoff_prover]
proof fn covered_labels_refine_source(p:ImageCase) -> (end:Snapshot)
    requires strict_compiled(p), covered_block(p.body), block_run(p.body,p.layout.image.unwrap().entry.scope,p.x,input(p)).is_some(),
    ensures reaches(p.x.l,p.code,p.initial,end), ({
        let (o,s)=block_run(p.body,p.layout.image.unwrap().entry.scope,p.x,input(p)).unwrap();
        machine_result(p,o,s,end)
    }),
{
    hide(halts);
    hide(mapped);
    hide(body_out);
    hide(layout_block);
    hide(leave_store);
    hide(run_block);
    hide(label_walk);
    mask_accepts_root(p);
    root_pending_parks(p);
    let a=p.layout.image.unwrap().entry;
    let s=input(p);
    if p.body.len()==0 {
        empty_result(p);
        return p.initial;
    }
    let (result,u)=block_run(p.body,a.scope,p.x,s).unwrap();
    let n=selected_scope_fuel(p.body,a.scope,p.x,s,result,u);
    assert(quiet_when_no_close(p,s)) by { reveal(quiet_when_no_close); }
    seed(p);
    frame(p);
    assert(preserves_registrations(s,s)) by { reveal(preserves_registrations); reveal(prefix); }
    let w=walk_trace_fuel(p,0,a.scope,s,p.initial,n,ISet::empty());
    let d=w.end;
    let (h,o,t)=block_steps(p.body,a.scope,p.x,s,false).unwrap();
    ordinary_exit(p.body,a.scope,p.x,s,h,o,t);
    let end=epilogue(p,o,t,d);
    join(p.x.l,p.code,p.initial,d,end);
    end
}

} // verus!
