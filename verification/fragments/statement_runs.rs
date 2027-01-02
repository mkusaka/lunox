//! Run certificates for the physical entries of an emitted statement list.
use super::*;

verus! {
pub(crate) struct RunGroup {
    pub from:int,
    pub to:int,
    pub pre:Gen,
    pub post:Gen,
}

// A fused LOADNIL has one physical edge. The source interval includes
// every statement it implements, rather than inventing intermediate PCs.
pub(in super::super) closed spec fn span(ss:Seq<Stmt>,lo:int,hi:int,g:Scope) -> Steps {
    |x:Ctx,s:Store| stmt_run(ss.subrange(lo,hi),g,x,s)
}

pub(super) proof fn span_one(ss:Seq<Stmt>,i:int,g:Scope)
    requires 0<=i<ss.len(),
    ensures span(ss,i,i+1,g)==one(ss[i],g),
{
    assert(ss.subrange(i,i+1) =~= seq![ss[i]]);
    assert forall |x:Ctx,s:Store| #[trigger] span(ss,i,i+1,g)(x,s)==one(ss[i],g)(x,s) by {
        singleton_run(ss[i],g,x,s);
    }
}

pub(super) proof fn span_more(ss:Seq<Stmt>,lo:int,i:int,g:Scope)
    requires 0<=lo<i<ss.len(),
    ensures span(ss,lo,i+1,g)==chain(span(ss,lo,i,g),|h:Scope| one(ss[i],h)),
{
    let p=ss.subrange(lo,i);
    let q=ss.subrange(lo,i+1);
    assert(q.drop_last() =~= p && q.last()==ss[i]);
    assert forall |x:Ctx,s:Store| #[trigger] span(ss,lo,i+1,g)(x,s)
        ==chain(span(ss,lo,i,g),|h:Scope| one(ss[i],h))(x,s) by {}
}

pub(super) open spec fn group_site(r:RunGroup,p:LayoutSite) -> bool {
    p.left==r.pre.code.len() && p.right==r.post.code.len()
        && (p.jump_words.is_some() ==> p.jump_words==Some((r.pre,r.post)) && p.right==p.left+2)
}

pub(crate) open spec fn group_child(st:Stmt,r:RunGroup,p:LayoutSite) -> bool {
    &&& (st is Do ==> p.blocks.len()==1 && p.blocks[0].image.is_some() && !p.blocks[0].image.unwrap().repeat
        && p.blocks[0].image.unwrap().entry==r.pre && p.blocks[0].closed==Some(r.post))
    &&& (st is Label ==> r.pre==r.post)
    &&& (pool_consumers::literal_return(st) ==> r.to==r.from+1
        && pool_consumers::literal_site(r.pre.code.len() as int,r.post,st->Return_0@[0]))
}

closed spec fn grouped_width(ss:Seq<Stmt>,r:RunGroup) -> bool {
    r.to>r.from+1 ==> r.post.code.len()==r.pre.code.len()+1
        && (forall |j:int| r.from<=j<r.to ==> ({ let st=#[trigger] ss[j]; st is Local || st is Assign }))
}

pub(crate) closed spec fn grouped_runs(ss:Seq<Stmt>,sites:Seq<LayoutSite>,groups:Seq<RunGroup>,a:Gen,b:Gen) -> bool {
    &&& sites.len()<=ss.len()
    &&& if groups.len()==0 { sites.len()==0 && a==b } else {
        &&& groups[0].from==0 && groups[0].pre==a
        &&& groups.last().to==sites.len() && groups.last().post==b
    }
    &&& forall |k:int| 0<=k<groups.len() ==> ({
        let r=#[trigger] groups[k];
        &&& 0<=r.from<r.to<=sites.len() && entered(r.pre,r.post) && grouped_width(ss,r)
        &&& prefix(r.post.code,b.code)
        &&& steps(r.pre,r.post,span(ss,r.from,r.to,r.pre.scope))
        &&& k>0 ==> (groups[k-1].to==r.from && groups[k-1].post==r.pre)
    })
    &&& forall |k:int,j:int| 0<=k<j<groups.len() ==>
        (#[trigger] groups[k]).post.code.len()<=(#[trigger] groups[j]).pre.code.len()
    &&& forall |k:int,j:int| 0<=k<groups.len() && groups[k].from<=j<groups[k].to ==>
        group_site(#[trigger] groups[k],#[trigger] sites[j]) && group_child(ss[j],groups[k],sites[j])
}

pub(crate) open spec fn layout_image(layout:LayoutBlock,a:Gen) -> Gen {
    if layout.runs.len()==0 {a} else {layout.runs.last().post}
}

pub(super) proof fn group_image(ss:Seq<Stmt>,sites:Seq<LayoutSite>,groups:Seq<RunGroup>,a:Gen,b:Gen)
    requires grouped_runs(ss,sites,groups,a,b),
    ensures groups.len()==0 <==> sites.len()==0,
        if groups.len()==0 {a==b} else {groups.last().post==b && 0<=groups.last().from<groups.last().to==sites.len()},
{}

proof fn group_constants_chain(groups:Seq<RunGroup>,j:int,k:int)
    requires 0<=j<=k<groups.len(),
        forall |i:int| 0<i<groups.len() ==> prefix(groups[i-1].post.constants,(#[trigger] groups[i]).post.constants),
    ensures prefix(groups[j].post.constants,groups[k].post.constants),
    decreases k-j,
{
    reveal(prefix);
    if j<k {
        group_constants_chain(groups,j,k-1);
        assert forall |i:int| 0<=i<groups[j].post.constants.len() implies
            #[trigger] groups[k].post.constants[i]==groups[j].post.constants[i] by {
            assert(groups[k].post.constants[i]==groups[k-1].post.constants[i]);
        }
    }
}

pub(crate) proof fn group_pool_prefix(ss:Seq<Stmt>,sites:Seq<LayoutSite>,groups:Seq<RunGroup>,a:Gen,b:Gen,j:int)
    requires grouped_runs(ss,sites,groups,a,b), 0<=j<groups.len(),
    ensures prefix(groups[j].post.code,b.code), prefix(groups[j].post.constants,b.constants),
{
    assert forall |i:int| 0<i<groups.len() implies prefix(groups[i-1].post.constants,(#[trigger] groups[i]).post.constants) by {
        reveal(entered);
        assert(groups[i-1].post==groups[i].pre);
    }
    assert(groups.last()==groups[groups.len()-1]);
    group_constants_chain(groups,j,groups.len()-1);
}

pub(super) proof fn no_groups(ss:Seq<Stmt>,a:Gen)
    ensures grouped_runs(ss,Seq::empty(),Seq::empty(),a,a),
{}

#[verifier::spinoff_prover]
#[verifier::rlimit(25)]
pub(super) proof fn append_group(ss:Seq<Stmt>,sites:Seq<LayoutSite>,groups:Seq<RunGroup>,a:Gen,b:Gen,f:Gen,p:LayoutSite)
    requires grouped_runs(ss,sites,groups,a,b), sites.len()<ss.len(), entered(b,f),
        steps(b,f,one(ss[sites.len() as int],b.scope)),
        ({let r=RunGroup {from:sites.len() as int,to:sites.len() as int+1,pre:b,post:f};
            group_site(r,p) && group_child(ss[sites.len() as int],r,p)
        }),
    ensures grouped_runs(ss,sites.push(p),groups.push(RunGroup {from:sites.len() as int,to:sites.len() as int+1,pre:b,post:f}),a,f),
{
    hide(group_site);
    let n=groups.len() as int;
    let i=sites.len() as int;
    let r=RunGroup {from:i,to:i+1,pre:b,post:f};
    let next=groups.push(r);
    let positions=sites.push(p);
    assert(next.last()==r);
    span_one(ss,i,b.scope);
    assert(grouped_width(ss,r));
    assert forall |k:int| 0<=k<next.len() implies ({
        let g=#[trigger] next[k];
        &&& 0<=g.from<g.to<=positions.len() && entered(g.pre,g.post) && grouped_width(ss,g)
        &&& prefix(g.post.code,f.code)
        &&& steps(g.pre,g.post,span(ss,g.from,g.to,g.pre.scope))
        &&& k>0 ==> (next[k-1].to==g.from && next[k-1].post==g.pre)
    }) by {
        if k==n {
            assert(next[k]==r);
            if k>0 { assert(next[k-1]==groups.last()); }
        } else {
            assert(next[k]==groups[k]);
            assert forall |j:int| 0<=j<next[k].post.code.len() implies
                #[trigger] f.code[j]==next[k].post.code[j] by { assert(b.code[j]==next[k].post.code[j]); }
            if k>0 { assert(next[k-1]==groups[k-1]); }
        }
    }
    assert forall |k:int,j:int| 0<=k<j<next.len() implies
        (#[trigger] next[k]).post.code.len()<=(#[trigger] next[j]).pre.code.len() by {
        assert(next[k]==groups[k]);
        if j==n { assert(next[j]==r); } else { assert(next[j]==groups[j]); }
    }
    assert forall |k:int,j:int| 0<=k<next.len() && next[k].from<=j<next[k].to implies
        group_site(#[trigger] next[k],#[trigger] positions[j]) && group_child(ss[j],next[k],positions[j]) by {
        if k==n { assert(positions[j]==p); }
        else { assert(next[k]==groups[k] && positions[j]==sites[j]); }
    }
}

proof fn fused_group_site(old:RunGroup,new:RunGroup,p:LayoutSite)
    requires group_site(old,p), old.post.code.len()==old.pre.code.len()+1,
        new.pre==old.pre, new.post.code.len()==old.post.code.len(),
    ensures group_site(new,p),
{}

#[verifier::spinoff_prover]
#[verifier::rlimit(35)]
pub(super) proof fn fuse_group(ss:Seq<Stmt>,sites:Seq<LayoutSite>,groups:Seq<RunGroup>,a:Gen,b:Gen,f:Gen,p:LayoutSite)
    requires grouped_runs(ss,sites,groups,a,b), 0<groups.len(), sites.len()<ss.len(),
        ({let r=groups.last();
            &&& entered(r.pre,f) && f.code.len()==b.code.len()==r.pre.code.len()+1
            &&& steps(r.pre,f,span(ss,r.from,sites.len() as int+1,r.pre.scope))
            &&& group_site(r,p)
            &&& forall |j:int| r.from<=j<=sites.len() ==> ({ let st=#[trigger] ss[j]; st is Local || st is Assign })
        }),
    ensures grouped_runs(ss,sites.push(p),groups.update(groups.len()-1,RunGroup {
        to:sites.len() as int+1,post:f,..groups.last()
    }),a,f),
{
    hide(group_site);
    let n=groups.len()-1;
    let r=groups.last();
    let new=RunGroup {to:sites.len() as int+1,post:f,..r};
    let next=groups.update(n,new);
    let positions=sites.push(p);
    assert(r==groups[n] && next.last()==new);
    assert forall |k:int| 0<=k<next.len() implies ({
        let g=#[trigger] next[k];
        &&& 0<=g.from<g.to<=positions.len() && entered(g.pre,g.post) && grouped_width(ss,g)
        &&& prefix(g.post.code,f.code)
        &&& steps(g.pre,g.post,span(ss,g.from,g.to,g.pre.scope))
        &&& k>0 ==> (next[k-1].to==g.from && next[k-1].post==g.pre)
    }) by {
        if k==n { assert(next[k]==new); }
        else {
            assert(next[k]==groups[k]);
            assert forall |j:int| 0<=j<next[k].post.code.len() implies
                #[trigger] f.code[j]==next[k].post.code[j] by {
                assert(b.code[j]==next[k].post.code[j]);
                assert(b.code[j]==r.pre.code[j]);
            }
        }
        if k>0 { assert(next[k-1]==groups[k-1]); }
    }
    assert forall |k:int,j:int| 0<=k<j<next.len() implies
        (#[trigger] next[k]).post.code.len()<=(#[trigger] next[j]).pre.code.len() by {
        assert(next[k]==groups[k] && next[j].pre==groups[j].pre);
    }
    assert forall |k:int,j:int| 0<=k<next.len() && next[k].from<=j<next[k].to implies
        group_site(#[trigger] next[k],#[trigger] positions[j]) && group_child(ss[j],next[k],positions[j]) by {
        if j<sites.len() {
            assert(sites[j]==positions[j] && j<groups[k].to);
            if k==n { fused_group_site(r,new,sites[j]); }
        } else {
            assert(k==n && positions[j]==p);
            fused_group_site(r,new,p);
        }
    }
}

pub(in super::super) closed spec fn group_index(groups:Seq<RunGroup>,i:int) -> int {
    choose |k:int| 0<=k<groups.len() && (#[trigger] groups[k]).from<=i<groups[k].to
}

// The grouped edge at each mapped position is available independently
// of execution from the block's entry, including after a backward goto.
#[verifier::spinoff_prover]
proof fn group_index_at(ss:Seq<Stmt>,sites:Seq<LayoutSite>,groups:Seq<RunGroup>,a:Gen,b:Gen,i:int) -> (j:int)
    requires grouped_runs(ss,sites,groups,a,b), 0<=i<sites.len(),
    ensures j==group_index(groups,i), 0<=j<groups.len(), groups[j].from<=i<groups[j].to,
        group_site(groups[j],sites[i]), group_child(ss[i],groups[j],sites[i]), prefix(groups[j].post.code,b.code),
        steps(groups[j].pre,groups[j].post,span(ss,groups[j].from,groups[j].to,groups[j].pre.scope)),
{
    hide(grouped_width);
    assert(groups.last()==groups[groups.len()-1]);
    first_cover(groups,i,groups.len() as int);
    let k=choose |k:int| 0<=k<groups.len() && (#[trigger] groups[k]).to>i
        && forall |j:int| 0<=j<k ==> (#[trigger] groups[j]).to<=i;
    assert(0<=k<groups.len() && groups[k].to>i);
    if k>0 { assert(groups[k-1].to<=i); }
    assert(groups[k].from<=i<groups[k].to);
    group_index(groups,i)
}

pub(in super::super) proof fn literal_group(ss:Seq<Stmt>,l:LayoutBlock,a:Gen,i:int) -> (r:RunGroup)
    requires grouped_runs(ss,l.sites,l.runs,a,layout_image(l,a)), 0<=i<l.sites.len(), pool_consumers::literal_return(ss[i]),
    ensures r==l.runs[group_index(l.runs,i)], 0<=group_index(l.runs,i)<l.runs.len(),
        r.from==i && r.to==i+1 && r.pre.code.len()==l.sites[i].left,
        prefix(r.post.code,layout_image(l,a).code),
        pool_consumers::literal_site(l.sites[i].left,r.post,ss[i]->Return_0@[0]),
{
    let j=group_index_at(ss,l.sites,l.runs,a,layout_image(l,a),i);
    l.runs[j]
}

#[verifier::spinoff_prover]
pub(super) proof fn first_group_source(ast:Block,l:LayoutBlock,x:Ctx,s:Store)
    requires layout_block(ast,l), ast.len()>0,
    ensures ({let a=l.image.unwrap().entry; let r=l.runs[group_index(l.runs,0)];
        r.pre==a && r.from==0 && l.sites[0].left==l.left
        && span(ast@,r.from,0,r.pre.scope)(x,s)==Some((a.scope,Outcome::Normal,s))
    }),
{
    hide(layout_block);
    layout_emitted(ast,l);
    let a=l.image.unwrap().entry;
    let k=group_index_at(ast@,l.sites,l.runs,a,layout_image(l,a),0);
    if k>0 { assert(0<l.runs[k-1].to==l.runs[k].from<=0); }
    assert(l.runs[k].pre==a && l.sites[0].left==l.left);
    assert(ast@.subrange(0,0) =~= Seq::<Stmt>::empty());
    reveal_with_fuel(stmt_run,1);
}

proof fn group_interval_order(groups:Seq<RunGroup>,j:int,k:int)
    requires 0<=j<k<groups.len(),
        forall |i:int| 0<i<groups.len() ==> (#[trigger] groups[i]).from==groups[i-1].to
            && groups[i].from<groups[i].to,
    ensures groups[j].to<=groups[k].from,
    decreases k-j,
{
    assert(groups[k-1].to==groups[k].from);
    if j<k-1 {
        group_interval_order(groups,j,k-1);
        assert(groups[k-1].from<groups[k-1].to);
    }
}

#[verifier::spinoff_prover]
proof fn group_source_order(ss:Seq<Stmt>,sites:Seq<LayoutSite>,groups:Seq<RunGroup>,a:Gen,b:Gen,j:int,k:int)
    requires grouped_runs(ss,sites,groups,a,b), 0<=j<k<groups.len(),
    ensures groups[j].to<=groups[k].from,
{
    assert forall |i:int| 0<i<groups.len() implies (#[trigger] groups[i]).from==groups[i-1].to
        && groups[i].from<groups[i].to by { reveal(grouped_runs); }
    group_interval_order(groups,j,k);
}

#[verifier::spinoff_prover]
pub(super) proof fn goto_group_entry(ast:Block,l:LayoutBlock,i:int,o:goto_lowering::SiteOrigin,x:Ctx,s:Store)
    requires layout_block(ast,l), 0<=i<ast.len(), site_goto(l.sites[i],o),
    ensures ({let a=l.image.unwrap().entry; let r=l.runs[group_index(l.runs,i)];
        &&& r.from==i && r.to==i+1 && lexical_at(ast@,i as nat,a,r.pre)
        &&& span(ast@,r.from,i,r.pre.scope)(x,s)==Some((r.pre.scope,Outcome::Normal,s))
    }),
{
    hide(layout_block);
    layout_emitted(ast,l);
    root_layout_site(ast,l,i);
    goto_site_not_nil(ast@[i],l.sites[i],o);
    let a=l.image.unwrap().entry;
    let k=group_index_at(ast@,l.sites,l.runs,a,layout_image(l,a),i);
    assert(l.runs[k].from==i && l.runs[k].to==i+1) by { reveal(grouped_runs); reveal(grouped_width); }
    assert(ast@.subrange(i,i) =~= Seq::<Stmt>::empty());
    reveal_with_fuel(stmt_run,1);
}

#[verifier::spinoff_prover]
proof fn label_group_positions(ast:Block,l:LayoutBlock,i:int)
    requires layout_block(ast,l), 0<=i<ast.len(), ast@[i] is Label,
    ensures ({ let r=l.runs[group_index(l.runs,i)];
        &&& r.from==i && r.pre==r.post && l.sites[i].left==r.pre.code.len()
        &&& if i+1==ast.len() { l.right==r.pre.code.len() } else {
            let next=l.runs[group_index(l.runs,i+1)];
            next.from==i+1 && next.pre==r.pre && l.sites[i+1].left==r.pre.code.len()
        }
    }),
{
    hide(layout_block);
    hide(span);
    layout_groups(ast,l);
    root_layout_site(ast,l,i);
    let a=l.image.unwrap().entry;
    let b=layout_image(l,a);
    let k=group_index_at(ast@,l.sites,l.runs,a,b,i);
    let r=l.runs[k];
    assert(r.pre==r.post && r.to==r.from+1 && r.from==i);
    if i+1==ast.len() {
        layout_end(ast,l);
        assert(l.sites.last()==l.sites[i]);
    } else {
        assert(k+1<l.runs.len()) by {
            if k+1==l.runs.len() { assert(l.runs.last()==r); }
        }
        let j=group_index_at(ast@,l.sites,l.runs,a,b,i+1);
        assert(l.runs[k+1].from==i+1 && l.runs[k+1].pre==r.pre);
        if j<k+1 { group_source_order(ast@,l.sites,l.runs,a,b,j,k+1); }
        if j>k+1 { group_source_order(ast@,l.sites,l.runs,a,b,k+1,j); }
        assert(j==k+1);
    }
}

#[verifier::spinoff_prover]
pub(super) proof fn label_group_successor(ast:Block,l:LayoutBlock,i:int,x:Ctx,s:Store)
    requires layout_block(ast,l), 0<=i<ast.len(), ast@[i] is Label,
    ensures ({ let r=l.runs[group_index(l.runs,i)];
        &&& r.from==i && r.pre==r.post && l.sites[i].left==r.pre.code.len()
        &&& span(ast@,r.from,i,r.pre.scope)(x,s)==Some((r.pre.scope,Outcome::Normal,s))
        &&& if i+1==ast.len() { l.right==r.pre.code.len() } else {
            let next=l.runs[group_index(l.runs,i+1)];
            next.from==i+1 && next.pre==r.pre && l.sites[i+1].left==r.pre.code.len()
                && span(ast@,next.from,i+1,next.pre.scope)(x,s)==Some((r.pre.scope,Outcome::Normal,s))
        }
    }),
{
    hide(layout_block);
    label_group_positions(ast,l,i);
    assert(ast@.subrange(i,i) =~= Seq::<Stmt>::empty());
    if i+1<ast.len() { assert(ast@.subrange(i+1,i+1) =~= Seq::<Stmt>::empty()); }
    reveal_with_fuel(stmt_run,1);
}

pub(in super::super) proof fn first_goto_group(ss:Seq<Stmt>,l:LayoutBlock,a:Gen)
    requires grouped_runs(ss,l.sites,l.runs,a,layout_image(l,a)),
        l.sites.len()>0, l.sites[0].jump_words.is_some(),
    ensures l.sites[0].jump_words.unwrap().0==a,
{
    group_image(ss,l.sites,l.runs,a,layout_image(l,a));
    assert(group_site(l.runs[0],l.sites[0]));
}

pub(in super::super) proof fn goto_group_image(ss:Seq<Stmt>,l:LayoutBlock,a:Gen,i:int)
    requires grouped_runs(ss,l.sites,l.runs,a,layout_image(l,a)), 0<=i<l.sites.len(), l.sites[i].jump_words.is_some(),
    ensures prefix(l.sites[i].jump_words.unwrap().1.code,layout_image(l,a).code),
{
    let k=group_index_at(ss,l.sites,l.runs,a,layout_image(l,a),i);
    let r=l.runs[k];
    assert(l.sites[i].jump_words==Some((r.pre,r.post)));
}

// At an alias in a fused group, the source prefix has advanced, but
// the machine is still parked at the group's one LOADNIL. The prefix
// relation makes this a related store without inventing a machine step.
#[verifier::spinoff_prover]
proof fn span_resume(ss:Seq<Stmt>,lo:int,i:int,hi:int,g:Scope,x:Ctx,s:Store,h:Scope,t:Store)
    requires 0<=lo<=i<=hi<=ss.len(), span(ss,lo,i,g)(x,s)==Some((h,Outcome::Normal,t)),
    ensures span(ss,lo,hi,g)(x,s)==span(ss,i,hi,h)(x,t),
    decreases hi-i,
{
    if i==hi { assert(ss.subrange(i,hi)==Seq::<Stmt>::empty()); }
    else {
        span_resume(ss,lo,i,hi-1,g,x,s,h,t);
        let whole=ss.subrange(lo,hi);
        let rest=ss.subrange(i,hi);
        assert(whole.drop_last() =~= ss.subrange(lo,hi-1));
        assert(rest.drop_last() =~= ss.subrange(i,hi-1));
        assert(whole.last()==rest.last() && whole.last()==ss[hi-1]);
    }
}

#[verifier::spinoff_prover]
proof fn group_endpoint(ast:Block,l:LayoutBlock,k:int)
    requires layout_block(ast,l), 0<=k<l.runs.len(),
    ensures ({let r=l.runs[k];
        r.post.code.len()==if r.to==ast.len() {l.right} else {layout_map(l)[seq![r.to]]}
    }),
{
    hide(layout_block);
    let a=l.image.unwrap().entry;
    let b=layout_image(l,a);
    layout_groups(ast,l);
    let r=l.runs[k];
    assert(l.runs.last()==l.runs[l.runs.len()-1]);
    if r.to<ast.len() {
        let next=l.runs[k+1];
        assert(k+1<l.runs.len() && next.from==r.to && next.pre==r.post);
        assert(group_site(next,l.sites[r.to]));
        root_layout_site(ast,l,r.to);
    } else {
        layout_end(ast,l);
        assert(l.sites.last()==l.sites[r.to-1]);
        assert(group_site(r,l.sites[r.to-1]));
    }
}

#[verifier::spinoff_prover]
pub(in super::super) proof fn run_from_group_position(ast:Block,l:LayoutBlock,i:int,x:Ctx,code:Seq<u32>,
    c:Snapshot,to:int,g:Scope,s:Store) -> (d:Snapshot)
    requires layout_block(ast,l), 0<=i<ast.len(), related_group_entry(ast,l,i,x,code,c,to,g,s),
        span(ast@,i,l.runs[group_index(l.runs,i)].to,g)(x,s).is_some(),
    ensures ({
        let r=l.runs[group_index(l.runs,i)];
        let (h,o,t)=span(ast@,i,r.to,g)(x,s).unwrap();
        &&& c.3==layout_map(l)[seq![i]] && c.3==l.sites[i].left
        &&& arrived(r.pre,r.post,x,code,c,d,o,t,to)
        &&& o is Normal ==> h==r.post.scope && d.3==if r.to==ast.len() {l.right} else {layout_map(l)[seq![r.to]]}
    }),
{
    hide(layout_block);
    let a=l.image.unwrap().entry;
    let b=layout_image(l,a);
    layout_groups(ast,l);
    let k=group_index_at(ast@,l.sites,l.runs,a,b,i);
    let r=l.runs[k];
    let start=store(r.pre,x,c);
    span_resume(ast@,r.from,i,r.to,r.pre.scope,x,start,g,s);
    let out=span(ast@,i,r.to,g)(x,s).unwrap();
    assert(stepped(r.pre,r.post,x,code,c,to,out));
    let d=choose |d:Snapshot| #[trigger] arrived(r.pre,r.post,x,code,c,d,out.1,out.2,to);
    assert(c.3==r.pre.code.len() && c.3==l.sites[i].left);
    if out.1 is Normal { assert(d.3==r.post.code.len() && out.0==r.post.scope); }
    root_layout_site(ast,l,i);
    group_endpoint(ast,l,k);
    d
}

proof fn prefix_join<T>(a:Seq<T>,b:Seq<T>,c:Seq<T>)
    requires prefix(a,b), prefix(b,c),
    ensures prefix(a,c),
{
    assert forall |j:int| 0<=j<a.len() implies #[trigger] c[j]==a[j] by { assert(b[j]==a[j]); }
}

proof fn group_history_prefix(ss:Seq<Stmt>,sites:Seq<LayoutSite>,groups:Seq<RunGroup>,a:Gen,b:Gen,j:int,k:int)
    requires grouped_runs(ss,sites,groups,a,b), 0<=j<=k<groups.len(),
    ensures prefix(groups[j].pre.goto_sites,groups[k].post.goto_sites),
    decreases k-j,
{
    if j<k {
        group_history_prefix(ss,sites,groups,a,b,j,k-1);
        assert(groups[k-1].post==groups[k].pre);
        prefix_join(groups[j].pre.goto_sites,groups[k].pre.goto_sites,groups[k].post.goto_sites);
    }
}

pub(in super::super) closed spec fn related_group_entry(ast:Block,l:LayoutBlock,i:int,x:Ctx,code:Seq<u32>,
    c:Snapshot,to:int,g:Scope,s:Store) -> bool {
    let r=l.runs[group_index(l.runs,i)];
    halts(r.pre,r.post,x,code,c,to)
        && span(ast@,r.from,i,r.pre.scope)(x,store(r.pre,x,c))==Some((g,Outcome::Normal,s))
}

#[verifier::spinoff_prover]
proof fn prefix_span(ss:Seq<Stmt>,lo:int,hi:int,g:Scope)
    requires 0<=lo<=hi<=ss.len(),
    ensures upto(ss,g,hi)==chain(upto(ss,g,lo),|h:Scope| span(ss,lo,hi,h)),
{
    reveal(upto);
    reveal(chain);
    assert(ss.subrange(0,lo) =~= ss.take(lo) && ss.subrange(0,hi) =~= ss.take(hi));
    assert forall |x:Ctx,s:Store| #[trigger] upto(ss,g,hi)(x,s)
        ==chain(upto(ss,g,lo),|h:Scope| span(ss,lo,hi,h))(x,s) by {
        if let Some((h,Outcome::Normal,t))=stmt_run(ss.take(lo),g,x,s) {
            span_resume(ss,0,lo,hi,g,x,s,h,t);
        } else {
            assert(ss.take(hi).take(lo) =~= ss.take(lo));
            linear_stopped(ss.take(hi),g,x,s,lo);
        }
    }
}

#[verifier::spinoff_prover]
proof fn group_prefix_steps(ss:Seq<Stmt>,sites:Seq<LayoutSite>,groups:Seq<RunGroup>,a:Gen,b:Gen,k:int)
    requires sane(a), grouped_runs(ss,sites,groups,a,b), 0<=k<groups.len(),
    ensures entered(a,groups[k].pre), steps(a,groups[k].pre,upto(ss,a.scope,groups[k].from)),
    decreases k,
{
    if k==0 { no_statements(a,ss); }
    else {
        let r=groups[k-1];
        assert(r.post==groups[k].pre && r.to==groups[k].from);
        group_prefix_steps(ss,sites,groups,a,b,k-1);
        prefix_span(ss,r.from,r.to,a.scope);
        chained(a,r.pre,r.post,upto(ss,a.scope,r.from),|h:Scope| span(ss,r.from,r.to,h));
    }
}

proof fn group_suffix_entered(ss:Seq<Stmt>,sites:Seq<LayoutSite>,groups:Seq<RunGroup>,a:Gen,b:Gen,k:int)
    requires grouped_runs(ss,sites,groups,a,b), 0<=k<groups.len(),
    ensures entered(groups[k].pre,b), entered(groups[k].post,b),
    decreases groups.len()-k,
{
    let r=groups[k];
    if k+1==groups.len() {
        assert(groups.last()==r && r.post==b);
        entered_sane(r.pre,b);
        assert(entered(b,b)) by { reveal(entered); }
    } else {
        group_suffix_entered(ss,sites,groups,a,b,k+1);
        assert(r.post==groups[k+1].pre);
        joined(r.pre,r.post,b);
    }
}

// Reach the physical group of a normal source prefix without taking a
// fictitious machine step for a source position inside a fused LOADNIL.
#[verifier::spinoff_prover]
proof fn raw_prefix_reaches_position(ast:Block,l:LayoutBlock,i:int,x:Ctx,code:Seq<u32>,c:Snapshot,to:int,g:Scope,s:Store)
    -> (d:Snapshot)
    requires layout_block(ast,l), 0<=i<ast.len(), ({let a=l.image.unwrap().entry;
        &&& sane(a) && halts(a,layout_image(l,a),x,code,c,to)
        &&& stmt_run(ast@.take(i),a.scope,x,store(a,x,c))==Some((g,Outcome::Normal,s))
    }),
    ensures reaches(x.l,code,c,d), d.3==l.sites[i].left,
        related_group_entry(ast,l,i,x,code,d,to,g,s),
{
    hide(layout_block);
    layout_groups(ast,l);
    let a=l.image.unwrap().entry;
    let b=layout_image(l,a);
    let k=group_index_at(ast@,l.sites,l.runs,a,b,i);
    let r=l.runs[k];
    group_prefix_steps(ast@,l.sites,l.runs,a,b,k);
    group_suffix_entered(ast@,l.sites,l.runs,a,b,k);
    first_part(a,r.pre,b,x,code,c,to);
    let start=store(a,x,c);
    let prefix=stmt_run(ast@.take(r.from),a.scope,x,start);
    if prefix.is_none() || !(prefix.unwrap().1 is Normal) {
        assert(ast@.take(i).take(r.from) =~= ast@.take(r.from));
        linear_stopped(ast@.take(i),a.scope,x,start,r.from);
        assert(false);
    }
    let (head,_,t)=prefix.unwrap();
    assert(stepped(a,r.pre,x,code,c,to,(head,Outcome::Normal,t))) by { reveal(upto); reveal(steps); }
    assert(head==r.pre.scope && ran(a,r.pre,x,code,c,to,Outcome::Normal,t)) by { reveal(stepped); }
    let d=choose |d:Snapshot| #[trigger] arrived(a,r.pre,x,code,c,d,Outcome::Normal,t,to);
    assert(ended(r.pre,x,code,c,d,t)) by { reveal(arrived); }
    assert(d.3==r.pre.code.len() && store(r.pre,x,d)==t && d.0.len()==c.0.len() && reaches(x.l,code,c,d)) by { reveal(ended); }
    rest_part(a,r.pre,b,x,code,c,d,to);
    first_part(r.pre,r.post,b,x,code,d,to);
    assert(ast@.subrange(0,r.from) =~= ast@.take(r.from) && ast@.subrange(0,i) =~= ast@.take(i));
    span_resume(ast@,0,r.from,i,a.scope,x,start,head,t);
    d
}

proof fn layout_groups(ast:Block,l:LayoutBlock)
    requires layout_block(ast,l),
    ensures l.image.is_some(), l.sites.len()==ast.len(),
        grouped_runs(ast@,l.sites,l.runs,l.image.unwrap().entry,layout_image(l,l.image.unwrap().entry)),
{}

proof fn group_holds_wide_word(ss:Seq<Stmt>,sites:Seq<LayoutSite>,groups:Seq<RunGroup>,a:Gen,b:Gen,k:int,j:int,pc:int)
    requires grouped_runs(ss,sites,groups,a,b), 0<=k<groups.len(), 0<=j<sites.len(),
        sites[j].left<=pc && pc+2<=sites[j].right, groups[k].pre.code.len()<=pc<groups[k].post.code.len(),
    ensures groups[k].from==j && groups[k].to==j+1,
{
    let m=group_index_at(ss,sites,groups,a,b,j);
    if m<k { assert(groups[m].post.code.len()<=groups[k].pre.code.len()); }
    if k<m { assert(groups[k].post.code.len()<=groups[m].pre.code.len()); }
    assert(m==k);
    assert(grouped_width(ss,groups[k]));
    assert(groups[k].to==groups[k].from+1);
}

#[verifier::spinoff_prover]
proof fn goto_path_in_group(ast:Block,l:LayoutBlock,k:int,i:int,o:goto_lowering::SiteOrigin,path:Seq<int>)
    requires layout_block(ast,l), 0<=k<l.runs.len(), l.runs[k].from<=i<l.runs[k].to,
        layout_at(l,path).is_some() && layout_at(l,path).unwrap().jump==Some(o),
        l.runs[k].pre.code.len()<=goto_lowering::goto_entry(o)<l.runs[k].post.code.len(),
    ensures path.len()>0 && path[0]==i && layout_map(l).dom().contains(path)
        && layout_map(l)[path]==goto_lowering::goto_entry(o), l.runs[k].from==i && l.runs[k].to==i+1,
{
    hide(layout_block);
    layout_groups(ast,l);
    source_layout::layout_origin_at_path(ast,l,path,o);
    let a=l.image.unwrap().entry;
    group_holds_wide_word(ast@,l.sites,l.runs,a,layout_image(l,a),k,path[0],goto_lowering::goto_entry(o));
}

#[verifier::spinoff_prover]
proof fn group_origin_path(ast:Block,l:LayoutBlock,k:int,o:goto_lowering::SiteOrigin) -> (path:Seq<int>)
    requires layout_block(ast,l), 0<=k<l.runs.len(), added_origin(l.runs[k].pre,l.runs[k].post,o),
    ensures layout_at(l,path).is_some(), layout_at(l,path).unwrap().jump==Some(o),
        source_at(ast,path).is_some() && source_at(ast,path).unwrap() is Goto && source_at(ast,path).unwrap()->Goto_0@==o.name,
{
    hide(layout_block);
    layout_groups(ast,l);
    let a=l.image.unwrap().entry;
    let b=layout_image(l,a);
    let r=l.runs[k];
    let end=l.runs.len()-1;
    assert(l.runs.last()==l.runs[end]);
    if k>0 { group_history_prefix(ast@,l.sites,l.runs,a,b,0,k-1); }
    if k<end { group_history_prefix(ast@,l.sites,l.runs,a,b,k+1,end); }
    origin_widen(r.pre,r.post,a,b,o);
    child_range(l,a,b,o);
    layout_history(ast,l,o);
    origin_path(ast,l,o)
}

#[verifier::spinoff_prover]
proof fn parked_group_route(ast:Block,l:LayoutBlock,k:int,i:int,o:goto_lowering::SiteOrigin) -> (path:Seq<int>)
    requires layout_block(ast,l), 0<=k<l.runs.len(), l.runs[k].from<=i<l.runs[k].to,
        added_origin(l.runs[k].pre,l.runs[k].post,o),
        l.runs[k].pre.code.len()<=goto_lowering::goto_entry(o)<l.runs[k].post.code.len(),
    ensures path.len()>0 && path[0]==i && layout_map(l).dom().contains(path)
        && layout_map(l)[path]==goto_lowering::goto_entry(o), l.runs[k].from==i && l.runs[k].to==i+1,
        block_goto(l.sites,o) ==> l.routes.dom().contains(o) && l.routes[o]==path,
        layout_at(l,path).is_some() && layout_at(l,path).unwrap().jump==Some(o),
        source_at(ast,path).is_some() && source_at(ast,path).unwrap() is Goto && source_at(ast,path).unwrap()->Goto_0@==o.name,
{
    hide(layout_block);
    let path=if block_goto(l.sites,o) { select_route(ast,l,o) } else { group_origin_path(ast,l,k,o) };
    goto_path_in_group(ast,l,k,i,o,path);
    source_layout::layout_origin_at_path(ast,l,path,o);
    path
}

// The run certificate selects a parked origin by execution, not by
// searching the syntax for any goto that happens to have the same name.
#[verifier::spinoff_prover]
pub(in super::super) proof fn indexed_pending_goto(ast:Block,l:LayoutBlock,i:int,
    x:Ctx,code:Seq<u32>,c:Snapshot,to:int,g:Scope,s:Store,h:Scope,name:Seq<char>,live:Store,t:Store)
    -> (out:(Snapshot,goto_lowering::SiteOrigin,Seq<int>))
    requires layout_block(ast,l), 0<=i<ast.len(), related_group_entry(ast,l,i,x,code,c,to,g,s),
        span(ast@,i,l.runs[group_index(l.runs,i)].to,g)(x,s)==Some((h,Outcome::Goto(name,live),t)),
    ensures ({ let (d,o,path)=out;
        &&& c.3==l.sites[i].left && reaches(x.l,code,c,d)
        &&& o.name==name && o.top==live.locals.len() && goto_lowering::goto_entry(o)==d.3
        &&& l.runs[group_index(l.runs,i)].pre.top<=o.top<=x.l.regs.len()<=d.0.len() && d.0.len()==c.0.len()
        &&& d.0.take(o.top as int)==live.locals && heap(x.l,d)==store_heap(live)
        &&& super::super::super::super::capture::open_below(d.1,o.top as int)
        &&& l.runs[group_index(l.runs,i)].from==i && l.runs[group_index(l.runs,i)].to==i+1
        &&& path.len()>0 && path[0]==i && layout_map(l).dom().contains(path) && layout_map(l)[path]==d.3
        &&& block_goto(l.sites,o) ==> l.routes.dom().contains(o) && l.routes[o]==path
        &&& layout_at(l,path).is_some() && layout_at(l,path).unwrap().jump==Some(o)
        &&& source_at(ast,path).is_some() && source_at(ast,path).unwrap() is Goto
            && source_at(ast,path).unwrap()->Goto_0@==name
    }),
{
    hide(layout_block);
    hide(arrived);
    layout_groups(ast,l);
    let a=l.image.unwrap().entry;
    let b=layout_image(l,a);
    let k=group_index_at(ast@,l.sites,l.runs,a,b,i);
    let r=l.runs[k];
    let d=run_from_group_position(ast,l,i,x,code,c,to,g,s);
    let o=paused_origin(r.pre,r.post,x,code,c,d,Outcome::Goto(name,live),t,to);
    let path=parked_group_route(ast,l,k,i,o);
    (d,o,path)
}

#[verifier::spinoff_prover]
proof fn raw_goto_prefix(ss:Seq<Stmt>,g:Scope,x:Ctx,s:Store,h:Scope,name:Seq<char>,live:Store,t:Store)
    -> (head:(int,Scope,Store))
    requires stmt_run(ss,g,x,s)==Some((h,Outcome::Goto(name,live),t)),
    ensures ({let (i,a,u)=head;
        &&& 0<=i<ss.len() && stmt_run(ss.take(i),g,x,s)==Some((a,Outcome::Normal,u))
        &&& stmt_step(ss[i],a,x,u)==Some((h,Outcome::Goto(name,live),t))
    }),
    decreases ss.len(),
{
    reveal_with_fuel(stmt_run,1);
    let i=ss.len()-1;
    assert(ss.len()>0 && ss.take(i) =~= ss.drop_last() && ss.last()==ss[i]);
    if let Some((a,Outcome::Normal,u))=stmt_run(ss.drop_last(),g,x,s) {
        (i,a,u)
    } else {
        let (j,a,u)=raw_goto_prefix(ss.drop_last(),g,x,s,h,name,live,t);
        assert(ss.drop_last().take(j) =~= ss.take(j) && ss.drop_last()[j]==ss[j]);
        (j,a,u)
    }
}

proof fn span_abrupt(ss:Seq<Stmt>,i:int,hi:int,g:Scope,x:Ctx,s:Store,h:Scope,o:Outcome,t:Store)
    requires 0<=i<hi<=ss.len(), !(o is Normal), stmt_step(ss[i],g,x,s)==Some((h,o,t)),
    ensures span(ss,i,hi,g)(x,s)==Some((h,o,t)),
{
    let suffix=ss.subrange(i,hi);
    assert(suffix.take(1) =~= seq![ss[i]]);
    singleton_run(ss[i],g,x,s);
    linear_stopped(suffix,g,x,s,1);
}

// A raw escaping block selects the emitting group and its actual park;
// neither the source index nor an execution trace is a caller premise.
#[verifier::spinoff_prover]
proof fn raw_block_pending_goto(ast:Block,l:LayoutBlock,x:Ctx,code:Seq<u32>,c:Snapshot,to:int,h:Scope,
    name:Seq<char>,live:Store,t:Store) -> (result:(Snapshot,goto_lowering::SiteOrigin,Seq<int>))
    requires layout_block(ast,l), ({let a=l.image.unwrap().entry;
        &&& sane(a) && halts(a,layout_image(l,a),x,code,c,to)
        &&& stmt_run(ast@,a.scope,x,store(a,x,c))==Some((h,Outcome::Goto(name,live),t))
    }),
    ensures ({let (d,o,path)=result;
        &&& reaches(x.l,code,c,d) && d.3==goto_lowering::goto_entry(o)
        &&& o.name==name && o.top==live.locals.len() && d.0.take(o.top as int)==live.locals && heap(x.l,d)==store_heap(live)
        &&& layout_at(l,path).is_some() && layout_at(l,path).unwrap().jump==Some(o)
        &&& source_at(ast,path).is_some() && source_at(ast,path).unwrap() is Goto
        &&& block_goto(l.sites,o) ==> l.routes.dom().contains(o) && path==l.routes[o]
    }),
{
    hide(layout_block);
    hide(stmt_run);
    hide(span);
    layout_groups(ast,l);
    let a=l.image.unwrap().entry;
    let b=layout_image(l,a);
    let (i,g,s)=raw_goto_prefix(ast@,a.scope,x,store(a,x,c),h,name,live,t);
    let entry=raw_prefix_reaches_position(ast,l,i,x,code,c,to,g,s);
    let k=group_index_at(ast@,l.sites,l.runs,a,b,i);
    let r=l.runs[k];
    span_abrupt(ast@,i,r.to,g,x,s,h,Outcome::Goto(name,live),t);
    let result=indexed_pending_goto(ast,l,i,x,code,entry,to,g,s,h,name,live,t);
    join(x.l,code,c,entry,result.0);
    result
}

#[verifier::spinoff_prover]
proof fn root_direct_origin(ast:Block,l:LayoutBlock,i:int,path:Seq<int>,o:goto_lowering::SiteOrigin)
    requires layout_block(ast,l), 0<=i<ast.len(), ast@[i] is Goto, path.len()>0 && path[0]==i,
        layout_at(l,path).is_some(), layout_at(l,path).unwrap().jump==Some(o),
    ensures l.sites[i].jump==Some(o), scope_path(ast,l,seq![i]).len()==0,
{
    hide(layout_block);
    root_layout_site(ast,l,i);
    if path.len()>1 {
        selected_layout_child(ast,l,path);
        assert(l.sites[i].blocks.len()==0) by {
            reveal(layout_site);
            assert(layout_site(ast@[i],l.sites[i]));
        }
        assert(false);
    }
    assert(path =~= seq![i]);
}

#[verifier::spinoff_prover]
proof fn direct_group_goto(ast:Block,l:LayoutBlock,i:int,x:Ctx,code:Seq<u32>,c:Snapshot,to:int,g:Scope,s:Store) -> (d:Snapshot)
    requires layout_block(ast,l), 0<=i<ast.len(), ast@[i] is Goto, related_group_entry(ast,l,i,x,code,c,to,g,s),
    ensures ({let o=l.sites[i].jump.unwrap();
        &&& l.sites[i].jump.is_some() && o.name==ast@[i]->Goto_0@
        &&& reaches(x.l,code,c,d) && d.3==goto_lowering::goto_entry(o)
        &&& o.top==s.locals.len() && d.0.take(o.top as int)==s.locals && heap(x.l,d)==store_heap(s)
        &&& scope_path(ast,l,seq![i]).len()==0
    }),
{
    hide(layout_block);
    layout_groups(ast,l);
    let a=l.image.unwrap().entry;
    let k=group_index_at(ast@,l.sites,l.runs,a,layout_image(l,a),i);
    let name=ast@[i]->Goto_0@;
    direct_goto(ast@[i],g,x,s);
    span_abrupt(ast@,i,l.runs[k].to,g,x,s,g,Outcome::Goto(name,s),s);
    let (d,o,path)=indexed_pending_goto(ast,l,i,x,code,c,to,g,s,g,name,s,s);
    root_direct_origin(ast,l,i,path,o);
    d
}

#[verifier::spinoff_prover]
proof fn raw_prefix_direct_goto(ast:Block,l:LayoutBlock,i:int,x:Ctx,code:Seq<u32>,c:Snapshot,to:int,g:Scope,s:Store)
    -> (d:Snapshot)
    requires layout_block(ast,l), 0<=i<ast.len(), ast@[i] is Goto, ({let a=l.image.unwrap().entry;
        &&& sane(a) && halts(a,layout_image(l,a),x,code,c,to)
        &&& stmt_run(ast@.take(i),a.scope,x,store(a,x,c))==Some((g,Outcome::Normal,s))
    }),
    ensures ({let o=l.sites[i].jump.unwrap();
        &&& l.sites[i].jump.is_some() && o.name==ast@[i]->Goto_0@
        &&& reaches(x.l,code,c,d) && d.3==goto_lowering::goto_entry(o)
        &&& o.top==s.locals.len() && d.0.take(o.top as int)==s.locals && heap(x.l,d)==store_heap(s)
        &&& scope_path(ast,l,seq![i]).len()==0
    }),
{
    hide(layout_block);
    let entry=raw_prefix_reaches_position(ast,l,i,x,code,c,to,g,s);
    let d=direct_group_goto(ast,l,i,x,code,entry,to,g,s);
    join(x.l,code,c,entry,d);
    d
}

#[verifier::spinoff_prover]
proof fn do_group_input(ast:Block,l:LayoutBlock,i:int,x:Ctx,code:Seq<u32>,c:Snapshot,
    to:int,g:Scope,s:Store,h:Scope,name:Seq<char>,live:Store,t:Store)
    requires 0<=i<ast.len(), ast@[i] is Do, related_group_entry(ast,l,i,x,code,c,to,g,s),
        l.runs[group_index(l.runs,i)].from==i && l.runs[group_index(l.runs,i)].to==i+1,
        span(ast@,i,i+1,g)(x,s)==Some((h,Outcome::Goto(name,live),t)),
    ensures ({let r=l.runs[group_index(l.runs,i)];
        &&& halts(r.pre,r.post,x,code,c,to) && g==r.pre.scope && s==store(r.pre,x,c)
        &&& linear_block_run(ast@[i]->Do_0,g,x,s)==Some((Outcome::Goto(name,live),t))
    }),
{
    assert(ast@.subrange(i,i) =~= Seq::<Stmt>::empty());
    span_one(ast@,i,g);
    do_linear_goto(ast@[i],g,x,s,h,name,live,t);
}

#[verifier::spinoff_prover]
proof fn do_group_layout(ast:Block,l:LayoutBlock,i:int)
    requires layout_block(ast,l), 0<=i<ast.len(), ast@[i] is Do,
    ensures ({let r=l.runs[group_index(l.runs,i)]; let image=l.sites[i].blocks[0];
        layout_block(ast@[i]->Do_0,image) && image.image.is_some() && !image.image.unwrap().repeat
            && image.image.unwrap().entry==r.pre && image.closed==Some(r.post)
    }),
{
    hide(layout_block);
    layout_groups(ast,l);
    let a=l.image.unwrap().entry;
    group_index_at(ast@,l.sites,l.runs,a,layout_image(l,a),i);
    do_layout(ast,l,i);
}

#[verifier::spinoff_prover]
proof fn do_departed_entry(ast:Block,l:LayoutBlock,i:int,x:Ctx,code:Seq<u32>,c:Snapshot,to:int,
    g:Scope,s:Store,h:Scope,name:Seq<char>,live:Store,t:Store) -> (e:goto_lowering::ScopeEntry)
    requires layout_block(ast,l), 0<=i<ast.len(), ast@[i] is Do, related_group_entry(ast,l,i,x,code,c,to,g,s),
        l.runs[group_index(l.runs,i)].from==i && l.runs[group_index(l.runs,i)].to==i+1,
        span(ast@,i,i+1,g)(x,s)==Some((h,Outcome::Goto(name,live),t)),
    ensures ({let r=l.runs[group_index(l.runs,i)]; let image=l.sites[i].blocks[0];
        &&& e==goto_lowering::scope_entry(r.pre,ast@[i]->Do_0,x,c)
        &&& e.scope==g && e.store==s && goto_lowering::scope_entry_domain(e,x) && t==clip(live,s.locals.len() as int)
        &&& block_run(ast@[i]->Do_0,g,x,s)==Some((Outcome::Goto(name,live),t))
        &&& image.image.is_some() && !image.image.unwrap().repeat && image.image.unwrap().entry==r.pre
        &&& c.3==e.pc==image.left && e.store.locals.len()==r.pre.top && !declares_label(e.body@)
        &&& halts(r.pre,layout_image(image,r.pre),x,code,c,to)
    }),
{
    hide(layout_block);
    do_group_input(ast,l,i,x,code,c,to,g,s,h,name,live,t);
    do_group_layout(ast,l,i);
    let child=ast@[i]->Do_0;
    linear_agrees(child,g,x,s);
    assert(!declares_label(child@)) by { reveal(linear_block_run); reveal_with_fuel(run_block,1); }
    let image=l.sites[i].blocks[0];
    layout_emitted(child,image);
    let start=image.image.unwrap().entry;
    assert(halts(start,layout_image(image,start),x,code,c,to)) by { reveal(scope_raw_entry); }
    emitted_scope_departure(child,image,x,code,c,to,name,live,t)
}

#[verifier::spinoff_prover]
pub(in super::super) proof fn indexed_do_entry(ast:Block,l:LayoutBlock,i:int,x:Ctx,code:Seq<u32>,c:Snapshot,
    to:int,g:Scope,s:Store,h:Scope,name:Seq<char>,live:Store,t:Store)
    -> (out:(goto_lowering::ScopeEntry,Snapshot,goto_lowering::SiteOrigin,Seq<int>))
    requires layout_block(ast,l), 0<=i<ast.len(), ast@[i] is Do, related_group_entry(ast,l,i,x,code,c,to,g,s),
        span(ast@,i,l.runs[group_index(l.runs,i)].to,g)(x,s)==Some((h,Outcome::Goto(name,live),t)),
    ensures ({let (e,d,o,path)=out;
        &&& e==goto_lowering::scope_entry(l.runs[group_index(l.runs,i)].pre,ast@[i]->Do_0,x,c)
        &&& e.scope==g && e.store==s && goto_lowering::scope_entry_domain(e,x) && t==clip(live,s.locals.len() as int)
        &&& block_run(ast@[i]->Do_0,g,x,s)==Some((Outcome::Goto(name,live),t))
        &&& reaches(x.l,code,c,d) && d.3==goto_lowering::goto_entry(o) && heap(x.l,d)==store_heap(live)
        &&& super::super::super::super::capture::open_below(d.1,o.top as int)
        &&& o.name==name && o.level<=o.top==live.locals.len() && o.scope<o.depth
        &&& o.top<=x.l.regs.len()<=d.0.len() && e.store.locals.len()<=o.top && d.0.take(o.top as int)==live.locals
        &&& path.len()>0 && path[0]==i && layout_at(l,path).is_some() && layout_at(l,path).unwrap().jump==Some(o)
        &&& source_at(ast,path).is_some() && source_at(ast,path).unwrap() is Goto
        &&& l.sites[i].blocks[0].image.is_some() && !l.sites[i].blocks[0].image.unwrap().repeat
        &&& c.3==e.pc==l.sites[i].blocks[0].left
        &&& l.sites[i].blocks[0].image.unwrap().entry==l.runs[group_index(l.runs,i)].pre
        &&& !declares_label(e.body@)
        &&& halts(l.sites[i].blocks[0].image.unwrap().entry,
            layout_image(l.sites[i].blocks[0],l.sites[i].blocks[0].image.unwrap().entry),x,code,c,to)
        &&& e.store.locals.len()==l.sites[i].blocks[0].image.unwrap().entry.top
    }),
{
    hide(layout_block);
    hide(arrived);
    let (d,o,path)=indexed_pending_goto(ast,l,i,x,code,c,to,g,s,h,name,live,t);
    let e=do_departed_entry(ast,l,i,x,code,c,to,g,s,h,name,live,t);
    assert(o.level<=o.top && o.scope<o.depth) by {
        let site=layout_at(l,path).unwrap();
        layout_lookup(ast,l,path);
        reveal(source_layout::layout_site);
        assert(layout_site(source_at(ast,path).unwrap(),site));
    }
    (e,d,o,path)
}

proof fn first_cover(groups:Seq<RunGroup>,i:int,n:int)
    requires 0<n<=groups.len(), groups[n-1].to>i,
    ensures exists |k:int| 0<=k<n && (#[trigger] groups[k]).to>i
        && forall |j:int| 0<=j<k ==> (#[trigger] groups[j]).to<=i,
    decreases n,
{
    if exists |k:int| 0<=k<n-1 && (#[trigger] groups[k]).to>i {
        let k=choose |k:int| 0<=k<n-1 && (#[trigger] groups[k]).to>i;
        first_cover(groups,i,k+1);
    }
}
}
