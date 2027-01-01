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
pub(super) closed spec fn span(ss:Seq<Stmt>,lo:int,hi:int,g:Scope) -> Steps {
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
}

pub(crate) closed spec fn grouped_runs(ss:Seq<Stmt>,sites:Seq<LayoutSite>,groups:Seq<RunGroup>,a:Gen,b:Gen) -> bool {
    &&& sites.len()<=ss.len()
    &&& if groups.len()==0 { sites.len()==0 && a==b } else {
        &&& groups[0].from==0 && groups[0].pre==a
        &&& groups.last().to==sites.len() && groups.last().post==b
    }
    &&& forall |k:int| 0<=k<groups.len() ==> ({
        let r=#[trigger] groups[k];
        &&& 0<=r.from<r.to<=sites.len() && entered(r.pre,r.post)
        &&& prefix(r.post.code,b.code)
        &&& steps(r.pre,r.post,span(ss,r.from,r.to,r.pre.scope))
        &&& k>0 ==> (groups[k-1].to==r.from && groups[k-1].post==r.pre)
    })
    &&& forall |k:int,j:int| 0<=k<j<groups.len() ==>
        (#[trigger] groups[k]).post.code.len()<=(#[trigger] groups[j]).pre.code.len()
    &&& forall |k:int,j:int| 0<=k<groups.len() && groups[k].from<=j<groups[k].to ==>
        group_site(#[trigger] groups[k],#[trigger] sites[j])
}

pub(crate) open spec fn layout_image(layout:LayoutBlock,a:Gen) -> Gen {
    if layout.runs.len()==0 {a} else {layout.runs.last().post}
}

pub(super) proof fn group_image(ss:Seq<Stmt>,sites:Seq<LayoutSite>,groups:Seq<RunGroup>,a:Gen,b:Gen)
    requires grouped_runs(ss,sites,groups,a,b),
    ensures groups.len()==0 <==> sites.len()==0,
        if groups.len()==0 {a==b} else {groups.last().post==b && 0<=groups.last().from<groups.last().to==sites.len()},
{}

pub(super) proof fn no_groups(ss:Seq<Stmt>,a:Gen)
    ensures grouped_runs(ss,Seq::empty(),Seq::empty(),a,a),
{}

#[verifier::spinoff_prover]
pub(super) proof fn append_group(ss:Seq<Stmt>,sites:Seq<LayoutSite>,groups:Seq<RunGroup>,a:Gen,b:Gen,f:Gen,p:LayoutSite)
    requires grouped_runs(ss,sites,groups,a,b), sites.len()<ss.len(), entered(b,f),
        steps(b,f,one(ss[sites.len() as int],b.scope)), p.left==b.code.len(), p.right==f.code.len(),
    ensures grouped_runs(ss,sites.push(p),groups.push(RunGroup {from:sites.len() as int,to:sites.len() as int+1,pre:b,post:f}),a,f),
{
    let n=groups.len() as int;
    let i=sites.len() as int;
    let r=RunGroup {from:i,to:i+1,pre:b,post:f};
    let next=groups.push(r);
    let positions=sites.push(p);
    assert(next.last()==r);
    span_one(ss,i,b.scope);
    assert forall |k:int| 0<=k<next.len() implies ({
        let g=#[trigger] next[k];
        &&& 0<=g.from<g.to<=positions.len() && entered(g.pre,g.post)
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
        group_site(#[trigger] next[k],#[trigger] positions[j]) by {
        if k==n { assert(positions[j]==p); }
        else { assert(next[k]==groups[k] && positions[j]==sites[j]); }
    }
}

#[verifier::spinoff_prover]
pub(super) proof fn fuse_group(ss:Seq<Stmt>,sites:Seq<LayoutSite>,groups:Seq<RunGroup>,a:Gen,b:Gen,f:Gen,p:LayoutSite)
    requires grouped_runs(ss,sites,groups,a,b), 0<groups.len(), sites.len()<ss.len(),
        ({let r=groups.last();
            &&& entered(r.pre,f) && f.code.len()==b.code.len()==r.pre.code.len()+1
            &&& steps(r.pre,f,span(ss,r.from,sites.len() as int+1,r.pre.scope))
            &&& group_site(r,p)
        }),
    ensures grouped_runs(ss,sites.push(p),groups.update(groups.len()-1,RunGroup {
        to:sites.len() as int+1,post:f,..groups.last()
    }),a,f),
{
    let n=groups.len()-1;
    let r=groups.last();
    let new=RunGroup {to:sites.len() as int+1,post:f,..r};
    let next=groups.update(n,new);
    let positions=sites.push(p);
    assert(r==groups[n] && next.last()==new);
    assert forall |k:int| 0<=k<next.len() implies ({
        let g=#[trigger] next[k];
        &&& 0<=g.from<g.to<=positions.len() && entered(g.pre,g.post)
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
        group_site(#[trigger] next[k],#[trigger] positions[j]) by {
        assert(next[k].pre==groups[k].pre && next[k].post.code.len()==groups[k].post.code.len());
        if j<sites.len() { assert(sites[j]==positions[j] && j<groups[k].to); }
        else { assert(k==n && positions[j]==p); }
    }
}

// The grouped edge at each mapped position is available independently
// of execution from the block's entry, including after a backward goto.
pub(super) proof fn group_at(ss:Seq<Stmt>,sites:Seq<LayoutSite>,groups:Seq<RunGroup>,a:Gen,b:Gen,i:int)
    -> (r:RunGroup)
    requires grouped_runs(ss,sites,groups,a,b), 0<=i<sites.len(),
    ensures r.from<=i<r.to && group_site(r,sites[i]), entered(r.pre,r.post), prefix(r.post.code,b.code),
        steps(r.pre,r.post,span(ss,r.from,r.to,r.pre.scope)),
{
    assert(groups.last()==groups[groups.len()-1]);
    first_cover(groups,i,groups.len() as int);
    let k=choose |k:int| 0<=k<groups.len() && (#[trigger] groups[k]).to>i
        && forall |j:int| 0<=j<k ==> (#[trigger] groups[j]).to<=i;
    assert(0<=k<groups.len() && groups[k].to>i);
    if k>0 { assert(groups[k-1].to<=i); }
    groups[k]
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

pub(super) proof fn run_from_group_position(ss:Seq<Stmt>,sites:Seq<LayoutSite>,groups:Seq<RunGroup>,a:Gen,b:Gen,
    k:int,i:int,x:Ctx,code:Seq<u32>,c:Snapshot,to:int,g:Scope,s:Store) -> (d:Snapshot)
    requires grouped_runs(ss,sites,groups,a,b), 0<=k<groups.len(), groups[k].from<=i<groups[k].to,
        halts(groups[k].pre,groups[k].post,x,code,c,to),
        span(ss,groups[k].from,i,groups[k].pre.scope)(x,store(groups[k].pre,x,c))==Some((g,Outcome::Normal,s)),
        span(ss,i,groups[k].to,g)(x,s).is_some(),
    ensures ({
        let r=groups[k];
        let (h,o,t)=span(ss,i,r.to,g)(x,s).unwrap();
        &&& c.3==sites[i].left
        &&& arrived(r.pre,r.post,x,code,c,d,o,t,to)
        &&& o is Normal ==> d.3==sites[i].right && h==r.post.scope
    }),
{
    let r=groups[k];
    let start=store(r.pre,x,c);
    span_resume(ss,r.from,i,r.to,r.pre.scope,x,start,g,s);
    let out=span(ss,i,r.to,g)(x,s).unwrap();
    assert(stepped(r.pre,r.post,x,code,c,to,out));
    choose |d:Snapshot| #[trigger] arrived(r.pre,r.post,x,code,c,d,out.1,out.2,to)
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
