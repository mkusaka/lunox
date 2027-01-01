//! Erased source positions emitted by the statement kernels. A path alternates
//! statement and child-block indices; PC aliases are permitted for LOADNIL fusion.
use super::*;

verus! {
pub(crate) struct LayoutBlock {
    pub left: int,
    pub right: int,
    pub sites: Seq<LayoutSite>,
    pub runs: Seq<RunGroup>,
}

pub(crate) struct LayoutSite {
    pub left: int,
    pub right: int,
    pub blocks: Seq<LayoutBlock>,
    pub mark: Option<(String,goto_lowering::kernels::Label)>,
    pub jump: Option<goto_lowering::SiteOrigin>,
}

pub(crate) open spec fn empty_layout(pc:int) -> LayoutBlock {
    LayoutBlock {left:pc,right:pc,sites:Seq::empty(),runs:Seq::empty()}
}

pub(crate) open spec fn child_at(l:LayoutBlock,lo:int,hi:int) -> bool {
    lo<=l.left<=l.right<=hi
}

pub(crate) open spec fn layout_site(st:Stmt,p:LayoutSite) -> bool
    decreases st,
{
    &&& p.left<=p.right
    &&& match st {
        Stmt::Label(name) => p.mark.is_some() && p.left==p.right
            && p.mark.unwrap().0@==name@ && p.mark.unwrap().1.pc==p.left
            && p.mark.unwrap().1.marked@==Some(p.left as usize),
        _ => p.mark.is_none(),
    }
    &&& match st {
        Stmt::Goto(name) => p.jump.is_some() && ({let o=p.jump.unwrap();
            o.name==name@ && o.level<=o.top && o.scope<o.depth && p.right==p.left+2
                && o.pc==p.left+if o.level<o.top {1int} else {0int}
        }),
        _ => p.jump.is_none(),
    }
    &&& match st {
        Stmt::Do(b) | Stmt::While(_,b) | Stmt::Repeat(b,_) | Stmt::For(_,_,_,_,b) | Stmt::ForIn(_,_,b) =>
            p.blocks.len()==1 && child_at(p.blocks[0],p.left,p.right) && layout_block(b,p.blocks[0]),
        Stmt::If(bs,tail) => p.blocks.len()==bs@.len()+1
            && child_at(p.blocks[bs@.len() as int],p.left,p.right) && layout_block(tail,p.blocks[bs@.len() as int])
            && forall |i:int| 0<=i<bs@.len() ==> child_at(#[trigger] p.blocks[i],p.left,p.right)
                && layout_block(bs@[i].1,p.blocks[i]),
        _ => p.blocks.len()==0,
    }
}

pub(crate) open spec fn ordered_sites(s:Seq<LayoutSite>) -> bool {
    forall |i:int,j:int| 0<=i<j<s.len() ==> (#[trigger] s[i]).left<=(#[trigger] s[j]).left && s[i].right<=s[j].right
}

// A fused LOADNIL can cover a second statement at the same word, but a
// zero-width label always shares its PC with the following entry or epilogue.
pub(crate) open spec fn adjoining(a:LayoutSite,b:LayoutSite) -> bool {
    a.right==b.left || (a.left==b.left && a.right==b.right && a.right==a.left+1)
}

pub(crate) open spec fn tiled_sites(s:Seq<LayoutSite>,left:int,right:int) -> bool {
    if s.len()==0 { left==right } else {
        &&& s[0].left==left && s.last().right==right
        &&& forall |i:int| 1<=i<s.len() ==> adjoining(s[i-1],#[trigger] s[i])
    }
}

pub(crate) open spec fn layout_block(b:Block,l:LayoutBlock) -> bool
    decreases b,
{
    l.left<=l.right && l.sites.len()==b@.len() && ordered_sites(l.sites) && tiled_sites(l.sites,l.left,l.right)
        && forall |i:int| 0<=i<b@.len() ==> ({
            let p=#[trigger] l.sites[i];
            l.left<=p.left<=p.right<=l.right && layout_site(b@[i],p)
        })
}

pub(crate) closed spec fn layout_at(l:LayoutBlock,path:Seq<int>) -> Option<LayoutSite>
    decreases path.len(),
{
    if path.len()==0 || !(0<=path[0]<l.sites.len()) { None }
    else {
        let s=l.sites[path[0]];
        if path.len()==1 { Some(s) }
        else if 0<=path[1]<s.blocks.len() { layout_at(s.blocks[path[1]],path.skip(2)) }
        else { None }
    }
}

pub(crate) open spec fn layout_pc(l:LayoutBlock,path:Seq<int>) -> Option<int> {
    match layout_at(l,path) { Some(site) => Some(site.left), None => None }
}

closed spec fn source_child(st:Stmt,i:int) -> Option<Block> {
    match st {
        Stmt::Do(b) | Stmt::While(_,b) | Stmt::Repeat(b,_) | Stmt::For(_,_,_,_,b) | Stmt::ForIn(_,_,b) =>
            if i==0 { Some(b) } else { None },
        Stmt::If(bs,tail) => if 0<=i<bs@.len() { Some(bs@[i].1) } else if i==bs@.len() { Some(tail) } else { None },
        _ => None,
    }
}

pub(crate) closed spec fn source_at(b:Block,path:Seq<int>) -> Option<Stmt>
    decreases path.len(),
{
    if path.len()==0 || !(0<=path[0]<b@.len()) { None }
    else {
        let st=b@[path[0]];
        if path.len()==1 { Some(st) }
        else if let Some(child)=source_child(st,path[1]) { source_at(child,path.skip(2)) }
        else { None }
    }
}

// Proper enclosing blocks of a statement path, inner to outer. The
// root is the declaring block and is not a crossed boundary.
pub(crate) closed spec fn enclosing_blocks(b:Block,path:Seq<int>) -> Seq<Block>
    decreases path.len(),
{
    if path.len()>1 && 0<=path[0]<b.len() {
        if let Some(child)=source_child(b@[path[0]],path[1]) {
            enclosing_blocks(child,path.skip(2)).push(child)
        } else {Seq::empty()}
    } else {Seq::empty()}
}

pub(crate) proof fn source_at_root(b:Block,i:int)
    requires 0<=i<b.len(),
    ensures source_at(b,seq![i])==Some(b@[i]),
{}

pub(crate) proof fn layout_lookup(b:Block,l:LayoutBlock,path:Seq<int>)
    requires layout_block(b,l),
    ensures layout_at(l,path).is_some()==source_at(b,path).is_some(),
        layout_map(l).dom().contains(path)==source_at(b,path).is_some(),
        layout_at(l,path).is_some() ==> ({ let site=layout_at(l,path).unwrap();
            layout_site(source_at(b,path).unwrap(),site) && l.left<=site.left<=site.right<=l.right
            && layout_map(l)[path]==site.left }),
    decreases path.len(),
{
    if path.len()>1 && 0<=path[0]<b@.len() {
        let st=b@[path[0]];
        let site=l.sites[path[0]];
        let j=path[1];
        assert(source_child(st,j).is_some() == (0<=j<site.blocks.len()));
        if let Some(child)=source_child(st,j) {
            assert(child_at(site.blocks[j],site.left,site.right));
            assert(layout_block(child,site.blocks[j]));
            layout_lookup(child,site.blocks[j],path.skip(2));
        }
    }
}

pub(crate) proof fn layout_mark(b:Block,l:LayoutBlock,path:Seq<int>) -> (pair:(String,goto_lowering::kernels::Label))
    requires layout_block(b,l), source_at(b,path).is_some(), source_at(b,path).unwrap() is Label,
    ensures pair==layout_at(l,path).unwrap().mark.unwrap(), pair.0@==source_at(b,path).unwrap()->Label_0@,
        layout_map(l).dom().contains(path) && pair.1.pc as int==layout_map(l)[path] && pair.1.marked@==Some(pair.1.pc),
{
    layout_lookup(b,l,path);
    layout_at(l,path).unwrap().mark.unwrap()
}

pub(crate) proof fn label_resume_pc(b:Block,l:LayoutBlock,i:int)
    requires layout_block(b,l), 0<=i<b.len(), b@[i] is Label,
    ensures layout_at(l,seq![i])==Some(l.sites[i]),
        layout_map(l)[seq![i]]==if i+1==b.len() {l.right} else {l.sites[i+1].left},
{
    source_at_root(b,i);
    layout_lookup(b,l,seq![i]);
    assert(layout_at(l,seq![i])==Some(l.sites[i]));
    if i+1==b.len() { assert(l.sites[i]==l.sites.last()); }
    else { assert(adjoining(l.sites[i],l.sites[i+1])); }
}

pub(crate) closed spec fn layout_map(l:LayoutBlock) -> IMap<Seq<int>,int> {
    IMap::new(|path:Seq<int>| layout_pc(l,path).is_some(), |path:Seq<int>| layout_pc(l,path).unwrap())
}

pub(super) proof fn layout_append(b:Block,sites:Seq<LayoutSite>,l:LayoutBlock,p:LayoutSite)
    requires l.left<=l.right, l.sites==sites.push(p), sites.len()<b@.len(),
        layout_site(b@[sites.len() as int],p), l.left<=p.left<=p.right<=l.right,
        ordered_sites(sites), sites.len()>0 ==> sites.last().left<=p.left && sites.last().right<=p.right,
        forall |i:int| 0<=i<sites.len() ==> ({
            let q=#[trigger] sites[i]; l.left<=q.left<=q.right<=l.right && layout_site(b@[i],q)
        }),
    ensures ordered_sites(l.sites), forall |i:int| 0<=i<l.sites.len() ==> ({
        let q=#[trigger] l.sites[i]; l.left<=q.left<=q.right<=l.right && layout_site(b@[i],q)
    }),
{
    assert forall |i:int| 0<=i<l.sites.len() implies ({
        let q=#[trigger] l.sites[i]; l.left<=q.left<=q.right<=l.right && layout_site(b@[i],q)
    }) by { if i==sites.len() { assert(l.sites[i]==p); } else { assert(l.sites[i]==sites[i]); } }
    assert forall |i:int,j:int| 0<=i<j<l.sites.len() implies
        (#[trigger] l.sites[i]).left<=(#[trigger] l.sites[j]).left && l.sites[i].right<=l.sites[j].right by {
        if j==sites.len() {
            assert(l.sites[i]==sites[i] && l.sites[j]==p && sites.last()==sites[sites.len()-1]);
        } else { assert(l.sites[i]==sites[i] && l.sites[j]==sites[j]); }
    }
}

pub(super) proof fn tile_append(s:Seq<LayoutSite>,p:LayoutSite,left:int,right:int)
    requires tiled_sites(s,left,right),
        if s.len()==0 {p.left==left} else {adjoining(s.last(),p)},
    ensures tiled_sites(s.push(p),left,p.right),
{
    let t=s.push(p);
    assert(t.last()==p);
    assert forall |i:int| 1<=i<t.len() implies adjoining(t[i-1],#[trigger] t[i]) by {
        if i==s.len() { assert(t[i-1]==s.last()); }
        else { assert(t[i-1]==s[i-1] && t[i]==s[i]); }
    }
}

pub(super) proof fn layout_finish(b:Block,l:LayoutBlock)
    requires l.left<=l.right, l.sites.len()==b@.len(), ordered_sites(l.sites), tiled_sites(l.sites,l.left,l.right),
        forall |i:int| 0<=i<l.sites.len() ==> ({
            let p=#[trigger] l.sites[i]; l.left<=p.left<=p.right<=l.right && layout_site(b@[i],p)
        }),
    ensures layout_block(b,l),
{
}

pub(super) proof fn layout_fused(st:Stmt,p:LayoutSite)
    requires st is Local || st is Assign, layout_site(st,p), p.left+1==p.right,
    ensures layout_site(st,LayoutSite {left:p.left-1,right:p.right-1,..p}),
{
}
}
