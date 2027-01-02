//! Erased source positions emitted by the statement kernels. A path alternates
//! statement and child-block indices; PC aliases are permitted for LOADNIL fusion.
use super::*;

verus! {
// A non-short-circuit operand reuses a lexical local or occupies one temporary.
pub(crate) open spec fn simple_operand(e:Expr) -> bool {
    !(bare(e) is Chain) && (!(bare(e) is Binary)
        || bare(e)->Binary_0@!="and"@ && bare(e)->Binary_0@!="or"@)
}

pub(crate) open spec fn after_operand(g:Scope,e:Expr,base:int) -> int {
    base + if reads_local(e,g) {0int} else {1int}
}

// Neither side can become the numeric constant of an immediate or K form.
pub(crate) open spec fn arithmetic_table_rhs(e:Expr) -> bool {
    e is Binary && event(e->Binary_0@).is_some() && simple_operand(*e->Binary_1)
        && folding::unfolded_number(*e->Binary_1).is_none() && *e->Binary_2 is Table
}

pub(crate) closed spec fn rhs_table_width(a:Gen,b:Gen,e:Expr,base:int) -> bool {
    let rhs=after_operand(a.scope,*e->Binary_1,base);
    exists |pc:int| a.code.len()<=pc<b.code.len() && tag(#[trigger] b.code[pc])==19
        && a_of(b.code[pc])==rhs
        && table_lowering::batch_width(a_of(b.code[pc]))==table_lowering::batch_width(rhs)
}

pub(crate) proof fn record_rhs_table_width(a:Gen,left:Gen,right:Gen,b:Gen,e:Expr,base:int)
    requires arithmetic_table_rhs(e), grows(a,left), grows(left,right), grows(right,b),
        table_lowering::header_slot(left,right,after_operand(a.scope,*e->Binary_1,base)),
    ensures rhs_table_width(a,b,e,base),
{
    let pc=left.code.len() as int;
    reveal(rhs_table_width);
    assert(b.code[pc]==right.code[pc]);
}

pub(crate) struct LayoutBlock {
    pub left: int,
    pub right: int,
    pub sites: Seq<LayoutSite>,
    pub runs: Seq<RunGroup>,
    pub labels: Set<(String,goto_lowering::kernels::Label)>,
    pub owner: Option<usize>,
    pub pending: ISet<goto_lowering::SiteOrigin>,
}

pub(crate) struct LayoutSite {
    pub left: int,
    pub right: int,
    pub blocks: Seq<LayoutBlock>,
    pub mark: Option<(String,goto_lowering::kernels::Label)>,
    pub jump: Option<goto_lowering::SiteOrigin>,
    pub jump_words: Option<(Gen,Gen)>,
}

pub(crate) open spec fn empty_layout(pc:int) -> LayoutBlock {
    LayoutBlock {left:pc,right:pc,sites:Seq::empty(),runs:Seq::empty(),labels:Set::empty(),owner:None,pending:ISet::empty()}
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
        Stmt::Goto(name) => p.jump.is_some() && p.jump_words.is_some() && ({
            let o=p.jump.unwrap(); let (a,b)=p.jump_words.unwrap();
            &&& o.name==name@ && o.level<=o.top && o.scope<o.depth && p.right==p.left+2
            &&& o.pc==p.left+if o.level<o.top {1int} else {0int}
            &&& a.top==o.top && a.code.len()==p.left && b.code.len()==p.right
            &&& goto_lowering::goto_words(a,b,o.level as int,o.pc as int)
        }),
        _ => p.jump.is_none() && p.jump_words.is_none(),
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

pub(crate) closed spec fn site_goto(p:LayoutSite,o:goto_lowering::SiteOrigin) -> bool {
    p.jump==Some(o) || exists |j:int| 0<=j<p.blocks.len() && (#[trigger] p.blocks[j]).pending.contains(o)
}

pub(crate) closed spec fn block_goto(sites:Seq<LayoutSite>,o:goto_lowering::SiteOrigin) -> bool {
    exists |j:int| 0<=j<sites.len() && #[trigger] site_goto(sites[j],o)
}

pub(super) proof fn goto_in_site(p:LayoutSite,o:goto_lowering::SiteOrigin,j:int)
    requires p.jump==Some(o) || 0<=j<p.blocks.len() && p.blocks[j].pending.contains(o),
    ensures site_goto(p,o),
{}

pub(super) proof fn goto_in_block(sites:Seq<LayoutSite>,i:int,o:goto_lowering::SiteOrigin)
    requires 0<=i<sites.len(), site_goto(sites[i],o),
    ensures block_goto(sites,o),
{}

pub(super) proof fn goto_site_index(sites:Seq<LayoutSite>,o:goto_lowering::SiteOrigin) -> (i:int)
    requires block_goto(sites,o),
    ensures 0<=i<sites.len(), site_goto(sites[i],o),
{ choose |i:int| 0<=i<sites.len() && #[trigger] site_goto(sites[i],o) }

pub(crate) open spec fn bound_goto(labels:Set<(String,goto_lowering::kernels::Label)>,o:goto_lowering::SiteOrigin) -> bool {
    exists |p:(String,goto_lowering::kernels::Label)| #[trigger] labels.contains(p) && p.1.origins@.contains(o)
}

pub(crate) open spec fn pending_at(sites:Seq<LayoutSite>,owner:Option<usize>) -> ISet<goto_lowering::SiteOrigin> {
    ISet::new(|o:goto_lowering::SiteOrigin| block_goto(sites,o) && owner!=Some(o.scope))
}

pub(crate) open spec fn pending_recorded(l:LayoutBlock,s:Seq<goto_lowering::kernels::Labels>) -> bool {
    forall |o:goto_lowering::SiteOrigin| #[trigger] l.pending.contains(o) ==> goto_lowering::stack_holds(s,o)
}

pub(super) proof fn carry_pending(l:LayoutBlock,a:Seq<goto_lowering::kernels::Labels>,b:Seq<goto_lowering::kernels::Labels>)
    requires pending_recorded(l,a), goto_lowering::kept_label_stack(a,b),
    ensures pending_recorded(l,b),
{
    assert forall |o:goto_lowering::SiteOrigin| #[trigger] l.pending.contains(o) implies goto_lowering::stack_holds(b,o) by {
        goto_lowering::retain_site(a,b,o);
    }
}

pub(super) proof fn carry_blocks(blocks:Seq<LayoutBlock>,a:Seq<goto_lowering::kernels::Labels>,b:Seq<goto_lowering::kernels::Labels>)
    requires goto_lowering::kept_label_stack(a,b), forall |j:int| 0<=j<blocks.len() ==> pending_recorded(#[trigger] blocks[j],a),
    ensures forall |j:int| 0<=j<blocks.len() ==> pending_recorded(#[trigger] blocks[j],b),
{
    assert forall |j:int| 0<=j<blocks.len() implies pending_recorded(#[trigger] blocks[j],b) by {
        carry_pending(blocks[j],a,b);
    }
}

pub(crate) open spec fn site_recorded(p:LayoutSite,s:Seq<goto_lowering::kernels::Labels>) -> bool {
    forall |o:goto_lowering::SiteOrigin| #[trigger] site_goto(p,o) ==> goto_lowering::stack_holds(s,o)
}

pub(super) proof fn record_site(p:LayoutSite,s:Seq<goto_lowering::kernels::Labels>)
    requires p.jump.is_some() ==> goto_lowering::stack_holds(s,p.jump.unwrap()),
        forall |j:int| 0<=j<p.blocks.len() ==> pending_recorded(#[trigger] p.blocks[j],s),
    ensures site_recorded(p,s),
{
    assert forall |o:goto_lowering::SiteOrigin| #[trigger] site_goto(p,o) implies goto_lowering::stack_holds(s,o) by {
        if p.jump!=Some(o) {
            let j=choose |j:int| 0<=j<p.blocks.len() && (#[trigger] p.blocks[j]).pending.contains(o);
        }
    }
}

pub(super) open spec fn block_recorded(sites:Seq<LayoutSite>,s:Seq<goto_lowering::kernels::Labels>) -> bool {
    forall |o:goto_lowering::SiteOrigin| #[trigger] block_goto(sites,o) ==> goto_lowering::stack_holds(s,o)
}

pub(super) proof fn empty_recorded(s:Seq<goto_lowering::kernels::Labels>)
    ensures block_recorded(Seq::empty(),s),
{}

pub(super) proof fn record_append(sites:Seq<LayoutSite>,p:LayoutSite,a:Seq<goto_lowering::kernels::Labels>,b:Seq<goto_lowering::kernels::Labels>)
    requires block_recorded(sites,a), goto_lowering::kept_label_stack(a,b), site_recorded(p,b),
    ensures block_recorded(sites.push(p),b),
{
    let all=sites.push(p);
    assert forall |o:goto_lowering::SiteOrigin| #[trigger] block_goto(all,o) implies goto_lowering::stack_holds(b,o) by {
        let k=choose |k:int| 0<=k<all.len() && #[trigger] site_goto(all[k],o);
        if k<sites.len() {
            assert(all[k]==sites[k]);
            assert(block_goto(sites,o));
            goto_lowering::retain_site(a,b,o);
        } else { assert(all[k]==p); }
    }
}

pub(super) proof fn record_close(body:Block,l:LayoutBlock,before:Seq<goto_lowering::kernels::Labels>,after:Seq<goto_lowering::kernels::Labels>,end:int)
    requires block_recorded(l.sites,before), l.pending==pending_at(l.sites,l.owner), goto_lowering::label_stack(before,end),
        before.len()<=usize::MAX,
        l.owner.is_some()==declares_label(body@), l.sites.len()==body.len(), goto_lowering::layout_targets(body@,l.sites,l.labels),
        if l.owner.is_some() {
            before.len()>0 && l.owner==Some((before.len()-1) as usize)
                && after==before.drop_last() && l.labels==before.last().entries@.to_set()
        } else { after==before && l.labels==Set::<(String,goto_lowering::kernels::Label)>::empty() },
    ensures pending_recorded(l,after),
        forall |o:goto_lowering::SiteOrigin| #[trigger] block_goto(l.sites,o) ==> ({
            &&& (l.owner==Some(o.scope))==label_index(body@,o.name).is_some()
            &&& l.owner==Some(o.scope) ==> bound_goto(l.labels,o)
        }),
{
    assert forall |o:goto_lowering::SiteOrigin| #[trigger] l.pending.contains(o) implies goto_lowering::stack_holds(after,o) by {
        assert(block_goto(l.sites,o));
        if l.owner.is_some() { assert(after[o.scope as int]==before[o.scope as int]); }
    }
    assert forall |o:goto_lowering::SiteOrigin| #[trigger] block_goto(l.sites,o) implies ({
        &&& (l.owner==Some(o.scope))==label_index(body@,o.name).is_some()
        &&& l.owner==Some(o.scope) ==> bound_goto(l.labels,o)
    }) by {
        assert(goto_lowering::stack_holds(before,o));
        if l.owner.is_some() {
            let i=l.owner.unwrap() as int;
            assert(before.len()>0 && i==before.len()-1);
            assert(before.last()==before[before.len()-1]);
            goto_lowering::target_row(body@,l.sites,before.last(),o.name);
            if o.scope==i { goto_lowering::held_name(before.last(),o,end); goto_lowering::bind_recorded(before.last(),o); }
            else { assert(!goto_lowering::has_label(before[i].entries@,o.name)); }
        } else {
            label_index_view(body@,o.name);
            label_declared_view(body@);
        }
    }
}

pub(crate) open spec fn layout_block(b:Block,l:LayoutBlock) -> bool
    decreases b,
{
    l.left<=l.right && l.sites.len()==b@.len() && ordered_sites(l.sites) && tiled_sites(l.sites,l.left,l.right)
        && l.pending==pending_at(l.sites,l.owner)
        && (forall |o:goto_lowering::SiteOrigin| #[trigger] block_goto(l.sites,o) ==> ({
            &&& (l.owner==Some(o.scope))==label_index(b@,o.name).is_some()
            &&& l.owner==Some(o.scope) ==> bound_goto(l.labels,o)
        }))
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

pub(crate) proof fn root_goto_bound(b:Block,l:LayoutBlock,i:int,o:goto_lowering::SiteOrigin)
    requires layout_block(b,l), 0<=i<b.len(), l.sites[i].jump==Some(o), label_index(b@,o.name).is_some(),
    ensures bound_goto(l.labels,o),
{
    assert(site_goto(l.sites[i],o));
    assert(block_goto(l.sites,o));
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
        l.pending==pending_at(l.sites,l.owner),
        forall |o:goto_lowering::SiteOrigin| #[trigger] block_goto(l.sites,o) ==> ({
            &&& (l.owner==Some(o.scope))==label_index(b@,o.name).is_some()
            &&& l.owner==Some(o.scope) ==> bound_goto(l.labels,o)
        }),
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
