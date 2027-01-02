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
    pub routes: IMap<goto_lowering::SiteOrigin,Seq<int>>,
    pub image: Option<BlockImage>,
    pub closed: Option<Gen>,
}

pub(crate) struct BlockImage {
    pub entry: Gen,
    pub patched: Seq<u32>,
    pub repeat: bool,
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
    LayoutBlock {left:pc,right:pc,sites:Seq::empty(),runs:Seq::empty(),labels:Set::empty(),owner:None,
        pending:ISet::empty(),routes:IMap::empty(),image:None,closed:None}
}

pub(crate) open spec fn child_at(l:LayoutBlock,lo:int,hi:int) -> bool {
    lo<=l.left<=l.right<=hi
}

pub(crate) open spec fn layout_site(st:Stmt,p:LayoutSite) -> bool
    decreases st,
{
    &&& p.left<=p.right
    &&& (st is CloseLocal ==> st->CloseLocal_2<st->CloseLocal_0.len())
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

pub(super) proof fn only_child_pending(p:LayoutSite,o:goto_lowering::SiteOrigin)
    requires p.jump.is_none(), p.blocks.len()==1, site_goto(p,o),
    ensures p.blocks[0].pending.contains(o),
{}

pub(super) proof fn empty_site_no_goto(p:LayoutSite,o:goto_lowering::SiteOrigin)
    requires p.jump.is_none(), p.blocks.len()==0,
    ensures !site_goto(p,o),
{}

pub(super) proof fn label_site_no_goto(st:Stmt,p:LayoutSite,o:goto_lowering::SiteOrigin)
    requires layout_site(st,p), st is Label,
    ensures !site_goto(p,o),
{}

pub(crate) closed spec fn block_goto(sites:Seq<LayoutSite>,o:goto_lowering::SiteOrigin) -> bool {
    exists |j:int| 0<=j<sites.len() && #[trigger] site_goto(sites[j],o)
}

pub(crate) open spec fn outward_children(children:Seq<LayoutBlock>) -> ISet<goto_lowering::SiteOrigin> {
    ISet::new(|o:goto_lowering::SiteOrigin| exists |j:int| 0<=j<children.len() && (#[trigger] children[j]).pending.contains(o))
}

pub(crate) open spec fn outward_site(p:LayoutSite) -> ISet<goto_lowering::SiteOrigin> {
    ISet::new(|o:goto_lowering::SiteOrigin| site_goto(p,o))
}

pub(crate) open spec fn outward_sites(sites:Seq<LayoutSite>) -> ISet<goto_lowering::SiteOrigin> {
    ISet::new(|o:goto_lowering::SiteOrigin| block_goto(sites,o))
}

pub(super) proof fn same_outward_site(a:LayoutSite,b:LayoutSite)
    requires a.jump==b.jump, a.blocks==b.blocks,
    ensures outward_site(a)==outward_site(b),
{
    assert(outward_site(a) =~= outward_site(b));
}

pub(super) proof fn new_site_records(before:Seq<goto_lowering::kernels::Labels>,after:Seq<goto_lowering::kernels::Labels>,p:LayoutSite)
    requires if p.jump.is_some() { goto_lowering::records_from(before,after,ISet::empty().insert(p.jump.unwrap())) }
        else { goto_lowering::records_from(before,after,outward_children(p.blocks)) },
        p.jump.is_some() ==> p.blocks.len()==0,
    ensures goto_lowering::records_from(before,after,outward_site(p)),
{
    if let Some(o)=p.jump { assert(outward_site(p) =~= ISet::empty().insert(o)); }
    else { assert(outward_site(p) =~= outward_children(p.blocks)); }
}

pub(super) proof fn new_child_records(a:Seq<goto_lowering::kernels::Labels>,b:Seq<goto_lowering::kernels::Labels>,c:Seq<goto_lowering::kernels::Labels>,ls:Seq<LayoutBlock>,p:LayoutBlock)
    requires goto_lowering::records_from(a,b,outward_children(ls)), goto_lowering::records_from(b,c,p.pending),
    ensures goto_lowering::records_from(a,c,outward_children(ls.push(p))),
{
    let next=ls.push(p);
    let more=outward_children(ls).union(p.pending);
    goto_lowering::records_join(a,b,c,outward_children(ls),p.pending);
    assert(outward_children(next) =~= more) by {
        assert forall |o:goto_lowering::SiteOrigin| #[trigger] outward_children(next).contains(o) == more.contains(o) by {
            if outward_children(next).contains(o) {
                let j=choose |j:int| 0<=j<next.len() && (#[trigger] next[j]).pending.contains(o);
                if j==ls.len() { assert(next[j]==p); } else { assert(next[j]==ls[j]); }
            }
            if outward_children(ls).contains(o) {
                let j=choose |j:int| 0<=j<ls.len() && (#[trigger] ls[j]).pending.contains(o);
                assert(next[j]==ls[j]);
            }
            if p.pending.contains(o) { assert(next[ls.len() as int]==p); }
        }
    }
}

pub(super) proof fn new_group_records(a:Seq<goto_lowering::kernels::Labels>,b:Seq<goto_lowering::kernels::Labels>,c:Seq<goto_lowering::kernels::Labels>,ls:Seq<LayoutSite>,p:LayoutSite)
    requires goto_lowering::records_from(a,b,outward_sites(ls)), goto_lowering::records_from(b,c,outward_site(p)),
    ensures goto_lowering::records_from(a,c,outward_sites(ls.push(p))),
{
    let next=ls.push(p);
    let more=outward_sites(ls).union(outward_site(p));
    goto_lowering::records_join(a,b,c,outward_sites(ls),outward_site(p));
    assert(outward_sites(next) =~= more) by {
        assert forall |o:goto_lowering::SiteOrigin| #[trigger] outward_sites(next).contains(o) == more.contains(o) by {
            if block_goto(next,o) {
                let j=goto_site_index(next,o);
                if j==ls.len() { assert(next[j]==p); } else {
                    assert(next[j]==ls[j]);
                    goto_in_block(ls,j,o);
                }
            }
            if block_goto(ls,o) {
                let j=goto_site_index(ls,o);
                assert(next[j]==ls[j]);
                goto_in_block(next,j,o);
            }
            if site_goto(p,o) {
                assert(next[ls.len() as int]==p);
                goto_in_block(next,ls.len() as int,o);
            }
        }
    }
}

pub(super) proof fn goto_site_not_nil(st:Stmt,p:LayoutSite,o:goto_lowering::SiteOrigin)
    requires layout_site(st,p), site_goto(p,o),
    ensures !(st is Local || st is Assign),
{}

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

pub(in super::super) open spec fn park_in(code:Seq<u32>,lo:int,hi:int,o:goto_lowering::SiteOrigin) -> bool {
    let at=goto_lowering::goto_entry(o);
    &&& 0<=lo<=at<=o.pc<hi<=code.len()
    &&& o.level<o.top ==> word(code[at],54,o.level as int,0,0,false)
    &&& tag(code[o.pc as int])==56
}

pub(crate) closed spec fn site_parks(p:LayoutSite,code:Seq<u32>) -> bool {
    forall |o:goto_lowering::SiteOrigin| #[trigger] site_goto(p,o) ==> park_in(code,p.left,p.right,o)
}

pub(crate) closed spec fn pending_parks(l:LayoutBlock,code:Seq<u32>) -> bool {
    forall |o:goto_lowering::SiteOrigin| #[trigger] l.pending.contains(o) ==> park_in(code,l.left,l.right,o)
}

pub(super) proof fn pending_park_words(l:LayoutBlock,code:Seq<u32>,o:goto_lowering::SiteOrigin)
    requires pending_parks(l,code), l.pending.contains(o),
    ensures park_in(code,l.left,l.right,o),
{}

pub(super) proof fn pending_parks_from_words(l:LayoutBlock,code:Seq<u32>)
    requires forall |o:goto_lowering::SiteOrigin| #[trigger] l.pending.contains(o) ==> park_in(code,l.left,l.right,o),
    ensures pending_parks(l,code),
{}

pub(super) proof fn stmt_park_words(p:LayoutSite,code:Seq<u32>)
    requires 0<=p.left<=p.right<=code.len(),
        if p.jump.is_some() { park_in(code,p.left,p.right,p.jump.unwrap()) } else {
            forall |j:int| 0<=j<p.blocks.len() ==> child_at(#[trigger] p.blocks[j],p.left,p.right)
                && pending_parks(p.blocks[j],code)
        },
        p.jump.is_some() ==> p.blocks.len()==0,
    ensures site_parks(p,code),
{
    assert forall |o:goto_lowering::SiteOrigin| #[trigger] site_goto(p,o) implies park_in(code,p.left,p.right,o) by {
        if p.jump!=Some(o) {
            let j=choose |j:int| 0<=j<p.blocks.len() && (#[trigger] p.blocks[j]).pending.contains(o);
            assert(park_in(code,p.blocks[j].left,p.blocks[j].right,o));
        }
    }
}

pub(super) proof fn rebase_pending_parks(l:LayoutBlock,raw:Seq<u32>,code:Seq<u32>)
    requires pending_parks(l,raw), l.right<=code.len(),
        forall |o:goto_lowering::SiteOrigin| #[trigger] l.pending.contains(o) ==> ({
            &&& code[o.pc as int]==raw[o.pc as int]
            &&& code[goto_lowering::goto_entry(o)]==raw[goto_lowering::goto_entry(o)]
        }),
    ensures pending_parks(l,code),
{}

pub(super) proof fn pending_parks_slice(l:LayoutBlock,raw:Seq<u32>,code:Seq<u32>)
    requires pending_parks(l,raw), l.right<=code.len(),
        forall |i:int| l.left<=i<l.right ==> #[trigger] code[i]==raw[i],
    ensures pending_parks(l,code),
{
    assert forall |o:goto_lowering::SiteOrigin| #[trigger] l.pending.contains(o) implies ({
        &&& code[o.pc as int]==raw[o.pc as int]
        &&& code[goto_lowering::goto_entry(o)]==raw[goto_lowering::goto_entry(o)]
    }) by { assert(park_in(raw,l.left,l.right,o)); }
    rebase_pending_parks(l,raw,code);
}

pub(crate) open spec fn recorded_parks(sites:Seq<LayoutSite>,code:Seq<u32>) -> bool {
    forall |j:int| 0<=j<sites.len() ==> site_parks(#[trigger] sites[j],code)
}

pub(super) proof fn append_parks(sites:Seq<LayoutSite>,p:LayoutSite,old:Seq<u32>,code:Seq<u32>)
    requires recorded_parks(sites,old), site_parks(p,code), old.len()<=code.len(),
        forall |j:int| 0<=j<sites.len() ==> (#[trigger] sites[j]).right<=old.len(),
        forall |i:int| 0<=i<old.len() && (tag(old[i])==54 || tag(old[i])==56) ==> #[trigger] code[i]==old[i],
    ensures recorded_parks(sites.push(p),code),
{
    let next=sites.push(p);
    assert forall |j:int| 0<=j<next.len() implies site_parks(#[trigger] next[j],code) by {
        if j<sites.len() {
            let s=sites[j];
            assert(next[j]==s && site_parks(s,old));
            assert forall |o:goto_lowering::SiteOrigin| #[trigger] site_goto(s,o) implies park_in(code,s.left,s.right,o) by {
                assert(park_in(old,s.left,s.right,o));
                let at=goto_lowering::goto_entry(o);
                assert(code[at]==old[at] && code[o.pc as int]==old[o.pc as int]);
            }
        } else { assert(next[j]==p); }
    }
}

pub(super) proof fn patched_parks(l:LayoutBlock,raw:Seq<u32>,stack:Seq<goto_lowering::kernels::Labels>)
    requires recorded_parks(l.sites,raw), pending_recorded(l,stack), l.pending==pending_at(l.sites,l.owner),
        goto_lowering::patched_scope(raw,l.image.unwrap().patched,l.labels),
        goto_lowering::scope_sites(l.labels,raw,l.left as usize),
        goto_lowering::keeps_goto_closes(raw,l.image.unwrap().patched,l.labels),
        forall |o:goto_lowering::SiteOrigin| #[trigger] block_goto(l.sites,o) && l.owner==Some(o.scope) ==> bound_goto(l.labels,o),
        forall |o:goto_lowering::SiteOrigin| #[trigger] goto_lowering::stack_holds(stack,o) ==> ({
            let code=l.image.unwrap().patched;
            &&& code[o.pc as int]==raw[o.pc as int]
            &&& code[goto_lowering::goto_entry(o)]==raw[goto_lowering::goto_entry(o)]
        }),
    ensures recorded_parks(l.sites,l.image.unwrap().patched),
{
    let code=l.image.unwrap().patched;
    goto_lowering::label_patch_width(raw,code,l.labels);
    assert forall |j:int| 0<=j<l.sites.len() implies site_parks(#[trigger] l.sites[j],code) by {
        let p=l.sites[j];
        assert forall |o:goto_lowering::SiteOrigin| #[trigger] site_goto(p,o) implies park_in(code,p.left,p.right,o) by {
            assert(park_in(raw,p.left,p.right,o) && block_goto(l.sites,o));
            if l.owner==Some(o.scope) { goto_lowering::patched_named_words(raw,code,l.labels,l.left as usize,o); }
            else {
                assert(pending_at(l.sites,l.owner).contains(o));
                assert(l.pending.contains(o));
                assert(goto_lowering::stack_holds(stack,o));
                let at=goto_lowering::goto_entry(o);
                assert(code[o.pc as int]==raw[o.pc as int] && code[at]==raw[at]);
            }
        }
    }
}

pub(super) proof fn named_landing_width(b:Block,l:LayoutBlock,i:int,o:goto_lowering::SiteOrigin)
    requires layout_block(b,l), 0<=i<b.len(), site_goto(l.sites[i],o), label_index(b@,o.name).is_some(),
    ensures o.level<=l.image.unwrap().entry.top+goto_lowering::declared_slots(b@,i as nat),
{
    goto_in_block(l.sites,i,o);
    assert(l.owner==Some(o.scope));
    assert(site_frontier(l.sites[i],o.scope,l.image.unwrap().entry.top+goto_lowering::declared_slots(b@,i as nat)));
}

pub(in super::super) proof fn park_in_image(b:Block,l:LayoutBlock,i:int,o:goto_lowering::SiteOrigin)
    requires layout_block(b,l), 0<=i<b.len(), site_goto(l.sites[i],o),
    ensures park_in(l.image.unwrap().patched,l.left,l.right,o),
        l.sites[i].left<=goto_lowering::goto_entry(o)<l.sites[i].right,
{
    let s=l.sites[i];
    assert(park_in(l.image.unwrap().patched,s.left,s.right,o));
}

pub(super) proof fn pending_in_image(b:Block,l:LayoutBlock)
    requires layout_block(b,l),
    ensures pending_parks(l,l.image.unwrap().patched),
{
    let code=l.image.unwrap().patched;
    assert forall |o:goto_lowering::SiteOrigin| #[trigger] l.pending.contains(o) implies park_in(code,l.left,l.right,o) by {
        let j=goto_site_index(l.sites,o);
        assert(park_in(code,l.sites[j].left,l.sites[j].right,o));
    }
}

pub(crate) open spec fn bound_goto(labels:Set<(String,goto_lowering::kernels::Label)>,o:goto_lowering::SiteOrigin) -> bool {
    exists |p:(String,goto_lowering::kernels::Label)| #[trigger] labels.contains(p) && p.1.origins@.contains(o)
}

pub(in super::super) proof fn owned_by_label(labels:Set<(String,goto_lowering::kernels::Label)>,p:(String,goto_lowering::kernels::Label),o:goto_lowering::SiteOrigin)
    requires labels.contains(p),p.1.origins@.contains(o),
    ensures bound_goto(labels,o),
{}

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

pub(crate) closed spec fn site_frontier(p:LayoutSite,owner:usize,width:int) -> bool {
    forall |o:goto_lowering::SiteOrigin| #[trigger] site_goto(p,o) && o.scope==owner ==> o.level<=width
}

pub(super) proof fn record_frontier(p:LayoutSite,s:Seq<goto_lowering::kernels::Labels>,owner:usize,end:int,width:int)
    requires site_recorded(p,s), goto_lowering::label_stack(s,end), owner<s.len(), s[owner as int].frontier==width,
    ensures site_frontier(p,owner,width),
{
    assert forall |o:goto_lowering::SiteOrigin| #[trigger] site_goto(p,o) && o.scope==owner implies o.level<=width by {
        assert(goto_lowering::stack_holds(s,o));
        goto_lowering::held_frontier(s[owner as int],o,owner,end);
    }
}

pub(super) open spec fn block_recorded(sites:Seq<LayoutSite>,s:Seq<goto_lowering::kernels::Labels>) -> bool {
    forall |o:goto_lowering::SiteOrigin| #[trigger] block_goto(sites,o) ==> goto_lowering::stack_holds(s,o)
}

pub(super) proof fn keep_block_recorded(sites:Seq<LayoutSite>,before:Seq<goto_lowering::kernels::Labels>,after:Seq<goto_lowering::kernels::Labels>)
    requires block_recorded(sites,before), goto_lowering::kept_label_stack(before,after),
    ensures block_recorded(sites,after),
{
    assert forall |o:goto_lowering::SiteOrigin| #[trigger] block_goto(sites,o) implies goto_lowering::stack_holds(after,o) by {
        goto_lowering::retain_site(before,after,o);
    }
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

// Patching keeps the register, constant and capture layout of the body.
pub(crate) open spec fn scope_storage(entry:Gen,raw:Gen,done:Gen) -> bool {
    prefix(raw.constants,done.constants) && prefix(raw.captured,done.captured) && raw.outer==done.outer
        && (raw.top==entry.top || raw.top<=raw.stack) && raw.stack<=done.stack
}

// Keep the child image before a parent patches its breaks or adds its
// epilogue. Its run and label certificates remain usable after nesting.
pub(crate) open spec fn emitted_block(b:Block,l:LayoutBlock) -> bool {
    let m=l.image.unwrap();
    let ran=layout_image(l,m.entry);
    let raw=ran.code;
    &&& l.image.is_some() && l.left==m.entry.code.len() && l.right==m.patched.len()<=usize::MAX
    &&& grouped_runs(b@,l.sites,l.runs,m.entry,ran)
    &&& forall |j:int| 0<=j<l.runs.len() ==>
        lexical_at(b@,(#[trigger] l.runs[j]).from as nat,m.entry,l.runs[j].pre)
    &&& forall |j:int| 0<=j<l.sites.len() && l.owner.is_some() ==>
        site_frontier(#[trigger] l.sites[j],l.owner.unwrap(),m.entry.top+goto_lowering::declared_slots(b@,j as nat))
    &&& goto_lowering::jump_ownership(m.entry,ran)
    &&& recorded_parks(l.sites,m.patched)
    &&& goto_lowering::patched_scope(raw,m.patched,l.labels)
    &&& label_history(l) && route_history(l)
    &&& goto_lowering::scope_sites(l.labels,raw,l.left as usize)
    &&& goto_lowering::keeps_goto_closes(raw,m.patched,l.labels)
    &&& goto_lowering::layout_targets(b@,l.sites,l.labels)
    &&& goto_lowering::layout_levels(b@,l.labels,m.repeat,m.entry.top)
    &&& l.closed.is_some() ==> widened(m.entry,l.closed.unwrap()) && scope_departures(m.entry,l.closed.unwrap(),b)
        && goto_lowering::jump_ownership(m.entry,l.closed.unwrap())
        && (l.closed.unwrap().goto_sites==ran.goto_sites && l.closed.unwrap().exits==ran.exits)
        && scope_storage(m.entry,ran,l.closed.unwrap()) && scope_ending(m.entry,l.right,l.closed.unwrap())
        && prefix(m.patched,l.closed.unwrap().code)
        && (b.len()==0 ==> l.closed.unwrap()==m.entry)
        && (declares_closer(b@,b.len() as int) ==> l.right<l.closed.unwrap().code.len())
        && (!declares_label(b@) ==> scope_raw_entry(m.entry,layout_image(l,m.entry),l.closed.unwrap()))
}

pub(crate) closed spec fn added_origin(a:Gen,b:Gen,o:goto_lowering::SiteOrigin) -> bool {
    exists |k:int| a.goto_sites.len()<=k<b.goto_sites.len() && #[trigger] b.goto_sites[k]==o
}

pub(super) proof fn same_origin_delta(a:Gen,b:Gen,c:Gen)
    requires b.goto_sites==c.goto_sites,
    ensures forall |o:goto_lowering::SiteOrigin| #[trigger] added_origin(a,c,o)==added_origin(a,b,o),
{}

pub(super) proof fn no_added_origin(a:Gen,b:Gen)
    requires a.goto_sites==b.goto_sites,
    ensures forall |o:goto_lowering::SiteOrigin| !#[trigger] added_origin(a,b,o),
{}

pub(super) proof fn one_added_origin(a:Gen,b:Gen,site:goto_lowering::SiteOrigin)
    requires b.goto_sites==a.goto_sites.push(site),
    ensures forall |o:goto_lowering::SiteOrigin| #[trigger] added_origin(a,b,o) ==> o==site,
{
    assert forall |o:goto_lowering::SiteOrigin| #[trigger] added_origin(a,b,o) implies o==site by {
        let i=choose |i:int| a.goto_sites.len()<=i<b.goto_sites.len() && #[trigger] b.goto_sites[i]==o;
        assert(i==a.goto_sites.len() && b.goto_sites[i]==site);
    }
}

pub(super) proof fn origin_added(a:Gen,b:Gen,k:int)
    requires a.goto_sites.len()<=k<b.goto_sites.len(),
    ensures added_origin(a,b,b.goto_sites[k]),
{}

pub(super) proof fn origin_widen(a:Gen,b:Gen,pre:Gen,post:Gen,o:goto_lowering::SiteOrigin)
    requires pre.goto_sites.len()<=a.goto_sites.len(), prefix(b.goto_sites,post.goto_sites), added_origin(a,b,o),
    ensures added_origin(pre,post,o),
{
    let k=choose |k:int| a.goto_sites.len()<=k<b.goto_sites.len() && #[trigger] b.goto_sites[k]==o;
    assert(post.goto_sites[k]==o);
}

pub(super) proof fn origin_split(a:Gen,b:Gen,c:Gen,o:goto_lowering::SiteOrigin)
    requires prefix(a.goto_sites,b.goto_sites), prefix(b.goto_sites,c.goto_sites), added_origin(a,c,o),
    ensures added_origin(a,b,o) || added_origin(b,c,o),
{
    let k=choose |k:int| a.goto_sites.len()<=k<c.goto_sites.len() && #[trigger] c.goto_sites[k]==o;
    if k<b.goto_sites.len() { assert(b.goto_sites[k]==o); }
}

pub(crate) closed spec fn child_origin(l:LayoutBlock,o:goto_lowering::SiteOrigin) -> bool {
    l.image.is_some() && added_origin(l.image.unwrap().entry,layout_image(l,l.image.unwrap().entry),o)
}

pub(crate) closed spec fn label_history(l:LayoutBlock) -> bool {
    forall |o:goto_lowering::SiteOrigin| #[trigger] bound_goto(l.labels,o) ==> block_goto(l.sites,o)
}

pub(super) proof fn recorded_label_history(l:LayoutBlock,row:goto_lowering::kernels::Labels)
    requires l.labels==row.entries@.to_set(),
        (forall |o:goto_lowering::SiteOrigin| #[trigger] goto_lowering::row_holds(row,o) ==> outward_sites(l.sites).contains(o)),
    ensures label_history(l),
{
    assert forall |o:goto_lowering::SiteOrigin| #[trigger] bound_goto(l.labels,o) implies block_goto(l.sites,o) by {
        let p=choose |p:(String,goto_lowering::kernels::Label)| #[trigger] l.labels.contains(p) && p.1.origins@.contains(o);
        let j=choose |j:int| 0<=j<row.entries.len() && #[trigger] row.entries@[j]==p;
        goto_lowering::recorded_at(row,j,o);
    }
}

pub(super) proof fn empty_label_history(l:LayoutBlock)
    requires l.labels.is_empty(),
    ensures label_history(l),
{}

pub(crate) closed spec fn child_origins(ls:Seq<LayoutBlock>,o:goto_lowering::SiteOrigin) -> bool {
    exists |j:int| 0<=j<ls.len() && child_origin(#[trigger] ls[j],o)
}

pub(super) proof fn child_origin_index(ls:Seq<LayoutBlock>,o:goto_lowering::SiteOrigin) -> (j:int)
    requires child_origins(ls,o),
    ensures 0<=j<ls.len(), child_origin(ls[j],o),
{ choose |j:int| 0<=j<ls.len() && child_origin(#[trigger] ls[j],o) }

pub(super) proof fn empty_child_history(a:Gen,ls:Seq<LayoutBlock>)
    requires ls.len()==0,
    ensures forall |o:goto_lowering::SiteOrigin| #[trigger] added_origin(a,a,o) <==> child_origins(ls,o),
{ no_added_origin(a,a); }

pub(crate) open spec fn site_origin(p:LayoutSite,o:goto_lowering::SiteOrigin) -> bool {
    p.jump==Some(o) || child_origins(p.blocks,o)
}

pub(crate) open spec fn site_history(a:Gen,b:Gen,p:LayoutSite) -> bool {
    forall |o:goto_lowering::SiteOrigin| #[trigger] added_origin(a,b,o) <==> site_origin(p,o)
}

pub(crate) open spec fn child_history(l:LayoutBlock,a:Gen,b:Gen) -> bool {
    l.image.is_some() && a.goto_sites==l.image.unwrap().entry.goto_sites
        && b.goto_sites==layout_image(l,l.image.unwrap().entry).goto_sites
}

pub(super) proof fn child_range(l:LayoutBlock,a:Gen,b:Gen,o:goto_lowering::SiteOrigin)
    requires child_history(l,a,b), added_origin(a,b,o),
    ensures child_origin(l,o),
{}

pub(super) proof fn child_origin_delta(l:LayoutBlock,a:Gen,b:Gen,o:goto_lowering::SiteOrigin)
    requires child_history(l,a,b), child_origin(l,o),
    ensures added_origin(a,b,o),
{}

pub(super) proof fn child_this_origin(ls:Seq<LayoutBlock>,j:int,o:goto_lowering::SiteOrigin)
    requires 0<=j<ls.len(), child_origin(ls[j],o),
    ensures child_origins(ls,o),
{}

pub(super) proof fn child_block_history(l:LayoutBlock,a:Gen,b:Gen)
    requires child_history(l,a,b),
        forall |o:goto_lowering::SiteOrigin| #[trigger] added_origin(a,b,o) <==> block_origin(l.sites,o),
    ensures forall |o:goto_lowering::SiteOrigin| #[trigger] child_origin(l,o) <==> block_origin(l.sites,o),
{
    assert forall |o:goto_lowering::SiteOrigin| #[trigger] child_origin(l,o) == block_origin(l.sites,o) by {
        reveal(child_origin);
        assert(child_origin(l,o)==added_origin(a,b,o));
    }
}

pub(super) proof fn child_origins_append(ls:Seq<LayoutBlock>,l:LayoutBlock,a:Gen,b:Gen,c:Gen)
    requires prefix(a.goto_sites,b.goto_sites), prefix(b.goto_sites,c.goto_sites), l.image.is_some(),
        b.goto_sites==l.image.unwrap().entry.goto_sites, c.goto_sites==layout_image(l,l.image.unwrap().entry).goto_sites,
        forall |o:goto_lowering::SiteOrigin| #[trigger] added_origin(a,b,o) <==> child_origins(ls,o),
    ensures forall |o:goto_lowering::SiteOrigin| #[trigger] added_origin(a,c,o) <==> child_origins(ls.push(l),o),
{
    let next=ls.push(l);
    assert forall |o:goto_lowering::SiteOrigin| #[trigger] added_origin(a,c,o) implies child_origins(next,o) by {
        origin_split(a,b,c,o);
        if added_origin(a,b,o) {
            let j=choose |j:int| 0<=j<ls.len() && child_origin(#[trigger] ls[j],o);
            assert(next[j]==ls[j]);
        } else {
            child_range(l,b,c,o);
            assert(next[ls.len() as int]==l);
        }
    }
    assert forall |o:goto_lowering::SiteOrigin| #[trigger] child_origins(next,o) implies added_origin(a,c,o) by {
        let j=choose |j:int| 0<=j<next.len() && child_origin(#[trigger] next[j],o);
        if j<ls.len() {
            assert(child_origin(ls[j],o) && child_origins(ls,o));
            origin_widen(a,b,a,c,o);
        } else {
            child_origin_delta(l,b,c,o);
            origin_widen(b,c,a,c,o);
        }
    }
}

pub(crate) closed spec fn block_origin(sites:Seq<LayoutSite>,o:goto_lowering::SiteOrigin) -> bool {
    exists |j:int| 0<=j<sites.len() && site_origin(#[trigger] sites[j],o)
}

pub(super) proof fn empty_block_history(a:Gen,sites:Seq<LayoutSite>)
    requires sites.len()==0,
    ensures forall |o:goto_lowering::SiteOrigin| #[trigger] added_origin(a,a,o) <==> block_origin(sites,o),
{ no_added_origin(a,a); }

pub(super) proof fn rebase_site_history(a:Gen,b:Gen,c:Gen,p:LayoutSite,q:LayoutSite)
    requires site_history(a,b,p), b.goto_sites==c.goto_sites, p.jump==q.jump && p.blocks==q.blocks,
    ensures site_history(a,c,q),
{ same_origin_delta(a,b,c); }

pub(super) proof fn block_origins_append(sites:Seq<LayoutSite>,p:LayoutSite,a:Gen,b:Gen,c:Gen)
    requires prefix(a.goto_sites,b.goto_sites), prefix(b.goto_sites,c.goto_sites), site_history(b,c,p),
        forall |o:goto_lowering::SiteOrigin| #[trigger] added_origin(a,b,o) <==> block_origin(sites,o),
    ensures forall |o:goto_lowering::SiteOrigin| #[trigger] added_origin(a,c,o) <==> block_origin(sites.push(p),o),
{
    let next=sites.push(p);
    assert forall |o:goto_lowering::SiteOrigin| #[trigger] added_origin(a,c,o) implies block_origin(next,o) by {
        origin_split(a,b,c,o);
        if added_origin(a,b,o) {
            let j=choose |j:int| 0<=j<sites.len() && site_origin(#[trigger] sites[j],o);
            assert(next[j]==sites[j]);
        } else {
            assert(site_origin(p,o) && next[sites.len() as int]==p);
        }
    }
    assert forall |o:goto_lowering::SiteOrigin| #[trigger] block_origin(next,o) implies added_origin(a,c,o) by {
        let j=choose |j:int| 0<=j<next.len() && #[trigger] site_origin(next[j],o);
        if j<sites.len() {
            assert(site_origin(sites[j],o) && block_origin(sites,o));
            origin_widen(a,b,a,c,o);
        } else {
            assert(site_origin(p,o));
            origin_widen(b,c,a,c,o);
        }
    }
}

pub(crate) open spec fn layout_block(b:Block,l:LayoutBlock) -> bool
    decreases b,
{
    l.left<=l.right && l.sites.len()==b@.len() && ordered_sites(l.sites) && tiled_sites(l.sites,l.left,l.right)
        && l.pending==pending_at(l.sites,l.owner) && emitted_block(b,l) && routes_match(b,l)
        && (forall |o:goto_lowering::SiteOrigin| #[trigger] child_origin(l,o) <==> block_origin(l.sites,o))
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

pub(crate) closed spec fn source_child(st:Stmt,i:int) -> Option<Block> {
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

pub(super) proof fn source_root(b:Block,i:int)
    requires 0<=i<b.len(),
    ensures source_at(b,seq![i])==Some(b@[i]),
{}

pub(super) proof fn do_source_child(b:Block,i:int)
    requires 0<=i<b.len(), b@[i] is Do,
    ensures source_child(b@[i],0)==Some(b@[i]->Do_0),
{}

pub(super) proof fn source_descend(b:Block,i:int,j:int,child:Block,path:Seq<int>)
    requires 0<=i<b.len(), source_child(b@[i],j)==Some(child),
    ensures source_at(b,seq![i,j]+path)==source_at(child,path),
{
    assert((seq![i,j]+path).skip(2) =~= path);
    reveal_with_fuel(source_at,1);
}

pub(crate) struct ScopeId { pub body:Block, pub pc:int }

// The root is not crossed. Traverse the selected children outermost
// first, using the same walk for bare scope IDs and for entry records.
pub(crate) closed spec fn scope_path_with<T>(b:Block,l:LayoutBlock,pos:Seq<int>,make:spec_fn(ScopeId,LayoutBlock)->T) -> Seq<T>
    decreases pos.len(),
{
    if pos.len()>1 && 0<=pos[0]<b.len() && pos[0]<l.sites.len() && 0<=pos[1]<l.sites[pos[0]].blocks.len() {
        if let Some(child)=source_child(b@[pos[0]],pos[1]) {
            let image=l.sites[pos[0]].blocks[pos[1]];
            seq![make(ScopeId {body:child,pc:image.left},image)]+scope_path_with(child,image,pos.skip(2),make)
        } else {Seq::empty()}
    } else {Seq::empty()}
}

pub(crate) open spec fn scope_path(b:Block,l:LayoutBlock,pos:Seq<int>) -> Seq<ScopeId> {
    scope_path_with(b,l,pos,|id:ScopeId,image:LayoutBlock| id)
}

pub(crate) proof fn scope_path_root<T>(b:Block,l:LayoutBlock,pos:Seq<int>,make:spec_fn(ScopeId,LayoutBlock)->T)
    requires pos.len()<=1,
    ensures scope_path_with(b,l,pos,make)==Seq::<T>::empty(),
{}

pub(crate) proof fn scope_path_step<T>(b:Block,l:LayoutBlock,pos:Seq<int>,make:spec_fn(ScopeId,LayoutBlock)->T)
    requires pos.len()>1, 0<=pos[0]<b.len() && pos[0]<l.sites.len(),
        0<=pos[1]<l.sites[pos[0]].blocks.len(), source_child(b@[pos[0]],pos[1]).is_some(),
    ensures ({let child=source_child(b@[pos[0]],pos[1]).unwrap(); let image=l.sites[pos[0]].blocks[pos[1]];
        scope_path_with(b,l,pos,make)==seq![make(ScopeId {body:child,pc:image.left},image)]
            +scope_path_with(child,image,pos.skip(2),make)
    }),
{}

pub(crate) proof fn project_scope_path<T,U>(b:Block,l:LayoutBlock,pos:Seq<int>,make:spec_fn(ScopeId,LayoutBlock)->T,project:spec_fn(T)->U)
    ensures scope_path_with(b,l,pos,make).map_values(project)
        ==scope_path_with(b,l,pos,|id:ScopeId,image:LayoutBlock| project(make(id,image))),
    decreases pos.len(),
{
    if pos.len()>1 && 0<=pos[0]<b.len() && pos[0]<l.sites.len() && 0<=pos[1]<l.sites[pos[0]].blocks.len() {
        if let Some(child)=source_child(b@[pos[0]],pos[1]) {
            let image=l.sites[pos[0]].blocks[pos[1]];
            project_scope_path(child,image,pos.skip(2),make,project);
            assert(scope_path_with(b,l,pos,make).map_values(project)
                =~= scope_path_with(b,l,pos,|id:ScopeId,image:LayoutBlock| project(make(id,image))));
        }
    }
}

// Append the child scope only while its goto is still pending. The
// owning block records the route but is not itself crossed.
closed spec fn emitted_route(sites:Seq<LayoutSite>,o:goto_lowering::SiteOrigin) -> Seq<int> {
    let i=choose |i:int| 0<=i<sites.len() && #[trigger] site_goto(sites[i],o);
    let p=sites[i];
    if p.jump==Some(o) { seq![i] }
    else {
        let j=choose |j:int| 0<=j<p.blocks.len() && (#[trigger] p.blocks[j]).pending.contains(o);
        seq![i,j]+p.blocks[j].routes[o]
    }
}

pub(crate) closed spec fn emitted_routes(sites:Seq<LayoutSite>) -> IMap<goto_lowering::SiteOrigin,Seq<int>> {
    IMap::new(|o:goto_lowering::SiteOrigin| block_goto(sites,o), |o:goto_lowering::SiteOrigin| emitted_route(sites,o))
}

pub(crate) closed spec fn route_history(l:LayoutBlock) -> bool { l.routes==emitted_routes(l.sites) }

pub(super) proof fn emitted_route_history(l:LayoutBlock)
    requires l.routes==emitted_routes(l.sites),
    ensures route_history(l),
{}

closed spec fn routed(b:Block,l:LayoutBlock,o:goto_lowering::SiteOrigin) -> bool {
    let path=l.routes[o];
    let ids=scope_path(b,l,path);
    &&& layout_at(l,path).is_some() && layout_at(l,path).unwrap().jump==Some(o)
    &&& forall |i:int| 0<=i<ids.len() ==> label_index((#[trigger] ids[i]).body@,o.name).is_none()
}

pub(crate) closed spec fn routes_match(b:Block,l:LayoutBlock) -> bool {
    forall |o:goto_lowering::SiteOrigin| #[trigger] block_goto(l.sites,o) ==> l.routes.dom().contains(o) && routed(b,l,o)
}

proof fn site_child(st:Stmt,site:LayoutSite,j:int)
    requires layout_site(st,site), 0<=j<site.blocks.len(),
    ensures source_child(st,j).is_some(), layout_block(source_child(st,j).unwrap(),site.blocks[j]),
{}

proof fn pending_route(b:Block,l:LayoutBlock,o:goto_lowering::SiteOrigin)
    requires layout_block(b,l), l.pending.contains(o),
    ensures routed(b,l,o), label_index(b@,o.name).is_none(),
{}

proof fn prepend_route_absence(head:ScopeId,tail:Seq<ScopeId>,name:Seq<char>)
    requires label_index(head.body@,name).is_none(),
        forall |k:int| 0<=k<tail.len() ==> label_index((#[trigger] tail[k]).body@,name).is_none(),
    ensures ({let ids=seq![head]+tail;
        forall |k:int| 0<=k<ids.len() ==> label_index((#[trigger] ids[k]).body@,name).is_none()
    }),
{
    let ids=seq![head]+tail;
    assert forall |k:int| 0<=k<ids.len() implies label_index((#[trigger] ids[k]).body@,name).is_none() by {
        if k==0 { assert(ids[k]==head); } else { assert(ids[k]==tail[k-1]); }
    }
}

#[verifier::spinoff_prover]
proof fn record_child_route(b:Block,l:LayoutBlock,i:int,j:int,o:goto_lowering::SiteOrigin)
    requires 0<=i<b.len(), i<l.sites.len(), layout_site(b@[i],l.sites[i]),
        0<=j<l.sites[i].blocks.len(), l.sites[i].blocks[j].pending.contains(o),
        l.routes[o]==seq![i,j]+l.sites[i].blocks[j].routes[o],
    ensures routed(b,l,o),
{
    hide(layout_block);
    hide(routed);
    hide(layout_at);
    hide(scope_path_with);
    let inner=l.sites[i].blocks[j];
    site_child(b@[i],l.sites[i],j);
    let child=source_child(b@[i],j).unwrap();
    pending_route(child,inner,o);
    let tail=inner.routes[o];
    let path=l.routes[o];
    assert(path.len()==2+tail.len() && path[0]==i && path[1]==j && path.skip(2) =~= tail);
    assert(layout_at(l,path)==layout_at(inner,tail)) by { reveal_with_fuel(layout_at,1); }
    let sub=scope_path(child,inner,tail);
    assert(layout_at(inner,tail).is_some() && layout_at(inner,tail).unwrap().jump==Some(o)
        && (forall |k:int| 0<=k<sub.len() ==> label_index((#[trigger] sub[k]).body@,o.name).is_none())) by { reveal(routed); }
    scope_path_step(b,l,path,|id:ScopeId,image:LayoutBlock| id);
    prepend_route_absence(ScopeId {body:child,pc:inner.left},sub,o.name);
    assert(routed(b,l,o)) by { reveal(routed); }
}

#[verifier::spinoff_prover]
proof fn record_route(b:Block,l:LayoutBlock,o:goto_lowering::SiteOrigin)
    requires l.sites.len()==b.len() && l.routes==emitted_routes(l.sites), block_goto(l.sites,o),
        forall |i:int| 0<=i<l.sites.len() ==> layout_site(b@[i],#[trigger] l.sites[i]),
    ensures l.routes.dom().contains(o), routed(b,l,o),
{
    hide(layout_block);
    let i=choose |i:int| 0<=i<l.sites.len() && #[trigger] site_goto(l.sites[i],o);
    let p=l.sites[i];
    assert(l.routes[o]==emitted_route(l.sites,o));
    if p.jump==Some(o) {
        assert(l.routes[o]==seq![i]);
        assert(layout_at(l,seq![i])==Some(p));
    } else {
        let j=choose |j:int| 0<=j<p.blocks.len() && (#[trigger] p.blocks[j]).pending.contains(o);
        record_child_route(b,l,i,j,o);
    }
}

pub(crate) proof fn select_route(b:Block,l:LayoutBlock,o:goto_lowering::SiteOrigin) -> (pos:Seq<int>)
    requires layout_block(b,l), block_goto(l.sites,o),
    ensures pos==l.routes[o], l.routes.dom().contains(o), layout_at(l,pos).is_some(),
        layout_at(l,pos).unwrap().jump==Some(o),
        forall |i:int| 0<=i<scope_path(b,l,pos).len() ==> label_index((#[trigger] scope_path(b,l,pos)[i]).body@,o.name).is_none(),
{
    l.routes[o]
}

#[verifier::spinoff_prover]
proof fn site_goto_span(st:Stmt,p:LayoutSite,o:goto_lowering::SiteOrigin)
    requires layout_site(st,p), site_goto(p,o),
    ensures p.left<=goto_lowering::goto_entry(o) && goto_lowering::goto_entry(o)+2<=p.right,
{
    if p.jump!=Some(o) {
        let j=choose |j:int| 0<=j<p.blocks.len() && (#[trigger] p.blocks[j]).pending.contains(o);
        site_child(st,p,j);
        let child=source_child(st,j).unwrap();
        let image=p.blocks[j];
        assert(block_goto(image.sites,o)) by { reveal(pending_at); }
        let path=select_route(child,image,o);
        layout_lookup(child,image,path);
    }
}

proof fn wide_site_before(s:Seq<LayoutSite>,left:int,right:int,i:int,j:int)
    requires ordered_sites(s), tiled_sites(s,left,right), 0<=i<j<s.len(), s[i].left+2<=s[i].right,
    ensures s[i].right<=s[j].left,
{
    assert(adjoining(s[i],s[i+1]));
    if i+1<j { assert(s[i+1].left<=s[j].left); }
}

// The physical two-word range identifies the source statement even when
// other positions in the block alias one LOADNIL word.
#[verifier::spinoff_prover]
pub(super) proof fn route_from_site(b:Block,l:LayoutBlock,i:int,o:goto_lowering::SiteOrigin) -> (path:Seq<int>)
    requires layout_block(b,l), 0<=i<b.len(), site_goto(l.sites[i],o),
    ensures path==l.routes[o], path.len()>0 && path[0]==i,
        layout_at(l,path).is_some() && layout_at(l,path).unwrap().jump==Some(o),
        l.pending.contains(o) || bound_goto(l.labels,o),
        forall |k:int| 0<=k<scope_path(b,l,path).len() ==> label_index((#[trigger] scope_path(b,l,path)[k]).body@,o.name).is_none(),
{
    root_layout_site(b,l,i);
    goto_in_block(l.sites,i,o);
    let path=select_route(b,l,o);
    let j=path[0];
    layout_lookup(b,l,path);
    root_layout_site(b,l,j);
    if path.len()>1 {
        selected_layout_child(b,l,path);
        let child=source_child(b@[j],path[1]).unwrap();
        layout_lookup(child,l.sites[j].blocks[path[1]],path.skip(2));
    } else { assert(layout_at(l,path)==Some(l.sites[j])); }
    site_goto_span(b@[i],l.sites[i],o);
    let pc=goto_lowering::goto_entry(o);
    assert(l.sites[j].left<=pc && pc+2<=l.sites[j].right);
    if i<j { wide_site_before(l.sites,l.left,l.right,i,j); }
    if j<i { wide_site_before(l.sites,l.left,l.right,j,i); }
    path
}

#[verifier::spinoff_prover]
pub(super) proof fn do_pending_route(b:Block,l:LayoutBlock,i:int,o:goto_lowering::SiteOrigin)
    requires layout_block(b,l), 0<=i<b.len(), b@[i] is Do, l.sites[i].blocks[0].pending.contains(o),
    ensures site_goto(l.sites[i],o), l.routes[o]==seq![i,0int]+l.sites[i].blocks[0].routes[o],
{
    hide(layout_block);
    root_layout_site(b,l,i);
    goto_in_site(l.sites[i],o,0);
    let path=route_from_site(b,l,i,o);
    assert(l.routes==emitted_routes(l.sites)) by { layout_emitted(b,l); reveal(route_history); }
    let j=choose |j:int| 0<=j<l.sites.len() && #[trigger] site_goto(l.sites[j],o);
    let site=l.sites[j];
    assert(path==emitted_route(l.sites,o));
    assert(path[0]==j);
    assert(j==i && site.jump.is_none() && site.blocks.len()==1);
    assert(path==seq![i,0int]+site.blocks[0].routes[o]);
}

pub(crate) proof fn one_child_route(b:Block,l:LayoutBlock,path:Seq<int>)
    requires b.len()==2, b@[0] is Do, b@[1] is Label,
        b@[0]->Do_0.len()>0 && b@[0]->Do_0@.last() is Goto,
        forall |i:int| 0<=i<b@[0]->Do_0.len()-1 ==> (#[trigger] b@[0]->Do_0@[i]) is Assign,
        source_at(b,path).is_some() && source_at(b,path).unwrap() is Goto, layout_at(l,path).is_some(),
    ensures scope_path(b,l,path)==seq![ScopeId {body:b@[0]->Do_0,pc:l.sites[0].blocks[0].left}],
{
    reveal_with_fuel(source_at,2);
    let child=b@[0]->Do_0;
    assert(path.len()>1 && path[0]==0 && path[1]==0);
    let tail=path.skip(2);
    assert(tail.len()>0 && 0<=tail[0]<child.len());
    assert(child@[child.len()-1]==child@.last());
    assert(child@[tail[0]] is Assign || child@[tail[0]] is Goto);
    assert(tail.len()==1);
    assert(scope_path(child,l.sites[0].blocks[0],tail)==Seq::<ScopeId>::empty());
}

pub(crate) proof fn selected_layout_child(b:Block,l:LayoutBlock,path:Seq<int>)
    requires layout_block(b,l), path.len()>1, layout_at(l,path).is_some(),
    ensures ({let i=path[0]; let j=path[1]; let tail=path.skip(2);
        let child=source_child(b@[i],j).unwrap(); let image=l.sites[i].blocks[j];
        &&& 0<=i<b.len() && i<l.sites.len() && 0<=j<l.sites[i].blocks.len() && source_child(b@[i],j).is_some()
        &&& layout_block(child,image) && layout_at(image,tail)==layout_at(l,path)
        &&& scope_path(b,l,path)==seq![ScopeId {body:child,pc:image.left}]+scope_path(child,image,tail)
    }),
{
    site_child(b@[path[0]],l.sites[path[0]],path[1]);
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
            && path.len()>0 && 0<=path[0]<l.sites.len()
            && l.sites[path[0]].left<=site.left<=site.right<=l.sites[path[0]].right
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

// The path crosses only blocks where the source lookup failed. At each
// boundary the emitted origin is still pending; the first matching block
// binds that origin, not another goto with the same name.
pub(super) proof fn layout_history(b:Block,l:LayoutBlock,o:goto_lowering::SiteOrigin)
    requires layout_block(b,l), child_origin(l,o),
    ensures block_origin(l.sites,o),
{}

proof fn layout_size(b:Block,l:LayoutBlock)
    requires layout_block(b,l),
    ensures l.sites.len()==b.len(),
{}

proof fn layout_child(b:Block,l:LayoutBlock,i:int,j:int)
    requires layout_block(b,l), 0<=i<b.len(), 0<=j<l.sites[i].blocks.len(),
    ensures source_child(b@[i],j).is_some(), layout_block(source_child(b@[i],j).unwrap(),l.sites[i].blocks[j]),
{}

#[verifier::spinoff_prover]
#[verifier::rlimit(45)]
pub(crate) proof fn origin_path(b:Block,l:LayoutBlock,o:goto_lowering::SiteOrigin) -> (p:Seq<int>)
    requires layout_block(b,l), block_origin(l.sites,o),
    ensures layout_at(l,p).is_some(), layout_at(l,p).unwrap().jump==Some(o),
        source_at(b,p).is_some() && source_at(b,p).unwrap() is Goto && source_at(b,p).unwrap()->Goto_0@==o.name,
    decreases b,
{
    hide(layout_block);
    layout_size(b,l);
    let i=choose |i:int| 0<=i<b.len() && i<l.sites.len() && site_origin(#[trigger] l.sites[i],o);
    let s=l.sites[i];
    if s.jump==Some(o) {
        assert(layout_at(l,seq![i])==Some(s));
        root_layout_site(b,l,i);
        source_at_root(b,i);
        seq![i]
    } else {
        let j=choose |j:int| 0<=j<s.blocks.len() && child_origin(#[trigger] s.blocks[j],o);
        layout_child(b,l,i,j);
        let child=source_child(b@[i],j).unwrap();
        let layout=s.blocks[j];
        layout_history(child,layout,o);
        assert(decreases_to!(b => b@));
        assert(decreases_to!(b@ => b@[i]));
        if let Stmt::If(branches,fallback)=b@[i] {
            if j<branches@.len() {
                assert(decreases_to!(b@[i] => branches));
                assert(decreases_to!(branches => branches@));
                assert(decreases_to!(branches@ => branches@[j]));
                assert(decreases_to!(branches@[j] => child));
            } else { assert(decreases_to!(b@[i] => fallback)); }
        } else { assert(decreases_to!(b@[i] => child)); }
        let tail=origin_path(child,layout,o);
        assert(tail.len()>0);
        let path=seq![i,j]+tail;
        assert(path.skip(2) =~= tail);
        path
    }
}

#[verifier::spinoff_prover]
pub(super) proof fn origin_at_site(b:Block,l:LayoutBlock,i:int,o:goto_lowering::SiteOrigin)
    requires layout_block(b,l), 0<=i<b.len(), block_goto(l.sites,o), l.sites[i].left<=o.pc<l.sites[i].right,
    ensures site_goto(l.sites[i],o),
{
    hide(layout_block);
    let s=l.sites;
    layout_size(b,l);
    let j=goto_site_index(s,o);
    root_layout_site(b,l,j);
    site_goto_span(b@[j],s[j],o);
    if i!=j {
        assert(ordered_sites(s) && tiled_sites(s,l.left,l.right)) by { reveal(layout_block); }
        if j<i { wide_site_before(s,l.left,l.right,j,i); }
        else {
            assert(adjoining(s[j-1],s[j]) && s[j-1].right==s[j].left);
            assert(s[i].right<=s[j-1].right);
        }
    }
}

#[verifier::spinoff_prover]
pub(super) proof fn park_at_site(b:Block,l:LayoutBlock,i:int,o:goto_lowering::SiteOrigin)
    requires layout_block(b,l), 0<=i<b.len(), block_goto(l.sites,o),
        l.sites[i].left<=goto_lowering::goto_entry(o)<l.sites[i].right,
    ensures site_goto(l.sites[i],o),
{
    hide(layout_block);
    layout_size(b,l);
    let j=goto_site_index(l.sites,o);
    root_layout_site(b,l,j);
    site_goto_span(b@[j],l.sites[j],o);
    if i!=j {
        assert(ordered_sites(l.sites) && tiled_sites(l.sites,l.left,l.right)) by { reveal(layout_block); }
        if j<i { wide_site_before(l.sites,l.left,l.right,j,i); }
        else {
            assert(adjoining(l.sites[j-1],l.sites[j]));
            assert(l.sites[i].right<=l.sites[j-1].right==l.sites[j].left);
        }
    }
}

pub(super) proof fn pending_patch_at_site(b:Block,l:LayoutBlock,i:int,o:goto_lowering::SiteOrigin)
    requires layout_block(b,l), 0<=i<b.len(), l.sites[i].left<=o.pc<l.sites[i].right, l.pending.contains(o),
    ensures site_goto(l.sites[i],o),
{
    assert(block_goto(l.sites,o));
    origin_at_site(b,l,i,o);
}

pub(super) proof fn named_patch_at_site(b:Block,l:LayoutBlock,i:int,k:int) -> (o:goto_lowering::SiteOrigin)
    requires layout_block(b,l), 0<=i<b.len(), l.sites[i].left<=k<l.sites[i].right,
        goto_lowering::owns_site(l.labels,k as usize),
    ensures o.pc==k, site_goto(l.sites[i],o), bound_goto(l.labels,o),
{
    hide(layout_block);
    layout_emitted(b,l);
    assert(0<=k<l.right<=usize::MAX) by { reveal(layout_block); }
    let a=l.image.unwrap().entry;
    let o=goto_lowering::owned_origin(l.labels,layout_image(l,a).code,l.left as usize,k as usize);
    assert(block_goto(l.sites,o)) by { reveal(label_history); }
    origin_at_site(b,l,i,o);
    o
}

pub(super) proof fn leaf_has_no_patch(b:Block,l:LayoutBlock,i:int,k:int)
    requires layout_block(b,l), 0<=i<b.len(), l.sites[i].jump.is_none(), l.sites[i].blocks.len()==0,
        l.sites[i].left<=k<l.sites[i].right,
    ensures !goto_lowering::owns_site(l.labels,k as usize),
{
    hide(layout_block);
    if goto_lowering::owns_site(l.labels,k as usize) {
        let o=named_patch_at_site(b,l,i,k);
        empty_site_no_goto(l.sites[i],o);
    }
}

pub(crate) proof fn layout_goto_owner(b:Block,l:LayoutBlock,path:Seq<int>,o:goto_lowering::SiteOrigin)
    requires layout_block(b,l), layout_at(l,path).is_some(), layout_at(l,path).unwrap().jump==Some(o),
        forall |k:int| 0<=k<scope_path(b,l,path).len() ==>
            label_index((#[trigger] scope_path(b,l,path)[k]).body@,o.name).is_none(),
    ensures block_goto(l.sites,o), path.len()>0 && 0<=path[0]<b.len() && site_goto(l.sites[path[0]],o),
        if label_index(b@,o.name).is_some() {bound_goto(l.labels,o)} else {l.pending.contains(o)},
    decreases path.len(),
{
    layout_lookup(b,l,path);
    let i=path[0];
    assert(0<=i<l.sites.len());
    let p=l.sites[i];
    if path.len()>1 {
        let j=path[1];
        let child=source_child(b@[i],j).unwrap();
        let body=p.blocks[j];
        let tail=path.skip(2);
        assert(layout_at(body,tail)==layout_at(l,path));
        let sub=scope_path(child,body,tail);
        let crossed=scope_path(b,l,path);
        assert(crossed==seq![ScopeId {body:child,pc:body.left}]+sub);
        assert(crossed[0].body==child);
        assert forall |k:int| 0<=k<sub.len() implies label_index((#[trigger] sub[k]).body@,o.name).is_none() by {
            assert(sub[k]==crossed[k+1]);
        }
        layout_goto_owner(child,body,tail,o);
        assert(body.pending.contains(o));
    } else { assert(layout_at(l,path)==Some(p)); }
    assert(site_goto(p,o));
    assert(block_goto(l.sites,o));
}

#[verifier::spinoff_prover]
pub(super) proof fn layout_route_history(b:Block,l:LayoutBlock,path:Seq<int>,o:goto_lowering::SiteOrigin)
    requires layout_block(b,l), layout_at(l,path).is_some(), layout_at(l,path).unwrap().jump==Some(o),
    ensures child_origin(l,o),
    decreases path.len(),
{
    layout_lookup(b,l,path);
    let i=path[0];
    let s=l.sites[i];
    if path.len()>1 {
        let j=path[1];
        let c=source_child(b@[i],j).unwrap();
        let tail=path.skip(2);
        layout_route_history(c,s.blocks[j],tail,o);
        child_this_origin(s.blocks,j,o);
    }
    assert(site_origin(s,o) && block_origin(l.sites,o));
}

pub(super) proof fn separate_layout_origins(b:Block,l:LayoutBlock,o:goto_lowering::SiteOrigin,t:goto_lowering::SiteOrigin)
    requires layout_block(b,l), child_origin(l,o), child_origin(l,t), o!=t,
    ensures o.pc<goto_lowering::goto_entry(t) || t.pc<goto_lowering::goto_entry(o),
{
    hide(layout_block);
    layout_emitted(b,l);
    let a=l.image.unwrap().entry;
    let raw=layout_image(l,a);
    let i=choose |i:int| a.goto_sites.len()<=i<raw.goto_sites.len() && #[trigger] raw.goto_sites[i]==o;
    let j=choose |j:int| a.goto_sites.len()<=j<raw.goto_sites.len() && #[trigger] raw.goto_sites[j]==t;
    goto_lowering::separate_named_words(a,raw,i,j);
}

#[verifier::spinoff_prover]
pub(super) proof fn layout_named_not_break(b:Block,l:LayoutBlock,path:Seq<int>,o:goto_lowering::SiteOrigin)
    requires layout_block(b,l), l.closed.is_some(), layout_at(l,path).is_some(), layout_at(l,path).unwrap().jump==Some(o),
    ensures !stopped(l.image.unwrap().entry,l.closed.unwrap(),o.pc as int),
        !stopped(l.image.unwrap().entry,l.closed.unwrap(),goto_lowering::goto_entry(o)),
{
    hide(layout_block);
    layout_route_history(b,l,path,o);
    layout_emitted(b,l);
    let a=l.image.unwrap().entry;
    let done=l.closed.unwrap();
    child_origin_delta(l,a,done,o);
    let j=choose |j:int| a.goto_sites.len()<=j<done.goto_sites.len() && #[trigger] done.goto_sites[j]==o;
    goto_lowering::named_owner_words(a,done,j);
}

#[verifier::spinoff_prover]
pub(super) proof fn pending_parks_after_breaks(b:Block,l:LayoutBlock,raw:Seq<u32>,code:Seq<u32>)
    requires layout_block(b,l), pending_parks(l,raw), l.right<=code.len(),
        ({let a=l.image.unwrap().entry; let ran=layout_image(l,a);
          forall |i:int| l.left<=i<l.right && !stopped(a,ran,i) ==> #[trigger] code[i]==raw[i]}),
    ensures pending_parks(l,code),
{
    hide(layout_block);
    layout_emitted(b,l);
    let a=l.image.unwrap().entry;
    let ran=layout_image(l,a);
    assert forall |o:goto_lowering::SiteOrigin| #[trigger] l.pending.contains(o) implies ({
        &&& code[o.pc as int]==raw[o.pc as int]
        &&& code[goto_lowering::goto_entry(o)]==raw[goto_lowering::goto_entry(o)]
    }) by {
        pending_route(b,l,o);
        layout_route_history(b,l,l.routes[o],o);
        child_origin_delta(l,a,ran,o);
        let j=choose |j:int| a.goto_sites.len()<=j<ran.goto_sites.len() && #[trigger] ran.goto_sites[j]==o;
        goto_lowering::named_owner_words(a,ran,j);
        assert(park_in(raw,l.left,l.right,o));
    }
    rebase_pending_parks(l,raw,code);
}

pub(crate) proof fn layout_end(b:Block,l:LayoutBlock)
    requires layout_block(b,l), b.len()>0,
    ensures l.sites.len()==b.len() && l.sites.last().right==l.right,
{}

pub(super) proof fn pending_has_outer_owner(b:Block,l:LayoutBlock,o:goto_lowering::SiteOrigin)
    requires layout_block(b,l), l.pending.contains(o),
    ensures label_index(b@,o.name).is_none(),
{
    assert(block_goto(l.sites,o) && l.owner!=Some(o.scope));
}

pub(crate) proof fn layout_emitted(b:Block,l:LayoutBlock)
    requires layout_block(b,l),
    ensures emitted_block(b,l), l.sites.len()==b.len(),
{}

pub(crate) proof fn root_layout_site(b:Block,l:LayoutBlock,i:int)
    requires layout_block(b,l), 0<=i<b.len(),
    ensures layout_site(b@[i],l.sites[i]), l.sites.len()==b.len(),
        layout_at(l,seq![i])==Some(l.sites[i]), scope_path(b,l,seq![i]).len()==0,
        layout_map(l).dom().contains(seq![i]) && layout_map(l)[seq![i]]==l.sites[i].left,
{}

pub(crate) proof fn do_layout(b:Block,l:LayoutBlock,i:int)
    requires layout_block(b,l), 0<=i<b.len(), b@[i] is Do,
    ensures layout_block(b@[i]->Do_0,l.sites[i].blocks[0]), l.sites[i].blocks.len()==1,
        source_child(b@[i],0)==Some(b@[i]->Do_0),
{
    root_layout_site(b,l,i);
}

pub(crate) proof fn root_goto_bound(b:Block,l:LayoutBlock,i:int,o:goto_lowering::SiteOrigin)
    requires layout_block(b,l), 0<=i<b.len(), l.sites[i].jump==Some(o), label_index(b@,o.name).is_some(),
    ensures bound_goto(l.labels,o),
{
    assert(layout_at(l,seq![i])==Some(l.sites[i]) && scope_path(b,l,seq![i]).len()==0);
    layout_goto_owner(b,l,seq![i],o);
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
    ensures 0<=l.sites[i].left<=l.right, layout_at(l,seq![i])==Some(l.sites[i]), layout_map(l)[seq![i]]==l.sites[i].left,
        l.sites[i].left==if i+1==b.len() {l.right} else {l.sites[i+1].left},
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
        l.pending==pending_at(l.sites,l.owner), emitted_block(b,l), l.routes==emitted_routes(l.sites),
        forall |o:goto_lowering::SiteOrigin| #[trigger] child_origin(l,o) <==> block_origin(l.sites,o),
        forall |o:goto_lowering::SiteOrigin| #[trigger] block_goto(l.sites,o) ==> ({
            &&& (l.owner==Some(o.scope))==label_index(b@,o.name).is_some()
            &&& l.owner==Some(o.scope) ==> bound_goto(l.labels,o)
        }),
        forall |i:int| 0<=i<l.sites.len() ==> ({
            let p=#[trigger] l.sites[i]; l.left<=p.left<=p.right<=l.right && layout_site(b@[i],p)
        }),
    ensures layout_block(b,l),
{
    assert forall |o:goto_lowering::SiteOrigin| #[trigger] block_goto(l.sites,o) implies
        l.routes.dom().contains(o) && routed(b,l,o) by { record_route(b,l,o); }
}

#[verifier::spinoff_prover]
pub(super) proof fn layout_left_scope(body:Block,l:LayoutBlock,done:Gen)
    requires layout_block(body,l), widened(l.image.unwrap().entry,done), scope_departures(l.image.unwrap().entry,done,body),
        scope_ending(l.image.unwrap().entry,l.right,done), goto_lowering::jump_ownership(l.image.unwrap().entry,done),
        ({let raw=layout_image(l,l.image.unwrap().entry);
            scope_storage(l.image.unwrap().entry,raw,done) && done.goto_sites==raw.goto_sites && done.exits==raw.exits
        }),
        declares_closer(body@,body.len() as int) ==> l.right<done.code.len(),
        prefix(l.image.unwrap().patched,done.code), body.len()==0 ==> done==l.image.unwrap().entry,
        pending_parks(l,done.code),
        !declares_label(body@) ==> scope_raw_entry(l.image.unwrap().entry,layout_image(l,l.image.unwrap().entry),done),
    ensures layout_block(body,LayoutBlock {closed:Some(done),..l}),
        pending_parks(LayoutBlock {closed:Some(done),..l},done.code),
{
    let out=LayoutBlock {closed:Some(done),..l};
    assert(emitted_block(body,out));
    assert forall |o:goto_lowering::SiteOrigin| #[trigger] child_origin(out,o) == block_origin(out.sites,o) by {
        assert(child_origin(out,o)==child_origin(l,o));
    }
    assert forall |o:goto_lowering::SiteOrigin| #[trigger] block_goto(out.sites,o) implies
        out.routes.dom().contains(o) && routed(body,out,o) by {
        let path=l.routes[o];
        assert(layout_at(l,path)==layout_at(out,path));
    }
}

pub(super) proof fn layout_fused(st:Stmt,p:LayoutSite)
    requires st is Local || st is Assign, layout_site(st,p), p.left+1==p.right,
    ensures layout_site(st,LayoutSite {left:p.left-1,right:p.right-1,..p}),
{
}
}
