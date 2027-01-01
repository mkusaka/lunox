//! One label's patched sites, and goto's scope-exit instruction order.
use super::*;
use super::statement::{Outcome, Step, label_fallthrough, label_frontier, label_index, leave_jump, stmt_run};
use super::statement::source_layout::{LayoutBlock,layout_block,layout_map,source_at};
use vstd::std_specs::cmp::PartialEqSpec;
use vstd::std_specs::hash::{group_hash_axioms,hash_map_inv,OccupiedEntrySpecFns};
use vstd::std_specs::iter::IteratorSpec;

#[path = "../../src/kernels/goto_lowering.rs"]
mod kernels;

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

pub(crate) open spec fn predeclared(m:Map<String,kernels::Label>,ss:Seq<Stmt>,i:int,top:int,limit:int) -> bool {
    &&& forall |j:int| 0<=j<i && #[trigger] ss[j] is Label ==> ({
        let name=ss[j]->Label_0;
        m.dom().contains(name) && m[name].level==top+if j<limit {declared_slots(ss,j as nat) as int} else {0}
            && m[name].pc==0 && m[name].jumps@==Seq::<usize>::empty()
            && m[name].marked@.is_none() && m[name].origins@==Seq::<SiteOrigin>::empty()
            && m[name].declaration@==name@
    })
    &&& forall |name:String| #[trigger] m.dom().contains(name) ==>
        exists |j:int| 0<=j<i && #[trigger] ss[j] is Label && ss[j]->Label_0==name
}

pub(crate) closed spec fn label_plan(m:Map<String,kernels::Label>,ss:Seq<Stmt>,repeat:bool,top:int) -> bool {
    exists |limit:int| limits_labels(ss,repeat,limit) && #[trigger] predeclared(m,ss,ss.len() as int,top,limit)
}

pub(super) proof fn planned(m:Map<String,kernels::Label>,ss:Seq<Stmt>,repeat:bool,top:int,limit:int)
    requires limits_labels(ss,repeat,limit), predeclared(m,ss,ss.len() as int,top,limit),
    ensures label_plan(m,ss,repeat,top), forall |owner:usize| #[trigger] pending_scope(m,owner,0),
{
    assert(exists |i:int| limits_labels(ss,repeat,i) && #[trigger] predeclared(m,ss,ss.len() as int,top,i));
    assert forall |key:String| #[trigger] m.dom().contains(key) implies ({
        let l=m[key]; l.jumps.len()==0 && l.origins@.len()==0 && l.marked@.is_none()
    }) by {
        let i=choose |j:int| 0<=j<ss.len() && #[trigger] ss[j] is Label && ss[j]->Label_0==key;
        assert(ss[i]->Label_0==key);
    }
    assert(forall |owner:usize| #[trigger] pending_scope(m,owner,0));
}

pub(crate) open spec fn has_label(m:Map<String,kernels::Label>,name:Seq<char>) -> bool {
    exists |s:String| #[trigger] m.dom().contains(s) && s@==name
}

pub(super) proof fn planned_target(m:Map<String,kernels::Label>,ss:Seq<Stmt>,repeat:bool,top:int,name:Seq<char>)
    requires label_plan(m,ss,repeat,top),
    ensures has_label(m,name)==label_index(ss,name).is_some(),
        label_index(ss,name).is_some() ==> ({
            let i=label_index(ss,name).unwrap();
            let key=ss[i]->Label_0;
            &&& m.dom().contains(key)
            &&& m[key].level==top+declared_slots(ss,label_frontier(ss,i,repeat))
        }),
{
    let limit=choose |limit:int| limits_labels(ss,repeat,limit) && #[trigger] predeclared(m,ss,ss.len() as int,top,limit);
    super::statement::label_index_view(ss,name);
    if let Some(i)=label_index(ss,name) {
        let key=ss[i]->Label_0;
        assert(m.dom().contains(key));
        assert(has_label(m,name));
        if !repeat && i<limit {
            assert(!(ss[limit] is Label));
        }
        if !repeat && i>=limit {
            assert(forall |j:int| i<j<ss.len() ==> #[trigger] ss[j] is Label);
        }
    } else if has_label(m,name) {
        let key=choose |s:String| #[trigger] m.dom().contains(s) && s@==name;
        assert(exists |j:int| 0<=j<ss.len() && #[trigger] ss[j] is Label && ss[j]->Label_0==key);
        assert(false);
    }
}

pub(crate) closed spec fn resolved_level(scopes:Seq<std::collections::HashMap<String,kernels::Label>>,
    name:Seq<char>,out:Option<(usize,usize)>) -> bool {
    match out {
        None => forall |i:int| 0<=i<scopes.len() ==> !has_label(#[trigger] scopes[i]@,name),
        Some((scope,level)) => {
            &&& scope<scopes.len()
            &&& forall |i:int| scope<i<scopes.len() ==> !has_label(#[trigger] scopes[i]@,name)
            &&& exists |key:String| #[trigger] scopes[scope as int]@.contains_key(key)
                && key@==name && scopes[scope as int]@[key].level==level
        },
    }
}

pub(crate) closed spec fn recorded_name(a:Map<String,kernels::Label>,b:Map<String,kernels::Label>,name:Seq<char>,pc:usize) -> bool {
    &&& has_label(a,name) && a.dom()==b.dom()
    &&& forall |key:String| a.dom().contains(key) ==> {
        let next=#[trigger] b[key];
        if key@==name { next.level==a[key].level && next.pc==a[key].pc && next.jumps@==a[key].jumps@.push(pc) }
        else { next==a[key] }
    }
}

pub(crate) closed spec fn recorded_origin(a:Map<String,kernels::Label>,b:Map<String,kernels::Label>,o:SiteOrigin) -> bool {
    forall |key:String| a.dom().contains(key) && key@==o.name ==>
        (#[trigger] b[key]).origins@==a[key].origins@.push(o) && b[key].marked@==a[key].marked@
        && b[key].declaration@==a[key].declaration@
}

pub(crate) closed spec fn pending_scope(m:Map<String,kernels::Label>,owner:usize,end:int) -> bool {
    &&& forall |key:String| m.dom().contains(key) ==> {
        let l=#[trigger] m[key];
        &&& l.origins@.len()==l.jumps.len() && l.declaration@==key@
        &&& l.marked@.is_some() ==> l.marked@==Some(l.pc) && l.pc<=end
    }
    &&& forall |key:String,i:int| m.dom().contains(key) && 0<=i<m[key].jumps.len() ==> {
        let l=m[key];
        let o=#[trigger] m[key].origins@[i];
        &&& o.pc==l.jumps@[i] && o.pc<end && o.name==key@ && o.scope==owner && owner<o.depth
        &&& o.level==l.level<=o.top
    }
    &&& forall |p:String,q:String,pc:usize| m.dom().contains(p) && m.dom().contains(q) && p!=q
        && #[trigger] m[p].jumps@.contains(pc) ==> !(#[trigger] m[q].jumps@.contains(pc))
}

#[verifier::spinoff_prover]
pub(super) proof fn recorded_preserves_scope(a:Map<String,kernels::Label>,b:Map<String,kernels::Label>,o:SiteOrigin)
    requires pending_scope(a,o.scope,o.pc as int), recorded_name(a,b,o.name,o.pc), recorded_origin(a,b,o),
        o.scope<o.depth, o.level<=o.top,
        forall |key:String| a.dom().contains(key) && key@==o.name ==> (#[trigger] a[key]).level==o.level,
        forall |p:String,q:String| a.dom().contains(p) && a.dom().contains(q) && p@==o.name && q@==o.name ==> p==q,
    ensures pending_scope(b,o.scope,o.pc+1),
{
    assert forall |key:String,i:int| b.dom().contains(key) && 0<=i<b[key].jumps.len() implies ({
        let l=b[key];
        let z=#[trigger] b[key].origins@[i];
        &&& z.pc==l.jumps@[i] && z.pc<o.pc+1 && z.name==key@ && z.scope==o.scope && z.scope<z.depth
        &&& z.level==l.level<=z.top
    }) by {
        if key@==o.name {
            let old=a[key];
            if i<old.jumps.len() {
                assert(b[key].origins@[i]==old.origins@[i]);
                assert(b[key].jumps@[i]==old.jumps@[i]);
            } else { assert(i==old.jumps.len()); }
        }
    }
    assert forall |p:String,q:String,pc:usize| b.dom().contains(p) && b.dom().contains(q) && p!=q
        && #[trigger] b[p].jumps@.contains(pc) implies !(#[trigger] b[q].jumps@.contains(pc)) by {
        if b[q].jumps@.contains(pc) {
            if pc==o.pc {
                if a[p].jumps@.contains(pc) {
                    let j=choose |j:int| 0<=j<a[p].jumps.len() && a[p].jumps@[j]==pc;
                    assert(a[p].origins@[j].pc==pc && a[p].origins@[j].pc<o.pc);
                }
                if a[q].jumps@.contains(pc) {
                    let j=choose |j:int| 0<=j<a[q].jumps.len() && a[q].jumps@[j]==pc;
                    assert(a[q].origins@[j].pc==pc && a[q].origins@[j].pc<o.pc);
                }
                assert(p@==o.name && q@==o.name);
            } else { assert(a[p].jumps@.contains(pc) && a[q].jumps@.contains(pc)); }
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

pub(super) proof fn finished_scope(m:Map<String,kernels::Label>,owner:usize,code:Seq<u32>,start:usize)
    requires pending_scope(m,owner,code.len() as int),
        forall |key:String| m.dom().contains(key) ==> (#[trigger] m[key]).marked@.is_some(),
        forall |key:String,i:int| m.dom().contains(key) && 0<=i<m[key].jumps.len() ==> start<=#[trigger] m[key].jumps@[i],
    ensures scope_sites(m.kv_pairs(),code,start),
{
    assert forall |p:(String,kernels::Label)| #[trigger] m.kv_pairs().contains(p) implies m.dom().contains(p.0) && m[p.0]==p.1 by {};
    assert forall |p:(String,kernels::Label),i:int| #[trigger] m.kv_pairs().contains(p) && 0<=i<p.1.jumps.len() implies ({
        let pc=#[trigger] p.1.jumps@[i];
        let o=p.1.origins@[i];
        &&& start<=pc<code.len()
        &&& o.pc==pc && o.name==p.0@ && o.scope<o.depth && o.level==p.1.level<=o.top
    }) by { assert(m[p.0].origins@[i]==p.1.origins@[i]); }
    assert forall |p:(String,kernels::Label),q:(String,kernels::Label),pc:usize|
        #[trigger] m.kv_pairs().contains(p) && #[trigger] m.kv_pairs().contains(q) && p!=q && #[trigger] p.1.jumps@.contains(pc)
        implies !q.1.jumps@.contains(pc) by {
        assert(p.0!=q.0);
        assert(m[p.0].jumps@.contains(pc));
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

// A reached source goto uses the whole scope patch, including unrelated
// names. Only its own JMP and the immediately preceding CLOSE are read.
#[verifier::spinoff_prover]
proof fn source_goto_patched<R:crate::aliasing::Detach>(a:Gen,b:Gen,ast:Block,base:int,entry:Scope,repeat:bool,
    at:int,to:int,fuel:nat,plan:Map<String,kernels::Label>,label:(String,kernels::Label),i:int,
    all:Set<(String,kernels::Label)>,raw:Seq<u32>,code:Seq<u32>,start:usize,x:Ctx,c:Snapshot,before:R,detached:R,held:Seq<int>) -> (d:Snapshot)
    requires label_plan(plan,ast@,repeat,base), label_index(ast@,label.0@)==Some(to),
        0<=at<ast.len(), ast@[at] is Goto, ast@[at]->Goto_0@==label.0@, fuel>0,
        all.contains(label), scope_sites(all,raw,start), patched_scope(raw,code,all), label.1.pc<code.len(),
        0<=i<label.1.jumps.len(), label.1.origins@[i].top==a.top,
        label.1.level==plan[ast@[to]->Label_0].level, goto_words(a,b,label.1.level as int,label.1.jumps@[i] as int),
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
        &&& super::statement::label_walk(ast,entry,base,repeat,at,a.scope,x,store(a,x,c),fuel)==
            if o is Normal {super::statement::label_walk(ast,entry,base,repeat,to+1,h,x,s,(fuel-1) as nat)}
            else {Some((h,o,s))}
    }),
{
    let pc=label.1.jumps@[i];
    let level=label.1.level;
    let target=label.1.pc as int;
    let s=store(a,x,c);
    assert(label.1.jumps@.contains(pc));
    scoped_goto_words(a,b,pc,label,all,raw,code);
    planned_target(plan,ast@,repeat,base,label.0@);
    super::statement::source_goto(ast,entry,base,repeat,at,a.scope,x,s,fuel,label.0@,to);
    super::statement::leave_jump_view(level,s);
    if level<a.top {
        goto_leaves_scope(a,b,label.0@,level,pc as int,target,code,x,c,before,detached,held)
    } else {
        assert(c.3==pc && s.locals.len()==level);
        jump_at(x.l,code,c,target);
        (c.0,c.1,c.2,target)
    }
}

// A same-name mark is an entry point, not an executable word.
proof fn source_label_entry(a:Gen,ast:Block,entry:Scope,base:int,repeat:bool,i:int,fuel:nat,
    label:(String,kernels::Label),x:Ctx,code:Seq<u32>,c:Snapshot)
    requires 0<=i<ast.len(), ast@[i] is Label, ast@[i]->Label_0==label.0, fuel>0,
        label.1.marked@==Some(label.1.pc), c.3==label.1.pc,
    ensures reaches(x.l,code,c,c), ({
        let s=store(a,x,c);
        super::statement::label_walk(ast,entry,base,repeat,i,a.scope,x,s,fuel)==
            super::statement::label_walk(ast,entry,base,repeat,i+1,a.scope,x,s,(fuel-1) as nat)
    }),
{
    super::statement::source_label(ast,entry,base,repeat,i,a.scope,x,store(a,x,c),fuel);
    stay(x.l,code,c);
}

// Recording the goto under its resolved name supplies the patch site;
// the label's own mark supplies the destination, not the CLOSE reply.
proof fn recorded_goto_reaches(a:Gen,b:Gen,name:String,pc:usize,
    before:Map<String,kernels::Label>,after:Map<String,kernels::Label>,label:kernels::Label,
    original:Seq<u32>,code:Seq<u32>,x:Ctx,c:Snapshot) -> (d:Snapshot)
    requires recorded_name(before,after,name@,pc), before.dom().contains(name),
        label.level==after[name].level, label.jumps@==after[name].jumps@,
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
    reveal(recorded_name);
    assert(after[name].jumps@==before[name].jumps@.push(pc));
    assert(label.jumps@==before[name].jumps@.push(pc));
    assert(label.jumps@[label.jumps.len()-1]==pc);
    assert(label.jumps@.last()==pc && label.jumps@.contains(pc));
    reached_goto_close(a,b,name@,label.level,pc as int,label.pc as int,label.jumps@,original,code,x,c)
}

// Local simulation at a reached goto. The enclosing emitter still has to
// establish the binding from the source indices to these two bytecode PCs.
#[verifier::spinoff_prover]
proof fn source_goto_edge(a:Gen,b:Gen,ast:Block,base:int,entry:Scope,repeat:bool,at:int,to:int,fuel:nat,
    plan:Map<String,kernels::Label>,before:Map<String,kernels::Label>,after:Map<String,kernels::Label>,
    name:String,label:kernels::Label,pc:usize,raw:Seq<u32>,code:Seq<u32>,x:Ctx,c:Snapshot) -> (d:Snapshot)
    requires label_plan(plan,ast@,repeat,base), label_index(ast@,name@)==Some(to),
        0<=at<ast.len(), ast@[at] is Goto, ast@[at]->Goto_0@==name@, fuel>0,
        before.dom().contains(name), recorded_name(before,after,name@,pc),
        label.level==after[name].level==plan[ast@[to]->Label_0].level, label.jumps@==after[name].jumps@,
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
    planned_target(plan,ast@,repeat,base,name@);
    super::statement::source_goto(ast,entry,base,repeat,at,a.scope,x,store(a,x,c),fuel,name@,to);
    super::statement::leave_jump_view(label.level,store(a,x,c));
    recorded_goto_reaches(a,b,name,pc,before,after,label,raw,code,x,c)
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
    label.mark_pc(&code[..at],&mut last_label_pc);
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
