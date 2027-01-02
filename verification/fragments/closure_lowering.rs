//! Bindings and instruction effects at a function's entry and creation.
use super::*;
use crate::bindings::{capture,interleave as vm};

#[path = "../../src/kernels/closure_lowering.rs"]
pub(super) mod kernels;

#[path = "main_lowering.rs"]
mod main_lowering;
pub(super) use main_lowering::kernels::main_generator;

verus! {

pub(crate) closed spec fn binds_child_slot(a:Gen,b:Gen,name:Seq<char>) -> bool {
    &&& (sane(b) || pending_slot(b)) && (a.top<a.stack ==> sane(b))
    &&& b==(Gen {top:a.top+1,scope:Scope {locals:b.scope.locals,..a.scope},..a})
    &&& b.scope.locals.drop_last()==a.scope.locals
    &&& b.scope.locals.last().0@==name && b.scope.locals.last().1==a.top
    &&& slot(name,b.scope)==Some(a.top as usize)
}

pub(crate) closed spec fn binds_named_slot(a:Gen,b:Gen,name:String) -> bool {
    b.scope.locals==a.scope.locals.push((name,a.top as usize))
}

pub(super) proof fn named_slot_exact(a:Gen,b:Gen,name:String)
    requires binds_named_slot(a,b,name),
    ensures b.scope.locals==a.scope.locals.push((name,a.top as usize)),
{ reveal(binds_named_slot); }

pub(super) proof fn child_slot_is_visible(a:Gen,b:Gen,name:Seq<char>)
    requires binds_child_slot(a,b,name),
    ensures slot(name,b.scope)==Some(a.top as usize),
{ reveal(binds_child_slot); }

pub(super) proof fn child_slot_layout(a:Gen,b:Gen,name:Seq<char>)
    requires binds_child_slot(a,b,name),
    ensures sane(b) || pending_slot(b), a.top<a.stack ==> sane(b), b.top==a.top+1, b.code==a.code,
        b==(Gen {top:a.top+1,scope:Scope {locals:b.scope.locals,..a.scope},..a}),
        b.scope.locals.drop_last()==a.scope.locals,
        b.scope.locals.last().0@==name, b.scope.locals.last().1==a.top,
{ reveal(binds_child_slot); }

pub(super) proof fn local_for_child(a:Gen,b:Gen,name:Seq<char>)
    requires sane(a), b.scope.locals.len()==a.scope.locals.len()+1,
        b.scope.locals.drop_last()==a.scope.locals,
        b.scope.locals.last().0@==name, b.scope.locals.last().1==a.top,
        b == (Gen { top: a.top+1, scope: Scope { locals: b.scope.locals, ..a.scope }, ..a }),
    ensures binds_child_slot(a,b,name),
{
    reveal(pending_slot);
    assert(a==(Gen {top:b.top-1,scope:Scope {locals:b.scope.locals.drop_last(),..b.scope},..b}));
    assert forall |i:int| 0<=i<b.scope.locals.len() implies #[trigger] b.scope.locals[i].1<b.top by {
        if i<a.scope.locals.len() { assert(b.scope.locals[i]==b.scope.locals.drop_last()[i]); }
        else { assert(b.scope.locals[i]==b.scope.locals.last()); }
    }
}

pub(crate) open spec fn installs_child(a:Gen,b:Gen,dest:int,i:int) -> bool {
    let w=b.code.last();
    pushed(a,b,w) && tag(w)==79 && a_of(w)==dest && bx_of(w)==i
}

#[verifier::opaque]
pub(crate) closed spec fn closure_range(code:Seq<u32>,lo:int,hi:int,first:int,end:int) -> bool {
    &&& 0<=lo<=hi<=code.len() && 0<=first<=end
    &&& forall |pc:int| lo<=pc<hi && tag(#[trigger] code[pc])==79 ==> first<=bx_of(code[pc])<end
}

pub(crate) open spec fn marked_child(p:crate::lowering::fixed::sequence::Proto,owners:Seq<bool>) -> bool {
    forall |i:int| 0<=i<p.upvalues.len() && (#[trigger] p.upvalues@[i]).in_stack
        ==> p.upvalues@[i].index<owners.len() && owners[p.upvalues@[i].index as int]
}

pub(crate) struct ScopeFlags {
    pub first_child: int,
    pub close: Seq<bool>,
}

pub(crate) open spec fn scanned_flags(children:Seq<crate::lowering::fixed::sequence::Proto>,first:int) -> ScopeFlags {
    ScopeFlags {first_child:first, close:Seq::new(256,|r:int|
        super::statement::children_capture(children,first,children.len() as int,Some(r as usize)))}
}

#[verifier::opaque]
pub(crate) closed spec fn closures_marked(words:Seq<u32>,children:Seq<crate::lowering::fixed::sequence::Proto>,
    flags:ScopeFlags) -> bool {
    &&& 0<=flags.first_child<=children.len()
    &&& forall |pc:int| 0<=pc<words.len() && tag(#[trigger] words[pc])==79 ==> {
        let p=bx_of(words[pc]);
        flags.first_child<=p<children.len() && marked_child(children[p],flags.close)
    }
}

pub(super) proof fn closures_empty(children:Seq<crate::lowering::fixed::sequence::Proto>,flags:ScopeFlags)
    requires 0<=flags.first_child<=children.len(),
    ensures closures_marked(Seq::empty(),children,flags),
{ reveal(closures_marked); }

pub(super) proof fn closures_append(words:Seq<u32>,word:u32,before:Seq<crate::lowering::fixed::sequence::Proto>,
    after:Seq<crate::lowering::fixed::sequence::Proto>,flags:ScopeFlags)
    requires closures_marked(words,before,flags), prefix(before,after),
        tag(word)==79 ==> flags.first_child<=bx_of(word)<after.len() && marked_child(after[bx_of(word)],flags.close),
    ensures closures_marked(words.push(word),after,flags),
{
    reveal(closures_marked);
    let out=words.push(word);
    assert forall |pc:int| 0<=pc<out.len() && tag(#[trigger] out[pc])==79 implies
        flags.first_child<=bx_of(out[pc])<after.len() && marked_child(after[bx_of(out[pc])],flags.close) by {
        if pc<words.len() { assert(before[bx_of(words[pc])]==after[bx_of(words[pc])]); }
    }
}

pub(super) open spec fn keeps_flags(from:ScopeFlags,to:ScopeFlags) -> bool {
    &&& to.first_child<=from.first_child
    &&& forall |r:int| 0<=r<from.close.len() && #[trigger] from.close[r] ==> r<to.close.len() && to.close[r]
}

pub(super) proof fn closures_absorb(parent:Seq<u32>,child:Seq<u32>,before:Seq<crate::lowering::fixed::sequence::Proto>,
    after:Seq<crate::lowering::fixed::sequence::Proto>,outer:ScopeFlags,inner:ScopeFlags,kept:ScopeFlags)
    requires closures_marked(parent,before,outer), closures_marked(child,after,inner),
        prefix(before,after), 0<=kept.first_child, keeps_flags(outer,kept), keeps_flags(inner,kept),
    ensures closures_marked(parent+child,after,kept),
{
    reveal(closures_marked);
    let words=parent+child;
    assert forall |pc:int| 0<=pc<words.len() && tag(#[trigger] words[pc])==79 implies
        kept.first_child<=bx_of(words[pc])<after.len() && marked_child(after[bx_of(words[pc])],kept.close) by {
        let p=bx_of(words[pc]);
        if pc<parent.len() { assert(before[p]==after[p]); }
        else {
            assert(words[pc]==child[pc-parent.len()]);
            assert(marked_child(after[p],inner.close));
        }
    }
}

pub(crate) closed spec fn named_slot(g:Gen,r:int) -> bool {
    exists |i:int| 0<=i<g.scope.locals.len() && (#[trigger] g.scope.locals[i]).1==r
}

pub(super) proof fn named_slot_at(g:Gen,i:int)
    requires 0<=i<g.scope.locals.len(),
    ensures named_slot(g,g.scope.locals[i].1 as int),
{}

pub(super) proof fn unnamed_slot(g:Gen,r:int)
    requires forall |i:int| 0<=i<g.scope.locals.len() ==> (#[trigger] g.scope.locals[i]).1!=r,
    ensures !named_slot(g,r),
{}

pub(super) open spec fn names_below(a:Gen,b:Gen) -> bool {
    &&& a.top<=b.top && prefix(a.scope.locals,b.scope.locals)
    &&& forall |i:int| a.scope.locals.len()<=i<b.scope.locals.len() ==> a.top<=(#[trigger] b.scope.locals[i]).1
}

pub(super) proof fn names_below_slot(a:Gen,b:Gen,r:int)
    requires names_below(a,b), 0<=r<a.top, named_slot(b,r),
    ensures named_slot(a,r),
{
    let i=choose |i:int| 0<=i<b.scope.locals.len() && (#[trigger] b.scope.locals[i]).1==r;
    assert(a.scope.locals[i]==b.scope.locals[i]);
}

pub(crate) open spec fn captures_named(g:Gen,p:crate::lowering::fixed::sequence::Proto) -> bool {
    forall |i:int| 0<=i<p.upvalues.len() && (#[trigger] p.upvalues@[i]).in_stack
        && p.upvalues@[i].index<g.top ==> named_slot(g,p.upvalues@[i].index as int)
}

// A child can capture only named slots below the incoming lexical frontier.
// Registers above that frontier can become locals within the emitted range.
pub(crate) open spec fn closure_extension(a:Gen,b:Gen) -> bool {
    if a.code.len()==b.code.len() && a.children==b.children { true }
    else {
        a.code.len()<=b.code.len() && prefix(a.children,b.children)
            && closures_marked(b.code.skip(a.code.len() as int),b.children,scanned_flags(b.children,a.children.len() as int))
            && forall |p:int| a.children.len()<=p<b.children.len() ==> captures_named(a,#[trigger] b.children[p])
    }
}

pub(super) proof fn unchanged_closures(a:Gen,b:Gen)
    requires a.children==b.children, a.code.len()==b.code.len(),
    ensures closure_extension(a,b),
{}

pub(super) proof fn appended_plain_closures(a:Gen,b:Gen,w:u32)
    requires b.children==a.children, b.code==a.code.push(w), tag(w)!=79,
    ensures closure_extension(a,b),
{
    let flags=scanned_flags(b.children,a.children.len() as int);
    closures_empty(a.children,flags);
    closures_append(Seq::empty(),w,a.children,b.children,flags);
    assert(b.code.skip(a.code.len() as int) =~= Seq::empty().push(w));
}

#[verifier::spinoff_prover]
pub(super) proof fn closure_extensions_join(a:Gen,b:Gen,c:Gen)
    requires closure_extension(a,b), closure_extension(b,c), prefix(b.code,c.code),
        b.children!=c.children ==> names_below(a,b),
    ensures closure_extension(a,c),
{
    assert forall |p:int| a.children.len()<=p<c.children.len() implies captures_named(a,#[trigger] c.children[p]) by {
        if p<b.children.len() { assert(c.children[p]==b.children[p]); }
        else {
            let child=c.children[p];
            assert(captures_named(b,child));
            assert forall |i:int| 0<=i<child.upvalues.len() && (#[trigger] child.upvalues@[i]).in_stack
                && child.upvalues@[i].index<a.top implies named_slot(a,child.upvalues@[i].index as int) by {
                names_below_slot(a,b,child.upvalues@[i].index as int);
            }
        }
    }
    if a.code.len()==b.code.len() && a.children==b.children { return; }
    if b.code.len()==c.code.len() && b.children==c.children {
        assert(b.code =~= c.code);
        return;
    }
    let first=a.children.len() as int;
    let mid=b.children.len() as int;
    let outer=scanned_flags(b.children,first);
    let inner=scanned_flags(c.children,mid);
    let kept=scanned_flags(c.children,first);
    assert forall |r:int| 0<=r<outer.close.len() && #[trigger] outer.close[r]
        implies r<kept.close.len() && kept.close[r] by {
        super::statement::scan_mark_widens(b.children,c.children,first,first,r as usize);
    }
    assert forall |r:int| 0<=r<inner.close.len() && #[trigger] inner.close[r]
        implies r<kept.close.len() && kept.close[r] by {
        super::statement::scan_mark_widens(c.children,c.children,first,mid,r as usize);
    }
    let left=b.code.skip(a.code.len() as int);
    let right=c.code.skip(b.code.len() as int);
    closures_absorb(left,right,b.children,c.children,outer,inner,kept);
    assert(c.code.skip(a.code.len() as int) =~= left+right);
    assert(prefix(a.children,c.children));
}

pub(super) proof fn patched_closures(a:Gen,b:Gen,c:Gen,pc:int)
    requires closure_extension(a,b), patched(b,c,pc),
    ensures closure_extension(a,c),
{
    assert forall |i:int| a.code.len()<=i<c.code.len() && tag(#[trigger] c.code[i])==79 implies c.code[i]==b.code[i] by {
        assert(i!=pc);
    }
    kept_closures(a,b,c);
}

pub(super) proof fn loop_closures(a:Gen,b:Gen,c:Gen,pc:int,header:u32,back:u32)
    requires closure_extension(a,b), 0<=pc<b.code.len(), b.children==c.children,
        c.code==b.code.update(pc,header).push(back), tag(header)!=79, tag(back)!=79,
    ensures closure_extension(a,c),
{
    let mid=Gen {code:b.code.update(pc,header),..b};
    assert forall |i:int| a.code.len()<=i<mid.code.len() && tag(#[trigger] mid.code[i])==79 implies
        mid.code[i]==b.code[i] by { assert(i!=pc); }
    kept_closures(a,b,mid);
    appended_plain_closures(mid,c,back);
    closure_extensions_join(a,mid,c);
}

pub(super) proof fn extension_range(a:Gen,b:Gen)
    requires closure_extension(a,b),
    ensures closure_range(b.code,a.code.len() as int,b.code.len() as int,a.children.len() as int,b.children.len() as int),
{
    reveal(closures_marked);
    reveal(closure_range);
    let words=b.code.skip(a.code.len() as int);
    assert forall |pc:int| a.code.len()<=pc<b.code.len() && tag(#[trigger] b.code[pc])==79 implies
        a.children.len()<=bx_of(b.code[pc])<b.children.len() by {
        assert(words[pc-a.code.len()]==b.code[pc]);
    }
}

pub(super) proof fn kept_closures(a:Gen,b:Gen,c:Gen)
    requires closure_extension(a,b), b.children==c.children, a.code.len()<=c.code.len()<=b.code.len(),
        forall |i:int| a.code.len()<=i<c.code.len() && tag(#[trigger] c.code[i])==79 ==>
            tag(b.code[i])==79 && bx_of(c.code[i])==bx_of(b.code[i]),
    ensures closure_extension(a,c),
{
    reveal(closures_marked);
    let raw=b.code.skip(a.code.len() as int);
    let words=c.code.skip(a.code.len() as int);
    let flags=scanned_flags(c.children,a.children.len() as int);
    assert forall |i:int| 0<=i<words.len() && tag(#[trigger] words[i])==79 implies
        flags.first_child<=bx_of(words[i])<c.children.len() && marked_child(c.children[bx_of(words[i])],flags.close) by {
        let at=i+a.code.len();
        assert(words[i]==c.code[at] && raw[i]==b.code[at]);
        assert(tag(raw[i])==79 && bx_of(words[i])==bx_of(raw[i]));
    }
}

#[verifier::opaque]
pub(crate) closed spec fn marked_range(code:Seq<u32>,lo:int,hi:int,
    children:Seq<crate::lowering::fixed::sequence::Proto>,owners:Seq<bool>) -> bool {
    &&& 0<=lo<=hi<=code.len()
    &&& forall |pc:int| lo<=pc<hi && tag(#[trigger] code[pc])==79
        ==> bx_of(code[pc])<children.len() && marked_child(children[bx_of(code[pc])],owners)
}

pub(super) proof fn single_closure_range(code:Seq<u32>,pc:int,i:int)
    requires 0<=pc<code.len(), 0<=i, tag(code[pc])==79, bx_of(code[pc])==i,
    ensures closure_range(code,pc,pc+1,i,i+1),
{ reveal(closure_range); }

pub(super) proof fn installed_range(a:Gen,b:Gen,dest:int,i:int)
    requires installs_child(a,b,dest,i), 0<=i,
    ensures closure_range(b.code,a.code.len() as int,b.code.len() as int,i,i+1),
{
    reveal(pushed);
    single_closure_range(b.code,a.code.len() as int,i);
}

pub(super) proof fn ranges_join(code:Seq<u32>,lo:int,mid:int,hi:int,first:int,next:int,end:int)
    requires closure_range(code,lo,mid,first,next), closure_range(code,mid,hi,next,end),
    ensures closure_range(code,lo,hi,first,end),
{ reveal(closure_range); }

pub(super) proof fn marked_ranges_join(code:Seq<u32>,lo:int,mid:int,hi:int,
    children:Seq<crate::lowering::fixed::sequence::Proto>,owners:Seq<bool>)
    requires marked_range(code,lo,mid,children,owners), marked_range(code,mid,hi,children,owners),
    ensures marked_range(code,lo,hi,children,owners),
{ reveal(marked_range); }

pub(super) proof fn closure_range_preserved(raw:Seq<u32>,code:Seq<u32>,lo:int,hi:int,first:int,end:int)
    requires closure_range(raw,lo,hi,first,end), hi<=code.len(),
        forall |pc:int| lo<=pc<hi && tag(#[trigger] code[pc])==79 ==> code[pc]==raw[pc],
    ensures closure_range(code,lo,hi,first,end),
{ reveal(closure_range); }

pub(super) proof fn mark_range_from_children(code:Seq<u32>,lo:int,hi:int,first:int,end:int,
    children:Seq<crate::lowering::fixed::sequence::Proto>,owners:Seq<bool>)
    requires closure_range(code,lo,hi,first,end), end<=children.len(),
        forall |p:int| first<=p<end ==> marked_child(#[trigger] children[p],owners),
    ensures marked_range(code,lo,hi,children,owners),
{ reveal(closure_range); reveal(marked_range); }

pub(super) proof fn marked_child_addresses(l:&Layout,desc:Seq<capture::Descriptor>,
    child:crate::lowering::fixed::sequence::Proto,owners:Seq<bool>)
    requires capture::descriptor_cells(desc,child.upvalues@), marked_child(child,owners),
        forall |r:int| 0<=r<l.regs.len() ==> #[trigger] l.regs@[r]==r,
        forall |i:int| 0<=i<l.up.len() ==> #[trigger] l.up@[i]>=l.regs.len(),
        forall |i:int| 0<=i<child.upvalues.len() ==> {
            let d=#[trigger] child.upvalues@[i];
            if d.in_stack {d.index<l.regs.len()} else {d.index<l.up.len()}
        },
    ensures capture::captured_marked(l,desc,owners),
{
    let ds=child.upvalues@;
    let refs=capture::captured(l,desc);
    capture::captured_count(l,desc,ds);
    assert forall |i:int| 0<=i<refs.len() && #[trigger] refs[i]<l.regs.len()
        implies refs[i]<owners.len() && owners[refs[i] as int] by {
        capture::captured_slot(l,desc,ds,i);
        assert(ds[i].in_stack);
        assert(refs[i]==ds[i].index);
    }
}

#[verifier::spinoff_prover]
pub(super) proof fn marked_range_step(l:Layout,code:Seq<u32>,lo:int,hi:int,d:Snapshot,
    children:Seq<crate::lowering::fixed::sequence::Proto>,owners:Seq<bool>)
    requires marked_range(code,lo,hi,children,owners), lo<=d.3<hi, world_enabled(l,d,code),
        heap_owners(heap(l,d),owners), owners.len()<=l.regs.len(),
        tag(code[d.3])==79 ==> {
            let p=bx_of(code[d.3]);
            &&& p<l.descriptors.len() && p<children.len()
            &&& capture::descriptor_cells(l.descriptors@[p]@,children[p].upvalues@)
            &&& forall |i:int| 0<=i<children[p].upvalues.len() && !(#[trigger] children[p].upvalues@[i]).in_stack
                ==> children[p].upvalues@[i].index<l.up.len()
        },
        forall |r:int| 0<=r<l.regs.len() ==> #[trigger] l.regs@[r]==r,
        forall |i:int| 0<=i<l.up.len() ==> #[trigger] l.up@[i]>=l.regs.len(),
    ensures heap_owners(heap(l,world_step(l,d,code)),owners),
{
    reveal(marked_range);
    let w=code[d.3];
    if tag(w)==79 {
        let p=bx_of(w);
        assert forall |i:int| 0<=i<children[p].upvalues.len() && (#[trigger] children[p].upvalues@[i]).in_stack
            implies children[p].upvalues@[i].index<l.regs.len() by { assert(marked_child(children[p],owners)); }
        marked_child_addresses(&l,l.descriptors@[p]@,children[p],owners);
    }
    world_owners_step(l,d,code,owners);
}

// Outside the certified range the probe cannot dispatch CLOSURE.
#[verifier::spinoff_prover]
pub(super) proof fn marked_probe(x:Ctx,raw:Seq<u32>,code:Seq<u32>,lo:int,hi:int,c:Snapshot,d:Snapshot,n:nat,
    children:Seq<crate::lowering::fixed::sequence::Proto>,owners:Seq<bool>)
    requires marked_range(raw,lo,hi,children,owners), 0<=lo<=hi<=raw.len(),
        forall |pc:int| 0<=pc<code.len() && tag(#[trigger] code[pc])==79 ==> lo<=pc<hi && code[pc]==raw[pc],
        world_trace(x.l,c,code,n)==Some(d), allocation_schedule(x,code,c),
        descriptor_layout(x.l,children), heap_owners(heap(x.l,c),owners),
        forall |r:int| 0<=r<x.l.regs.len() ==> #[trigger] x.l.regs@[r]==r,
        forall |i:int| 0<=i<x.l.up.len() ==> #[trigger] x.l.up@[i]>=x.l.regs.len(),
    ensures heap_owners(heap(x.l,d),owners),
    decreases n,
{
    if n>0 {
        assert(world_enabled(x.l,c,code));
        world_threading::trace_entry_size(x.l,code,c,n);
        let w=code[c.3];
        if tag(w)==79 {
            stay(x.l,code,c);
            assert(valid(&x.l,c.0,c.1,c.2,c.3,code)) by { reveal(allocation_schedule); }
            let p=bx_of(w);
            reveal(marked_range);
            reveal(descriptor_layout);
            let desc=x.l.descriptors@[p]@;
            let child=children[p];
            capture::admitted_child(&x.l,c.0,c.1,c.2,w);
            assert forall |i:int| 0<=i<child.upvalues.len() implies {
                let d=#[trigger] child.upvalues@[i];
                if d.in_stack {d.index<x.l.regs.len()} else {d.index<x.l.up.len()}
            } by {
                capture::captured_slot(&x.l,desc,child.upvalues@,i);
                assert(0<=i<desc.len());
            }
            marked_child_addresses(&x.l,desc,child,owners);
        }
        world_owners_step(x.l,c,code,owners);
        let next=world_step(x.l,c,code);
        assert(world_trace(x.l,next,code,0)==Some(next));
        assert(world_trace(x.l,c,code,1)==Some(next));
        allocation_schedule_reached(x,code,c,next);
        marked_probe(x,raw,code,lo,hi,next,d,(n-1) as nat,children,owners);
    }
}

pub(super) proof fn closure_opcode(a:Gen,b:Gen,dest:int,i:int)
    requires installs_child(a,b,dest,i),
    ensures grows(a,b), b.code==a.code.push(b.code.last()), tag(b.code.last())==79, a_of(b.code.last())==dest,
{ reveal(installs_child); reveal(pushed); }

pub(crate) closed spec fn emits_vararg_prep(a:Gen,b:Gen) -> bool {
    emitted(a,b,83,0,0,0,false)
}

pub(super) proof fn vararg_prep_grows(a:Gen,b:Gen)
    requires emits_vararg_prep(a,b),
    ensures grows(a,b), b.code==a.code.push(b.code.last()), word(b.code.last(),83,0,0,0,false),
{ reveal(emits_vararg_prep); }

pub(crate) closed spec fn implicit_return(a:Gen,b:Gen,adjustment:int) -> bool {
    emitted(a,b,70,a.top,1,adjustment,true)
}

pub(super) proof fn implicit_return_grows(a:Gen,b:Gen,adjustment:int)
    requires implicit_return(a,b,adjustment),
    ensures grows(a,b), word(b.code.last(),70,a.top,1,adjustment,true), b.code==a.code.push(b.code.last()),
{ reveal(implicit_return); }

proof fn nothing_returned(a:Gen,b:Gen,adjustment:int,regs:Seq<Value>,i:int)
    requires implicit_return(a,b,adjustment), i>=0,
    ensures crate::result_at(regs,b.code.last(),i)==Value::Nil,
{
}

// A child that falls through returns no values. Specialization may
// shorten RETURN only when its whole-function closing check allows it;
// jump threading does not change the terminal word at all.
fn finalize_implicit_return(g:&mut Generator<'_>,adjustment:usize,flags:u8,
    children:&[crate::lowering::fixed::sequence::Proto]) -> (out:Result<()>)
    requires sane(old(g)@),
    ensures out.is_ok() ==> ({
        let a=old(g)@;
        let w=final(g)@.code.last();
        &&& final(g)@.code.len()==a.code.len()+1
        &&& a_of(w)==a.top
        &&& (tag(w)==70 && b_of(w)==1 && c_of(w)==adjustment || tag(w)==71 && adjustment==0)
        &&& forall |r:Seq<Value>,i:int| i>=0 ==> #[trigger] crate::result_at(r,w,i)==Value::Nil
    }),
{
    use crate::lowering::fixed::sequence::{specialize_code,eligible};
    use crate::branch::threading::unchanged_non_jump;
    g.emit_implicit_return(adjustment)?;
    let ghost after=g@.code;
    if !specialize_code(flags,children,&mut g.proto.code) { return failure("invalid opcode"); }
    let ghost specialized=g@.code;
    proof {
        if eligible(flags,children@,after) {
            assert(crate::lowering::fixed::sequence::rewritten(after.last(),specialized.last()));
        }
        assert(tag(specialized.last())==70 || tag(specialized.last())==71);
    }
    if crate::branch::thread_jumps(&mut g.proto.code).is_err() { return failure("invalid jump"); }
    proof {
        unchanged_non_jump(specialized,g@.code,specialized.len() as int-1);
    }
    Ok(())
}

// A normal source exit reaches the appended implicit return. Both final
// rewrites preserve arrival there and its empty result before Closing.
proof fn fallthrough_returns_empty(a:Gen,body:Gen,raw:Gen,st:Block,x:Ctx,c:Snapshot,
    adjustment:int,special:Seq<u32>,finished:Seq<u32>) -> (d:Snapshot)
    requires body.exits==a.exits, implicit_return(body,raw,adjustment), body.top<=x.l.regs.len(),
        statement::runs(a,Gen { top:a.top,..body },statement::block_meaning(st,a.scope)),
        statement::begins(a.code.len() as int,Gen { top:a.top,..body },x,raw.code,c),
        capture::detached(&x.l,a.top),
        statement::linear_block_run(st,a.scope,x,store(a,x,c)).is_some(),
        statement::linear_block_run(st,a.scope,x,store(a,x,c)).unwrap().0 is Normal,
        raw.code.len()==special.len(), forall |i:int| 0<=i<raw.code.len() ==>
            crate::lowering::fixed::sequence::rewritten(raw.code[i],#[trigger] special[i]),
        crate::branch::same_jump_exits(special,finished),
    ensures
        return_trace(x.l,finished,c,d,Seq::empty(),heap(x.l,d)), d.3==body.code.len(),
        store(Gen { top:a.top,..body },x,d)==statement::linear_block_run(st,a.scope,x,store(a,x,c)).unwrap().1,
{
    let clipped=Gen { top:a.top,..body };
    let meaning=statement::block_meaning(st,a.scope);
    statement::block_means(st,a.scope,x,store(a,x,c));
    statement::begins_frame(a.code.len() as int,clipped,x,raw.code,c);
    statement::unbroken_runs(a,clipped,meaning,x,raw.code,c);
    let t=meaning(x,store(a,x,c)).unwrap().1;
    let d=choose |d:Snapshot| #[trigger] statement::ended(clipped,x,raw.code,c,d,t);
    statement::ended_at(clipped,x,raw.code,c,d,t);
    assert(raw.code[d.3]==raw.code.last());
    assert(crate::lowering::fixed::sequence::rewritten(raw.code[d.3],special[d.3]));
    assert(tag(special[d.3])==70 || tag(special[d.3])==71);
    super::exit_rewrite::rewritten_reaches(x.l,c,d,raw.code,special);
    super::world_threading::threaded_reaches(x.l,special,finished,c,d);
    crate::branch::threading::unchanged_non_jump(special,finished,d.3);
    assert(return_at(x.l,d,finished,None)==Some((Seq::<Value>::empty(),heap(x.l,d)))) by {
        assert(d.0.subrange(body.top,body.top) =~= Seq::<Value>::empty());
    }
    assert(open_run(x.l,d,finished,None,0)==Some((d,None)));
    d
}

// When the executable layout supplies the selected child's descriptors,
// the closure points at their live cells, not at copies of the values.
pub(super) proof fn installed_closure(a:Gen,b:Gen,dest:int,child:int,l:&Layout,cells:Seq<Value>,log:Seq<Entry>,id:usize)
    requires installs_child(a,b,dest,child), vm::valid(l,cells,log,id,a.code.len() as int,b.code),
    ensures vm::trace(l,cells,log,id,a.code.len() as int,b.code,1)==
        Some((cells.update(dest,Value::Closure(id,child as usize)),log,(id+1) as usize,b.code.len() as int)),
{
    let at=a.code.len() as int;
    let w=b.code.last();
    assert(b.code[at]==w);
    capture::closure_write(cells,id,w);
    reveal_with_fuel(vm::trace,2);
}

// parameter_slots assigns source names to the exact initialized cells
// in the fixed-call entry model. Omitted arguments take the nil arm.
proof fn fixed_parameter_value(params:Seq<String>,locals:Seq<(String,usize)>,caller:Seq<Value>,
                              call:u32,n:nat,i:int)
    requires locals.len()==params.len(), 0<=i<params.len()<=n,
        forall |j:int| 0<=j<locals.len() ==> #[trigger] locals[j].1==j && locals[j].0@==params[j]@,
        0<b_of(call), a_of(call)+b_of(call)<=caller.len(),
    ensures locals[i].0@==params[i]@,
        crate::arguments(caller,call,n)[locals[i].1 as int] ==
            if i<b_of(call)-1 { caller[a_of(call)+1+i] } else { Value::Nil },
{
}

} // verus!
