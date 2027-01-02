//! The cell selection part of CLOSURE. Capturing copies addresses,
//! so later writes are visible through every alias to the same slot.
use super::{Entry,Layout,Value};
use vstd::prelude::*;

verus! {
#[derive(Clone,Copy)]
pub(super) struct Descriptor { pub(super) in_stack:bool, pub(super) index:usize }

spec fn address(l:&Layout,d:Descriptor) -> usize {
    if d.in_stack { l.regs@[d.index as int] } else { l.up@[d.index as int] }
}

spec fn valid(l:&Layout,d:Descriptor,n:usize) -> bool {
    &&& d.index < (if d.in_stack { l.regs.len() } else { l.up.len() })
    &&& address(l,d) < n
}

pub(super) closed spec fn captured(l:&Layout,desc:Seq<Descriptor>) -> Seq<usize> {
    Seq::new(desc.len(),|i:int| address(l,desc[i]))
}

pub(super) proof fn captured_len(l:&Layout,desc:Seq<Descriptor>)
    ensures captured(l,desc).len()==desc.len(),
{ reveal(captured); }

pub(super) proof fn captured_hidden(l:&Layout,k:&Layout,desc:Seq<Descriptor>)
    requires *k==(Layout{hidden:false,..*l}),
    ensures captured(l,desc)==captured(k,desc),
{ assert(captured(l,desc) =~= captured(k,desc)); }

pub(super) proof fn captured_at(l:&Layout,desc:Seq<Descriptor>,i:int)
    requires 0<=i<desc.len(),
    ensures captured(l,desc)[i]==if desc[i].in_stack {l.regs@[desc[i].index as int]} else {l.up@[desc[i].index as int]},
{ reveal(captured); }

fn capture(l:&Layout, desc:&Vec<Descriptor>, n:usize) -> (out:Vec<usize>)
    requires forall |i:int| 0 <= i < desc.len() ==> valid(l,#[trigger] desc@[i],n),
    ensures out@ == captured(l,desc@),
{
    let mut refs = Vec::new();
    while refs.len() < desc.len()
        invariant
            refs.len() <= desc.len(),
            forall |i:int| 0 <= i < desc.len() ==> valid(l,#[trigger] desc@[i],n),
            forall |i:int| 0 <= i < refs.len() ==> #[trigger] refs@[i] == address(l,desc@[i]),
        decreases desc.len()-refs.len(),
    {
        let item = desc[refs.len()];
        let index = item.index;
        refs.push(if item.in_stack { l.regs[index] } else { l.up[index] });
    }
    assert(refs@ =~= captured(l,desc@));
    refs
}

proof fn observe_write(l:&Layout,desc:Seq<Descriptor>,cells:Seq<Value>,i:int,slot:int,v:Value)
    requires
        cells.len() <= usize::MAX,
        0 <= i < desc.len(), valid(l,desc[i],cells.len() as usize),
        0 <= slot < cells.len(),
    ensures ({
        let target = captured(l,desc)[i] as int;
        target < cells.len() && cells.update(slot,v)[target]
            == if slot == address(l,desc[i]) { v } else { cells[target] }
    }),
{
}

// A register is a reply-visible cell only after CLOSURE has opened it.
#[verifier::opaque]
pub(super) closed spec fn open_slots(log:Seq<Entry>) -> Set<int>
    decreases log.len(),
{
    if log.len()==0 { Set::empty() }
    else if let Entry::OpenCells(slots)=log.last() { slots@ }
    else { open_slots(log.drop_last()) }
}

pub(super) open spec fn open_below(log:Seq<Entry>,n:int) -> bool {
    forall |i:int| #[trigger] open_slots(log).contains(i) ==> 0<=i<n
}

// Each entry repeats the closing flag of the lexical scope owning that slot.
#[verifier::opaque]
pub(super) closed spec fn cells_owned(log:Seq<Entry>,owners:Seq<bool>) -> bool {
    forall |r:int| #[trigger] open_slots(log).contains(r) ==> 0<=r<owners.len() && owners[r]
}

pub(super) proof fn owners_initial(owners:Seq<bool>)
    ensures cells_owned(Seq::empty(),owners),
{
    reveal(cells_owned);
    reveal_with_fuel(open_slots,1);
}

pub(super) proof fn owned_below(log:Seq<Entry>,owners:Seq<bool>)
    requires cells_owned(log,owners),
    ensures open_below(log,owners.len() as int),
{
    reveal(cells_owned);
}

pub(super) proof fn owned_cut_below(log:Seq<Entry>,owners:Seq<bool>,base:int,cut:int)
    requires cells_owned(log,owners), open_below(log,cut), 0<=base<=cut,
        forall |i:int| base<=i<cut && i<owners.len() ==> !#[trigger] owners[i],
    ensures open_below(log,base),
{
    reveal(cells_owned);
    reveal(open_below);
}

pub(super) proof fn owners_at_entry(log:Seq<Entry>,owners:Seq<bool>,base:int)
    requires 0<=base<=owners.len(), open_below(log,base),
        forall |i:int| 0<=i<base ==> #[trigger] owners[i],
    ensures cells_owned(log,owners),
{ reveal(cells_owned); }

pub(super) proof fn owners_enter(log:Seq<Entry>,outer:Seq<bool>,inner:Seq<bool>)
    requires cells_owned(log,outer), outer.len()<=inner.len(), inner.take(outer.len() as int)==outer,
    ensures cells_owned(log,inner),
{
    reveal(cells_owned);
}

pub(super) proof fn owners_keep(before:Seq<Entry>,after:Seq<Entry>,owners:Seq<bool>)
    requires cells_owned(before,owners), open_slots(after).subset_of(open_slots(before)),
    ensures cells_owned(after,owners),
{
    reveal(cells_owned);
}

pub(super) proof fn owners_project(before:Seq<Entry>,after:Seq<Entry>,owners:Seq<bool>,base:int)
    requires cells_owned(before,owners), 0<=base<=owners.len(),
        open_slots(after).subset_of(open_slots(before)), open_below(after,base),
    ensures cells_owned(after,owners.take(base)),
{
    reveal(cells_owned);
}

pub(super) proof fn owners_leave_unmarked(log:Seq<Entry>,owners:Seq<bool>,base:int)
    requires cells_owned(log,owners), 0<=base<=owners.len(),
        forall |r:int| base<=r<owners.len() ==> !(#[trigger] owners[r]),
    ensures cells_owned(log,owners.take(base)), open_below(log,base),
{
    reveal(cells_owned);
}

pub(super) proof fn no_open_cells()
    ensures open_slots(Seq::empty())==Set::empty(),
{ reveal_with_fuel(open_slots,1); }

pub(super) proof fn open_after(log:Seq<Entry>,entry:Entry)
    ensures open_slots(log.push(entry))==match entry { Entry::OpenCells(slots)=>slots@, _=>open_slots(log) },
{
    reveal_with_fuel(open_slots,1);
    assert(log.push(entry).drop_last() =~= log);
}

pub(super) closed spec fn publish(slots:Set<int>,regs:Seq<Value>) -> Map<int,Value> {
    Map::new(slots,|i:int| regs[i])
}

pub(super) closed spec fn refresh(regs:Seq<Value>,cells:Map<int,Value>) -> Seq<Value> {
    Seq::new(regs.len(), |i:int| if cells.dom().contains(i) { cells[i] } else { regs[i] })
}

pub(super) proof fn published(slots:Set<int>,regs:Seq<Value>)
    ensures publish(slots,regs).dom()==slots,
        forall |i:int| #[trigger] slots.contains(i) ==> publish(slots,regs)[i]==regs[i],
{
}

pub(super) proof fn refresh_length(regs:Seq<Value>,cells:Map<int,Value>)
    ensures refresh(regs,cells).len()==regs.len(),
{}

pub(super) proof fn refreshed(regs:Seq<Value>,cells:Map<int,Value>,i:int)
    requires 0<=i<regs.len(),
    ensures refresh(regs,cells).len()==regs.len(),
        refresh(regs,cells)[i]==if cells.dom().contains(i) { cells[i] } else { regs[i] },
{
}

pub(super) proof fn publish_prefix(slots:Set<int>,regs:Seq<Value>,n:int)
    requires 0<=n<=regs.len(), forall |i:int| #[trigger] slots.contains(i) ==> 0<=i<n,
    ensures publish(slots,regs.take(n))==publish(slots,regs),
{
    assert(publish(slots,regs.take(n)) =~= publish(slots,regs));
}

pub(super) proof fn refresh_prefix(regs:Seq<Value>,cells:Map<int,Value>,n:int)
    requires 0<=n<=regs.len(),
    ensures refresh(regs,cells).take(n)==refresh(regs.take(n),cells),
{
    assert(refresh(regs,cells).take(n) =~= refresh(regs.take(n),cells));
}

pub(super) proof fn refresh_empty(regs:Seq<Value>,cells:Map<int,Value>)
    requires cells.dom().is_empty(),
    ensures refresh(regs,cells)==regs,
{
    assert(refresh(regs,cells) =~= regs);
}

pub(super) proof fn refresh_published(slots:Set<int>,regs:Seq<Value>)
    ensures refresh(regs,publish(slots,regs))==regs,
{
    assert(refresh(regs,publish(slots,regs)) =~= regs);
}

pub(super) proof fn publish_refreshed(slots:Set<int>,regs:Seq<Value>,cells:Map<int,Value>)
    requires cells.dom()==slots, forall |i:int| #[trigger] slots.contains(i) ==> 0<=i<regs.len(),
    ensures publish(slots,refresh(regs,cells))==cells,
{
    assert(publish(slots,refresh(regs,cells)) =~= cells);
}

pub(super) closed spec fn opened_child(l:&Layout,log:Seq<Entry>,p:int) -> Seq<Entry> {
    let refs = captured(l,l.descriptors@[p]@);
    let newly = refs.to_set().filter(|i:usize| i<l.regs.len()).map(|i:usize| i as int);
    if newly.subset_of(open_slots(log)) { log }
    else { log.push(Entry::OpenCells(Ghost(open_slots(log).union(newly)))) }
}

pub(super) proof fn opened_child_view(l:&Layout,log:Seq<Entry>,p:int)
    ensures ({let refs=captured(l,l.descriptors@[p]@);
        let added=refs.to_set().filter(|i:usize| i<l.regs.len()).map(|i:usize| i as int);
        let open=open_slots(log).union(added);
        opened_child(l,log,p)==if added.subset_of(open_slots(log)) {log}
            else {log.push(Entry::OpenCells(Ghost(open)))}
    }),
{ reveal(opened_child); }

pub(super) open spec fn opened(l:&Layout,log:Seq<Entry>,w:u32) -> Seq<Entry> {
    opened_child(l,log,crate::bx_of(w))
}

pub(super) proof fn opened_child_cells(l:&Layout,log:Seq<Entry>,p:int)
    ensures opened_child(l,log,p).len()<=log.len()+1,
        open_slots(log).subset_of(open_slots(opened_child(l,log,p))),
        super::close_slots(opened_child(l,log,p))==super::close_slots(log),
        open_slots(opened_child(l,log,p))==open_slots(log).union(
            captured(l,l.descriptors@[p]@).to_set().filter(|i:usize| i<l.regs.len()).map(|i:usize| i as int)),
{
    let refs=captured(l,l.descriptors@[p]@);
    let added=refs.to_set().filter(|i:usize| i<l.regs.len()).map(|i:usize| i as int);
    if !added.subset_of(open_slots(log)) {
        let mark=Entry::OpenCells(Ghost(open_slots(log).union(added)));
        open_after(log,mark);
        super::close_slots_after(log,mark);
    } else {
        assert(open_slots(log).union(added) =~= open_slots(log));
    }
}

pub(super) proof fn opened_child_below(l:&Layout,log:Seq<Entry>,p:int,base:int)
    requires open_below(log,base), 0<=p<l.descriptors.len(),
        forall |i:int| 0<=i<l.descriptors@[p].len() && (#[trigger] captured(l,l.descriptors@[p]@)[i])<l.regs.len()
            ==> captured(l,l.descriptors@[p]@)[i]<base,
    ensures open_below(opened_child(l,log,p),base),
{
    let refs=captured(l,l.descriptors@[p]@);
    let inside=refs.to_set().filter(|r:usize| r<l.regs.len());
    let added=inside.map(|r:usize| r as int);
    if !added.subset_of(open_slots(log)) {
        open_after(log,Entry::OpenCells(Ghost(open_slots(log).union(added))));
        assert forall |r:int| #[trigger] open_slots(opened_child(l,log,p)).contains(r) implies 0<=r<base by {
            if !open_slots(log).contains(r) {
                let a=choose |a:usize| #[trigger] inside.contains(a) && r==a as int;
                let i=choose |i:int| 0<=i<refs.len() && #[trigger] refs[i]==a;
            }
        }
    }
}

pub(super) open spec fn captured_marked(l:&Layout,desc:Seq<Descriptor>,owners:Seq<bool>) -> bool {
    let refs=captured(l,desc);
    forall |i:int| 0<=i<refs.len() && #[trigger] refs[i]<l.regs.len()
        ==> refs[i]<owners.len() && owners[refs[i] as int]
}

pub(super) closed spec fn descriptor_cells(desc:Seq<Descriptor>, slots:Seq<crate::lowering::fixed::sequence::Upvalue>) -> bool {
    desc.len()==slots.len() && forall |i:int| 0<=i<desc.len() ==>
        (#[trigger] desc[i]).in_stack==slots[i].in_stack && desc[i].index==slots[i].index
}

pub(super) proof fn captured_count(l:&Layout,desc:Seq<Descriptor>,slots:Seq<crate::lowering::fixed::sequence::Upvalue>)
    requires descriptor_cells(desc,slots),
    ensures captured(l,desc).len()==slots.len(),
{}

pub(super) proof fn captured_slot(l:&Layout,desc:Seq<Descriptor>,slots:Seq<crate::lowering::fixed::sequence::Upvalue>,i:int)
    requires descriptor_cells(desc,slots), 0<=i<slots.len(),
    ensures desc.len()==slots.len(), desc[i].in_stack==slots[i].in_stack, desc[i].index==slots[i].index,
        captured(l,desc).len()==slots.len(), captured(l,desc)[i]==
        if slots[i].in_stack { l.regs@[slots[i].index as int] } else { l.up@[slots[i].index as int] },
{}

pub(super) proof fn owners_open(l:&Layout,log:Seq<Entry>,w:u32,owners:Seq<bool>)
    requires cells_owned(log,owners), crate::bx_of(w)<l.descriptors.len(),
        captured_marked(l,l.descriptors@[crate::bx_of(w)]@,owners),
    ensures cells_owned(opened(l,log,w),owners),
{
    reveal(cells_owned);
    let refs=captured(l,l.descriptors@[crate::bx_of(w)]@);
    let inside=refs.to_set().filter(|r:usize| r<l.regs.len());
    let added=inside.map(|r:usize| r as int);
    if !added.subset_of(open_slots(log)) {
        let mark=Entry::OpenCells(Ghost(open_slots(log).union(added)));
        open_after(log,mark);
        assert forall |r:int| #[trigger] open_slots(opened(l,log,w)).contains(r)
            implies 0<=r<owners.len() && owners[r] by {
            if !open_slots(log).contains(r) {
                let a=choose |a:usize| #[trigger] inside.contains(a) && r==a as int;
                let i=choose |i:int| 0<=i<refs.len() && #[trigger] refs[i]==a;
                assert(refs[i]==address(l,l.descriptors@[crate::bx_of(w)]@[i]));
            }
        }
    }
}

pub(super) proof fn opened_keeps_closers(l:&Layout,log:Seq<Entry>,w:u32)
    ensures super::close_slots(opened(l,log,w))==super::close_slots(log),
{ opened_child_cells(l,log,crate::bx_of(w)); }

// The layout is immutable along a trace. The pair (fresh id, prototype)
// identifies a closure. Its captured addresses can be projected from
// the prototype's descriptor list while the layout stays unchanged.
spec fn prior(values:Seq<Value>,id:usize) -> bool {
    forall |i:int| 0<=i<values.len() && #[trigger] values[i] is Closure
        ==> values[i]->Closure_0<id
}

spec fn fresh(l:&Layout,cells:Seq<Value>,log:Seq<super::Entry>,id:usize) -> bool {
    &&& id<usize::MAX
    &&& prior(cells,id) && prior(l.constants@,id) && prior(l.args@,id)
    &&& forall |i:int| 0<=i<log.len() ==> match #[trigger] log[i] {
        super::Entry::Write { at, value } => (value is Closure ==> value->Closure_0<id)
            && (at.key is Closure ==> at.key->Closure_0<id),
        super::Entry::CloseError(v) => v is Closure ==> v->Closure_0<id,
        super::Entry::Closers(_) | super::Entry::OpenCells(_) => true,
        super::Entry::DetachedCells(cells) => forall |i:int| cells@.dom().contains(i) && #[trigger] cells@[i] is Closure
            ==> cells@[i]->Closure_0<id,
        _ => true,
    }
    &&& forall |i:int| 0<=i<l.bodies.len() ==> prior(#[trigger] l.bodies@[i].constants@,id)
}

// No suffix containing an address used by a closure may change identity.
pub(super) closed spec fn detached(l:&Layout,base:int) -> bool {
    forall |p:int,i:int| 0<=p<l.descriptors.len() && 0<=i<l.descriptors@[p].len()
        ==> !(base<=#[trigger] address(l,l.descriptors@[p]@[i])<l.regs.len())
}

pub(super) proof fn detached_without_children(l:&Layout,base:int)
    requires l.descriptors.len()==0,
    ensures detached(l,base),
{
}

pub(super) proof fn detached_above(l:&Layout,base:int,from:int)
    requires detached(l,base), base<=from,
    ensures detached(l,from),
{
    assert forall |p:int,i:int| 0<=p<l.descriptors.len() && 0<=i<l.descriptors@[p].len()
        implies !(from<=#[trigger] address(l,l.descriptors@[p]@[i])<l.regs.len()) by {
        assert(!(base<=address(l,l.descriptors@[p]@[i])<l.regs.len()));
    }
}

pub(super) closed spec fn admitted(l:&Layout,cells:Seq<Value>,log:Seq<super::Entry>,id:usize,w:u32) -> bool {
    let p=crate::bx_of(w);
    &&& crate::tag(w)==79 && crate::a_of(w)<l.regs.len()<=cells.len()<=usize::MAX
    &&& p<l.bodies.len() && p<l.descriptors.len()
    &&& fresh(l,cells,log,id)
    &&& forall |i:int| 0<=i<l.descriptors@[p].len()
        ==> valid(l,#[trigger] l.descriptors@[p]@[i],cells.len() as usize)
}

pub(super) proof fn admitted_child(l:&Layout,cells:Seq<Value>,log:Seq<Entry>,id:usize,w:u32)
    requires admitted(l,cells,log,id,w),
    ensures crate::bx_of(w)<l.descriptors.len(),
        forall |i:int| 0<=i<l.descriptors@[crate::bx_of(w)].len() ==> {
            let d=#[trigger] l.descriptors@[crate::bx_of(w)]@[i];
            if d.in_stack {d.index<l.regs.len()} else {d.index<l.up.len()}
        },
{}

pub(super) closed spec fn writes(cells:Seq<Value>,id:usize,w:u32) -> Seq<Value> {
    cells.update(crate::a_of(w),Value::Closure(id,crate::bx_of(w) as usize))
}

pub(super) proof fn closure_write(cells:Seq<Value>,id:usize,w:u32)
    ensures writes(cells,id,w)==cells.update(crate::a_of(w),Value::Closure(id,crate::bx_of(w) as usize)),
{
}

pub(super) fn create(l:&Layout,s:&mut super::State,w:u32) -> (refs:Vec<usize>)
    requires admitted(l,old(s).cells@,old(s).log@,old(s).next,w),
    ensures
        final(s).cells.len()==old(s).cells.len(),
        final(s).cells@==writes(old(s).cells@,old(s).next,w),
        final(s).next==old(s).next+1,
        final(s).log@==old(s).log@,
        refs@==captured(l,l.descriptors@[crate::bx_of(w)]@),
        forall |i:int| 0<=i<refs.len() ==> #[trigger] refs@[i]<final(s).cells.len()
            && final(s).cells@[refs@[i] as int] ==
                if refs@[i]==crate::a_of(w) {
                    Value::Closure(old(s).next,crate::bx_of(w) as usize)
                } else { old(s).cells@[refs@[i] as int] },
{
    let p=crate::Instruction(w).bx();
    let a=crate::Instruction(w).a();
    let desc=&l.descriptors[p];
    let refs=capture(l,desc,s.cells.len());
    let id=s.next;
    s.next+=1;
    s.cells.set(a,Value::Closure(id,p));
    assert forall |i:int| 0<=i<refs.len() implies #[trigger] refs@[i]<s.cells.len()
        && s.cells@[refs@[i] as int] ==
            if refs@[i]==a { Value::Closure(id,p) } else { old(s).cells@[refs@[i] as int] } by {
        assert(valid(l,desc@[i],old(s).cells.len()));
        assert(refs@[i]==address(l,desc@[i]));
        observe_write(l,desc@,old(s).cells@,i,a as int,Value::Closure(id,p));
    }
    refs
}
}
