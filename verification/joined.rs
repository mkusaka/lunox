//! Closure identity and the sparse redirection of suspended bytecode frames.
//! Each entry lists cell identities, not their values. IDs may be reused
//! only after all frames of the previous owner are gone.
use vstd::prelude::*;

verus! {
type Cells=Seq<nat>;
type Catalog=Map<nat,Cells>;
struct Frame {
    owner:nat,
    captured:Cells,
}

spec fn resolve(f:Frame,overrides:Catalog) -> Cells {
    if overrides.dom().contains(f.owner) {overrides[f.owner]} else {f.captured}
}

spec fn agrees(heap:Catalog,overrides:Catalog,frames:Seq<Frame>) -> bool {
    &&& forall |id:nat| #[trigger] overrides.dom().contains(id) ==>
        heap.dom().contains(id) && heap[id]==overrides[id]
    &&& forall |i:int| 0<=i<frames.len() ==> {
        let f=#[trigger] frames[i];
        heap.dom().contains(f.owner) && resolve(f,overrides)==heap[f.owner]
    }
}

// Both indices are checked before taking the source cell. This includes
// self-joins and joining two positions that already alias one another.
proof fn join(heap:Catalog,overrides:Catalog,frames:Seq<Frame>,dst:nat,src:nat,a:int,b:int)
    requires
        agrees(heap,overrides,frames),
        heap.dom().contains(dst), heap.dom().contains(src),
        0<=a<heap[dst].len(), 0<=b<heap[src].len(),
    ensures ({
        let row=heap[dst].update(a,heap[src][b]);
        let next=overrides.insert(dst,row);
        &&& agrees(heap.insert(dst,row),next,frames)
        &&& forall |i:int| 0<=i<frames.len() ==> {
            let f=#[trigger] frames[i];
            let old=resolve(f,overrides);
            let new=resolve(f,next);
            &&& new.len()==old.len()
            &&& forall |j:int| 0<=j<old.len() ==> #[trigger] new[j]==
                if f.owner==dst && j==a {heap[src][b]} else {old[j]}
        }
    }),
{
    let row=heap[dst].update(a,heap[src][b]);
    let next=overrides.insert(dst,row);
    assert forall |i:int| 0<=i<frames.len() implies ({
        let f=#[trigger] frames[i];
        resolve(f,next)==heap.insert(dst,row)[f.owner]
    }) by {
        let f=frames[i];
        if f.owner!=dst {assert(resolve(f,next)==resolve(f,overrides));}
    }
}

// Remove the override before returning an ID to the free list. The
// recycled closure may have a different arity and unrelated cells.
proof fn recycle(heap:Catalog,overrides:Catalog,frames:Seq<Frame>,id:nat,fresh:Cells)
    requires
        agrees(heap,overrides,frames),heap.dom().contains(id),
        forall |i:int| 0<=i<frames.len() ==> (#[trigger] frames[i]).owner!=id,
    ensures ({
        let next=overrides.remove(id);
        let f=Frame{owner:id,captured:fresh};
        &&& agrees(heap.remove(id),next,frames)
        &&& agrees(heap.remove(id).insert(id,fresh),next,frames.push(f))
        &&& resolve(f,next)==fresh
        &&& forall |i:int| 0<=i<frames.len() ==>
            resolve(#[trigger] frames[i],next)==resolve(frames[i],overrides)
    }),
{
    let next=overrides.remove(id);
    let f=Frame{owner:id,captured:fresh};
    let all=frames.push(f);
    let after=heap.remove(id).insert(id,fresh);
    assert forall |i:int| 0<=i<all.len() implies ({
        let x=#[trigger] all[i];
        after.dom().contains(x.owner) && resolve(x,next)==after[x.owner]
    }) by {
        if i==frames.len() {assert(all[i]==f);}
        else {assert(all[i]==frames[i]);}
    }
}
}

verus! {
enum Event {
    Redirect(nat,nat,int,int),
    Replace(nat,Cells),
    Enter(nat),
    Leave(int),
}
struct State {
    heap:Catalog,
    overrides:Catalog,
    frames:Seq<Frame>,
}

spec fn valid(s:State) -> bool {
    agrees(s.heap,s.overrides,s.frames)
}

spec fn enabled(s:State,e:Event) -> bool {
    match e {
        Event::Redirect(d,c,a,b) =>
            s.heap.dom().contains(d) && s.heap.dom().contains(c)
            && 0<=a<s.heap[d].len() && 0<=b<s.heap[c].len(),
        Event::Replace(id,_) => s.heap.dom().contains(id) &&
            forall |i:int| 0<=i<s.frames.len() ==> (#[trigger] s.frames[i]).owner!=id,
        Event::Enter(id) => s.heap.dom().contains(id),
        Event::Leave(i) => 0<=i<s.frames.len(),
    }
}

spec fn step(s:State,e:Event) -> State {
    match e {
        Event::Redirect(d,c,a,b) => {
            let row=s.heap[d].update(a,s.heap[c][b]);
            State{heap:s.heap.insert(d,row),overrides:s.overrides.insert(d,row),frames:s.frames}
        },
        Event::Replace(id,cells) => State{
            heap:s.heap.remove(id).insert(id,cells),overrides:s.overrides.remove(id),
            frames:s.frames.push(Frame{owner:id,captured:cells})},
        Event::Enter(id) => State{frames:s.frames.push(Frame{owner:id,captured:s.heap[id]}),..s},
        Event::Leave(i) => State{frames:s.frames.remove(i),..s},
    }
}

proof fn preserve(s:State,e:Event)
    requires valid(s),enabled(s,e),
    ensures valid(step(s,e)),
{
    match e {
        Event::Redirect(d,c,a,b) => join(s.heap,s.overrides,s.frames,d,c,a,b),
        Event::Replace(id,cells) => recycle(s.heap,s.overrides,s.frames,id,cells),
        Event::Enter(id) => {
            let all=step(s,e).frames;
            assert forall |i:int| 0<=i<all.len() implies ({
                let f=#[trigger] all[i];
                s.heap.dom().contains(f.owner) && resolve(f,s.overrides)==s.heap[f.owner]
            }) by {
                if i<s.frames.len() {assert(all[i]==s.frames[i]);}
                else {assert(all[i].owner==id);}
            }
        },
        Event::Leave(k) => {
            let all=step(s,e).frames;
            assert forall |i:int| 0<=i<all.len() implies ({
                let f=#[trigger] all[i];
                s.heap.dom().contains(f.owner) && resolve(f,s.overrides)==s.heap[f.owner]
            }) by {
                if i<k {assert(all[i]==s.frames[i]);}
                else {assert(all[i]==s.frames[i+1]);}
            }
        },
    }
}

proof fn trace(states:Seq<State>,events:Seq<Event>,end:nat)
    requires
        states.len()==events.len()+1, valid(states[0]), end<=events.len(),
        forall |i:int| 0<=i<events.len() ==> enabled(states[i],#[trigger] events[i])
            && states[i+1]==step(states[i],events[i]),
    ensures valid(states[end as int]),
    decreases end,
{
    if end>0 {
        trace(states,events,(end-1) as nat);
        preserve(states[end-1],events[end-1]);
    }
}
}

// Project Rc cells to their allocation identities. Resolve the actual
// sparse map used by GETUPVAL, SETUPVAL, GETTABUP, SETTABUP and CLOSURE.
mod lookup {
use std::collections::HashMap;
use vstd::prelude::*;
use vstd::std_specs::hash::{group_hash_axioms,hash_map_inv};
use super::{Cells,Catalog,resolve};

verus! {
type Slot=usize;
struct ByteFn {upvalues:Vec<Slot>}
struct Frame {owner:Option<usize>,function:ByteFn}
struct UpvalueIds {joined:HashMap<usize,Vec<Slot>>}
struct Lua {upvalue_ids:UpvalueIds}

spec fn identities(row:Seq<Slot>) -> Cells {
    Seq::new(row.len(),|i:int|row[i] as nat)
}

spec fn projects(rows:Map<usize,Vec<Slot>>,catalog:Catalog) -> bool {
    forall |i:usize| {
        &&& #[trigger] rows.dom().contains(i) == catalog.dom().contains(i as nat)
        &&& rows.dom().contains(i) ==> identities(rows[i]@)==catalog[i as nat]
    }
}

spec fn current(frame:&Frame,rows:Map<usize,Vec<Slot>>) -> Seq<Slot> {
    match frame.owner {
        Some(id) if rows.dom().contains(id)=>rows[id]@,
        _=>frame.function.upvalues@,
    }
}

proof fn matches_resolution(frame:&Frame,rows:Map<usize,Vec<Slot>>,catalog:Catalog,id:usize)
    requires projects(rows,catalog),frame.owner==Some(id),
    ensures identities(current(frame,rows))==resolve(
        super::Frame{owner:id as nat,captured:identities(frame.function.upvalues@)},catalog),
{
    assert(rows.dom().contains(id)==catalog.dom().contains(id as nat));
}

impl Lua {
    fn live_upvalues<'a>(&'a self, frame: &'a Frame) -> (out: &'a [Slot])
        requires hash_map_inv(&self.upvalue_ids.joined),
        ensures out@==current(frame,self.upvalue_ids.joined@),
    {
        broadcast use {group_hash_axioms,vstd::laws_eq::group_laws_eq};
        // START RUST
        if self.upvalue_ids.joined.is_empty() {
            return &frame.function.upvalues;
        }
        let Some(id) = frame.owner else {
            return &frame.function.upvalues;
        };
        if let Some(cells) = self.upvalue_ids.joined.get(&id) {
            return cells;
        }
        &frame.function.upvalues
        // END RUST
    }
}
// Both backends construct the replacement vector before publication.
// Map the concrete insertion to the same update used by join(), even
// when the old row was absent or its cells already aliased the source.
struct Destination {function:usize}

impl Lua {
    fn publish(&mut self, dest:Destination, slots:Vec<Slot>)
        requires hash_map_inv(&old(self).upvalue_ids.joined),
        ensures
            hash_map_inv(&final(self).upvalue_ids.joined),
            final(self).upvalue_ids.joined@==old(self).upvalue_ids.joined@.insert(dest.function,slots),
    {
        broadcast use {group_hash_axioms,vstd::laws_eq::group_laws_eq};
        self.upvalue_ids.joined.insert(dest.function, slots);
    }
}

proof fn project_update(rows:Map<usize,Vec<Slot>>,catalog:Catalog,id:usize,slots:Vec<Slot>)
    requires projects(rows,catalog),
    ensures
        projects(rows.insert(id,slots),catalog.insert(id as nat,identities(slots@))),
        projects(rows.remove(id),catalog.remove(id as nat)),
{
    let next=rows.insert(id,slots);
    let after=catalog.insert(id as nat,identities(slots@));
    assert forall |i:usize| true implies ({
        &&& #[trigger] next.dom().contains(i)==after.dom().contains(i as nat)
        &&& next.dom().contains(i) ==> identities(next[i]@)==after[i as nat]
    }) by {
        assert(rows.dom().contains(i)==catalog.dom().contains(i as nat));
        if i!=id {assert(i as nat!=id as nat);}
    }
    let left=rows.remove(id);
    let rest=catalog.remove(id as nat);
    assert forall |i:usize| true implies ({
        &&& #[trigger] left.dom().contains(i)==rest.dom().contains(i as nat)
        &&& left.dom().contains(i) ==> identities(left[i]@)==rest[i as nat]
    }) by {
        assert(rows.dom().contains(i)==catalog.dom().contains(i as nat));
        if i!=id {assert(i as nat!=id as nat);}
    }
}

// The physical row comes from the backend's resolved, checked operands.
// It is sufficient to verify the destination cell and the unchanged prefix
// and suffix. The conclusion refers to the heap, independently of snapshots.
proof fn after_publish(rows:Map<usize,Vec<Slot>>,catalog:Catalog,heap:Catalog,
    frames:Seq<super::Frame>,frame:&Frame,k:int,dst:usize,src:usize,a:int,b:int,row:Vec<Slot>)
    requires
        projects(rows,catalog),super::agrees(heap,catalog,frames),
        0<=k<frames.len(),frame.owner==Some(dst),
        frames[k]==(super::Frame{owner:dst as nat,captured:identities(frame.function.upvalues@)}),
        heap.dom().contains(dst as nat),heap.dom().contains(src as nat),
        0<=a<heap[dst as nat].len(),0<=b<heap[src as nat].len(),
        row.len()==heap[dst as nat].len(),
        row@[a]==heap[src as nat][b],
        forall |i:int| 0<=i<row.len() && i!=a ==> #[trigger] row@[i]==heap[dst as nat][i],
    ensures
        identities(current(frame,rows.insert(dst,row)))==
            heap[dst as nat].update(a,heap[src as nat][b]),
        super::agrees(heap.insert(dst as nat,identities(row@)),
            catalog.insert(dst as nat,identities(row@)),frames),
{
    let expected=heap[dst as nat].update(a,heap[src as nat][b]);
    assert(identities(row@) =~= expected);
    project_update(rows,catalog,dst,row);
    super::join(heap,catalog,frames,dst as nat,src as nat,a,b);
    matches_resolution(frame,rows.insert(dst,row),catalog.insert(dst as nat,expected),dst);
}
}
}
