//! Joining one closure's upvalue changes its live view, including
//! earlier activations and suspended frames. Cell contents do not move.
use super::Slot;
use vstd::prelude::*;

verus! {
type Row=Vec<Slot>;
type Overrides=Option<Row>;

spec fn coherent(canonical:Seq<Row>,joined:Seq<Overrides>) -> bool {
    &&& joined.len()==canonical.len()
    &&& forall |id:int| 0<=id<canonical.len() && (#[trigger] joined[id]).is_some() ==>
        joined[id].unwrap()@==canonical[id]@
}

spec fn live(override_row:Overrides,snapshot:Seq<Slot>) -> Seq<Slot> {
    match override_row {
        Some(row)=>row@,
        None=>snapshot,
    }
}

// Both indices have already passed numeric conversion and lookup.
// Resolve the source cell before editing the destination, including
// when both arguments refer to the same closure.
fn join(rows:&mut [Row],overrides:&mut [Overrides],
        dest:usize,i:usize,src:usize,j:usize)
    requires
        coherent(old(rows)@,old(overrides)@),
        dest<old(rows).len(),src<old(rows).len(),
        i<old(rows)@[dest as int].len(),j<old(rows)@[src as int].len(),
    ensures ({
        let d=dest as int;
        let source=old(rows)@[src as int]@[j as int];
        &&& final(rows).len()==old(rows).len()
        &&& coherent(final(rows)@,final(overrides)@)
        &&& final(rows)@[d]@==old(rows)@[d]@.update(i as int,source)
        &&& final(overrides)@[d].is_some()
        &&& forall |k:int| 0<=k<old(rows).len() && k!=d ==> (
            (#[trigger] final(rows)@[k])==old(rows)@[k]
            && final(overrides)@[k]==old(overrides)@[k])
    }),
{
    let cell=rows[src][j];
    let dst=&mut rows[dest];
    dst[i]=cell;
    let fresh=dst.clone();
    assert(fresh@==dst@);
    overrides[dest]=Some(fresh);
    assert forall |k:int| 0<=k<rows.len() && (#[trigger] overrides@[k]).is_some()
        implies overrides@[k].unwrap()@==rows@[k]@ by {
        if k!=dest {
            assert(overrides@[k]==old(overrides)@[k]);
            assert(rows@[k]==old(rows)@[k]);
        }
    }
}

// An old frame's unshadowed registers resolve against the new row.
// Fresh lexical locals disagree with the old slot identity and stay
// local. Closures that had already captured a cell retain that address.
fn active(rows:&mut [Row],overrides:&mut [Overrides],
          dest:usize,i:usize,src:usize,j:usize,frame:&[Slot],local:Slot)
    -> (out:(Slot,Slot))
    requires
        coherent(old(rows)@,old(overrides)@),
        dest<old(rows).len(),src<old(rows).len(),
        i<old(rows)@[dest as int].len(),j<old(rows)@[src as int].len(),
        live(old(overrides)@[dest as int],frame@)==old(rows)@[dest as int]@,
        i<frame.len(),
    ensures ({
        let d=dest as int;
        let source=old(rows)@[src as int]@[j as int];
        let earlier=live(old(overrides)@[d],frame@);
        &&& coherent(final(rows)@,final(overrides)@)
        &&& live(final(overrides)@[d],frame@)==earlier.update(i as int,source)
        &&& out.0==source
        &&& out.1==if local==frame@[i as int] {source} else {local}
        &&& forall |k:int| 0<=k<old(rows).len() && k!=d ==>
            #[trigger] final(rows)@[k]==old(rows)@[k]
    }),
{
    join(rows,overrides,dest,i,src,j);
    let current=match &overrides[dest] {
        Some(cells)=>cells[i],None=>frame[i],
    };
    let binding=if local==frame[i] {current} else {local};
    (current,binding)
}
}

verus! {
struct Snapshot {
    upvalues:Vec<Slot>,
}

struct Frame {
    owner:Option<usize>,
    function:Snapshot,
}

impl Frame {
    fn direct_captures(&self) -> (out: &[Slot])
        ensures out@==if self.owner.is_some() {Seq::empty()} else {self.function.upvalues@},
    {
        // START RUST
        if self.owner.is_some() {
            &[]
        } else {
            &self.function.upvalues
        }
        // END RUST
    }
}

fn member(cells:&[Slot],key:Slot) -> (out:bool)
    ensures out==cells@.contains(key),
{
    let mut i=0;
    while i<cells.len()
        invariant
            i<=cells.len(),
            forall |j:int| 0<=j<i ==> #[trigger] cells@[j]!=key,
        decreases cells.len()-i,
    {
        if cells[i]==key {assert(cells@[i as int]==key); return true;}
        i+=1;
    }
    false
}

// Membership after scanning the owner, plus any local register or
// lexical binding. Other independent roots are represented by locals.
// A detached address stays reachable iff another reference reaches it.
fn rooted(frame:&Frame,canonical:&[Slot],locals:&[Slot],key:Slot) -> (out:bool)
    ensures
        out==(locals@.contains(key)
            || if frame.owner.is_some() {canonical@.contains(key)}
               else {frame.function.upvalues@.contains(key)}),
        frame.owner.is_some() && !canonical@.contains(key)
            ==> out==locals@.contains(key),
{
    let direct=frame.direct_captures();
    if frame.owner.is_some() && member(canonical,key) {return true;}
    member(direct,key) || member(locals,key)
}
}

verus! {
// Updating a freshly joined destination also changes every alias of
// the source address. If the destination previously referred elsewhere,
// that original cell is unaffected. The source may be the same closure.
fn join_then_setup(rows:&mut [Row],overrides:&mut [Overrides],
                   dest:usize,i:usize,src:usize,j:usize,raw:i64,
                   args:&[u64],heap:&mut [u64])
    requires
        coherent(old(rows)@,old(overrides)@),
        dest<old(rows).len(),src<old(rows).len(),
        i<old(rows)@[dest as int].len(),j<old(rows)@[src as int].len(),
        super::signed(raw)==i+1,args.len()>=3,
        forall |k:int| 0<=k<old(rows)@[dest as int].len() ==>
            #[trigger] old(rows)@[dest as int]@[k]<old(heap).len(),
        old(rows)@[src as int]@[j as int]<old(heap).len(),
    ensures ({
        let target=old(rows)@[src as int]@[j as int];
        let previous=old(rows)@[dest as int]@[i as int];
        &&& coherent(final(rows)@,final(overrides)@)
        &&& final(rows)@[dest as int]@[i as int]==target
        &&& final(rows)@[src as int]@[j as int]==target
        &&& final(heap)@==old(heap)@.update(target as int,args@.last())
        &&& final(heap)@[target as int]==args@.last()
        &&& previous!=target ==> final(heap)@[previous as int]==old(heap)@[previous as int]
    }),
{
    join(rows,overrides,dest,i,src,j);
    let ghost target=old(rows)@[src as int]@[j as int];
    assert(rows@[src as int]@[j as int]==target);
    assert forall |k:int| 0<=k<rows@[dest as int].len() implies
        #[trigger] rows@[dest as int]@[k]<heap.len() by {
        if k!=i {
            assert(rows@[dest as int]@[k]==old(rows)@[dest as int]@[k]);
        }
    }
    let slots=&rows[dest];
    let result=super::setup(args,Some(raw),Some(slots.as_slice()),heap);
    assert(result==super::Set::Written);
}
}
