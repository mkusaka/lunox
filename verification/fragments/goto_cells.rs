//! Project close detachment onto the observed register-cell view.
use super::*;

verus! {
// Interpret a Detach result in the Value view without assuming that a
// register ID in the post-CLOSE bank still names the original cell.
closed spec fn detached_view<R:crate::aliasing::Detach>(r:R,value:spec_fn(int)->Value) -> CellView {
    RegisterCells {ids:r.ids(),values:Map::new(r.heap().dom(),|c:int| value(r.heap()[c]))}
}

proof fn released_cell_view<R:crate::aliasing::Detach>(before:R,after:R,value:spec_fn(int)->Value,level:int,hi:int)
    requires crate::aliasing::released(before,after,level,hi), crate::aliasing::valid(before), crate::aliasing::valid(after),
    ensures after_detach(detached_view(before,value),detached_view(after,value),level,hi),
{
    let a=detached_view(before,value);
    let b=detached_view(after,value);
    assert(a.values.dom() =~= before.heap().dom());
    assert(b.values.dom() =~= after.heap().dom());
    assert forall |c:int| #[trigger] a.values.dom().contains(c) implies b.values.dom().contains(c) && a.values[c]==b.values[c] by {
        assert(after.heap()[c]==before.heap()[c]);
    }
    assert forall |i:int| 0<=i<a.ids.len() implies ({let id=#[trigger] b.ids[i];
        if level<=i<hi { !a.values.dom().contains(id) && b.values[id]==a.values[a.ids[i]] }
        else {id==a.ids[i]}
    }) by {
        let id=after.ids()[i];
        if level<=i<hi {
            assert(after.heap().dom().contains(id) && before.heap().dom().contains(before.ids()[i]));
            assert(after.heap()[id]==before.heap()[before.ids()[i]]);
        }
    }
}
// Use fresh names above the observed register-cell window. The release
// relation is independent of the particular fresh names chosen.
#[verifier::spinoff_prover]
pub(super) proof fn release_view(a:CellView,lo:int) -> (b:CellView)
    requires 0<=lo<=a.ids.len(), forall |i:int| 0<=i<a.ids.len() ==> a.values.dom().contains(#[trigger] a.ids[i]),
        forall |id:int| #[trigger] a.values.dom().contains(id) ==> id<a.ids.len(),
    ensures after_detach(a,b,lo,a.ids.len() as int),
{
    let hi=a.ids.len() as int;
    let fresh=Seq::new((a.ids.len()-lo) as nat,|i:int| hi+lo+i);
    let ids=a.ids.take(lo)+fresh;
    let b=RegisterCells{ids,values:Map::new(a.values.dom()+fresh.to_set(),|id:int|
        if id<hi { a.values[id] } else { a.values[a.ids[id-hi]] })};
    assert forall |id:int| #[trigger] a.values.dom().contains(id) implies
        b.values.dom().contains(id) && b.values[id]==a.values[id] by {};
    assert forall |i:int| 0<=i<a.ids.len() implies ({let id=#[trigger] b.ids[i];
        if lo<=i<a.ids.len() { !a.values.dom().contains(id) && b.values[id]==a.values[a.ids[i]] }
        else {id==a.ids[i]}
    }) by {
        if lo<=i {
            assert(b.ids[i]==fresh[i-lo] && fresh.contains(fresh[i-lo]));
            assert(fresh.to_set().contains(b.ids[i]));
        }
    }
    b
}
} // verus!
