//! Lexical scope propagation and shared upvalue cells.
use vstd::prelude::*;

verus! {
// Projection onto the only field inspected by the boundary search.
struct FunctionScope { base: usize }

spec fn ordered(s: Seq<FunctionScope>) -> bool {
    forall|i:int,j:int| 0 <= i <= j < s.len() ==> s[i].base <= s[j].base
}

    fn capture_start(scopes: &[FunctionScope], index: usize) -> (start: usize)
        requires ordered(scopes@),
        ensures
            start <= scopes.len(),
            forall|i:int| 0 <= i < scopes.len() ==> (i >= start <==> index < scopes@[i].base),
    {
        // START RUST
        let mut n = scopes.len();
        while n > 0 && index < scopes[n - 1].base
            invariant
                n <= scopes.len(),
                forall|i:int| n <= i < scopes.len() ==> index < scopes@[i].base,
            decreases n,
        {
            n -= 1;
        }
        n
        // END RUST
    }

    // The implicit environment crosses every nested scope. Numbering
    // explicit bindings from one preserves each original strict bound.
    fn capture_route(scopes: &[FunctionScope], binding: Option<usize>) -> (out: (usize, usize))
        requires
            ordered(scopes@),
            match binding { Some(i) => i < usize::MAX, None => true },
        ensures
            out.0 <= scopes.len(),
            match binding { Some(i) => out.1 == i + 1, None => out.1 == 0 },
            forall|i:int| 0 <= i < scopes.len() ==> (i >= out.0 <==> out.1 <= scopes@[i].base),
    {
        // START RUST
        match binding {
            Some(index) => (capture_start(scopes, index), index + 1),
            None => (0, 0),
        }
        // END RUST
    }

    fn cell_cost(fresh: bool) -> (out: u128)
        ensures out == if fresh { 40int } else { 0int },
    {
        // START RUST
        if fresh { 40 } else { 0 }
        // END RUST
    }


// Identity denotes a live Rc allocation, not the value stored in it.
// The initial set can include the already charged environment slot.
spec fn charge(slots:Seq<int>, initial:Set<int>) -> nat
    decreases slots.len(),
{
    if slots.len()==0 { 0nat } else {
        let before = slots.drop_last();
        charge(before,initial) + if initial.contains(slots.last()) || before.contains(slots.last()) {
            0nat
        } else { 40nat }
    }
}

proof fn shared_cells(slots:Seq<int>, initial:Set<int>)
    ensures charge(slots,initial) == 40 * ((initial + slots.to_set()).len() - initial.len()),
    decreases slots.len(),
{
    if slots.len()==0 {
        assert(slots.to_set() =~= Set::empty());
        assert(initial + slots.to_set() =~= initial);
    } else {
        let before = slots.drop_last();
        let used = initial + before.to_set();
        let cell = slots.last();
        shared_cells(before,initial);
        assert(slots =~= before.push(cell));
        assert(slots.to_set() =~= before.to_set().insert(cell));
        assert(initial + slots.to_set() =~= used.insert(cell));
        if used.contains(cell) { assert(used.insert(cell) =~= used); }
    }
}

// References are resolved by the parser before entering the propagation
// loop. A local declared before entry to a function must remain reachable
// through that function, even if only a deeper descendant reads it.
struct Reference {
    binding: usize,
    depth: nat,
}

spec fn crosses(s: Seq<FunctionScope>, level: int, r: Reference) -> bool {
    0 <= level < r.depth && r.depth <= s.len() && r.binding <= s[level].base
}

spec fn needed(s: Seq<FunctionScope>, level: int, rs: Seq<Reference>, key: usize) -> bool {
    exists|i:int| 0 <= i < rs.len() && rs[i].binding == key && crosses(s,level,rs[i])
}

spec fn propagated(s: Seq<FunctionScope>, level:int, rs: Seq<Reference>) -> Set<usize>
    decreases rs.len(),
{
    if rs.len() == 0 { Set::empty() }
    else {
        let before = propagated(s,level,rs.drop_last());
        let r = rs.last();
        if crosses(s,level,r) { before.insert(r.binding) } else { before }
    }
}

proof fn exactly_required(s:Seq<FunctionScope>, level:int, rs:Seq<Reference>, key:usize)
    ensures propagated(s,level,rs).contains(key) <==> needed(s,level,rs,key),
    decreases rs.len(),
{
    if rs.len() != 0 {
        let prior = rs.drop_last();
        let last = rs.len() - 1;
        exactly_required(s,level,prior,key);
        if needed(s,level,rs,key) {
            let i = choose|i:int| 0 <= i < rs.len() && rs[i].binding == key && crosses(s,level,rs[i]);
            if i < last {
                assert(prior[i] == rs[i]);
                assert(needed(s,level,prior,key));
            } else { assert(rs.last() == rs[i]); }
        }
        if needed(s,level,prior,key) {
            let i = choose|i:int| 0 <= i < prior.len() && prior[i].binding == key && crosses(s,level,prior[i]);
            assert(prior[i] == rs[i]);
            assert(needed(s,level,rs,key));
        } else if crosses(s,level,rs.last()) && rs.last().binding == key {
            assert(rs[last] == rs.last());
            assert(needed(s,level,rs,key));
        }
    }
}
}
