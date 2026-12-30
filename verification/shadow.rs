use vstd::prelude::*;

verus! {
    // Project one arbitrary name to its slot identity. Neither rebinding
    // nor popping a binding restores an earlier value inside the cell.
    type Binding = Option<int>;

    spec fn bind(names:Seq<int>, ids:Seq<int>, name:int, old:Binding, n:nat) -> Binding
        recommends n<=names.len(), names.len()==ids.len(),
        decreases n,
    {
        if n==0 { old }
        else if names[n-1]==name { Some(ids[n-1]) }
        else { bind(names,ids,name,old,(n-1) as nat) }
    }

    // All saved slots for one declaration come from its pre-state,
    // including when the declaration repeats the same name.
    spec fn pop(names:Seq<int>, name:int, old:Binding, current:Binding, n:nat) -> Binding
        recommends n<=names.len(),
        decreases n,
    {
        if n==0 { current }
        else {
            let next=if names[n-1]==name { old } else { current };
            pop(names,name,old,next,(n-1) as nat)
        }
    }

    proof fn pop_original(names:Seq<int>, name:int, old:Binding, n:nat)
        requires n<=names.len(),
        ensures pop(names,name,old,old,n)==old,
        decreases n,
    {
        if n>0 { pop_original(names,name,old,(n-1) as nat); }
    }

    proof fn reverse_declaration(names:Seq<int>, ids:Seq<int>, name:int, old:Binding, n:nat)
        requires n<=names.len(), names.len()==ids.len(),
        ensures pop(names,name,old,bind(names,ids,name,old,n),n)==old,
        decreases n,
    {
        if n==0 { return; }
        if names[n-1]==name {
            pop_original(names,name,old,(n-1) as nat);
        } else {
            reverse_declaration(names,ids,name,old,(n-1) as nat);
        }
    }

    spec fn lookup(env:Map<int,int>, name:int) -> Binding {
        if env.dom().contains(name) { Some(env[name]) } else { None }
    }

    // The two branches of the Rust drain loop implement exactly the
    // projected update above, including a missing outer binding.
    proof fn restore_slot(env:Map<int,int>, key:int, old:Binding, name:int)
        ensures ({
            let after=match old {
                Some(slot)=>env.insert(key,slot),
                None=>env.remove(key),
            };
            lookup(after,name)==if name==key { old } else { lookup(env,name) }
        }),
    {}
}

