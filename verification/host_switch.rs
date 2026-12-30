//! Coroutine debug state handoff. A payload token identifies the rest
//! of the debug state, zero its default. The parked flag is independent.
mod debug {
use vstd::prelude::*;
verus! {
    #[derive(Clone,Copy)]
    pub(super) struct DebugState {
        pub(super) payload:u64,
        pub(super) parked_nonyieldable:bool,
    }
}
}

mod handoff {
use super::debug::DebugState;
use std::collections::HashMap;
use vstd::prelude::*;
use vstd::std_specs::hash::{group_hash_axioms,hash_map_inv};

verus! {
#[derive(Clone,Copy)]
enum State { Active, Other }

struct Threads {
    states:HashMap<usize,State>,
    current:usize,
    debug:HashMap<usize,DebugState>,
    yield_depth:Option<usize>,
}

spec fn flagged(state:DebugState,flag:bool) -> DebugState {
    DebugState {payload:state.payload,parked_nonyieldable:flag}
}

spec fn blocked(depth:usize,allowed:Option<usize>) -> bool {
    depth!=0 && allowed!=Some(depth)
}

spec fn selected(t:&Threads,id:usize,live:DebugState) -> DebugState {
    if t.current==id {live}
    else if t.debug@.dom().contains(id) {t.debug@[id]}
    else {DebugState{payload:0,parked_nonyieldable:false}}
}

spec fn parking(t:&Threads,id:usize,live:DebugState) -> Map<usize,DebugState> {
    if t.current==id {t.debug@}
    else {t.debug@.remove(id).insert(t.current,live)}
}

// Verus exposes swap. The returned argument is the old slot, exactly
// the operation performed by core::mem::replace at these three sites.
fn exchange<T>(slot:&mut T,mut value:T) -> (out:T)
    ensures out==*old(slot),*final(slot)==value,
{
    std::mem::swap(slot,&mut value);
    value
}

spec fn permission(t:&Threads,id:usize,depth:usize) -> bool {
    let started=id!=0 || t.states@.dom().contains(id);
    let initial=id==0 && depth==0 && !(t.states@[id] is Active);
    let parked=t.debug@.dom().contains(id) && t.debug@[id].parked_nonyieldable;
    started && if t.current==id {initial || t.yield_depth==Some(depth)} else {!parked}
}

impl Threads {
    fn test_count(&self) -> (out: usize)
        requires hash_map_inv(&self.states),self.states@.dom().len()<usize::MAX,
        ensures
            out>=1,
            out==self.states@.dom().insert(0usize).len(),
            out-1==self.states@.dom().remove(0usize).len(),
    {
        broadcast use {group_hash_axioms,vstd::laws_eq::group_laws_eq};
        let ghost ids=self.states@.dom();
        proof {
            if ids.contains(0usize) {
                assert(ids.remove(0usize).insert(0usize) =~= ids);
                assert(ids.insert(0usize) =~= ids);
            } else {
                assert(ids.remove(0usize) =~= ids);
            }
        }
        // START RUST
        let n = self.states.len();
        if self.states.contains_key(&0) {
            n
        } else {
            n + 1
        }
        // END RUST
    }

    fn has_thread(&self, id: usize) -> (out: bool)
        requires hash_map_inv(&self.states),
        ensures out==self.states@.dom().insert(0usize).contains(id),
    {
        broadcast use {group_hash_axioms,vstd::laws_eq::group_laws_eq};
        // START RUST
        id == 0 || self.states.contains_key(&id)
        // END RUST
    }

    // Construct the live inventory inputs of host_stack::census from
    // any iteration order of stack overrides, including stale rows.
    fn inventory(&self, entries:&[(usize,usize,usize)]) -> (out:(usize,Vec<bool>))
        requires hash_map_inv(&self.states),self.states@.dom().len()<usize::MAX,
        ensures ({
            let live=self.states@.dom().insert(0usize);
            &&& live.contains(0)
            &&& live.len()==out.0+1
            &&& out.1.len()==entries.len()
            &&& forall |j:int| 0<=j<entries.len() ==>
                #[trigger] out.1@[j]==live.contains(entries@[j].0)
        }),
    {
        let children=self.test_count()-1;
        let mut present=Vec::<bool>::new();
        let mut i=0usize;
        while i<entries.len()
            invariant
                hash_map_inv(&self.states),
                i<=entries.len(),
                present.len()==i,
                forall |j:int| 0<=j<i ==> #[trigger] present@[j]==
                    self.states@.dom().insert(0usize).contains(entries@[j].0),
            decreases entries.len()-i,
        {
            present.push(self.has_thread(entries[i].0));
            i+=1;
        }
        (children,present)
    }

    fn is_yieldable(&self, id: usize, depth: usize) -> (out: bool)
        requires hash_map_inv(&self.states),hash_map_inv(&self.debug),
        ensures out==permission(self,id,depth),
    {
        broadcast use {group_hash_axioms,vstd::laws_eq::group_laws_eq};
        // START RUST
        let state = self.states.get(&id);
        // Only a host resume or reset installs a main-thread state.
        // Both clear the original non-yieldable base in Lua 5.5.
        if id == 0 && state.is_none() {
            false
        } else if id == self.current {
            self.yield_depth == Some(depth)
                || (id == 0 && depth == 0 && !matches!(state, Some(State::Active)))
        } else {
            !matches!(self.debug.get(&id), Some(frame) if frame.parked_nonyieldable)
        }
        // END RUST
    }

    fn switch(&mut self, id: usize, state: &mut super::debug::DebugState) -> (out: usize)
        requires hash_map_inv(&old(self).debug),
        ensures
            hash_map_inv(&final(self).debug),
            final(self).current==id,out==old(self).current,
            final(self).yield_depth==old(self).yield_depth,
            final(self).states==old(self).states,
            final(self).debug@==parking(old(self),id,*old(state)),
            *final(state)==selected(old(self),id,*old(state)),
    {
        broadcast use {group_hash_axioms,vstd::laws_eq::group_laws_eq};
        // START RUST
        // A host may resume the main thread directly. It already owns
        // the current hooks and any suspended or failed debug frames.
        if self.current == id {
            return id;
        }
        let previous = exchange(&mut self.current, id);
        let next = self.debug.remove(&id).unwrap_or(DebugState{payload:0,parked_nonyieldable:false});
        self.debug.insert(previous, exchange(state, next));
        previous
        // END RUST
    }

    fn enter(
        &mut self,
        id: usize,
        depth: usize,
        state: &mut super::debug::DebugState,
    ) -> (out: (usize, bool))
        requires hash_map_inv(&old(self).debug),
        ensures
            hash_map_inv(&final(self).debug),
            final(self).current==id,
            final(self).yield_depth==old(self).yield_depth,
            final(self).states==old(self).states,
            out==(old(self).current,old(state).parked_nonyieldable),
            ({
                let caller=flagged(*old(state),blocked(depth,old(self).yield_depth));
                &&& final(self).debug@==parking(old(self),id,caller)
                &&& *final(state)==selected(old(self),id,caller)
                &&& id!=old(self).current ==> final(self).debug@[old(self).current]==caller
            }),
    {
        // START RUST
        // A plain lua_call can have a nonyieldable caller without an
        // active lua_resume. Record the boundary with the parked frames.
        let blocked = depth != 0 && self.yield_depth != Some(depth);
        let previous = exchange(&mut state.parked_nonyieldable, blocked);
        (self.switch(id, state), previous)
        // END RUST
    }

    fn leave(&mut self, saved: (usize, bool), state: &mut super::debug::DebugState) -> (out: ())
        requires hash_map_inv(&old(self).debug),
        ensures
            hash_map_inv(&final(self).debug),
            final(self).current==saved.0,
            final(self).yield_depth==old(self).yield_depth,
            final(self).states==old(self).states,
            final(self).debug@==parking(old(self),saved.0,*old(state)),
            *final(state)==flagged(selected(old(self),saved.0,*old(state)),saved.1),
    {
        let (id,previous)=saved;
        // START RUST
        self.switch(id, state);
        state.parked_nonyieldable = previous;
        // END RUST
    }
}

// The host may run the main thread directly or transfer into a child
// with no previous row. The child's edits are retained in either case.
fn edited_call(t:&mut Threads,id:usize,depth:usize,state:&mut DebugState,edited:DebugState)
    requires hash_map_inv(&old(t).debug),!old(t).debug@.dom().contains(old(t).current),
    ensures
        hash_map_inv(&final(t).debug),final(t).current==old(t).current,
        final(t).yield_depth==old(t).yield_depth,
        !final(t).debug@.dom().contains(final(t).current),
        id==old(t).current ==> final(t).debug@==old(t).debug@
            && *final(state)==flagged(edited,old(state).parked_nonyieldable),
        id!=old(t).current ==> final(t).debug@==old(t).debug@.insert(id,edited)
            && *final(state)==*old(state),
{
    let saved=t.enter(id,depth,state);
    *state=edited;
    t.leave(saved,state);
    if id!=saved.0 {
        assert(t.debug@ =~= old(t).debug@.insert(id,edited));
    }
}

// A child can reenter the caller, edit that suspended frame and then
// return. Its caller keeps the edit but gets its previous flag back.
fn reentered(t:&mut Threads,id:usize,depth:usize,child_depth:usize,
             state:&mut DebugState,edited:DebugState)
    requires
        hash_map_inv(&old(t).debug),!old(t).debug@.dom().contains(old(t).current),
        id!=old(t).current,
    ensures
        hash_map_inv(&final(t).debug),final(t).current==old(t).current,
        final(t).yield_depth==old(t).yield_depth,
        final(t).debug@==old(t).debug@.insert(id,selected(old(t),id,*old(state))),
        *final(state)==flagged(edited,old(state).parked_nonyieldable),
{
    let saved=t.enter(id,depth,state);
    let ghost child=*state;
    assert(child==selected(old(t),id,*old(state)));
    edited_call(t,saved.0,child_depth,state,edited);
    t.leave(saved,state);
    assert(t.debug@ =~= old(t).debug@.insert(id,child));
}
// A child inspecting its suspended caller sees the barrier set by entry,
// regardless of how deep the child's own call chain has become.
fn query_parent(t:&mut Threads,id:usize,depth:usize,child_depth:usize,
                state:&mut DebugState) -> (observed:bool)
    requires
        hash_map_inv(&old(t).debug),hash_map_inv(&old(t).states),
        id!=old(t).current,
    ensures
        final(t).current==old(t).current,
        *final(state)==*old(state),
        observed==((old(t).current!=0 || old(t).states@.dom().contains(0usize))
            && (depth==0 || old(t).yield_depth==Some(depth))),
{
    let saved=t.enter(id,depth,state);
    let observed=t.is_yieldable(saved.0,child_depth);
    t.leave(saved,state);
    observed
}

// A direct main-thread resume leaves its own debug payload in place.
// Even a pre-existing parked flag is irrelevant while it is current.
fn query_direct(t:&mut Threads,depth:usize,state:&mut DebugState) -> (observed:bool)
    requires hash_map_inv(&old(t).debug),hash_map_inv(&old(t).states),
    ensures
        final(t).current==old(t).current,
        final(t).debug@==old(t).debug@,
        *final(state)==*old(state),
        observed==permission(old(t),old(t).current,depth),
{
    let caller=t.current;
    let saved=t.enter(caller,depth,state);
    let observed=t.is_yieldable(caller,depth);
    t.leave(saved,state);
    observed
}
}
}
