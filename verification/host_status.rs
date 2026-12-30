//! Host-visible coroutine status, using the observation order of
//! lcorolib.c auxstatus. Payloads are projected to presence and length.
use std::collections::HashMap;
use vstd::prelude::*;
use vstd::std_specs::hash::{group_hash_axioms,hash_map_inv};

verus! {
enum Value { Nil, Present }
enum State { New(Value), Active, Suspended(u8), Failed(u8,u8,u8), Dead }
struct DebugState { stack:Vec<u8> }
struct Threads {
    current:usize,
    states:HashMap<usize,State>,
    debug:HashMap<usize,DebugState>,
    test_slots:HashMap<usize,Vec<u8>>,
}

spec fn auxstatus(same:bool,yielded:bool,failed:bool,frame:bool,top:nat) -> Seq<char> {
    if same {"running"@}
    else if yielded {"suspended"@}
    else if failed {"dead"@}
    else if frame {"normal"@}
    else if top==0 {"dead"@}
    else {"suspended"@}
}

spec fn observe(t:&Threads,id:usize) -> Seq<char> {
    let state=if t.states@.dom().contains(id) {t.states@[id]} else {State::Dead};
    let frame=state is Active || (t.debug@.dom().contains(id) && t.debug@[id].stack.len()!=0);
    let pending=match state {State::New(Value::Present)=>1nat,_=>0nat};
    let extra=if t.test_slots@.dom().contains(id) {t.test_slots@[id].len() as nat} else {0nat};
    auxstatus(id==t.current,state is Suspended,state is Failed,frame,pending+extra)
}

impl Threads {
    fn host_lua_status(&self, id: usize) -> (out: &'static str)
        requires hash_map_inv(&self.states),hash_map_inv(&self.debug),hash_map_inv(&self.test_slots),
        ensures out@==observe(self,id),
    {
        broadcast use {group_hash_axioms,vstd::laws_eq::group_laws_eq};
        // START RUST
        if id == self.current {
            return "running";
        }
        match self.states.get(&id) {
            Some(State::Suspended(_)) => "suspended",
            Some(State::Failed(..)) => "dead",
            Some(State::Active) => "normal",
            _ if matches!(self.debug.get(&id), Some(d) if !d.stack.is_empty()) => "normal",
            Some(State::New(Value::Nil) | State::Dead) | None => {
                if matches!(self.test_slots.get(&id), Some(slots) if !slots.is_empty()) {
                    "suspended"
                } else {
                    "dead"
                }
            }
            Some(State::New(_)) => "suspended",
        }
        // END RUST
    }
}
}
