//! Descriptors and capture bounds across a tree of nested prototypes.
#![feature(proc_macro_hygiene)]
use vstd::prelude::*;

#[path = "../src/kernels/prototype.rs"]
mod kernels;
pub(crate) use kernels::*;
#[path = "../src/kernels/return_shape.rs"]
mod return_shape;
#[path = "../src/kernels/constructor.rs"]
mod constructor;
use constructor::constructor_batch;

verus! {
pub struct Upvalue {
    pub in_stack:bool,
    pub index:u8,
    pub kind:u8,
}

pub open spec fn fits(item:Upvalue,regs:u8,inherited:usize) -> bool {
    if item.in_stack { item.index<regs } else { (item.index as int)<inherited }
}

pub open spec fn descriptor(params:u8,stack:u8,flags:u8,upvalues:nat,words:nat) -> bool {
    &&& words>0
    &&& upvalues<=255
    &&& params<=stack
    &&& flags<=2
    &&& flags!=0 ==> params<stack
}

// The compiler can encode the adjustment without truncation. In a
// hidden frame the displacement also fits the allocated window.
fn encoded_adjustment(params:u8,stack:u8,flags:u8,upvalues:usize,words:usize) -> (c:u8)
    requires descriptor(params,stack,flags,upvalues as nat,words as nat),
    ensures
        c <= stack,
        (c == 0) == (flags != 1),
        flags == 1 ==> c as int == params+1,
{
    let value = vararg_adjustment(flags, params);
    assert(value <= stack);
    value as u8
}

pub open spec fn access_ok(flags:u8, params:u8, b:usize, table:Option<bool>) -> bool {
    match table {
        None => flags == 1 && b as int == params as int,
        Some(k) => flags != 0 && k == (flags == 2) && (!k || b as int == params as int),
    }
}

// Only table expansion and indexed hidden reads consume B. For bulk
// hidden reads the descriptor still reserves a private parameter slot.
proof fn variadic_slot(params:u8,stack:u8,flags:u8,upvalues:nat,words:nat,
                       b:usize,table:Option<bool>)
    requires descriptor(params,stack,flags,upvalues,words), access_ok(flags,params,b,table),
    ensures
        params < stack,
        (flags == 2) == (table == Some(true)),
        (flags == 1) == (table != Some(true)),
        table != Some(false) ==> b as int == params as int && (b as int) < stack as int,
{
    match table {
        None => {},
        Some(_) => {},
    }
}

}

verus! {
// Project away instruction operands and debug metadata. The caller's
// checks may reject additional prototypes regardless of this result.
pub(crate) struct Node {
    pub(crate) params:u8,
    pub(crate) stack:u8,
    pub(crate) flags:u8,
    pub(crate) code:Vec<u32>,
    pub(crate) operands:Vec<bool>,
    pub(crate) upvalues:Vec<Upvalue>,
    pub(crate) children:Vec<Node>,
}

pub(crate) closed spec fn sound(p:&Node,budget:nat) -> bool
    decreases budget,
{
    &&& budget>0
    &&& descriptor(p.params,p.stack,p.flags,p.upvalues@.len(),p.code@.len())
    &&& forall |i:int| #![trigger p.children@[i]] 0<=i<p.children.len() ==> {
        let child=p.children@[i];
        &&& sound(&child,(budget-1) as nat)
        &&& forall |j:int| 0<=j<child.upvalues.len() ==>
            fits(#[trigger] child.upvalues@[j],p.stack,p.upvalues@.len() as usize)
    }
}

pub(crate) fn check_tree(p:&Node,depth:usize) -> (ok:bool)
    requires depth<=101,
    ensures ok==sound(p,(101-depth) as nat),
    decreases 101-depth,
{
    if depth>100 { return false; }
    if valid_descriptor(p.params,p.stack,p.flags,p.upvalues.len(),p.code.len()).is_err() {
        return false;
    }
    let mut i=0usize;
    while i<p.children.len()
        invariant
            depth<=100, i<=p.children.len(),
            descriptor(p.params,p.stack,p.flags,p.upvalues@.len(),p.code@.len()),
            forall |k:int| #![trigger p.children@[k]] 0<=k<i ==> {
                let child=p.children@[k];
                &&& sound(&child,(100-depth) as nat)
                &&& forall |j:int| 0<=j<child.upvalues.len() ==>
                    fits(#[trigger] child.upvalues@[j],p.stack,p.upvalues@.len() as usize)
            },
        decreases p.children.len()-i,
    {
        let child=&p.children[i];
        if !valid_captures(child.upvalues.as_slice(),p.stack,p.upvalues.len())
            || !check_tree(child,depth+1) {
            assert(!sound(p,(101-depth) as nat));
            return false;
        }
        i+=1;
    }
    true
}
}

verus! {
// Preserve every discriminant inspected by the compiler. Names and
// interned text are opaque because the scan never reads their contents.
pub enum Binding { Local(u64, LocalKind), Global(u64, bool), Wildcard(bool) }
pub enum LocalKind { Mutable, ReadOnly, Vararg, Foldable, Int(i64), Float(u64),
                 Bool(bool), Nil, Text(u64) }

pub open spec fn omitted(item:Binding) -> bool {
    match item {
        Binding::Global(_,_) | Binding::Wildcard(_) => true,
        Binding::Local(_,kind) => match kind {
            LocalKind::Foldable | LocalKind::Nil | LocalKind::Text(_) |
            LocalKind::Int(_) | LocalKind::Float(_) | LocalKind::Bool(_) => true,
            _ => false,
        },
    }
}

pub open spec fn occupied(live:Seq<Binding>, n:nat) -> nat
    decreases n,
{
    if n == 0 || n > live.len() {0}
    else {occupied(live,(n-1) as nat) + (if omitted(live[n-1]) {0nat} else {1nat})}
}

proof fn occupied_bound(live:Seq<Binding>, n:nat)
    requires n <= live.len(),
    ensures occupied(live,n) <= n,
    decreases n,
{
    if n > 0 {
        occupied_bound(live,(n-1) as nat);
    }
}

// Project the active scope slice. The parser's local-limit check ensures
// the named bindings and hidden parameters together use at most 200 slots.
struct ScopeBudget {
    hidden: usize,
    live: Vec<Binding>,
}

impl ScopeBudget {
    fn has_registers(&self, limit: usize, slots: usize) -> (ok: bool)
        ensures ok == (self.hidden + occupied(self.live@, self.live@.len()) + slots <= limit),
    {
        binding_space(limit, self.hidden, slots, self.live.as_slice())
    }

    fn register_overflow(&self, slots: usize) -> (overflow: bool)
        requires self.hidden + occupied(self.live@, self.live@.len()) <= 200,
        ensures overflow == (self.hidden + occupied(self.live@, self.live@.len()) + slots > 255),
    {
        // START RUST
        // At most 200 locals (including hidden registers) are live.
        slots > 255 - 200 && !self.has_registers(255, slots)
        // END RUST
    }
}

// Count only list items. A record assignment preserves the pending
// prefix. This models the register accounting, not evaluation of fields.
fn constructor_prefix(base: usize, hidden: usize, live: &[Binding], items: usize)
    -> (result: Option<(usize, usize)>)
    ensures
        match result {
            None => base + hidden + occupied(live@, live@.len()) > 255 ||
                (items > 0 && base + hidden + occupied(live@, live@.len()) == 255),
            Some((stored, pending)) =>
                stored + pending == items &&
                base + hidden + occupied(live@, live@.len()) + pending <= 255 &&
                (items > 0 ==> base + hidden + occupied(live@, live@.len()) + pending < 255),
        },
{
    let free = constructor_room(base, hidden, live)?;
    let batch = constructor_batch(free);
    let mut stored = 0usize;
    let mut pending = 0usize;
    let mut i = 0usize;
    while i < items
        invariant
            i <= items,
            stored + pending == i,
            pending < batch,
            free == 0 ==> i == 0,
            free > 0 ==> batch <= free,
            base + hidden + occupied(live@, live@.len()) + free == 255,
        decreases items - i,
    {
        let Some(next) = list_field(free, batch, pending) else {
            return None;
        };
        if next == 0 {
            stored += batch;
        }
        pending = next;
        i += 1;
    }
    Some((stored, pending))
}
}

verus! {
// Observe one positive integer key after the latest record write.
// Slots store value identities, including an identity for nil. A final
// open list can exceed the static batch and commits as one SETLIST.
fn constructor_commit(live: usize, stored: usize, pending: &[u64], last: bool,
                      key: usize, before: u64) -> (out: (usize, usize, u64))
    requires
        key>0, stored+pending.len()<=usize::MAX, stored+pending.len()<=i64::MAX,
        !last ==> pending.len()<=
            (if live<=94 { (254-live)/5 } else if live<=174 {10int} else {1int}),
    ensures ({
        let batch=if live<=94 {(254-live)/5} else if live<=174 {10int} else {1int};
        let flush=last || pending.len()==batch;
        &&& out.0+out.1==stored+pending.len()
        &&& out.0==if flush {stored+pending.len()} else {stored as int}
        &&& out.1<batch
        &&& out.2==if flush && stored<key<=stored+pending.len() {
            pending@[key-stored-1]
        } else {before}
    }),
{
    let batch=constructor_batch(254usize.saturating_sub(live));
    assert(batch==if live<=94 {(254-live)/5} else if live<=174 {10int} else {1int});
    if pending.is_empty() || (!last && pending.len()!=batch) {
        return (stored,pending.len(),before);
    }
    let mut i=0usize;
    let mut written=stored;
    let mut value=before;
    while i<pending.len()
        invariant
            i<=pending.len(),written==stored+i,
            stored+pending.len()<=usize::MAX,stored+pending.len()<=i64::MAX,
            value==if stored<key<=written {pending@[key-stored-1]} else {before},
        decreases pending.len()-i
    {
        written+=1;
        assert(written as i64==written);
        if written==key {
            assert(key-stored-1==i);
            value=pending[i];
        }
        i+=1;
    }
    (written,0,value)
}
}
