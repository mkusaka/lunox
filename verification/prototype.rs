//! Descriptors and capture bounds across a tree of nested prototypes.
use vstd::prelude::*;

verus! {
const HIDDEN_ARGS:u8=1;
const TABLE_ARGS:u8=2;

pub(crate) struct Upvalue {
    in_stack:bool,
    index:u8,
    kind:u8,
}

spec fn fits(item:Upvalue,regs:u8,inherited:usize) -> bool {
    if item.in_stack { item.index<regs } else { (item.index as int)<inherited }
}

spec fn descriptor(params:u8,stack:u8,flags:u8,upvalues:nat,words:nat) -> bool {
    &&& words>0
    &&& upvalues<=255
    &&& params<=stack
    &&& flags<=2
    &&& flags!=0 ==> params<stack
}

    fn valid_descriptor(
        params: u8,
        stack: u8,
        flags: u8,
        upvalues: usize,
        words: usize,
    ) -> (out: std::result::Result<(), &'static str>)
        ensures out.is_ok()==descriptor(params,stack,flags,upvalues as nat,words as nat),
    {
        // START RUST
        if words == 0 || stack < params || upvalues > 255 {
            return Err("invalid prototype descriptor");
        }
        if flags != 0 && (!matches!(flags, HIDDEN_ARGS | TABLE_ARGS) || stack <= params) {
            return Err("invalid variadic frame");
        }
        Ok(())
        // END RUST
    }

    fn valid_captures(items: &[Upvalue], registers: u8, inherited: usize) -> (ok: bool)
        ensures ok==(forall |i:int| 0<=i<items.len() ==> fits(#[trigger] items@[i],registers,inherited)),
    {
        // START RUST
        let mut i = 0;
        while i < items.len()
            invariant
                i<=items.len(),
                forall |j:int| 0<=j<i ==> fits(#[trigger] items@[j],registers,inherited),
            decreases items.len()-i,
        {
            let up = &items[i];
            let limit = if up.in_stack {
                usize::from(registers)
            } else {
                inherited
            };
            if usize::from(up.index) >= limit {
                return false;
            }
            i += 1;
        }
        true
        // END RUST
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
