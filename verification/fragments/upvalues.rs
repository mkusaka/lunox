//! Resolve a child's upvalue against its parent, preserving capture order.
use super::Upvalue;
use crate::lowering;
use std::collections::HashSet;
use vstd::prelude::*;
use vstd::std_specs::hash::hash_set_inv;

verus! {
spec fn absent(slots:Seq<String>,name:Seq<char>) -> bool {
    forall |j:int| 0<=j<slots.len() ==> slots[j]@!=name
}

spec fn visible(outer:&HashSet<String>,name:Seq<char>) -> bool {
    name=="_ENV"@ || (exists |s:String| #[trigger] outer@.contains(s) && s@==name)
}

spec fn interned(before:Seq<String>,after:Seq<String>,outer:&HashSet<String>,
                name:Seq<char>,slot:Option<usize>) -> bool {
    if absent(before,name) {
        if visible(outer,name) {
            after.len()==before.len()+1 && (forall |j:int| 0<=j<before.len() ==> after[j]==before[j])
                && after.last()@==name && slot==Some(before.len() as usize)
        } else { before==after && slot.is_none() }
    } else {
        before==after && slot.is_some() && slot.unwrap()<before.len()
            && before[slot.unwrap() as int]@==name
            && (forall |j:int| 0<=j<slot.unwrap() ==> before[j]@!=name)
    }
}

    fn upvalue_slot(captured: &mut Vec<String>, outer: &HashSet<String>, name: &str) -> (slot: Option<usize>)
        requires hash_set_inv(outer), old(captured).len()<usize::MAX,
        ensures interned(old(captured)@,final(captured)@,outer,name@,slot),
    {
        // START RUST
        let mut i = 0;
        while i < captured.len()
            invariant
                captured@ == old(captured)@,
                i <= captured.len(),
                forall |j:int| 0<=j<i ==> captured@[j]@!=name@,
            decreases captured.len()-i,
        {
            if captured[i].as_str() == name {
                return Some(i);
            }
            i += 1;
        }
        if name != "_ENV" && !outer.contains(name) {
            return None;
        }
        captured.push(name.to_owned());
        Some(i)
        // END RUST
    }

spec fn resolved(locals:Seq<(String,usize)>,before:Seq<String>,after:Seq<String>,
                 outer:&HashSet<String>,name:Seq<char>,out:Option<(bool,usize)>) -> bool {
    match lowering::lookup(locals,name,locals.len()) {
        Some(reg) => before==after && out==Some((true,reg)),
        None => match out {
            None => interned(before,after,outer,name,None),
            Some((stack,index)) => !stack && interned(before,after,outer,name,Some(index)),
        }
    }
}

    fn resolve_parent(
        locals: &[(String, usize)],
        captured: &mut Vec<String>,
        outer: &HashSet<String>,
        name: &str,
    ) -> (out: Option<(bool, usize)>)
        requires hash_set_inv(outer), old(captured).len()<usize::MAX,
        ensures resolved(locals@,old(captured)@,final(captured)@,outer,name@,out),
    {
        // START RUST
        if let Some(reg) = lowering::local_slot(locals, name) {
            return Some((true, reg));
        }
        Some((false, upvalue_slot(captured, outer, name)?))
        // END RUST
    }

    fn child_upvalue(in_stack: bool, index: usize) -> (out: Option<Upvalue>)
        ensures out.is_some() == (index<=255),
            out.is_some() ==> out.unwrap().in_stack==in_stack
                && out.unwrap().index==index && out.unwrap().kind==0,
    {
        // START RUST
        Some(Upvalue {
            in_stack,
            index: u8::try_from(index).ok()?,
            kind: 0,
        })
        // END RUST
    }

spec fn extends(before:Seq<String>,after:Seq<String>) -> bool {
    before.len()<=after.len() && (forall |j:int| 0<=j<before.len() ==> after[j]==before[j])
}

spec fn first(slots:Seq<String>,name:Seq<char>,index:int) -> bool {
    0<=index<slots.len() && slots[index]@==name
        && (forall |j:int| 0<=j<index ==> slots[j]@!=name)
}

spec fn selects(locals:Seq<(String,usize)>,parent:Seq<String>,name:Seq<char>,d:Upvalue) -> bool {
    d.kind==0 && match lowering::lookup(locals,name,locals.len()) {
        Some(reg) => d.in_stack && d.index==reg,
        None => !d.in_stack && first(parent,name,d.index as int),
    }
}

spec fn available(locals:Seq<(String,usize)>,before:Seq<String>,outer:&HashSet<String>,name:Seq<char>) -> bool {
    match lowering::lookup(locals,name,locals.len()) {
        Some(reg) => reg<=255,
        None => visible(outer,name) || !absent(before,name),
    }
}

proof fn stable(locals:Seq<(String,usize)>,before:Seq<String>,after:Seq<String>,name:Seq<char>,d:Upvalue)
    requires extends(before,after), selects(locals,before,name,d),
    ensures selects(locals,after,name,d),
{
    if !d.in_stack {
        assert(before[d.index as int]==after[d.index as int]);
    }
}

// Construct the descriptor vector in child first-use order. Appending
// a new parent capture cannot change the selection of any earlier entry.
fn descriptors(locals:&[(String,usize)],captured:&mut Vec<String>,outer:&HashSet<String>,
               names:&[String]) -> (out:Option<Vec<Upvalue>>)
    requires
        hash_set_inv(outer), names.len()<=255, old(captured).len()+names.len()<=256,
        forall |j:int| 0<=j<names.len() ==>
            available(locals@,old(captured)@,outer,#[trigger] names@[j]@),
    ensures out.is_some(), out.unwrap().len()==names.len(),
        extends(old(captured)@,final(captured)@),
        final(captured).len()<=old(captured).len()+names.len(),
        forall |j:int| 0<=j<names.len() ==>
            selects(locals@,final(captured)@,names@[j]@,#[trigger] out.unwrap()@[j]),
{
    let mut slots = Vec::new();
    while slots.len()<names.len()
        invariant
            hash_set_inv(outer), slots.len()<=names.len()<=255,
            old(captured).len()+names.len()<=256,
            extends(old(captured)@,captured@),
            captured.len()<=old(captured).len()+slots.len(),
            forall |j:int| 0<=j<names.len() ==>
                available(locals@,old(captured)@,outer,#[trigger] names@[j]@),
            forall |j:int| 0<=j<slots.len() ==>
                selects(locals@,captured@,names@[j]@,#[trigger] slots@[j]),
        decreases names.len()-slots.len(),
    {
        let i = slots.len();
        let name = names[i].as_str();
        let ghost before = captured@;
        assert(available(locals@,before,outer,name@));
        let (stack,index) = resolve_parent(locals,captured,outer,name)?;
        let slot = child_upvalue(stack,index)?;
        assert(extends(before,captured@));
        assert(selects(locals@,captured@,name@,slot));
        let ghost prior = slots@;
        slots.push(slot);
        assert forall |j:int| 0<=j<slots.len() implies
            selects(locals@,captured@,names@[j]@,#[trigger] slots@[j]) by {
            if j<i { stable(locals@,before,captured@,names@[j]@,prior[j]); }
        }
    }
    Some(slots)
}

// Link the generated descriptor vector to the parent return optimization.
fn child_closes(locals:&[(String,usize)],captured:&mut Vec<String>,outer:&HashSet<String>,
                names:&[String]) -> (out:Option<bool>)
    requires
        hash_set_inv(outer), names.len()<=255, old(captured).len()+names.len()<=256,
        forall |j:int| 0<=j<names.len() ==>
            available(locals@,old(captured)@,outer,#[trigger] names@[j]@),
    ensures out.is_some(),
        out.unwrap() == (exists |j:int| 0<=j<names.len() &&
            lowering::lookup(locals@,#[trigger] names@[j]@,locals@.len()).is_some()),
{
    let slots = descriptors(locals,captured,outer,names)?;
    let closes = super::captures_stack(&slots);
    assert forall |j:int| 0<=j<names.len() implies
        slots@[j].in_stack == lowering::lookup(locals@,#[trigger] names@[j]@,locals@.len()).is_some() by {
        assert(selects(locals@,captured@,names@[j]@,slots@[j]));
    }
    Some(closes)
}

// A Slot is the identity of an Rc<RefCell<_>>. Cloning a reference
// preserves the identity, irrespective of the value inside its cell.
type Slot = usize;

spec fn valid(d:Upvalue,regs:Seq<Slot>,up:Seq<Slot>) -> bool {
    d.index < if d.in_stack { regs.len() } else { up.len() }
}

spec fn bound(d:Upvalue,regs:Seq<Slot>,up:Seq<Slot>) -> Slot {
    if d.in_stack { regs[d.index as int] } else { up[d.index as int] }
}

    fn bind_slots(
        items: &[Upvalue],
        registers: &[Slot],
        inherited: &[Slot],
    ) -> (out: std::result::Result<Vec<Slot>, &'static str>)
        ensures
            out.is_ok() == (forall |j:int| 0<=j<items.len() ==>
                valid(#[trigger] items@[j],registers@,inherited@)),
            out.is_ok() ==> out.unwrap().len()==items.len(),
            out.is_ok() ==> forall |j:int| 0<=j<items.len() ==>
                #[trigger] out.unwrap()@[j]==bound(items@[j],registers@,inherited@),
            out.is_err() ==> exists |j:int| 0<=j<items.len()
                && !valid(#[trigger] items@[j],registers@,inherited@)
                && (forall |k:int| 0<=k<j ==> valid(#[trigger] items@[k],registers@,inherited@))
                && out.unwrap_err()@ == if items@[j].in_stack {
                    "invalid register"@
                } else { "invalid upvalue"@ },
    {
        // START RUST
        let mut slots = Vec::with_capacity(items.len());
        while slots.len() < items.len()
            invariant
                slots.len()<=items.len(),
                forall |j:int| 0<=j<slots.len() ==> valid(#[trigger] items@[j],registers@,inherited@),
                forall |j:int| 0<=j<slots.len() ==> #[trigger] slots@[j]==bound(items@[j],registers@,inherited@),
            decreases items.len()-slots.len(),
        {
            let item = &items[slots.len()];
            let i = usize::from(item.index);
            let slot = if item.in_stack {
                registers.get(i).ok_or("invalid register")?
            } else {
                inherited.get(i).ok_or("invalid upvalue")?
            };
            slots.push(slot.clone());
        }
        Ok(slots)
        // END RUST
    }

// The chosen cell is determined by the newest visible local or the first
// capture in the parent's completed namespace, independently of payloads.
spec fn lexical(locals:Seq<(String,usize)>,parent:Seq<String>,name:Seq<char>,
                regs:Seq<Slot>,up:Seq<Slot>,slot:Slot) -> bool {
    match lowering::lookup(locals,name,locals.len()) {
        Some(reg) => reg<regs.len() && slot==regs[reg as int],
        None => exists |j:int| 0<=j<up.len() && #[trigger] first(parent,name,j) && slot==up[j],
    }
}

proof fn selected(locals:Seq<(String,usize)>,parent:Seq<String>,name:Seq<char>,
                  regs:Seq<Slot>,up:Seq<Slot>,d:Upvalue)
    requires selects(locals,parent,name,d), valid(d,regs,up),
    ensures lexical(locals,parent,name,regs,up,bound(d,regs,up)),
{
    if !d.in_stack { assert(first(parent,name,d.index as int)); }
}

fn materialize(locals:&[(String,usize)],captured:&mut Vec<String>,outer:&HashSet<String>,
               names:&[String],regs:&[Slot],up:&[Slot]) -> (out:Option<Vec<Slot>>)
    requires
        hash_set_inv(outer), names.len()<=255, old(captured).len()+names.len()<=256,
        forall |j:int| 0<=j<locals.len() ==> locals@[j].1<regs.len(),
        forall |j:int| 0<=j<names.len() ==>
            available(locals@,old(captured)@,outer,#[trigger] names@[j]@),
    ensures
        up.len()>=final(captured).len() ==> out.is_some(),
        out.is_some() ==> out.unwrap().len()==names.len(),
        out.is_some() ==> forall |j:int| 0<=j<names.len() ==>
            lexical(locals@,final(captured)@,names@[j]@,regs@,up@,#[trigger] out.unwrap()@[j]),
{
    let ds = descriptors(locals,captured,outer,names)?;
    proof {
        if up.len()>=captured.len() {
            assert forall |j:int| 0<=j<ds.len() implies
                valid(#[trigger] ds@[j],regs@,up@) by {
                let name = names@[j]@;
                assert(selects(locals@,captured@,name,ds@[j]));
                lowering::newest(locals@,name,locals@.len());
            }
        }
    }
    let slots = bind_slots(&ds,regs,up).ok()?;
    assert forall |j:int| 0<=j<names.len() implies
        lexical(locals@,captured@,names@[j]@,regs@,up@,#[trigger] slots@[j]) by {
        selected(locals@,captured@,names@[j]@,regs@,up@,ds@[j]);
    }
    Some(slots)
}

proof fn shared(locals:Seq<(String,usize)>,parent:Seq<String>,name:Seq<char>,
                regs:Seq<Slot>,up:Seq<Slot>,x:Slot,y:Slot)
    requires lexical(locals,parent,name,regs,up,x), lexical(locals,parent,name,regs,up,y),
    ensures x==y,
{
    if lowering::lookup(locals,name,locals.len()).is_none() {
        let a = choose |j:int| 0<=j<up.len() && #[trigger] first(parent,name,j) && x==up[j];
        let b = choose |j:int| 0<=j<up.len() && #[trigger] first(parent,name,j) && y==up[j];
        assert(a==b);
    }
}

// CLOSURE first binds cell identities, then writes the new function into
// its destination, which may itself be captured. Call with one argument.
fn install_and_call(locals:&[(String,usize)],captured:&mut Vec<String>,outer:&HashSet<String>,
                    names:&[String],regs:&[Slot],up:&[Slot],mut cells:Vec<crate::Value>,
                    dest:u8,proto:usize,id:usize,arg:crate::Value,put:u8,get:u8,base:u8)
    -> (out:Option<(Vec<crate::Value>,crate::Value,Slot,Slot)>)
    requires
        hash_set_inv(outer), names.len()<=255, old(captured).len()+names.len()<=256,
        forall |j:int| 0<=j<locals.len() ==> locals@[j].1<regs.len(),
        forall |j:int| 0<=j<names.len() ==>
            available(locals@,old(captured)@,outer,#[trigger] names@[j]@),
        cells.len()+2<=usize::MAX, dest<regs.len(), proto<=131071,
        put<names.len(),get<names.len(),base<=253,
        forall |j:int| 0<=j<regs.len() ==> #[trigger] regs@[j]<cells.len(),
        forall |j:int| 0<=j<up.len() ==> #[trigger] up@[j]<cells.len(),
    ensures
        up.len()>=final(captured).len() ==> out.is_some(),
        out.is_some() ==> ({
            let (after,value,w,r) = out.unwrap();
            let closure = crate::Value::Closure(id,proto);
            let target = regs@[dest as int];
            lexical(locals@,final(captured)@,names@[put as int]@,regs@,up@,w)
            && lexical(locals@,final(captured)@,names@[get as int]@,regs@,up@,r)
            && w<cells.len() && r<cells.len()
            && after@==cells@.update(target as int,closure).update(w as int,arg)
            && value==(if w==r { arg } else if r==target { closure } else { cells@[r as int] })
            && (names@[put as int]@==names@[get as int]@ ==> value==arg)
        }),
{
    let word = crate::loop_words::bx_word(79,dest,proto)?;
    let slots = materialize(locals,captured,outer,names,regs,up)?;
    let w = slots[put as usize];
    let r = slots[get as usize];
    proof {
        if names@[put as int]@==names@[get as int]@ {
            shared(locals@,captured@,names@[get as int]@,regs@,up@,w,r);
        }
        assert(w<cells.len() && r<cells.len());
    }
    let i = crate::Instruction(word);
    cells.set(regs[i.a()],crate::Value::Closure(id,i.bx()));
    let write = super::super::encode(10,0,put,0,false);
    let read = super::super::encode(9,1,get,0,false);
    let ret = super::super::encode(72,1,2,0,false);
    let call = super::super::encode(68,base,2,2,false);
    let (after,value) = crate::bindings::exchange::dispatch(cells,slots,arg,regs[i.a()],
                                                            id,proto,call,write,read,ret)?;
    Some((after,value,w,r))
}

// Resolve both source names in first-use order. No capture indices,
// descriptor lists, closure body words or returned values are inputs.
fn from_names(locals:&[(String,usize)],captured:&mut Vec<String>,outer:&HashSet<String>,
              child_outer:&HashSet<String>,write:&str,read:&str,regs:&[Slot],up:&[Slot],
              cells:Vec<crate::Value>,dest:u8,proto:usize,id:usize,arg:crate::Value,base:u8)
    -> (out:Option<(Vec<crate::Value>,crate::Value,Slot,Slot)>)
    requires
        hash_set_inv(outer), hash_set_inv(child_outer), old(captured).len()<=254,
        visible(child_outer,write@), visible(child_outer,read@),
        available(locals@,old(captured)@,outer,write@),
        available(locals@,old(captured)@,outer,read@),
        forall |j:int| 0<=j<locals.len() ==> locals@[j].1<regs.len(),
        cells.len()+2<=usize::MAX, dest<regs.len(), proto<=131071, base<=253,
        forall |j:int| 0<=j<regs.len() ==> #[trigger] regs@[j]<cells.len(),
        forall |j:int| 0<=j<up.len() ==> #[trigger] up@[j]<cells.len(),
    ensures
        up.len()>=final(captured).len() ==> out.is_some(),
        out.is_some() ==> ({
            let (after,value,w,r) = out.unwrap();
            let closure = crate::Value::Closure(id,proto);
            let target = regs@[dest as int];
            lexical(locals@,final(captured)@,write@,regs@,up@,w)
            && lexical(locals@,final(captured)@,read@,regs@,up@,r)
            && w<cells.len() && r<cells.len()
            && after@==cells@.update(target as int,closure).update(w as int,arg)
            && value==(if w==r { arg } else if r==target { closure } else { cells@[r as int] })
            && (write@==read@ ==> value==arg)
        }),
{
    let mut names = Vec::new();
    let put = upvalue_slot(&mut names,child_outer,write)?;
    assert(put==0 && names.len()==1 && names@[0]@==write@);
    let get = upvalue_slot(&mut names,child_outer,read)?;
    assert(names@[0]@==write@ && names@[get as int]@==read@);
    assert(get==if write@==read@ { 0usize } else { 1usize });
    assert forall |j:int| 0<=j<names.len() implies
        available(locals@,captured@,outer,#[trigger] names@[j]@) by {
        assert(j==put || j==get);
    }
    install_and_call(locals,captured,outer,&names,regs,up,cells,dest,proto,id,arg,
                     put as u8,get as u8,base)
}
}
