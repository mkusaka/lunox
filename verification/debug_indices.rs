//! Lua 5.5 debug-library arguments cross the signed 32-bit C int boundary.
use vstd::prelude::*;

mod indices {
use super::*;
verus! {
    pub(super) fn debug_integer(n: i64) -> (out: i64)
        ensures
            i32::MIN<=out<=i32::MAX,
            out==if (n & 0xffff_ffff)<0x8000_0000 {
                (n & 0xffff_ffff) as int
            } else {
                (n & 0xffff_ffff) as int-0x1_0000_0000
            },
    {
        assert(((n as i32) as i64)==if (n & 0xffff_ffffi64)<0x8000_0000i64 {
            n & 0xffff_ffffi64
        } else {
            sub((n & 0xffff_ffffi64),0x1_0000_0000i64)
        }) by(bit_vector);
        // START RUST
        (#[verifier::truncate] (n as i32)) as i64
        // END RUST
    }
}
}

verus! {
#[derive(Clone,Copy)]
struct Local {
    start:u32,
    end:u32,
    name:Option<usize>,
}

type Slot=usize;
type Binding=(Option<usize>,Slot);

spec fn labels(locals:Seq<Local>,pc:u32,n:nat) -> Seq<Option<usize>>
    decreases n,
{
    if n==0 {Seq::empty()}
    else {
        let prior=labels(locals,pc,(n-1) as nat);
        let l=locals[n-1];
        if l.start<=pc<l.end {prior.push(l.name)} else {prior}
    }
}

spec fn size(active:nat,limit:nat,capacity:nat) -> nat {
    let shown=if limit>active {limit} else {active};
    if shown>capacity {capacity} else {shown}
}

spec fn paired(bindings:Seq<Binding>,names:Seq<Option<usize>>,regs:Seq<Slot>) -> bool {
    &&& bindings.len()<=regs.len()
    &&& forall |j:int| 0<=j<bindings.len() ==> (
        (#[trigger] bindings[j]).1==regs[j]
        && bindings[j].0==if j<names.len() {names[j]} else {None})
}

// Project Locals::materialize. None represents the temporary label.
// The visible limit may be below the count of active debug entries.
fn materialize(locals:&[Local],pc:u32,regs:&[Slot],limit:usize) -> (out:Vec<Binding>)
    ensures
        out.len()==size(labels(locals@,pc,locals@.len()).len(),limit as nat,regs@.len()),
        paired(out@,labels(locals@,pc,locals@.len()),regs@),
{
    let mut bindings:Vec<Binding>=Vec::new();
    let mut i=0;
    while i<locals.len()
        invariant
            i<=locals.len(),
            bindings.len()==size(labels(locals@,pc,i as nat).len(),0,regs@.len()),
            paired(bindings@,labels(locals@,pc,i as nat),regs@),
        decreases locals.len()-i,
    {
        let old_i=i;
        let local=locals[i];
        let ghost prior=bindings@;
        let ghost names=labels(locals@,pc,i as nat);
        if local.start<=pc && pc<local.end && bindings.len()<regs.len() {
            let index=bindings.len();
            bindings.push((local.name,regs[index]));
        }
        i+=1;
        let ghost now=labels(locals@,pc,i as nat);
        assert forall |j:int| 0<=j<bindings.len() implies (
            (#[trigger] bindings@[j]).1==regs@[j]
            && bindings@[j].0==if j<now.len() {now[j]} else {None}) by {
            if j<prior.len() {
                assert(bindings@[j]==prior[j]);
                assert(now[j]==names[j]);
            } else {
                assert(now[j]==locals@[old_i as int].name);
            }
        }
    }
    let ghost names=labels(locals@,pc,locals@.len());
    let visible=limit.min(regs.len());
    while bindings.len()<visible
        invariant
            visible==if limit<=regs.len() {limit} else {regs.len()},
            size(names.len(),0,regs@.len())<=bindings.len()<=size(names.len(),limit as nat,regs@.len()),
            paired(bindings@,names,regs@),
        decreases visible-bindings.len(),
    {
        let index=bindings.len();
        let ghost prior=bindings@;
        bindings.push((None,regs[index]));
        assert forall |j:int| 0<=j<bindings.len() implies (
            (#[trigger] bindings@[j]).1==regs@[j]
            && bindings@[j].0==if j<names.len() {names[j]} else {None}) by {
            if j<prior.len() {assert(bindings@[j]==prior[j]);}
            else {assert(j>=names.len());}
        }
    }
    bindings
}
}

verus! {
spec fn signed(n:i64) -> int {
    let bits=n & 0xffff_ffffi64;
    if bits<0x8000_0000 {bits as int} else {bits as int-0x1_0000_0000}
}

// Project the current frame, including its already-filtered vararg view.
// A slot is a cell identity. Its contents may change after the lookup.
fn select(locals:&[Local],pc:u32,regs:&[Slot],limit:usize,extra:&[Slot],raw:i64)
    -> (out:Option<Slot>)
    ensures ({
        let n=signed(raw);
        let names=labels(locals@,pc,locals@.len());
        let visible=size(names.len(),limit as nat,regs@.len());
        out==if 1<=n<=visible {Some(regs@[n-1])}
             else if 1<=-n<=extra.len() {Some(extra@[-n-1])}
             else {None}
    }),
{
    let n=indices::debug_integer(raw);
    assert(n==signed(raw));
    let bindings=materialize(locals,pc,regs,limit);
    if n<0 {
        let index=(-n-1) as usize;
        if index<extra.len() {Some(extra[index])} else {None}
    } else if n>0 {
        let index=(n-1) as usize;
        if index<bindings.len() {Some(bindings[index].1)} else {None}
    } else {None}
}
}

verus! {
    fn temporary(index: usize, argc: usize, write: bool, thread: bool) -> (visible: bool)
        ensures
            visible ==> index<argc,
            !write ==> (visible==(index<argc)),
            write ==> (visible==(index<argc && index+1<=3+if thread {1int} else {0int})),
    {
        // START RUST
        index < argc && (!write || index < if thread { 4 } else { 3 })
        // END RUST
    }

// A write first shrinks the argument area to thread?, level, slot,
// replacement. The local belongs to the debug call itself and expires
// when that call returns. Only the success flag remains observable.
fn current(raw:i64,args:&[Slot],write:bool,thread:bool) -> (out:(bool,Option<Slot>))
    ensures ({
        let n=signed(raw);
        let limit=if thread {4int} else {3int};
        &&& out.0==(1<=n<=args.len() && (!write || n<=limit))
        &&& out.1==if out.0 && !write {Some(args@[n-1])} else {None}
    }),
{
    let n=indices::debug_integer(raw);
    assert(n==signed(raw));
    if n<=0 {return (false,None);}
    let index=(n-1) as usize;
    if !temporary(index,args.len(),write,thread) {(false,None)}
    else if write {(true,None)}
    else {(true,Some(args[index]))}
}
}
