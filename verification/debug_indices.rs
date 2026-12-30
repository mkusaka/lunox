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

verus! {
struct Frame {
    entries:Vec<Local>,
    pc:u32,
    regs:Vec<Slot>,
    limit:usize,
    flags:u8,
    extra:Vec<Slot>,
}

spec fn in_frame(frame:Frame,raw:i64) -> Option<Slot> {
    let n=signed(raw);
    let names=labels(frame.entries@,frame.pc,frame.entries@.len());
    let visible=size(names.len(),frame.limit as nat,frame.regs@.len());
    if 1<=n<=visible {Some(frame.regs@[n-1])}
    else if (frame.flags & 1)!=0 && 1<=-n<=frame.extra.len() {Some(frame.extra@[-n-1])}
    else {None}
}

// The outer option distinguishes an invalid level from an absent slot.
// This projects a register stack after the debug call's own level zero
// and any exposed host callback have been handled.
spec fn address(active:Seq<Frame>,saved:Seq<Frame>,same:bool,level:i64,raw:i64)
    -> Option<Option<Slot>>
{
    let stack=if same {active} else {saved};
    let offset=signed(level);
    if 0<=offset<stack.len() {Some(in_frame(stack[stack.len()-1-offset],raw))}
    else {None}
}

fn resolve(active:&[Frame],saved:&[Frame],same:bool,level:i64,raw:i64)
    -> (out:Option<Option<Slot>>)
    ensures out==address(active@,saved@,same,level,raw),
{
    let stack=if same {active} else {saved};
    let offset=indices::debug_integer(level);
    assert(offset==signed(level));
    if offset<0 || offset as usize>=stack.len() { return None; }
    let frame=&stack[stack.len()-1-offset as usize];
    let empty:Vec<Slot>=Vec::new();
    let extra=if (frame.flags & 1)!=0 {&frame.extra} else {&empty};
    Some(select(&frame.entries,frame.pc,&frame.regs,frame.limit,extra,raw))
}

// Bindings store identities. Every alias observes an update, and every
// other address keeps its contents. A failed lookup touches no cell.
fn replace(active:&[Frame],saved:&[Frame],same:bool,level:i64,raw:i64,
           heap:&mut [u64],value:u64) -> (out:Option<Option<u64>>)
    requires
        forall |i:usize| address(active@,saved@,same,level,raw)==Some(Some(i))
            ==> i<old(heap).len(),
    ensures ({
        let found=address(active@,saved@,same,level,raw);
        &&& final(heap).len()==old(heap).len()
        &&& out==match found {
            None=>None,Some(None)=>Some(None),Some(Some(i))=>Some(Some(old(heap)@[i as int])),
        }
        &&& forall |j:int| 0<=j<final(heap).len() ==> #[trigger] final(heap)@[j]==
            if found==Some(Some(j as usize)) {value} else {old(heap)@[j]}
    }),
{
    match resolve(active,saved,same,level,raw) {
        None=>None,
        Some(None)=>Some(None),
        Some(Some(i))=>{
            let previous=heap[i];
            heap[i]=value;
            Some(Some(previous))
        }
    }
}
}

verus! {
// Project successful Lua integer conversions as Some. A missing or
// non-integral argument is None. The diagnostic detail is formed by
// the runtime and is not part of this precedence relation.
#[derive(PartialEq,Eq,Structural)]
enum Check {
    Number(usize),
    Level(usize),
    Replacement(usize),
    Parameter(i64),
    Position(i64,i64),
}

fn validate(write:bool,thread:bool,function:bool,level:Option<i64>,position:Option<i64>,
            depth:usize,supplied:bool) -> (out:Check)
    requires function ==> level.is_none(),
    ensures ({
        let first=if thread {2usize} else {1usize};
        let n=signed(position.unwrap());
        let l=signed(level.unwrap());
        out==if write && level.is_none() {Check::Number(first)}
            else if position.is_none() {Check::Number((first+1) as usize)}
            else if function {Check::Parameter(n as i64)}
            else if level.is_none() {Check::Number(first)}
            else if l<0 || l>=depth {Check::Level(first)}
            else if write && !supplied {Check::Replacement((first+2) as usize)}
            else {Check::Position(l as i64,n as i64)}
    }),
{
    let first=if thread {2usize} else {1usize};
    let early=if write {
        match level {
            Some(v)=>Some(indices::debug_integer(v)),
            None=>return Check::Number(first),
        }
    } else {None};
    let n=match position {
        Some(v)=>indices::debug_integer(v),
        None=>return Check::Number(first+1),
    };
    if !write && function {return Check::Parameter(n);}
    let l=match early {
        Some(v)=>v,
        None=>match level {
            Some(v)=>indices::debug_integer(v),
            None=>return Check::Number(first),
        }
    };
    if l<0 {return Check::Level(first);}
    if write && !supplied {
        if l as usize>=depth {return Check::Level(first);}
        return Check::Replacement(first+2);
    }
    if l as usize>=depth {return Check::Level(first);}
    Check::Position(l,n)
}
}

verus! {
    fn upvalue_replacement(argc: usize) -> (out: Option<usize>)
        ensures
            out.is_none()==(argc<3),
            out.is_some() ==> 2<=out.unwrap()<argc && out.unwrap()+1==argc,
    {
        // START RUST
        if argc < 3 { None } else { Some(argc - 1) }
        // END RUST
    }

#[derive(PartialEq,Eq,Structural)]
enum Set {
    Missing,
    Number,
    Function,
    Absent,
    Written,
}

// A valid Lua closure projects to its ordered cell addresses. A native
// function with no upvalues projects to an empty list. The replacement
// check precedes integer conversion and function validation.
fn setup(args:&[u64],raw:Option<i64>,slots:Option<&[Slot]>,heap:&mut [u64]) -> (out:Set)
    requires
        slots.is_some() ==> forall |j:int| 0<=j<slots.unwrap().len() ==>
            #[trigger] slots.unwrap()@[j]<old(heap).len(),
    ensures ({
        let n=match raw {Some(index)=>signed(index),None=>0int};
        let cells=match slots {Some(s)=>s@,None=>Seq::<Slot>::empty()};
        &&& out==if args.len()<3 {Set::Missing}
             else if raw.is_none() {Set::Number}
             else if slots.is_none() {Set::Function}
             else if n<1 || n>cells.len() {Set::Absent}
             else {Set::Written}
        &&& final(heap)@==if out==Set::Written {
                old(heap)@.update(cells[n-1] as int,args@.last())
            } else {old(heap)@}
    }),
{
    let Some(i)=upvalue_replacement(args.len()) else {return Set::Missing;};
    let Some(index)=raw else {return Set::Number;};
    let n=indices::debug_integer(index);
    assert(n==signed(index));
    let Some(cells)=slots else {return Set::Function;};
    if n<1 || n as usize>cells.len() {return Set::Absent;}
    let slot=cells[(n-1) as usize];
    assert(slot<heap.len());
    heap[slot]=args[i];
    Set::Written
}
}

#[path = "fragments/debug_join.rs"]
mod debug_join;
