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

// Read the original optional byte name by the same active rank used
// to create the binding. A missing name still consumes one rank.
fn raw_name(locals:&[Local],pc:u32,index:usize) -> (out:Option<usize>)
    ensures ({
        let names=labels(locals@,pc,locals@.len());
        out==if index<names.len() {names[index as int]} else {None}
    }),
{
    let mut i=0usize;
    let mut rank=0usize;
    let mut found=None;
    while i<locals.len()
        invariant
            rank<=i<=locals.len(),
            rank==labels(locals@,pc,i as nat).len(),
            found==if index<rank {labels(locals@,pc,i as nat)[index as int]} else {None},
        decreases locals.len()-i,
    {
        let ghost prior=labels(locals@,pc,i as nat);
        let name=locals[i];
        if name.start<=pc && pc<name.end {
            if rank==index {
                found=name.name;
            }
            rank+=1;
            assert(labels(locals@,pc,(i+1) as nat)==prior.push(name.name));
        } else {
            assert(labels(locals@,pc,(i+1) as nat)==prior);
        }
        assert(index<prior.len() ==>
            labels(locals@,pc,(i+1) as nat)[index as int]==prior[index as int]);
        i+=1;
    }
    found
}

// luaF_getlocalname never skips ahead past a future declaration.
spec fn begun(src:Seq<Local>,pc:u32,n:int) -> int
    decreases n
{
    if n<=0 {0int}
    else {
        let prior=begun(src,pc,n-1);
        if prior==n-1 && src[n-1].start<=pc {n} else {prior}
    }
}

proof fn future_stops(src:Seq<Local>,pc:u32,k:int,n:int)
    requires 0<=k<n<=src.len(),begun(src,pc,k)==k,src[k].start>pc,
    ensures begun(src,pc,n)==k,
    decreases n-k
{
    if n>k+1 {future_stops(src,pc,k,n-1);}
    assert(begun(src,pc,n-1)==k);
}

spec fn prefix_names(src:Seq<Local>,pc:u32) -> Seq<Option<usize>> {
    let early=src.subrange(0,begun(src,pc,src.len() as int));
    labels(early,pc,early.len())
}

fn active_prefix(locals:&[Local],pc:u32) -> (out:&[Local])
    ensures
        out@==locals@.subrange(0,begun(locals@,pc,locals.len() as int)),
        out.len()<=locals.len(),
        forall |j:int| 0<=j<out.len() ==> (#[trigger] out@[j]).start<=pc,
        out.len()<locals.len() ==> locals@[out.len() as int].start>pc,
{
    let mut n=0usize;
    while n<locals.len() && locals[n].start<=pc
        invariant
            n<=locals.len(),begun(locals@,pc,n as int)==n,
            forall |j:int| 0<=j<n ==> (#[trigger] locals@[j]).start<=pc,
        decreases locals.len()-n,
    {
        assert(begun(locals@,pc,n+1)==n+1);
        n+=1;
    }
    proof {
        if n<locals.len() {
            future_stops(locals@,pc,n as int,locals.len() as int);
        }
    }
    let out=vstd::slice::slice_subrange(locals,0,n);
    assert forall |j:int| 0<=j<out.len() implies (#[trigger] out@[j]).start<=pc by {
        assert(out@[j]==locals@[j]);
    }
    out
}

fn inactive_name(locals:&[Local],index:usize) -> (out:Option<usize>)
    ensures ({
        let names=prefix_names(locals@,0);
        out==if index<names.len() {names[index as int]} else {None}
    }),
{
    raw_name(active_prefix(locals,0),0,index)
}

fn register_name(locals:&[Local],pc:u32,regs:&[Slot],limit:usize,index:usize)
    -> (out:Option<Binding>)
    ensures ({
        let names=prefix_names(locals@,pc);
        let visible=size(names.len(),limit as nat,regs@.len());
        &&& out.is_some()==(index<visible)
        &&& index<visible ==> out==Some((
            if index<names.len() {names[index as int]} else {None},
            regs@[index as int]))
    }),
{
    let active=active_prefix(locals,pc);
    let bindings=materialize(active,pc,regs,limit);
    if index>=bindings.len() {return None;}
    let entry=bindings[index];
    let raw=raw_name(active,pc,index);
    assert(entry.0==raw);
    Some((raw,entry.1))
}

// The transfer starts at one-based base. A vararg name can occupy
// exactly one additional slot past the fixed parameters.
fn entry_parameter(base:usize,count:usize,index:usize,vararg:bool) -> (out:Option<usize>)
    ensures
        out.is_some()==(base>0 && base-1<=index &&
            (index<base-1+count || (vararg && index==base-1+count))),
        out.is_some() ==> out.unwrap()==index+1-base,
{
    let Some(start)=base.checked_sub(1) else {return None;};
    let Some(offset)=index.checked_sub(start) else {return None;};
    if offset>count || (offset==count && !vararg) {return None;}
    Some(offset)
}

// Project the current frame, including its already-filtered vararg view.
// A slot is a cell identity. Its contents may change after the lookup.
fn select(locals:&[Local],pc:u32,regs:&[Slot],limit:usize,extra:&[Slot],raw:i64)
    -> (out:Option<Slot>)
    ensures ({
        let n=signed(raw);
        let names=prefix_names(locals@,pc);
        let visible=size(names.len(),limit as nat,regs@.len());
        out==if 1<=n<=visible {Some(regs@[n-1])}
             else if 1<=-n<=extra.len() {Some(extra@[-n-1])}
             else {None}
    }),
{
    let n=indices::debug_integer(raw);
    assert(n==signed(raw));
    let active=active_prefix(locals,pc);
    let bindings=materialize(active,pc,regs,limit);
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
    let names=prefix_names(frame.entries@,frame.pc);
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

verus! {
    fn hidden_offset(index: usize, live: usize, fixed: u8) -> (out: Option<(bool, usize)>)
        ensures
            out.is_none() == (index < live),
            (live <= index <= live + fixed) ==> out == Some((true, (index-live) as usize)),
            index > live + fixed ==> out == Some((false, (index-live-fixed-1) as usize)),
    {
        // START RUST
        let offset = index.checked_sub(live)?;
        if offset <= fixed as usize {
            Some((true, offset))
        } else {
            Some((false, offset - fixed as usize - 1))
        }
        // END RUST
    }

    // The caller's visible registers end before the callee's old function.
    // Each following position up to the relocated function is addressable.
    fn relocated_slot(index: usize, live: usize, fixed: u8,
                      prefix: &[Slot], extra: &[Slot]) -> (out: Option<Slot>)
        requires prefix.len()==fixed+1,
        ensures
            out.is_some()==(live<=index<live+prefix.len()+extra.len()),
            live<=index<live+prefix.len() ==> out==Some(prefix@[index-live]),
            live+prefix.len()<=index<live+prefix.len()+extra.len() ==>
                out==Some(extra@[index-live-prefix.len()]),
    {
        let Some((original, offset))=hidden_offset(index,live,fixed) else {return None;};
        if original {
            assert(index<=live+fixed);
            assert(offset<prefix.len());
            Some(prefix[offset])
        } else if offset<extra.len() {
            Some(extra[offset])
        } else {None}
    }

    fn relocated_alias(index: usize, live: usize, fixed: u8, prefix: &[Slot], extra: &[Slot],
                       entries: &[Local], pc: u32, regs: &[Slot], limit: usize, raw: i64) -> (out:(Option<Slot>,Option<Slot>))
        requires
            prefix.len()==fixed+1,
            1<=-signed(raw)<=extra.len(),
            index==live+prefix.len()-signed(raw)-1,
        ensures
            out.0==out.1, out.0==Some(extra@[-signed(raw)-1]),
    {
        let parent=relocated_slot(index,live,fixed,prefix,extra);
        let child=select(entries,pc,regs,limit,extra,raw);
        assert(parent==child);
        (parent,child)
    }
}

verus! {
// The next younger frame has repositioned its function. A positive
// caller position after the original fixed parameters denotes the
// very same address as the corresponding negative callee position.
spec fn adjacent_extra(stack:Seq<Frame>,level:i64,raw:i64,callee:i64,negative:i64,fixed:u8)
    -> bool
{
    let depth=signed(level);
    let j=stack.len()-1-depth;
    let parent=stack[j];
    let child=stack[j+1];
    let names=prefix_names(parent.entries@,parent.pc);
    let live=size(names.len(),parent.limit as nat,parent.regs@.len());
    &&& 1<=depth<stack.len()
    &&& signed(callee)==depth-1
    &&& (child.flags & 1)!=0
    &&& 1<=-signed(negative)<=child.extra.len()
    &&& signed(raw)==live+fixed+1-signed(negative)
}

fn caller_alias(active:&[Frame],saved:&[Frame],same:bool,level:i64,raw:i64,
                callee:i64,negative:i64,fixed:u8,prefix:&[Slot]) -> (slot:Slot)
    requires
        prefix.len()==fixed+1,
        adjacent_extra(if same {active@} else {saved@},level,raw,callee,negative,fixed),
    ensures
        address(active@,saved@,same,level,raw)==Some(None),
        address(active@,saved@,same,callee,negative)==Some(Some(slot)),
{
    let stack=if same {active} else {saved};
    let depth=indices::debug_integer(level);
    let n=indices::debug_integer(raw);
    assert(depth==signed(level) && n==signed(raw));
    assert(1<=depth<stack.len());
    let j=stack.len()-1-depth as usize;
    let parent=&stack[j];
    let child=&stack[j+1];
    let names=active_prefix(&parent.entries,parent.pc);
    let bindings=materialize(names,parent.pc,&parent.regs,parent.limit);
    assert(bindings.len()==size(prefix_names(parent.entries@,parent.pc).len(),
                                parent.limit as nat,parent.regs@.len()));
    assert(bindings.len()<n);
    let ordinary=resolve(active,saved,same,level,raw);
    assert(ordinary==Some(None));
    let index=(n-1) as usize;
    let (caller,inner)=relocated_alias(index,bindings.len(),fixed,prefix,&child.extra,
                                    &child.entries,child.pc,&child.regs,child.limit,negative);
    assert(stack.len()-1-signed(callee)==j+1);
    let direct=resolve(active,saved,same,callee,negative);
    assert(direct==Some(inner));
    caller.unwrap()
}

// Mutate through the caller and observe via the callee. Reversing the
// write uses replace above with the same address. Aliases elsewhere in
// the heap are allowed.
fn write_caller_extra(active:&[Frame],saved:&[Frame],same:bool,level:i64,raw:i64,
                      callee:i64,negative:i64,fixed:u8,prefix:&[Slot],heap:&mut [u64],value:u64)
    -> (slot:Slot)
    requires
        prefix.len()==fixed+1,
        adjacent_extra(if same {active@} else {saved@},level,raw,callee,negative,fixed),
        forall |i:usize| address(active@,saved@,same,callee,negative)==Some(Some(i))
            ==> i<old(heap).len(),
    ensures
        address(active@,saved@,same,callee,negative)==Some(Some(slot)),
        slot<final(heap).len(), final(heap).len()==old(heap).len(),
        final(heap)@[slot as int]==value,
        forall |i:int| 0<=i<final(heap).len() && i!=slot ==>
            #[trigger] final(heap)@[i]==old(heap)@[i],
{
    let slot=caller_alias(active,saved,same,level,raw,callee,negative,fixed,prefix);
    assert(slot<heap.len());
    heap[slot]=value;
    slot
}
}

verus! {
// Nested source calls temporarily move the outer target, receiver and
// previously evaluated arguments into one editable stack. Project only
// the requested depth and keep the physical order across nested calls.
spec fn staged(rows:Seq<(usize,Slot)>,depth:usize,n:int) -> Seq<Slot>
    decreases n
{
    if n<=0 {Seq::empty()} else {
        let before=staged(rows,depth,n-1);
        if rows[n-1].0==depth {before.push(rows[n-1].1)} else {before}
    }
}

fn argument_position(rows:&[(usize,Slot)],depth:usize,live:usize,index:usize)
    -> (out:(usize,Option<Slot>))
    requires live<=index,live+rows.len()<=usize::MAX,
    ensures ({
        let visible=staged(rows@,depth,rows.len() as int);
        &&& out.0==live+visible.len()
        &&& out.1==if index<out.0 {Some(visible[index-live])} else {None}
    }),
{
    let mut end=live;
    let mut slot=None;
    let mut i=0usize;
    while i<rows.len()
        invariant
            i<=rows.len(),live<=index,live+rows.len()<=usize::MAX,
            live<=end<=live+i,end==live+staged(rows@,depth,i as int).len(),
            slot==if index<end {Some(staged(rows@,depth,i as int)[index-live])} else {None},
        decreases rows.len()-i
    {
        let ghost before=staged(rows@,depth,i as int);
        let (owner,address)=rows[i];
        if owner==depth {
            assert(staged(rows@,depth,i+1)==before.push(address));
            if index==end {
                assert(index-live==before.len());
                slot=Some(address);
            } else if index<end {
                assert(staged(rows@,depth,i+1)[index-live]==before[index-live]);
            }
            end+=1;
        } else {
            assert(staged(rows@,depth,i+1)==before);
        }
        i+=1;
    }
    (end,slot)
}

// A live outer expression shifts the start of a hidden argument row.
// The two regions never overlap and both precede the relocated function.
fn source_temporary(rows:&[(usize,Slot)],depth:usize,live:usize,index:usize,
                    fixed:u8,prefix:&[Slot],extra:&[Slot]) -> (out:Option<Slot>)
    requires live<=index,live+rows.len()<=usize::MAX,prefix.len()==fixed+1,
    ensures ({
        let visible=staged(rows@,depth,rows.len() as int);
        let end=live+visible.len();
        out==if index<end {Some(visible[index-live])}
            else if index<end+prefix.len() {Some(prefix@[index-end])}
            else if index<end+prefix.len()+extra.len() {Some(extra@[index-end-prefix.len()])}
            else {None}
    }),
{
    let (end,outer)=argument_position(rows,depth,live,index);
    if outer.is_some() {outer}
    else {relocated_slot(index,end,fixed,prefix,extra)}
}
}

verus! {
// Appending an outer expression's target, optional receiver and
// preceding arguments preserves their order even when a deeper
// expression already owns cells at this or another depth.
spec fn publish_operands(rows:Seq<(usize,Slot)>,owner:usize,cells:Seq<Slot>,n:int)
    -> Seq<(usize,Slot)>
    decreases n
{
    if n<=0 {rows} else {
        publish_operands(rows,owner,cells,n-1).push((owner,cells[n-1]))
    }
}

proof fn operand_order(rows:Seq<(usize,Slot)>,owner:usize,cells:Seq<Slot>,n:int,depth:usize)
    requires 0<=n<=cells.len(),
    ensures ({
        let after=publish_operands(rows,owner,cells,n);
        let before=staged(rows,depth,rows.len() as int);
        &&& after.len()==rows.len()+n
        &&& after.take(rows.len() as int)==rows
        &&& staged(after,depth,after.len() as int)==
            if owner==depth {before+cells.take(n)} else {before}
    }),
    decreases n
{
    let after=publish_operands(rows,owner,cells,n);
    let before=staged(rows,depth,rows.len() as int);
    if n==0 {
        assert(after.take(rows.len() as int) =~= rows);
        assert(before+cells.take(0) =~= before);
    } else {
        operand_order(rows,owner,cells,n-1,depth);
        let prior=publish_operands(rows,owner,cells,n-1);
        assert(after==prior.push((owner,cells[n-1])));
        assert(after.take(rows.len() as int) =~= prior.take(rows.len() as int));
        let view=staged(prior,depth,prior.len() as int);
        assert(staged(after,depth,after.len()-1)==view) by {
            staged_prefix(prior,depth,(owner,cells[n-1]),prior.len() as int);
        }
        if owner==depth {
            assert(staged(after,depth,after.len() as int)==view.push(cells[n-1]));
            assert(view.push(cells[n-1]) =~= before+cells.take(n));
        }
    }
}

proof fn staged_prefix(rows:Seq<(usize,Slot)>,depth:usize,last:(usize,Slot),n:int)
    requires 0<=n<=rows.len(),
    ensures staged(rows.push(last),depth,n)==staged(rows,depth,n),
    decreases n
{
    if n>0 {
        staged_prefix(rows,depth,last,n-1);
        assert(rows.push(last)[n-1]==rows[n-1]);
    }
}
}

verus! {
// The target and earlier arguments of an outer source call and the
// evaluated prefix of its CONCAT argument occupy consecutive slots at
// the same depth. Draining the second suffix preserves the first one.
proof fn nested_operand_order(rows:Seq<(usize,Slot)>,d:usize,
                              args:Seq<Slot>,left:Seq<Slot>,i:int)
    ensures ({
        let outer=publish_operands(rows,d,args,args.len() as int);
        let nested=publish_operands(outer,d,left,left.len() as int);
        let prior=staged(rows,d,rows.len() as int);
        let view=staged(nested,d,nested.len() as int);
        &&& nested.take(outer.len() as int)==outer
        &&& outer.take(rows.len() as int)==rows
        &&& view==prior+args+left
        &&& 0<=i<args.len() ==> view[prior.len()+i]==args[i]
        &&& 0<=i<left.len() ==> view[prior.len()+args.len()+i]==left[i]
    }),
{
    let outer=publish_operands(rows,d,args,args.len() as int);
    operand_order(rows,d,args,args.len() as int,d);
    operand_order(outer,d,left,left.len() as int,d);
    assert(args.take(args.len() as int) =~= args);
    assert(left.take(left.len() as int) =~= left);
}

// A computed key can itself run a nested call. Its saved table follows
// the pending constructor registers, after the enclosing arguments.
proof fn indexed_call_order(rows:Seq<(usize,Slot)>,d:usize,
                            args:Seq<Slot>,fields:Seq<Slot>,table:Slot,i:int)
    ensures ({
        let outer=publish_operands(rows,d,args,args.len() as int);
        let pending=publish_operands(outer,d,fields,fields.len() as int);
        let nested=publish_operands(pending,d,seq![table],1);
        let prior=staged(rows,d,rows.len() as int);
        let view=staged(nested,d,nested.len() as int);
        &&& view==prior+args+fields+seq![table]
        &&& view[prior.len() as int+args.len()+fields.len()]==table
        &&& 0<=i<args.len() ==> view[prior.len()+i]==args[i]
        &&& 0<=i<fields.len() ==> view[prior.len()+args.len()+i]==fields[i]
        &&& nested.take(pending.len() as int)==pending
        &&& pending.take(outer.len() as int)==outer
        &&& outer.take(rows.len() as int)==rows
    }),
{
    nested_operand_order(rows,d,args,fields,i);
    let outer=publish_operands(rows,d,args,args.len() as int);
    let pending=publish_operands(outer,d,fields,fields.len() as int);
    operand_order(pending,d,seq![table],1,d);
    assert(seq![table].take(1) =~= seq![table]);
}
}

verus! {
// Once the ordinary binding row has missed, live expressions precede
// any unused scratch cells. Only the hook's own frame has the latter.
fn line_position(rows:&[(usize,Slot)],stack:usize,level:usize,owner:usize,
                 live:usize,index:usize,suffix:&[Slot]) -> (out:Option<Slot>)
    requires level<stack,live<=index,live+rows.len()<=usize::MAX,
    ensures ({
        let inputs=staged(rows@,(stack-level) as usize,rows.len() as int);
        let end=live+inputs.len();
        out==if index<end {Some(inputs[index-live])}
            else if owner+level==stack && index<end+suffix.len() {Some(suffix@[index-end])}
            else {None}
    }),
{
    let (end,operand)=argument_position(rows,stack-level,live,index);
    if operand.is_some() {return operand;}
    if stack.checked_sub(level)==Some(owner) {
        let gap=index-end;
        if gap<suffix.len() {return Some(suffix[gap]);}
    }
    None
}
}

verus! {
// Project the contents of saved bindings, before the handler can edit
// them. Each matching entry becomes its own mutable temporary.
fn preserve_operands(saved:&mut Vec<Slot>,captured:&mut bool,
                     rows:&[(usize,Slot)],depth:usize)
    requires old(saved).len()+rows.len()<=usize::MAX,
    ensures
        *final(captured),
        final(saved)@==if *old(captured) {old(saved)@}
            else {old(saved)@+staged(rows@,depth,rows.len() as int)},
        final(saved).len()<=old(saved).len()+rows.len(),
{
    if *captured {return;}
    *captured=true;
    let ghost before=saved@;
    assert(before+staged(rows@,depth,0) =~= before);
    let mut i=0usize;
    while i<rows.len()
        invariant
            i<=rows.len(),before.len()+rows.len()<=usize::MAX,
            saved.len()<=before.len()+i,
            saved@==before+staged(rows@,depth,i as int),
        decreases rows.len()-i
    {
        let (owner,value)=rows[i];
        if owner==depth {
            saved.push(value);
            assert(staged(rows@,depth,i+1)==staged(rows@,depth,i as int).push(value));
            assert(saved@ =~= before+staged(rows@,depth,i+1));
        } else {
            assert(staged(rows@,depth,i+1)==staged(rows@,depth,i as int));
        }
        i+=1;
    }
}

fn nested_failure(mut bindings:Vec<Slot>,first:&[(usize,Slot)],later:&[(usize,Slot)],depth:usize)
    -> (out:Vec<Slot>)
    requires bindings.len()+first.len()+later.len()<=usize::MAX,
    ensures out@==bindings@+staged(first@,depth,first.len() as int),
{
    let mut captured=false;
    preserve_operands(&mut bindings,&mut captured,first,depth);
    preserve_operands(&mut bindings,&mut captured,later,depth);
    bindings
}
}

verus! {
// Collapse parentheses and unary wrappers. Edges select either side
// of a binary or indexed expression, chain steps, CONCAT operands and
// constructor keys and values. A nested function body contributes no
// edge: creating the closure does not execute its body.
spec fn call_scan(edges:vstd::set::Set<(int,int)>,calls:vstd::set::Set<int>,node:int,depth:int) -> bool
    decreases depth
{
    depth<=0 || calls.contains(node) || (exists|child:int|
        #[trigger] edges.contains((node,child)) && call_scan(edges,calls,child,depth-1))
}

// An arbitrary path to an explicit call cannot be missed, even when
// the remaining path is longer than the lookahead budget.
proof fn explicit_call_visible(edges:vstd::set::Set<(int,int)>,calls:vstd::set::Set<int>,path:Seq<int>,i:int,depth:int)
    requires
        0<=i<path.len(),0<=depth,
        calls.contains(path.last()),
        forall|j:int| 0<=j<path.len()-1 ==> #[trigger] edges.contains((path[j],path[j+1])),
    ensures call_scan(edges,calls,path[i],depth),
    decreases depth,
{
    if depth>0 {
        if i==path.len()-1 {
            assert(path.last()==path[i]);
        } else {
            assert(edges.contains((path[i],path[i+1])));
            explicit_call_visible(edges,calls,path,i+1,depth-1);
            assert(exists|child:int| #[trigger] edges.contains((path[i],child))
                && call_scan(edges,calls,child,depth-1));
        }
    }
}
}

verus! {
// A CONCAT callback sees the whole pending run. Its argument copies
// are already separate, so only edits below the reduced pair survive.
// A second callback sees the retained prefix followed by the result.
proof fn callback_reduction(outer:Seq<Slot>,parts:Seq<Slot>,i:int,edit:Slot,result:Slot)
    requires parts.len()>=2,0<=i<outer.len()+parts.len(),
    ensures ({
        let before=outer+parts;
        let changed=before.update(i,edit);
        let next=changed.take(before.len()-2).push(result);
        &&& next.len()+1==before.len()
        &&& next.last()==result
        &&& i<before.len()-2 ==> next[i]==edit
        &&& before.len()-2<=i ==> next==before.take(before.len()-2).push(result)
        &&& i<outer.len() ==> next.take(outer.len() as int)==outer.update(i,edit)
        &&& i>=outer.len() ==> next.take(outer.len() as int)==outer
    }),
{
    let before=outer+parts;
    let changed=before.update(i,edit);
    let kept=changed.take(before.len()-2);
    let next=kept.push(result);
    if before.len()-2<=i {
        assert(kept =~= before.take(before.len()-2));
    }
    if i<outer.len() {
        assert(next.take(outer.len() as int) =~= outer.update(i,edit));
    } else {
        assert(next.take(outer.len() as int) =~= outer);
    }
}
}
