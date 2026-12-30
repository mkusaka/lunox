//! Selecting an entire suffix out of the borrowed tail of an argument list.
use vstd::prelude::*;

#[path = "open_results.rs"]
mod open_results;
use open_results::{Slot,expanded,visible};

verus! {
// Both GETVARG paths receive an already-normalized key.
    fn extra_index(key: i64, len: usize) -> (out: Option<usize>)
        ensures
            out.is_some() <==> 1 <= key <= len,
            out.is_some() ==> out.unwrap() < len && out.unwrap() + 1 == key,
    {
        // START RUST
        let offset = usize::try_from(key).ok()?.checked_sub(1)?;
        (offset < len).then_some(offset)
        // END RUST
    }

    fn extra_count_key(key: &[u8]) -> (out: bool)
        ensures out == (key@.len() == 1 && key@[0] == 110),
    {
        // START RUST
        key.len() == 1 && key[0] == b'n'
        // END RUST
    }

fn read_extra<T:Copy>(values:&[T],key:i64) -> (out:Option<T>)
    ensures out == if 1 <= key <= values@.len() {Some(values@[key-1])} else {None},
{
    let offset = extra_index(key, values.len())?;
    Some(values[offset])
}

// Lua 5.5 getnumargs validates the raw integer independently of wanted.
    fn vararg_count(n: i64, wanted: Option<usize>) -> (out: Option<usize>)
        ensures
            out.is_some() <==> 0 <= n <= 1073741823,
            out.is_some() ==> out.unwrap() <= n,
            out.is_some() ==> out.unwrap() == match wanted {
                Some(limit) if limit < n => limit as int,
                _ => n as int,
            },
    {
        // START RUST
        let count = usize::try_from(n).ok()?;
        if count > i32::MAX as usize / 2 {
            return None;
        }
        match wanted {
            Some(limit) if limit < count => Some(limit),
            _ => Some(count),
        }
        // END RUST
    }

    fn vararg_width(total: usize, prefix: usize) -> (out: usize)
        ensures
            out == if prefix < total {total-prefix} else {0},
            out > 0 ==> prefix+out == total,
            out == 0 <==> total <= prefix,
    {
        // START RUST
        total.saturating_sub(prefix)
        // END RUST
    }

    fn vararg_space(used: usize, count: usize) -> (fits: bool)
        ensures
            fits <==> used + count <= 1000000,
            !fits ==> used + count > 1000000,
    {
        // START RUST
        used <= 1_000_000 && count <= 1_000_000 - used
        // END RUST
    }

// Every raw integer probe is representable and within the declared count.
proof fn vararg_index(n:i64, count:usize, i:usize)
    requires count <= n <= 1073741823, i < count,
    ensures 1 <= i+1 <= n, i+1 <= i64::MAX,
{
}

spec fn requested(index:i64,len:nat) -> int {
    if index < 0 { -index }
    else if index > len { 0 }
    else { len+1-index }
}

    fn select_offset(index: i64, len: usize, available: usize) -> (out: Option<usize>)
        requires available <= len,
        ensures
            out.is_some() <==> index != 0 && requested(index,len as nat) <= available,
            out.is_some() ==> out.unwrap() + requested(index,len as nat) == available,
    {
        // START RUST
        let count = match index {
            ..=-1 => usize::try_from(index.abs_diff(0)).ok()?,
            0 => return None,
            1.. => len.saturating_sub(usize::try_from(index - 1).unwrap_or(usize::MAX)),
        };
        available.checked_sub(count)
        // END RUST
    }

// A full call includes the selector itself. The prefix survives the
// split and is visible below the results through a native return hook.
    fn selector_prefix(index: i64, argc: usize) -> (out: Option<usize>)
        ensures
            out.is_some() <==> argc > 0 && index != 0 && index > -(argc as int),
            out.is_some() ==> 1 <= out.unwrap() <= argc,
            out.is_some() ==> out.unwrap() + requested(index, (argc-1) as nat) == argc,
            out.is_some() ==> out.unwrap() == if index < 0 {argc+index}
                else if index < argc {index as int} else {argc as int},
    {
        // START RUST
        let len = argc.checked_sub(1)?;
        let start = select_offset(index, len, len)?;
        Some(start + 1)
        // END RUST
    }

// Relate the actual machine offset to the values exposed by the
// complete argument list, including an empty selection beyond the end.
fn select<T>(index:i64, all:&Vec<T>, tail:&Vec<T>) -> (out:Option<usize>)
    requires
        tail.len() <= all.len(),
        tail@ == all@.skip(all.len()-tail.len()),
    ensures
        out.is_some() <==> index != 0 && requested(index,all@.len()) <= tail.len(),
        out.is_some() ==> out.unwrap() <= tail.len()
            && tail@.skip(out.unwrap() as int) == all@.skip(all.len()-requested(index,all@.len())),
{
    let offset = select_offset(index,all.len(),tail.len())?;
    assert(tail@.skip(offset as int) =~= all@.skip(all.len()-requested(index,all@.len())));
    Some(offset)
}
}

verus! {
// For a compressed spill (prefix == 0), resize appends nil slots,
// then rotate_right(holes) puts them before the stored tail.
proof fn expand_layout(tail:Seq<Slot>,holes:nat)
    ensures ({
        let padded=tail+Seq::new(holes,|i:int| None::<u64>);
        let split=tail.len() as int;
        padded.skip(split)+padded.take(split)==expanded(holes,tail)
    }),
{
    let nils=Seq::new(holes,|i:int| None::<u64>);
    let padded=tail+nils;
    assert(padded.take(tail.len() as int) =~= tail);
    assert(padded.skip(tail.len() as int) =~= nils);
    assert(padded.skip(tail.len() as int)+padded.take(tail.len() as int)
        =~= expanded(holes,tail));
}

// Eligible native integer call. The bool records whether the first
// offset failed and the spill had to be materialized for a second try.
fn select_spill(index:i64,len:usize,used:usize,holes:usize,tail:&Vec<Slot>,
                Ghost(all):Ghost<Seq<Slot>>) -> (out:(bool,Option<usize>))
    requires
        used<=len==all.len(), used<=holes+tail.len(),
        expanded(holes as nat,tail@).take(used as int)==all.skip(len-used),
    ensures
        out.1.is_some()==(index!=0 && requested(index,len as nat)<=used),
        ({
            let keep=if used>holes {used-holes} else {0int};
            let count=requested(index,len as nat);
            let view=if out.0 {expanded(holes as nat,tail@).take(used as int)}
                     else {tail@.take(keep)};
            &&& out.0==(holes>0 && (index==0 || count>keep))
            &&& out.1.is_some() ==> out.1.unwrap()+count==view.len()
            &&& out.1.is_some() ==> view.skip(out.1.unwrap() as int)==all.skip(len-count)
        }),
{
    let (hidden,keep)=visible(used,holes,tail);
    let ghost count=requested(index,len as nat);
    let ghost full=expanded(holes as nat,tail@).take(used as int);
    let ghost short=tail@.take(keep as int);
    assert(short==full.skip(hidden as int));
    assert(short =~= all.skip(len-keep));
    let first=select_offset(index,len,keep);
    if first.is_some() || holes==0 {
        proof {
            if first.is_some() {
                assert(short.skip(first.unwrap() as int) =~= all.skip(len-count));
            }
        }
        return (false,first);
    }
    proof { expand_layout(tail@,holes as nat); }
    let second=select_offset(index,len,used);
    proof {
        if second.is_some() {
            assert(full.skip(second.unwrap() as int) =~= all.skip(len-count));
        }
    }
    (true,second)
}
}

verus! {
struct Spill {
    buffer:Seq<Slot>,
    prefix:nat,
    holes:nat,
}

spec fn layout(s:Spill) -> bool {
    &&& s.prefix<=s.buffer.len()
    &&& s.holes>0 ==> s.prefix==0
}

spec fn payload(s:Spill) -> Seq<Slot> {
    expanded(s.holes,s.buffer.skip(s.prefix as int))
}

spec fn materialized(s:Spill) -> Seq<Slot> {
    if s.holes==0 {s.buffer} else {
        let padded=s.buffer+Seq::new(s.holes,|i:int| None::<u64>);
        padded.skip(s.buffer.len() as int)+padded.take(s.buffer.len() as int)
    }
}

proof fn materialization(s:Spill)
    requires layout(s),
    ensures
        materialized(s).skip(s.prefix as int)==payload(s),
        materialized(s).take(s.prefix as int)==s.buffer.take(s.prefix as int),
        materialized(s).len()==s.prefix+payload(s).len(),
{
    if s.holes>0 {
        expand_layout(s.buffer,s.holes);
        assert(s.buffer.skip(0) =~= s.buffer);
        assert(materialized(s) =~= expanded(s.holes,s.buffer));
    }
    assert(materialized(s).skip(s.prefix as int) =~= payload(s));
    assert(materialized(s).take(s.prefix as int) =~= s.buffer.take(s.prefix as int));
}

spec fn overwrite(s:Spill,values:Seq<Slot>,holes:nat) -> Spill {
    if payload(s).len()>values.len() {
        let full=materialized(s);
        Spill{
            buffer:full.take(s.prefix as int)+values+full.skip((s.prefix+values.len()) as int),
            prefix:s.prefix, holes:0,
        }
    } else {
        Spill{buffer:values.skip(holes as int),prefix:0,holes}
    }
}

// A shorter open result write must preserve slots beyond its new top
// until the call truncates the spill. Longer writes may compress nils.
proof fn write_snapshot(s:Spill,values:Seq<Slot>,holes:nat)
    requires layout(s), holes<=values.len(),
        forall |i:int| 0<=i<holes ==> #[trigger] values[i]==None,
    ensures ({
        let next=overwrite(s,values,holes);
        &&& layout(next)
        &&& payload(next).take(values.len() as int)==values
        &&& payload(next).skip(values.len() as int)==
            if values.len()<payload(s).len() {payload(s).skip(values.len() as int)}
            else {Seq::<Slot>::empty()}
        &&& payload(next).len()==if values.len()<payload(s).len()
            {payload(s).len()} else {values.len()}
    }),
{
    let next=overwrite(s,values,holes);
    let n=values.len() as int;
    if payload(s).len()>n {
        materialization(s);
        let full=materialized(s);
        assert(full.skip(s.prefix+n) =~= payload(s).skip(n));
        assert(payload(next) =~= values+payload(s).skip(n));
        assert(payload(next).skip(n) =~= payload(s).skip(n));
    } else {
        open_results::compact(values,holes);
        assert(next.buffer.skip(0) =~= next.buffer);
        assert(payload(next)==values);
        assert(payload(next).skip(n) =~= Seq::<Slot>::empty());
    }
    assert(payload(next).take(n) =~= values);
}
}

verus! {
// A scalar open result crosses the fixed register boundary. Split off
// the part stored in registers, overwrite only the active spill prefix
// and read from any earlier consumer base up to the new top. This also
// covers an all-nil suffix and a shorter write into a reused allocation.
proof fn receive_prefix(regs:Seq<Slot>,s:Spill,values:Seq<Slot>,
                        begin:nat,start:nat,holes:nat)
    requires
        layout(s), begin<=start<=regs.len(), start+values.len()>regs.len(),
        holes<=start+values.len()-regs.len(),
        forall |j:int| 0<=j<holes ==> #[trigger] values[regs.len()-start+j]==None,
    ensures ({
        let fixed=regs.len()-start;
        let newregs=regs.take(start as int)+values.take(fixed);
        let next=overwrite(s,values.skip(fixed),holes);
        let top=start+values.len();
        let view=newregs+payload(next);
        &&& layout(next)
        &&& newregs.len()==regs.len()
        &&& top<=view.len()
        &&& view.take(start as int)==regs.take(start as int)
        &&& view.subrange(begin as int,top as int)==regs.subrange(begin as int,start as int)+values
        &&& view.skip(top as int)==if top<regs.len()+payload(s).len() {
            payload(s).skip(top-regs.len())
        } else { Seq::<Slot>::empty() }
    }),
{
    let fixed=regs.len()-start;
    let tail=values.skip(fixed);
    assert forall |j:int| 0<=j<holes implies #[trigger] tail[j]==None by {
        assert(values[regs.len()-start+j]==None);
    }
    write_snapshot(s,tail,holes);
    let next=overwrite(s,tail,holes);
    let newregs=regs.take(start as int)+values.take(fixed);
    let top=start+values.len();
    let view=newregs+payload(next);
    assert(view.take(start as int) =~= regs.take(start as int));
    assert(view.take(top as int) =~= newregs+payload(next).take(tail.len() as int));
    assert(view.take(top as int) =~= regs.take(start as int)+values);
    assert(view.subrange(begin as int,top as int) =~= view.take(top as int).skip(begin as int));
    assert(view.subrange(begin as int,top as int) =~= regs.subrange(begin as int,start as int)+values);
    assert(view.skip(top as int) =~= payload(next).skip(tail.len() as int));
}
}

verus! {
spec fn clipped(s:Spill,used:nat) -> Spill {
    let holes=if used<s.holes {used} else {s.holes};
    let keep=used-holes;
    let n=if keep<s.buffer.len()-s.prefix {s.prefix+keep} else {s.buffer.len() as int};
    Spill{prefix:s.prefix,holes,buffer:s.buffer.take(n)}
}

// Reconstruct the slots visible when a callback enables a debug hook.
// An earlier high-water mark restores the address space, not the values.
spec fn inspect(s:Spill,extent:nat) -> Seq<Slot> {
    let stored=Seq::new(s.holes,|i:int| None::<u64>)+s.buffer.skip(s.prefix as int);
    stored+Seq::new((extent-stored.len()) as nat,|i:int| None::<u64>)
}

proof fn truncate_visible(s:Spill,used:nat,extent:nat)
    requires layout(s), payload(s).len()<=extent,
    ensures ({
        let next=clipped(s,used);
        let end=if used<payload(s).len() {used} else {payload(s).len()};
        &&& layout(next)
        &&& payload(next)==payload(s).take(end as int)
        &&& inspect(next,extent).len()==extent
        &&& forall |i:int| 0<=i<extent ==> #[trigger] inspect(next,extent)[i]
            == if i<end {payload(s)[i]} else {None}
    }),
{
    let next=clipped(s,used);
    let end=if used<payload(s).len() {used} else {payload(s).len()};
    assert(payload(next).len()==end);
    assert forall |i:int| 0<=i<end implies #[trigger] payload(next)[i]==payload(s)[i] by {
        if i>=next.holes {
            assert(next.buffer[s.prefix+i-next.holes]==s.buffer[s.prefix+i-next.holes]);
        }
    }
    assert(payload(next) =~= payload(s).take(end as int));
    assert forall |i:int| 0<=i<extent implies #[trigger] inspect(next,extent)[i]
            == if i<end {payload(s)[i]} else {None} by {
        if i<end {assert(payload(next)[i]==payload(s)[i]);}
    }
}
}

verus! {
// Compose the producer, open CALL and the hook-visible caller view.
// The old high-water mark may exceed both old and new logical lengths.
proof fn call_after_write(regs:Seq<Slot>,s:Spill,values:Seq<Slot>,extent:nat,
                          begin:nat,start:nat,holes:nat)
    requires
        layout(s), payload(s).len()<=extent,
        begin<=start<=regs.len(), start+values.len()>regs.len(),
        holes<=start+values.len()-regs.len(),
        forall |j:int| 0<=j<holes ==> #[trigger] values[regs.len()-start+j]==None,
    ensures ({
        let fixed=regs.len()-start;
        let newregs=regs.take(start as int)+values.take(fixed);
        let tail=values.skip(fixed);
        let next=overwrite(s,tail,holes);
        let used=tail.len();
        let high=if used>extent {used} else {extent};
        let argv=(newregs+payload(next)).subrange(begin as int,(start+values.len()) as int);
        let frame=newregs+inspect(clipped(next,used),high);
        &&& argv==regs.subrange(begin as int,start as int)+values
        &&& frame==regs.take(begin as int)+argv+Seq::new((high-used) as nat,|i:int| None::<u64>)
    }),
{
    receive_prefix(regs,s,values,begin,start,holes);
    let fixed=regs.len()-start;
    let tail=values.skip(fixed);
    let next=overwrite(s,tail,holes);
    let used=tail.len();
    let high=if used>extent {used} else {extent};
    assert forall |j:int| 0<=j<holes implies #[trigger] tail[j]==None by {
        assert(values[regs.len()-start+j]==None);
    }
    write_snapshot(s,tail,holes);
    truncate_visible(next,used,high);
    let visible=inspect(clipped(next,used),high);
    let nils=Seq::new((high-used) as nat,|i:int| None::<u64>);
    assert(visible =~= tail+nils);
    let newregs=regs.take(start as int)+values.take(fixed);
    assert(newregs+tail =~= regs.take(begin as int)+(regs.subrange(begin as int,start as int)+values));
    assert(newregs+visible =~= (newregs+tail)+nils);
}
}
