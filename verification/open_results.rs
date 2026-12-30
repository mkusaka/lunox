//! Reusing an owned result allocation across the register boundary.
//! None is nil. A Some payload stands for any Lua value by identity.
//! This unit assumes materialized, disjoint register slots and that
//! the scalar eligibility and capacity checks have succeeded.
use vstd::prelude::*;

verus! {
pub open spec fn eligible(start:usize,count:usize,registers:usize,old_len:usize) -> bool {
    start<=registers && start+count>registers && start+count>=registers+old_len
}

    fn adopt_prefix(start: usize, count: usize, registers: usize, old: usize) -> (out: Option<usize>)
        ensures
            out.is_some()==eligible(start,count,registers,old),
            out.is_some() ==> start+out.unwrap()==registers
                && out.unwrap()<count && count-out.unwrap()>=old,
    {
        // START RUST
        let fixed = registers.checked_sub(start)?;
        let tail = count.checked_sub(fixed)?;
        (tail != 0 && tail >= old).then_some(fixed)
        // END RUST
    }

    fn return_len(range: (usize, usize), registers: usize, spill: (usize, usize)) -> (out: Option<usize>)
        ensures
            out.is_some()==(range.0+spill.0==registers && registers<range.1<=registers+spill.1),
            out.is_some() ==> range.0+out.unwrap()==range.1
                && spill.0<out.unwrap()<=spill.0+spill.1,
    {
        // START RUST
        let (begin, end) = range;
        let (prefix, tail) = spill;
        let aligned = registers.checked_sub(begin) == Some(prefix);
        if aligned && end > registers && end - registers <= tail {
            Some(end - begin)
        } else {
            None
        }
        // END RUST
    }

pub type Slot = Option<u64>;

// The incoming allocation overwrites all old active spill slots. The
// register prefix of that allocation holds nil so it retains no roots.
fn store(regs:&mut Vec<Slot>,start:usize,buf:&mut Vec<Slot>,previous:usize) -> (fixed:usize)
    requires eligible(start,old(buf).len(),old(regs).len(),previous),
    ensures
        start+fixed==old(regs).len(), fixed<old(buf).len(),
        fixed+previous<=old(buf).len(),
        final(regs)@==old(regs)@.take(start as int)+old(buf)@.take(fixed as int),
        final(buf).len()==old(buf).len(),
        forall |j:int| 0<=j<old(buf).len() ==> #[trigger] final(buf)@[j]
            == if j<fixed { None } else { old(buf)@[j] },
        final(buf)@.skip(fixed as int)==old(buf)@.skip(fixed as int),
{
    let fixed=adopt_prefix(start,buf.len(),regs.len(),previous).unwrap();
    let mut i=0usize;
    while i<fixed
        invariant
            start+fixed==regs.len(), i<=fixed<buf.len(),
            regs.len()==old(regs).len(), buf.len()==old(buf).len(),
            forall |j:int| 0<=j<buf.len() ==> #[trigger] buf@[j]
                ==if j<i { None } else { old(buf)@[j] },
            forall |j:int| 0<=j<regs.len() ==> #[trigger] regs@[j]
                ==if start<=j<start+i { old(buf)@[j-start] } else { old(regs)@[j] },
        decreases fixed-i,
    {
        let value=buf[i];
        buf.set(i,None);
        regs.set(start+i,value);
        i+=1;
    }
    assert(regs@ =~= old(regs)@.take(start as int)+old(buf)@.take(fixed as int));
    assert(buf@.skip(fixed as int) =~= old(buf)@.skip(fixed as int));
    fixed
}

// Model the truncate and prefix restoration in transfer_range. The live
// register values may have changed since store, including by alias.
fn recover(regs:&Vec<Slot>,begin:usize,end:usize,buf:&mut Vec<Slot>,prefix:usize)
    requires
        begin+prefix==regs.len(), prefix<old(buf).len(),
        regs.len()<end<=begin+old(buf).len(),
    ensures
        final(buf)@==regs@.skip(begin as int)+old(buf)@.subrange(prefix as int,end-begin),
{
    let tail=buf.len()-prefix;
    let len=return_len((begin,end),regs.len(),(prefix,tail)).unwrap();
    while buf.len()>len
        invariant
            len<=buf.len()<=old(buf).len(),
            forall |j:int| 0<=j<buf.len() ==> #[trigger] buf@[j]==old(buf)@[j],
        decreases buf.len()-len,
    {
        buf.pop();
    }
    let mut i=0usize;
    while i<prefix
        invariant
            begin+prefix==regs.len(), i<=prefix<len,
            buf.len()==len, len<=old(buf).len(),
            forall |j:int| 0<=j<len ==> #[trigger] buf@[j]
                ==if j<i { regs@[begin+j] } else { old(buf)@[j] },
        decreases prefix-i,
    {
        buf.set(i,regs[begin+i]);
        i+=1;
    }
    assert(buf@ =~= regs@.skip(begin as int)+old(buf)@.subrange(prefix as int,end-begin));
}

// A full open return with no intervening writes reconstructs the
// original list pointwise, even with an empty register prefix.
pub fn roundtrip(regs:&mut Vec<Slot>,start:usize,buf:&mut Vec<Slot>,previous:usize)
    requires
        eligible(start,old(buf).len(),old(regs).len(),previous),
        start+old(buf).len()<=usize::MAX,
    ensures final(buf)@==old(buf)@,
        final(regs)@.take(start as int)==old(regs)@.take(start as int),
        final(regs)@.skip(start as int)==old(buf)@.take(old(regs).len()-start),
{
    let end=start+buf.len();
    let fixed=store(regs,start,buf,previous);
    assert(regs@.take(start as int) =~= old(regs)@.take(start as int));
    assert(regs@.skip(start as int) =~= old(buf)@.take(fixed as int));
    assert(buf@.subrange(fixed as int,end-start) =~= old(buf)@.skip(fixed as int));
    recover(regs,start,end,buf,fixed);
    assert(buf@ =~= old(buf)@);
}

    fn split_holes(len: usize, holes: usize) -> (out: (usize, usize))
        ensures
            out.0<=holes, out.0+out.1==len,
            len<=holes ==> out.0==len && out.1==0,
            len>holes ==> out.0==holes && out.1==len-holes,
    {
        // START RUST
        (len.min(holes), len.saturating_sub(holes))
        // END RUST
    }

pub open spec fn expanded(holes:nat,tail:Seq<Slot>) -> Seq<Slot> {
    Seq::new(holes,|i:int| None::<u64>)+tail
}

pub proof fn compact(values:Seq<Slot>,holes:nat)
    requires
        holes<=values.len(),
        forall |i:int| 0<=i<holes ==> #[trigger] values[i]==None,
    ensures expanded(holes,values.skip(holes as int))==values,
{
    assert(expanded(holes,values.skip(holes as int)) =~= values);
}

// The requested range may end inside the compressed prefix. In that
// case every visible value is nil and no stored slot is consumed.
pub fn visible(used:usize,holes:usize,tail:&Vec<Slot>) -> (out:(usize,usize))
    requires used<=holes+tail.len(),
    ensures
        out.0+out.1==used, out.1<=tail.len(),
        out.1==(if used>holes {used-holes} else {0int}),
        expanded(holes as nat,tail@).take(used as int).skip(out.0 as int)==tail@.take(out.1 as int),
        expanded(out.0 as nat,tail@.take(out.1 as int))==
            expanded(holes as nat,tail@).take(used as int),
{
    let pair=split_holes(used,holes);
    assert(expanded(pair.0 as nat,tail@.take(pair.1 as int)) =~=
        expanded(holes as nat,tail@).take(used as int));
    assert(expanded(holes as nat,tail@).take(used as int).skip(pair.0 as int)
        =~= tail@.take(pair.1 as int));
    pair
}
}

verus! {
struct SpillBuffer {
    buffer:Vec<Slot>,
    prefix:usize,
    holes:usize,
}

spec fn valid_spill(s:&SpillBuffer) -> bool {
    s.prefix<=s.buffer.len() && (s.holes>0 ==> s.prefix==0)
}

spec fn contents(s:&SpillBuffer) -> Seq<Slot> {
    expanded(s.holes as nat,s.buffer@.skip(s.prefix as int))
}

impl SpillBuffer {
    fn tail(&self) -> (out:&[Slot])
        requires self.prefix<=self.buffer.len(),
        ensures out@==self.buffer@.skip(self.prefix as int),
    {
        let out=vstd::slice::slice_subrange(self.buffer.as_slice(),self.prefix,self.buffer.len());
        assert(out@ =~= self.buffer@.skip(self.prefix as int));
        out
    }

    fn truncate(&mut self, len: usize) -> (out: ())
        requires valid_spill(old(self)),
        ensures
            valid_spill(final(self)),
            final(self).prefix==old(self).prefix,
            final(self).holes==(if len<old(self).holes {len} else {old(self).holes}),
            final(self).buffer.len()==old(self).prefix+
                (if len<contents(old(self)).len() {len as int} else {contents(old(self)).len() as int})
                -final(self).holes,
            forall |i:int| 0<=i<final(self).buffer.len() ==>
                #[trigger] final(self).buffer@[i]==old(self).buffer@[i],
    {
        // START RUST
        let (holes, keep) = split_holes(len, self.holes);
        self.holes = holes;
        if keep < self.tail().len() {
            self.buffer.truncate(self.prefix + keep);
        }
        // END RUST
    }
}

fn clip(spill:&mut SpillBuffer,len:usize)
    requires valid_spill(old(spill)),
    ensures valid_spill(final(spill)),
        contents(final(spill))==contents(old(spill)).take(if len<contents(old(spill)).len() {len as int} else {contents(old(spill)).len() as int}),
        final(spill).buffer@.take(final(spill).prefix as int)==
            old(spill).buffer@.take(old(spill).prefix as int),
{
    let ghost prior=contents(spill);
    let ghost prefix=spill.prefix as int;
    let ghost before=spill.buffer@;
    let ghost holes=spill.holes as int;
    spill.truncate(len);
    let ghost len=if len<prior.len() {len as int} else {prior.len() as int};
    assert(contents(spill).len()==len);
    assert(spill.buffer@.take(prefix) =~= before.take(prefix));
    assert forall |i:int| 0<=i<len implies #[trigger] contents(spill)[i]==prior[i] by {
        if i<holes {
            assert(contents(spill)[i]==None);
            assert(prior[i]==None);
        } else {
            assert(spill.holes==holes);
            assert(spill.buffer@[prefix+i-holes]==before[prefix+i-holes]);
        }
    }
    assert(contents(spill) =~= prior.take(len as int));
}
}

verus! {
// Project register cells to their live values at hook entry. Rebuild
// the exact extent with two nil runs surrounding the retained tail.
fn expose(regs:&mut Vec<Slot>,spill:&mut SpillBuffer,len:usize,extent:usize)
    requires valid_spill(old(spill)),
        contents(old(spill)).len()<=extent,
        old(regs).len()+extent<=usize::MAX,
    ensures
        final(regs).len()==old(regs).len()+extent,
        final(regs)@.take(old(regs).len() as int)==old(regs)@,
        forall |j:int| 0<=j<extent ==> #[trigger] final(regs)@[old(regs).len()+j]
            == if j<len && j<contents(old(spill)).len() {contents(old(spill))[j]} else {None},
{
    let ghost prior=contents(spill);
    clip(spill,len);
    let base=regs.len();
    let end=base+extent;
    let mut pos=0usize;
    while regs.len()<end
        invariant
            base==old(regs).len(), end==base+extent,
            regs.len()==base+pos, pos<=extent, valid_spill(spill),
            contents(spill).len()<=extent,
            contents(spill)==prior.take(if len<prior.len() {len as int} else {prior.len() as int}),
            regs@.take(base as int)==old(regs)@,
            forall |j:int| 0<=j<pos ==> #[trigger] regs@[base+j]
                == if j<len && j<prior.len() {prior[j]} else {None},
        decreases end-regs.len(),
    {
        let mut slot=None;
        if pos>=spill.holes {
            let tail=spill.tail();
            let i=pos-spill.holes;
            assert(contents(spill).len()==spill.holes+tail.len());
            if i<tail.len() {
                slot=tail[i];
                assert(slot==contents(spill)[pos as int]);
            }
        }
        proof {
            if pos<spill.holes {assert(contents(spill)[pos as int]==None);}
            if pos<len && pos<prior.len() {
                assert(pos<contents(spill).len());
                assert(slot==contents(spill)[pos as int]);
                assert(contents(spill)[pos as int]==prior[pos as int]);
            } else {assert(slot==None);}
        }
        assert(slot==if pos<len && pos<prior.len() {prior[pos as int]} else {None});
        let ghost before=regs@;
        regs.push(slot);
        assert(regs@.take(base as int) =~= before.take(base as int));
        pos+=1;
    }
}
}

verus! {
// The open consumer can begin before the producer's register window.
// Re-read every intervening register, then copy the adopted tail.
pub fn collect_after_store(regs:&mut Vec<Slot>,start:usize,buf:&mut Vec<Slot>,
                           previous:usize,begin:usize,end:usize) -> (args:Vec<Slot>)
    requires
        eligible(start,old(buf).len(),old(regs).len(),previous),
        begin<=start, start+old(buf).len()==end,
    ensures
        args@==old(regs)@.subrange(begin as int,start as int)+old(buf)@,
        final(regs)@.take(begin as int)==old(regs)@.take(begin as int),
        final(regs)@.skip(begin as int)+final(buf)@.skip(final(regs).len()-start)==args@,
{
    let fixed=store(regs,start,buf,previous);
    let ghost expected=old(regs)@.subrange(begin as int,start as int)+old(buf)@;
    assert(regs@.take(begin as int) =~= old(regs)@.take(begin as int));
    assert(regs@.skip(begin as int)+buf@.skip(fixed as int) =~= expected);
    let mut args=Vec::new();
    let mut i=begin;
    while i<end
        invariant
            begin<=i<=end, args.len()==i-begin, begin<=start,
            regs.len()==start+fixed, start+buf.len()==end,
            expected==regs@.skip(begin as int)+buf@.skip(fixed as int),
            args@==expected.take(i-begin),
        decreases end-i,
    {
        let slot=if i<regs.len() {regs[i]} else {buf[i-start]};
        assert(slot==expected[i-begin]);
        args.push(slot);
        i+=1;
        assert(args@ =~= expected.take(i-begin));
    }
    assert(args@ =~= expected);
    args
}
}
