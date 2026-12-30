//! Right-associative CONCAT on a nonempty window of byte strings.
//! The callback proof models visibility at entry, not callback execution.
use vstd::prelude::*;

verus! {
    fn concat_window(start: usize, end: usize) -> (out: Option<(u16, u16)>)
        ensures
            out.is_some() == (start + 2 <= end <= u16::MAX),
            out.is_some() ==> out.unwrap().0 == start && out.unwrap().1 == end,
    {
        // START RUST
        if start < end && end - start >= 2 && end <= u16::MAX as usize {
            Some((start as u16, end as u16))
        } else {
            None
        }
        // END RUST
    }

    // A primitive run leaves one result at first. Its next window, or
    // that of a pair reduction, is a strict subrange of the current one.
    fn resume_concat(a: u8, b: u8, end: usize, first: usize)
        requires b >= 2, a + 2 <= end <= a + b, a <= first < end - 1,
    {
        let base = a as usize;
        let limit = base + b as usize;
        let initial = concat_window(base, limit);
        assert(initial.is_some());
        if first > base {
            let grouped = concat_window(base, first + 1);
            assert(grouped.is_some());
        }
        let (_, right, more) = concat_pair(base, end);
        if more {
            let pair = concat_window(base, right);
            assert(pair.is_some());
        }
    }

    fn concat_pair(start: usize, end: usize) -> (out: (usize, usize, bool))
        requires start + 2 <= end,
        ensures out.0 + 2 == end, out.1 + 1 == end, start <= out.0,
                out.2 == (start < out.0),
    {
        // START RUST
        (end - 2, end - 1, end > start + 2)
        // END RUST
    }

    fn metamethod_limit(frame: usize, pair: Option<usize>) -> (out: usize)
        ensures
            out<=frame,
            out==match pair {
                None => frame as int,
                Some(left) => if left+2<=frame {left+2} else {frame as int},
            },
    {
        // START RUST
        match pair {
            Some(left) => left.saturating_add(2).min(frame),
            None => frame,
        }
        // END RUST
    }

    // The next pair always exposes exactly one fewer slot. The left
    // slot remains live so the callback result replaces that argument.
    fn concat_callback(frame:usize,start:usize,end:usize)
        requires start+2<=end<=frame,
    {
        let (left,right,more)=concat_pair(start,end);
        let limit=metamethod_limit(frame,Some(left));
        assert(limit==end);
        assert(start<=left<right<limit);
        if more {
            let (next,_,_)=concat_pair(start,right);
            let after=metamethod_limit(frame,Some(next));
            assert(after+1==limit);
            assert(next<left<after);
        }
        let restored=metamethod_limit(frame,None);
        assert(restored==frame);
    }

    spec fn suffix(r: Seq<Vec<u8>>, i: int, end: int) -> Seq<u8>
        decreases end - i
    {
        if i >= end { Seq::empty() }
        else if i + 1 == end { r[i]@ }
        else { r[i]@ + suffix(r, i + 1, end) }
    }

    fn reduce(r: &mut Vec<Vec<u8>>, start: usize, end: usize)
        requires start + 2 <= end <= old(r).len(),
        ensures
            final(r).len() == old(r).len(),
            forall |i:int| 0 <= i < old(r).len() ==>
                #[trigger] final(r)@[i]@ ==
                    if start <= i < end { suffix(old(r)@,i,end as int) }
                    else { old(r)@[i]@ },
    {
        let ghost init = r@;
        let mut top = end;
        loop
            invariant
                init == old(r)@, r.len() == old(r).len(),
                start + 2 <= top <= end <= r.len(), r.len() == init.len(),
                forall |i:int| 0 <= i < init.len() ==>
                    #[trigger] r@[i]@ ==
                        if top-1 <= i < end { suffix(init,i,end as int) }
                        else { init[i]@ },
            decreases top,
        {
            let (left, right, more) = concat_pair(start, top);
            let mut joined = r[left].clone();
            joined.extend_from_slice(&r[right]);
            assert(joined@ == suffix(init, left as int, end as int));
            r.set(left, joined);
            if !more { return; }
            top = right;
        }
    }

    // After the backward scan finds a string run, the VM fills a single
    // buffer from left to right. The unconsumed suffix is a ghost value.
    fn grouped(r: &Vec<Vec<u8>>, first: usize, end: usize) -> (out: Vec<u8>)
        requires first < end <= r.len(),
        ensures out@ == suffix(r@, first as int, end as int),
    {
        let mut out = Vec::<u8>::new();
        let mut i = first;
        assert(out@ + suffix(r@, i as int, end as int) =~= suffix(r@, first as int, end as int));
        while i < end
            invariant
                first <= i <= end <= r.len(),
                out@ + suffix(r@, i as int, end as int) == suffix(r@, first as int, end as int),
            decreases end - i,
        {
            let ghost rest = suffix(r@, i + 1, end as int);
            if i + 1 == end {
                assert(rest == Seq::<u8>::empty());
                assert(r@[i as int]@ + rest =~= r@[i as int]@);
            }
            assert(suffix(r@, i as int, end as int) == r@[i as int]@ + rest);
            proof { vstd::seq_lib::lemma_concat_associative(out@,r@[i as int]@,rest); }
            out.extend_from_slice(&r[i]);
            i += 1;
        }
        assert(suffix(r@, end as int, end as int) == Seq::<u8>::empty());
        assert(out@ + Seq::<u8>::empty() =~= out@);
        out
    }
}

verus! {
    // Snapshot of read(i). strings[i] means byte data is available,
    // either directly or from rendering a number. Other operands end
    // the group. The instruction theorem uses ordinary byte strings.
    spec fn admitted(r:Seq<Vec<u8>>, strings:Seq<bool>, external_flags:Seq<bool>,
                     i:int, end:int) -> bool {
        strings[i] && (i+2<end || r[i]@.len()>0 || external_flags[i])
    }

    spec fn run(r:Seq<Vec<u8>>, strings:Seq<bool>, external_flags:Seq<bool>,
                start:int, end:int) -> bool {
        forall |i:int| start<=i<end ==> #[trigger] admitted(r,strings,external_flags,i,end)
    }

    // Pair carries a witness for why the last triple could not be
    // grouped. Overflow reports the index of the first failed addition.
    #[derive(Clone,Copy)]
    enum Scan {
        Pair(usize),
        Overflow(usize),
        Group(usize,usize),
    }

    spec fn selected(r:Seq<Vec<u8>>, strings:Seq<bool>, external_flags:Seq<bool>,
                     base:int, end:int, result:Scan) -> bool {
        match result {
            Scan::Pair(i) => end-base<3 || (end-3<=i<end
                && !admitted(r,strings,external_flags,i as int,end)),
            Scan::Overflow(i) => {
                &&& base<=i<end
                &&& run(r,strings,external_flags,i as int,end)
                &&& suffix(r,i as int,end).len()>usize::MAX
                &&& suffix(r,i+1,end).len()<=usize::MAX
            }
            Scan::Group(first,len) => {
                &&& base<=first && first+3<=end
                &&& run(r,strings,external_flags,first as int,end)
                &&& first>base ==> !admitted(r,strings,external_flags,first-1,end)
                &&& suffix(r,first as int,end).len()==len
            }
        }
    }

    fn select_group(r:&Vec<Vec<u8>>, strings:&Vec<bool>, external_flags:&Vec<bool>,
                    base:usize, end:usize) -> (result:Scan)
        requires base<=end<=r.len(), strings.len()==r.len(), external_flags.len()==r.len(),
        ensures selected(r@,strings@,external_flags@,base as int,end as int,result),
    {
        if end-base<3 {
            return Scan::Pair(base);
        }
        let mut start=end;
        let mut len=0usize;
        while start>base
            invariant
                base+3<=end<=r.len(), base<=start<=end,
                strings.len()==r.len(), external_flags.len()==r.len(),
                run(r@,strings@,external_flags@,start as int,end as int),
                suffix(r@,start as int,end as int).len()==len,
            decreases start,
        {
            let i=start-1;
            if !strings[i] {
                if end-start<3 {
                    return Scan::Pair(i);
                }
                return Scan::Group(start,len);
            }
            let text=&r[i];
            if start>=end-1 && text.is_empty() && !external_flags[i] {
                return Scan::Pair(i);
            }
            proof {
                assert(admitted(r@,strings@,external_flags@,i as int,end as int));
                assert forall |j:int| i<=j<end implies
                    #[trigger] admitted(r@,strings@,external_flags@,j,end as int) by {
                    if j!=i {
                        assert(start<=j);
                    }
                }
                assert(run(r@,strings@,external_flags@,i as int,end as int));
                if start==end {
                    assert(suffix(r@,i as int,end as int)==text@);
                } else {
                    assert(suffix(r@,i as int,end as int)==text@+suffix(r@,start as int,end as int));
                }
                assert(suffix(r@,i as int,end as int).len()==len+text@.len());
            }
            let Some(next)=len.checked_add(text.len()) else {
                return Scan::Overflow(i);
            };
            len=next;
            start=i;
        }
        Scan::Group(start,len)
    }

    // Only the first slot is overwritten. A remaining prefix resumes
    // with the grouped value on the right and a strictly smaller window.
    fn grouped_step(r:&mut Vec<Vec<u8>>, strings:&Vec<bool>, external_flags:&Vec<bool>,
                    base:usize, end:usize) -> (result:Scan)
        requires base+2<=end<=old(r).len(),
                 strings.len()==old(r).len(), external_flags.len()==old(r).len(),
        ensures
            selected(old(r)@,strings@,external_flags@,base as int,end as int,result),
            final(r).len()==old(r).len(),
            match result {
                Scan::Group(first,len) => {
                    &&& final(r)@[first as int]@==suffix(old(r)@,first as int,end as int)
                    &&& final(r)@[first as int]@.len()==len
                    &&& forall |i:int| 0<=i<old(r).len() && i!=first ==>
                        #[trigger] final(r)@[i]==old(r)@[i]
                    &&& first>base ==> base+2<=first+1<end
                }
                _ => final(r)@==old(r)@,
            },
    {
        let ghost init=r@;
        let result=select_group(r,strings,external_flags,base,end);
        if let Scan::Group(first,len)=result {
            assert(base<=first && first+3<=end);
            let bytes=grouped(r,first,end);
            assert(bytes@.len()==len);
            r.set(first,bytes);
            assert forall |i:int| 0<=i<init.len() && i!=first implies
                #[trigger] r@[i]==init[i] by {}
            assert(r@[first as int]==bytes);
        }
        result
    }
}

verus! {
// Replacing a suffix by its concatenation preserves the meaning of
// the whole open CONCAT window, including all unevaluated operands.
proof fn collapse(before:Seq<Vec<u8>>,after:Seq<Vec<u8>>,base:int,first:int,end:int)
    requires
        0<=base<=first<end<=before.len(), first<after.len(),
        after[first]@==suffix(before,first,end),
        forall |i:int| base<=i<first ==> #[trigger] after[i]==before[i],
    ensures suffix(after,base,first+1)==suffix(before,base,end),
    decreases first-base,
{
    if base<first {
        assert(after[base]==before[base]);
        collapse(before,after,base+1,first,end);
    }
}

proof fn shorter(r:Seq<Vec<u8>>,base:int,i:int,end:int)
    requires 0<=base<=i<end<=r.len(),
    ensures suffix(r,i,end).len()<=suffix(r,base,end).len(),
    decreases i-base,
{
    if base<i {
        shorter(r,base+1,i,end);
        assert(suffix(r,base,end)==r[base]@+suffix(r,base+1,end));
    }
}

spec fn ordinary(strings:Seq<bool>,flags:Seq<bool>,base:int,end:int) -> bool {
    forall |i:int| base<=i<end ==> (#[trigger] strings[i] && !flags[i])
}

// Ordinary empty strings at either of the last two positions force
// the pair path. Otherwise the scan includes the entire byte window.
spec fn pair_path(r:Seq<Vec<u8>>,base:int,end:int) -> bool {
    end==base+2 || r[end-2]@.len()==0 || r[end-1]@.len()==0
}

proof fn decide(r:Seq<Vec<u8>>,strings:Seq<bool>,flags:Seq<bool>,base:int,end:int,scan:Scan)
    requires
        base>=0, base+3<=end<=r.len(), strings.len()==r.len(), flags.len()==r.len(),
        ordinary(strings,flags,base,end),selected(r,strings,flags,base,end,scan),
    ensures match scan {
        Scan::Pair(_) => pair_path(r,base,end),
        Scan::Group(i,_) => !pair_path(r,base,end) && i==base,
        Scan::Overflow(_) => true,
    },
{
    match scan {
        Scan::Pair(i) => {
            assert(strings[i as int]);
            assert(!admitted(r,strings,flags,i as int,end));
            assert(i==end-1 || i==end-2);
        }
        Scan::Group(i,_) => {
            if i>base {
                assert(strings[i-1]);
                assert(admitted(r,strings,flags,i-1,end));
            }
            assert(strings[end-2] && strings[end-1]);
            assert(admitted(r,strings,flags,end-2,end));
            assert(admitted(r,strings,flags,end-1,end));
        }
        Scan::Overflow(_) => {}
    }
}

struct Collector {
    debt:usize,
}

spec fn sat(n:int) -> int {
    if n>usize::MAX {usize::MAX as int} else {n}
}

impl Collector {
    fn charge(&mut self, bytes: usize) -> (out: ())
        ensures final(self).debt==sat(old(self).debt+bytes),
    {
        // START RUST
        self.debt = self.debt.saturating_add(bytes);
        // END RUST
    }
}

// Each remaining pair has the previous result as its right operand.
// A single grouped result instead charges the complete target once.
spec fn balance(r:Seq<Vec<u8>>,base:int,top:int,right:int,total:int,debt:int) -> int
    decreases top-base,
{
    if top<=base+1 {debt}
    else if top==base+2 || right==0 || r[top-2]@.len()==0 {
        let joined=r[top-2]@.len()+right;
        balance(r,base,top-1,joined,total,sat(debt+joined+24))
    } else {
        sat(debt+total+24)
    }
}

spec fn final_debt(r:Seq<Vec<u8>>,base:int,end:int,debt:int) -> int {
    balance(r,base,end,r[end-1]@.len() as int,suffix(r,base,end).len() as int,debt)
}

// One visit to the continuation. Its cursor is the exclusive end of
// the active window. base+1 denotes no further pending operation.
fn visit(r:&mut Vec<Vec<u8>>,strings:&Vec<bool>,flags:&Vec<bool>,base:usize,end:usize)
    -> (next:usize)
    requires
        base+2<=end<=old(r).len(), strings.len()==old(r).len(), flags.len()==old(r).len(),
        ordinary(strings@,flags@,base as int,end as int),
        suffix(old(r)@,base as int,end as int).len()<=usize::MAX,
    ensures
        base<next<end, final(r).len()==old(r).len(),
        if pair_path(old(r)@,base as int,end as int) {
            &&& next+1==end
            &&& final(r)@[next-1]@.len()==old(r)@[end-2]@.len()+old(r)@[end-1]@.len()
        } else {next==base+1},
        forall |i:int| 0<=i<next-1 ==> #[trigger] final(r)@[i]==old(r)@[i],
        suffix(final(r)@,base as int,next as int)==suffix(old(r)@,base as int,end as int),
        forall |i:int| 0<=i<old(r).len() && (i<base || i>=end) ==>
            #[trigger] final(r)@[i]==old(r)@[i],
{
    let ghost init=r@;
    if end-base>2 {
        let scan=grouped_step(r,strings,flags,base,end);
        proof { decide(init,strings@,flags@,base as int,end as int,scan); }
        match scan {
            Scan::Group(first,_) => {
                proof {
                    assert forall |i:int| base<=i<first implies #[trigger] r@[i]==init[i] by {}
                    collapse(init,r@,base as int,first as int,end as int);
                }
                return first+1;
            }
            Scan::Overflow(i) => {
                proof { shorter(init,base as int,i as int,end as int); }
                assert(false);
                return base;
            }
            Scan::Pair(_) => { assert(r@==init); }
        }
    }
    assert(pair_path(init,base as int,end as int));
    let (left,right,more)=concat_pair(base,end);
    assert(r@==init);
    proof {
        shorter(init,base as int,left as int,end as int);
        assert(suffix(init,right as int,end as int)==init[right as int]@);
        assert(suffix(init,left as int,end as int)==init[left as int]@+init[right as int]@);
        assert(r@[left as int]@.len()+r@[right as int]@.len()<=usize::MAX);
    }
    let mut bytes=r[left].clone();
    bytes.extend_from_slice(&r[right]);
    assert(bytes@==suffix(init,left as int,end as int));
    r.set(left,bytes);
    proof {
        assert forall |i:int| base<=i<left implies #[trigger] r@[i]==init[i] by {}
        collapse(init,r@,base as int,left as int,end as int);
    }
    if more {right} else {base+1}
}

fn execute(c:&mut Collector,r:&mut Vec<Vec<u8>>,strings:&Vec<bool>,flags:&Vec<bool>,base:usize,end:usize)
    requires
        base+2<=end<=old(r).len(), strings.len()==old(r).len(), flags.len()==old(r).len(),
        ordinary(strings@,flags@,base as int,end as int),
        suffix(old(r)@,base as int,end as int).len()<=usize::MAX,
    ensures
        final(r).len()==old(r).len(),
        final(r)@[base as int]@==suffix(old(r)@,base as int,end as int),
        final(c).debt==final_debt(old(r)@,base as int,end as int,old(c).debt as int),
        forall |i:int| 0<=i<old(r).len() && (i<base || i>=end) ==>
            #[trigger] final(r)@[i]==old(r)@[i],
{
    let ghost init=r@;
    let ghost target=suffix(init,base as int,end as int);
    let ghost bill=final_debt(init,base as int,end as int,c.debt as int);
    let mut top=end;
    while top>base+1
        invariant
            init==old(r)@, r@.len()==init.len(), base<top<=end<=r.len(),
            strings.len()==r.len(), flags.len()==r.len(),
            ordinary(strings@,flags@,base as int,end as int),
            target==suffix(init,base as int,end as int), target.len()<=usize::MAX,
            suffix(r@,base as int,top as int)==target,
            bill==final_debt(init,base as int,end as int,old(c).debt as int),
            bill==balance(init,base as int,top as int,r@[top-1]@.len() as int,
                          target.len() as int,c.debt as int),
            forall |i:int| 0<=i<top-1 ==> #[trigger] r@[i]==init[i],
            forall |i:int| 0<=i<init.len() && (i<base || i>=end) ==> #[trigger] r@[i]==init[i],
        decreases top,
    {
        assert(ordinary(strings@,flags@,base as int,top as int));
        let ghost prior=r@;
        let ghost debt=c.debt as int;
        let ghost old_top=top as int;
        assert(prior[old_top-2]==init[old_top-2]);
        top=visit(r,strings,flags,base,top);
        let len=r[top-1].len();
        c.charge(len.saturating_add(24));
        proof {
            assert(c.debt==sat(debt+len+24));
            let right=prior[old_top-1]@.len() as int;
            if pair_path(prior,base as int,old_top) {
                assert(top==old_top-1);
                assert(len==init[old_top-2]@.len()+right);
                assert(bill==balance(init,base as int,old_top-1,len as int,
                                     target.len() as int,c.debt as int));
            } else {
                assert(top==base+1);
                assert(target==r@[top-1]@);
                assert(bill==c.debt);
            }
            assert forall |i:int| 0<=i<top-1 implies #[trigger] r@[i]==init[i] by {
                assert(r@[i]==prior[i]);
                assert(prior[i]==init[i]);
            }
        }
        assert forall |i:int| 0<=i<init.len() && (i<base || i>=end) implies
            #[trigger] r@[i]==init[i] by {
            assert(r@[i]==prior[i]);
            assert(prior[i]==init[i]);
        }
    }
    assert(top==base+1);
    assert(bill==c.debt);
    assert(suffix(r@,base as int,top as int)==r@[base as int]@);
}
}

verus! {
#[derive(Clone,Copy)]
struct Instruction(u32);

spec fn a_of(w:u32) -> int { ((w>>7)&255u32) as int }
spec fn b_of(w:u32) -> int { ((w>>16)&255u32) as int }

impl Instruction {
    fn a(self) -> (n:usize)
        ensures n == a_of(self.0),
    {
        ((self.0 >> 7) & 255) as usize
    }
    fn b(self) -> (n:usize)
        ensures n == b_of(self.0),
    {
        ((self.0 >> 16) & 255) as usize
    }
}

    fn fetch_word(code: &[u32], pc: &mut usize) -> (out: Option<Instruction>)
        ensures
            out.is_some()==(*old(pc)<code.len()),
            out.is_some() ==> out.unwrap().0==code@[*old(pc) as int],
            *final(pc)==*old(pc)+(if *old(pc)<code.len() {1int} else {0int}),
    {
        assert(code.len()<=usize::MAX);
        // START RUST
        let word = *code.get(*pc)?;
        *pc += 1;
        Some(Instruction(word))
        // END RUST
    }

    fn register_span(base: usize, len: usize, top: usize) -> (fits: bool)
        ensures fits == (base as int + len as int <= top as int),
    {
        // START RUST
        base <= top && len <= top - base
        // END RUST
    }

spec fn admitted_word(word:u32,top:int) -> bool {
    (word&127u32)==53 && b_of(word)>=2 && a_of(word)+b_of(word)<=top
}

// Validation precedes execution. A rejected word does not enter the
// dispatch loop. An admitted word is fetched exactly once.
fn checked_concat(code:&[u32],pc:&mut usize,c:&mut Collector,r:&mut Vec<Vec<u8>>,
                  strings:&Vec<bool>,flags:&Vec<bool>) -> (ok:bool)
    requires
        *old(pc)<code.len(), strings.len()==old(r).len(), flags.len()==old(r).len(),
        ({
            let w=code@[*old(pc) as int];
            let a=a_of(w);
            let end=a+b_of(w);
            admitted_word(w,old(r).len() as int) ==> (
                ordinary(strings@,flags@,a,end)
                && suffix(old(r)@,a,end).len()<=usize::MAX)
        }),
    ensures ({
        let w=code@[*old(pc) as int];
        let a=a_of(w);
        let end=a+b_of(w);
        &&& ok==admitted_word(w,old(r).len() as int)
        &&& *final(pc)==*old(pc)+(if ok {1int} else {0int})
        &&& final(r).len()==old(r).len()
        &&& !ok ==> final(r)@==old(r)@ && final(c).debt==old(c).debt
        &&& ok ==> final(c).debt==final_debt(old(r)@,a,end,old(c).debt as int)
        &&& ok ==> final(r)@[a]@==suffix(old(r)@,a,end)
        &&& forall |i:int| 0<=i<old(r).len() && (i<a || i>=end) ==>
            #[trigger] final(r)@[i]==old(r)@[i]
    }),
{
    let w=code[*pc];
    let check=Instruction(w);
    if w&127!=53 || check.b()<2 || !register_span(check.a(),check.b(),r.len()) {
        return false;
    }
    let ins=fetch_word(code,pc).unwrap();
    assert(ins.0==w);
    let a=ins.a();
    let b=ins.b();
    execute(c,r,strings,flags,a,a+b);
    true
}
}

verus! {
// Snapshot of a selected run. Numeric entries are the bytes supplied
// by render. The stack is built in descending register order.
spec fn buffered(r:Seq<Vec<u8>>,numeric:Seq<bool>,cache:Seq<(usize,Vec<u8>)>,i:int,end:int) -> bool
    decreases end-i,
{
    if i>=end { cache.len()==0 } else {
        &&& cache.len()>0 ==> i<=cache.last().0<end
        &&& if numeric[i] {
            &&& cache.len()>0
            &&& cache.last().0==i
            &&& cache.last().1@==r[i]@
            &&& buffered(r,numeric,cache.drop_last(),i+1,end)
        } else {
            buffered(r,numeric,cache,i+1,end)
        }
    }
}

fn mixed_buffer(r:&Vec<Vec<u8>>,numeric:&Vec<bool>,first:usize,end:usize) -> (out:Vec<u8>)
    requires first<end<=r.len(),numeric.len()==r.len(),
    ensures out@==suffix(r@,first as int,end as int),
{
    let mut cache=Vec::<(usize,Vec<u8>)>::new();
    let mut i=end;
    while i>first
        invariant
            first<=i<=end<=r.len(),numeric.len()==r.len(),
            buffered(r@,numeric@,cache@,i as int,end as int),
        decreases i-first,
    {
        i-=1;
        if numeric[i] {
            let ghost prior=cache@;
            cache.push((i,r[i].clone()));
            assert(cache@.drop_last() =~= prior);
            assert(cache@.last().0==i);
            assert(cache@.last().1@==r@[i as int]@);
        } else {
            assert(buffered(r@,numeric@,cache@,i+1,end as int));
            if cache.len()>0 { assert(cache@.last().0>i); }
        }
        assert(buffered(r@,numeric@,cache@,i as int,end as int));
    }
    let mut out=Vec::<u8>::new();
    assert(out@+suffix(r@,first as int,end as int) =~= suffix(r@,first as int,end as int));
    while i<end
        invariant
            first<=i<=end<=r.len(),numeric.len()==r.len(),
            buffered(r@,numeric@,cache@,i as int,end as int),
            out@+suffix(r@,i as int,end as int)==suffix(r@,first as int,end as int),
        decreases end-i,
    {
        let ghost prior=cache@;
        let ghost prefix=out@;
        let ghost rest=suffix(r@,i+1,end as int);
        proof {
            if !numeric@[i as int] {
                assert(buffered(r@,numeric@,prior,i+1,end as int));
                if prior.len()>0 { assert(prior.last().0>i); }
            }
            if i+1==end {
                assert(rest==Seq::<u8>::empty());
                assert(r@[i as int]@+rest =~= r@[i as int]@);
            }
            assert(suffix(r@,i as int,end as int)==r@[i as int]@+rest);
            vstd::seq_lib::lemma_concat_associative(prefix,r@[i as int]@,rest);
        }
        // Equivalent to pop_if on a matching index. An unmatched entry
        // stays in place while an ordinary byte string is read.
        if cache.len()>0 && cache[cache.len()-1].0==i {
            assert(numeric@[i as int]);
            let (_,text)=cache.pop().unwrap();
            assert(text@==r@[i as int]@);
            assert(cache@==prior.drop_last());
            out.extend_from_slice(&text);
        } else {
            assert(!numeric@[i as int]);
            out.extend_from_slice(&r[i]);
        }
        assert(out@==prefix+r@[i as int]@);
        assert(buffered(r@,numeric@,cache@,i+1,end as int));
        i+=1;
    }
    assert(cache.len()==0);
    assert(suffix(r@,end as int,end as int)==Seq::<u8>::empty());
    assert(out@+Seq::<u8>::empty() =~= out@);
    out
}

// The selection and the buffered copy agree on the range and length.
// The model does not publish any intermediate conversions on fallback.
fn mixed_run(r:&Vec<Vec<u8>>,strings:&Vec<bool>,flags:&Vec<bool>,numeric:&Vec<bool>,
             base:usize,end:usize) -> (out:(Scan,Option<Vec<u8>>))
    requires
        base<=end<=r.len(),strings.len()==r.len(),flags.len()==r.len(),numeric.len()==r.len(),
    ensures
        selected(r@,strings@,flags@,base as int,end as int,out.0),
        match out.0 {
            Scan::Group(first,len) => out.1.is_some() && out.1.unwrap()@.len()==len
                && out.1.unwrap()@==suffix(r@,first as int,end as int),
            _ => out.1.is_none(),
        },
{
    let scan=select_group(r,strings,flags,base,end);
    match scan {
        Scan::Group(first,_) => (scan,Some(mixed_buffer(r,numeric,first,end))),
        _ => (scan,None),
    }
}
}

verus! {

#[derive(Clone, Copy)]
enum HostOperand {
    Bytes,
    Empty,
    Numeric,
    Other,
}

spec fn staged_operand(value: HostOperand) -> HostOperand {
    if matches!(value, HostOperand::Numeric) { HostOperand::Bytes } else { value }
}

fn host_concat_prepare_model(
    values: &mut Vec<HostOperand>, accepts: &[bool], base: usize,
) -> (out: (usize, bool))
    requires base + 2 <= old(values)@.len(), old(values)@.len() == accepts@.len(),
    ensures
        final(values)@.len() == old(values)@.len(),
        base <= out.0 <= old(values)@.len(),
        forall|j: int| 0 <= j < out.0
            ==> (#[trigger] final(values)@[j]) == old(values)@[j],
        forall|j: int| out.0 <= j < old(values)@.len()
            ==> (#[trigger] final(values)@[j]) == staged_operand(old(values)@[j]),
        forall|j: int| out.0 <= j < old(values)@.len()
            && old(values)@[j] == HostOperand::Numeric ==> #[trigger] accepts@[j],
        !out.1 ==> base < out.0
            && old(values)@[(out.0 - 1) as int] == HostOperand::Numeric
            && !accepts@[(out.0 - 1) as int],
        old(values)@[old(values)@.len() - 2] == HostOperand::Other
            ==> out == (old(values).len(), true),
        (old(values)@[old(values)@.len() - 2] == HostOperand::Empty
            || old(values)@[old(values)@.len() - 1] == HostOperand::Empty)
            ==> old(values)@.len() - 2 <= out.0,
{
    let end = values.len();
    let left = end - 2;
    let right = end - 1;
    let left_tag = values[left];
    let right_tag = values[right];
    assert(left_tag == old(values)@[old(values)@.len() - 2]);
    assert(right_tag == old(values)@[old(values)@.len() - 1]);
    if matches!(left_tag, HostOperand::Other) || matches!(right_tag, HostOperand::Other) {
        return (end, true);
    }
    if matches!(right_tag, HostOperand::Numeric) {
        if !accepts[right] {
            assert(!accepts@[(end - 1) as int]);
            return (end, false);
        }
        assert(accepts@[right as int]);
        values.set(right, HostOperand::Bytes);
    }
    let start = if matches!(left_tag, HostOperand::Empty) || matches!(right_tag, HostOperand::Empty) {
        left
    } else {
        base
    };
    let mut i = right;
    while i > start
        invariant
            values@.len() == old(values)@.len() == accepts@.len(),
            base <= start <= i <= right < values@.len(),
            start == left || start == base,
            left == values@.len() - 2,
            right == values@.len() - 1,
            right_tag == old(values)@[right as int],
            left_tag == old(values)@[left as int],
            left_tag != HostOperand::Other,
            (matches!(left_tag, HostOperand::Empty) || matches!(right_tag, HostOperand::Empty))
                ==> start == left,
            forall|j: int| 0 <= j < i ==> (#[trigger] values@[j]) == old(values)@[j],
            forall|j: int| i <= j < values@.len()
                ==> (#[trigger] values@[j]) == staged_operand(old(values)@[j]),
            forall|j: int| i <= j < values@.len()
                && old(values)@[j] == HostOperand::Numeric ==> #[trigger] accepts@[j],
        decreases i - start,
    {
        let slot = i - 1;
        let tag = values[slot];
        assert(tag == old(values)@[slot as int]);
        if matches!(tag, HostOperand::Other) {
            return (i, true);
        }
        if matches!(tag, HostOperand::Numeric) {
            if !accepts[slot] {
                assert(!accepts@[(i - 1) as int]);
                return (i, false);
            }
            assert(accepts@[slot as int]);
            values.set(slot, HostOperand::Bytes);
        }
        assert(values@[slot as int] == staged_operand(old(values)@[slot as int]));
        i = slot;
    }
    (i, true)
}

spec fn temporary_operator_cells(base: nat, len: nat) -> Seq<nat> {
    Seq::new(len, |i: int| base + i as nat)
}

proof fn operator_cell_root_alias(
    cells: Seq<nat>, old_roots: Seq<nat>, base: nat, index: int, replacement: nat,
)
    requires 0 <= index < cells.len(),
    ensures ({
        let bindings = temporary_operator_cells(base, cells.len());
        let roots = old_roots + bindings;
        let root = roots[old_roots.len() + index];
        &&& root == bindings[index]
        &&& root == base + index as nat
        &&& cells.update(index, replacement)[(root - base) as int] == replacement
        &&& roots.take(old_roots.len() as int) =~= old_roots
    }),
{
    let bindings = temporary_operator_cells(base, cells.len());
    let roots = old_roots + bindings;
    assert(bindings[index] == base + index as nat);
    assert(roots[old_roots.len() + index] == bindings[index]);
}

// The callback's final cell contents are read through the same cells,
// even if the callback returned an error.
fn operator_writeback(slots: &mut Vec<usize>, cells: &[usize])
    requires old(slots)@.len() == cells@.len(),
    ensures final(slots)@ =~= cells@,
{
    let mut i = 0;
    while i < cells.len()
        invariant
            i <= cells@.len(),
            slots@.len() == cells@.len(),
            forall|j: int| 0 <= j < i ==> (#[trigger] slots@[j]) == cells@[j],
            forall|j: int| i <= j < slots@.len()
                ==> (#[trigger] slots@[j]) == old(slots)@[j],
        decreases cells@.len() - i,
    {
        slots.set(i, cells[i]);
        i += 1;
    }
}

fn shared_operator_exit(slots: &mut Vec<usize>, cells: &[usize], removed: usize, result: Option<usize>)
    requires old(slots)@.len() == cells@.len(), removed <= cells@.len(),
    ensures
        result.is_none() ==> final(slots)@ =~= cells@,
        result.is_some() ==> final(slots)@ =~=
            cells@.take(cells@.len() as int - removed).push(result.unwrap()),
{
    operator_writeback(slots, cells);
    if let Some(value) = result {
        slots.truncate(slots.len() - removed);
        slots.push(value);
    }
}

enum CompareValue {
    Nil,
    False,
    Truthy,
}

enum CompareDispatch {
    PrepareError(usize),
    Ready(CompareValue),
    Shared(Result<CompareValue, usize>),
}

spec fn compare_truth(value: CompareValue) -> i64 {
    if matches!(value, CompareValue::Truthy) { 1 } else { 0 }
}

// Comparison returns its integer reply separately from the API stack.
// Only a callback that visited the shared scope writes back its cells.
fn finish_shared_compare(
    slots: &mut Vec<usize>, cells: &[usize], left_valid: bool, right_valid: bool,
    dispatch: CompareDispatch,
) -> (reply: Result<i64, usize>)
    requires old(slots)@.len() == cells@.len(),
    ensures
        final(slots)@.len() == old(slots)@.len(),
        !(left_valid && right_valid) ==> reply == Ok(0) && final(slots)@ =~= old(slots)@,
        left_valid && right_valid ==> match dispatch {
            CompareDispatch::PrepareError(error) =>
                reply == Err(error) && final(slots)@ =~= old(slots)@,
            CompareDispatch::Ready(value) =>
                reply == Ok(compare_truth(value)) && final(slots)@ =~= old(slots)@,
            CompareDispatch::Shared(result) =>
                final(slots)@ =~= cells@ && reply == match result {
                    Ok(value) => Ok(compare_truth(value)),
                    Err(error) => Err(error),
                },
        },
{
    if !(left_valid && right_valid) {
        return Ok(0);
    }
    let value = match dispatch {
        CompareDispatch::PrepareError(error) => return Err(error),
        CompareDispatch::Ready(value) => value,
        CompareDispatch::Shared(result) => {
            operator_writeback(slots, cells);
            match result {
                Ok(value) => value,
                Err(error) => return Err(error),
            }
        }
    };
    Ok(if matches!(value, CompareValue::Truthy) { 1 } else { 0 })
}

enum IndexKey {
    StackValue(usize),
    Integer(i64),
}

// The field wrapper appends the key above the value. Integer keys
// arrive separately and do not contribute to the consumed suffix.
fn index_arguments(slots: &[usize], set: bool, field: bool, integer: Option<i64>)
    -> (out: (usize, IndexKey, Option<usize>))
    requires
        field ==> set && integer.is_none(),
        (if set { 1nat } else { 0nat }) + (if integer.is_none() { 1nat } else { 0nat }) <= slots@.len(),
    ensures ({
        let end = slots@.len() as int;
        &&& out.0 == end - (if set { 1int } else { 0int }) - (if integer.is_none() { 1int } else { 0int })
        &&& out.1 == match integer {
            Some(key) => IndexKey::Integer(key),
            None => IndexKey::StackValue(slots@[if field { end - 1 } else { out.0 as int }]),
        }
        &&& out.2 == if set { Some(slots@[if field { end - 2 } else { end - 1 }]) } else { None }
    }),
{
    let consumed = (if set { 1 } else { 0 }) + (if integer.is_none() { 1 } else { 0 });
    let base = slots.len() - consumed;
    let key = match integer {
        Some(key) => IndexKey::Integer(key),
        None => IndexKey::StackValue(slots[if field { slots.len() - 1 } else { base }]),
    };
    let value = if set {
        Some(slots[if field { slots.len() - 2 } else { slots.len() - 1 }])
    } else {
        None
    };
    (base, key, value)
}

enum IndexOutcome {
    Get(usize),
    Set,
    CallbackError(usize),
    PrepareError(usize, Option<usize>),
}

fn index_operator_exit(
    slots: &mut Vec<usize>, cells: &[usize], base: usize, outcome: IndexOutcome,
) -> (reply: Result<(), usize>)
    requires old(slots)@.len() == cells@.len(), base <= cells@.len(),
        cells@.len() < usize::MAX,
    ensures match outcome {
        IndexOutcome::Get(value) => reply == Ok(())
            && final(slots)@ =~= cells@.take(base as int).push(value),
        IndexOutcome::Set => reply == Ok(()) && final(slots)@ =~= cells@.take(base as int),
        IndexOutcome::CallbackError(error) => reply == Err(error) && final(slots)@ =~= cells@,
        IndexOutcome::PrepareError(error, anchor) => reply == Err(error)
            && final(slots)@ =~= match anchor {
                Some(value) => old(slots)@.push(value),
                None => old(slots)@,
            },
    },
{
    if let IndexOutcome::PrepareError(error, anchor) = outcome {
        if let Some(value) = anchor {
            slots.push(value);
        }
        return Err(error);
    }
    operator_writeback(slots, cells);
    match outcome {
        IndexOutcome::Get(value) => {
            slots.truncate(base);
            slots.push(value);
            Ok(())
        }
        IndexOutcome::Set => {
            slots.truncate(base);
            Ok(())
        }
        IndexOutcome::CallbackError(error) => Err(error),
        IndexOutcome::PrepareError(..) => unreachable!(),
    }
}

spec fn gc_shares_caller(action: i64, finalizing: bool, caller_visible: bool, hook: bool) -> bool {
    (action == 2 || action == 5) && !finalizing && caller_visible && !hook
}

// The C control call saves gc_top for every selector. Only collect and
// step expose a visible non-hook caller's cells while control runs.
fn gc_shared_caller_exit(
    slots: &mut Vec<usize>, cells: &[usize], top: &mut Option<(usize, bool)>,
    prefix: usize, action: i64, finalizing: bool, caller_visible: bool, hook: bool,
    outcome: Result<i64, usize>,
) -> (out: (bool, Option<(usize, bool)>, Result<i64, usize>))
    requires old(slots)@.len() == cells@.len(),
        prefix + 1 + old(slots)@.len() <= usize::MAX,
    ensures
        *final(top) == *old(top),
        out.0 == (action == 5),
        out.1 == Some(((prefix + 1 + old(slots)@.len()) as usize, true)),
        out.2 == outcome,
        final(slots)@ =~= if gc_shares_caller(action, finalizing, caller_visible, hook) {
            cells@
        } else {
            old(slots)@
        },
{
    let saved = *top;
    *top = Some((prefix + 1 + slots.len(), true));
    let plan = action == 5;
    let observed = *top;
    if (action == 2 || action == 5) && !finalizing && caller_visible && !hook {
        operator_writeback(slots, cells);
    }
    *top = saved;
    (plan, observed, outcome)
}

// An automatic checkpoint installs a non-explicit GC top, roots the
// published stack for planning and then uses the common caller scope.
fn automatic_gc_shared_exit(
    slots: &mut Vec<usize>, cells: &[usize], top: &mut Option<(usize, bool)>,
    root_count: &mut usize, prefix: usize, due: bool, caller_visible: bool, hook: bool,
) -> (planned: Option<(usize, bool)>)
    requires
        old(slots)@.len() == cells@.len(),
        prefix + 1 + old(slots)@.len() <= usize::MAX,
        *old(root_count) + old(slots)@.len() <= usize::MAX,
    ensures
        *final(top) == *old(top), *final(root_count) == *old(root_count),
        planned == if due { Some(((prefix + 1 + cells@.len()) as usize, false)) } else { None },
        final(slots)@ =~= if due && caller_visible && !hook { cells@ } else { old(slots)@ },
{
    if !due {
        return None;
    }
    let saved_top = *top;
    let mark = *root_count;
    *top = Some((prefix + 1 + slots.len(), false));
    *root_count += slots.len();
    let planned = *top;
    if caller_visible && !hook {
        operator_writeback(slots, cells);
    }
    *root_count = mark;
    *top = saved_top;
    planned
}

// Live handles project to indices in the shared cell array. In the
// unshared path the same indices select from the original snapshot.
fn close_slot_visit(
    pending: &[usize], remaining: usize, visible: bool,
    snapshot: &[usize], current: &[usize],
) -> (out: (usize, usize, usize))
    requires
        0 < remaining <= pending@.len(),
        snapshot@.len() == current@.len(),
        forall|i: int| 0 <= i < pending@.len()
            ==> 0 < (#[trigger] pending@[i]) <= current@.len(),
    ensures
        out.0 == remaining - 1,
        out.1 + 1 == pending@[out.0 as int],
        out.2 == if visible { current@[out.1 as int] } else { snapshot@[out.1 as int] },
{
    let next = remaining - 1;
    let index = pending[next] - 1;
    (next, index, if visible { current[index] } else { snapshot[index] })
}

// Completion of the shared scope writes back even if unwind failed.
// No old frame is reinstalled if the native frame disappeared.
fn finish_close_slot_view(
    slots: &mut Vec<usize>, cells: &[usize], binding: &mut Option<usize>,
    roots: &mut usize, old_binding: usize, root_mark: usize, result: Result<(), usize>,
) -> (out: Result<(), usize>)
    requires old(slots)@.len() == cells@.len(),
    ensures
        final(slots)@ =~= cells@,
        *final(binding) == if old(binding).is_some() { Some(old_binding) } else { None },
        *final(roots) == root_mark,
        out == result,
{
    operator_writeback(slots, cells);
    if binding.is_some() {
        *binding = Some(old_binding);
    }
    *roots = root_mark;
    result
}

// Compute the result suffix from the written-back stack only after
// successful synchronous unwind. Error keeps the whole stack.
fn synchronous_close_suffix(slots: &mut Vec<usize>, start: usize, result: Result<(), usize>)
    -> (out: Result<Vec<usize>, usize>)
    requires start <= old(slots)@.len(),
    ensures match result {
        Ok(()) => out.is_ok()
            && out.unwrap()@ =~= old(slots)@.skip(start as int)
            && final(slots)@ =~= old(slots)@.take(start as int),
        Err(error) => out == Err(error) && final(slots)@ =~= old(slots)@,
    },
{
    if let Err(error) = result {
        return Err(error);
    }
    let mut suffix = Vec::new();
    let mut i = start;
    while i < slots.len()
        invariant
            start <= i <= slots@.len(),
            slots@ == old(slots)@,
            suffix@ =~= old(slots)@.subrange(start as int, i as int),
        decreases slots@.len() - i,
    {
        suffix.push(slots[i]);
        i += 1;
    }
    slots.truncate(start);
    Ok(suffix)
}

spec fn call_prefix_length(packet: Seq<usize>, nargs: nat) -> int {
    packet.len() - nargs - 2
}

// Packet order is prefix, target, arguments, handler. The optional
// message handler becomes part of the private call, never its prefix.
proof fn synchronous_call_partition(packet: Seq<usize>, nargs: nat, handler_present: bool)
    requires nargs + 2 <= packet.len(),
    ensures ({
        let base = call_prefix_length(packet, nargs);
        let prefix = packet.take(base);
        let target = packet[base];
        let args = packet.subrange(base + 1, packet.len() - 1);
        let handler = packet.last();
        let call = if handler_present {
            seq![target, handler] + args
        } else {
            seq![target] + args
        };
        &&& prefix.len() == base
        &&& args.len() == nargs
        &&& call[0] == target
        &&& handler_present ==> call[1] == handler
        &&& prefix + seq![target] + args + seq![handler] =~= packet
    }),
{}

spec fn synchronous_call_reply(
    edited_prefix: Seq<usize>, returned: Seq<usize>, requested: Option<nat>, nil: usize,
) -> Seq<usize> {
    match requested {
        None => edited_prefix + returned,
        Some(count) => edited_prefix + Seq::new(count, |i: int|
            if i < returned.len() { returned[i] } else { nil }),
    }
}

proof fn synchronous_call_prefix_survives(
    edited_prefix: Seq<usize>, returned: Seq<usize>, requested: Option<nat>, nil: usize,
    error: usize,
)
    ensures ({
        let reply = synchronous_call_reply(edited_prefix, returned, requested, nil);
        let failed = edited_prefix.push(error);
        &&& reply.take(edited_prefix.len() as int) =~= edited_prefix
        &&& failed.drop_last() =~= edited_prefix
        &&& failed.last() == error
        &&& reply.len() == edited_prefix.len() + match requested {
            None => returned.len(),
            Some(count) => count,
        }
    }),
{}

// A C API protection has no synthetic Lua xpcall locals and does not
// consume a separate Lua success slot. An active handler can still
// exist in either case.
fn protected_call_slot_policy(lua_builtin: bool, has_handler: bool, hooks: bool)
    -> (out: (bool, bool, bool))
    ensures
        out.0 == (lua_builtin && has_handler),
        out.1 == (lua_builtin && has_handler),
        out.2 == (lua_builtin && !hooks),
{
    (lua_builtin && has_handler, lua_builtin && has_handler, lua_builtin && !hooks)
}

// The wire ordinal addresses a cell, even when two cells hold the
// same function token. A copied argument or absent view cannot bind it.
fn synchronous_handler_index(
    ordinal: i64, prefix: usize, hook: bool, view: bool, supplied: bool,
) -> (slot: Option<usize>)
    ensures
        slot.is_some() == (supplied && !hook && view && 1 <= ordinal <= prefix),
        slot.is_some() ==> slot.unwrap() + 1 == ordinal,
{
    if supplied && !hook && view && ordinal > 0 && ordinal as u128 <= prefix as u128 {
        Some((ordinal - 1) as usize)
    } else {
        None
    }
}

proof fn aliased_handler_values_keep_distinct_cells(
    cells: Seq<usize>, selected: int, other: int, replacement: usize,
)
    requires 0 <= selected < cells.len(), 0 <= other < cells.len(), selected != other,
        cells[selected] == cells[other],
    ensures
        cells.update(selected, replacement)[selected] == replacement,
        cells.update(selected, replacement)[other] == cells[other],
{}

// Keep the continuation's snapshot in the unshared case. A parked
// shared prefix roots the cell identities and reads their latest values.
spec fn parked_prefix_values(snapshot: Seq<usize>, cells: Seq<usize>, shared: bool) -> Seq<usize> {
    if shared { cells } else { snapshot }
}

fn resume_parked_prefix(
    slots: &mut Vec<usize>, cells: &[usize], binding: &mut Option<usize>,
    parked: &mut bool, parked_identity: usize, previous: usize,
)
    requires old(slots)@.len() == cells@.len(),
    ensures
        !*final(parked),
        final(slots)@ =~= parked_prefix_values(old(slots)@, cells@, *old(parked)),
        *final(binding) == if *old(parked) && *old(binding) == Some(parked_identity) {
            Some(previous)
        } else {
            *old(binding)
        },
{
    if *parked {
        *parked = false;
        operator_writeback(slots, cells);
        if *binding == Some(parked_identity) {
            *binding = Some(previous);
        }
    }
}

// The close list records slot ordinals. Close values are refreshed
// from the active stack after the prefix has been written back.
proof fn resumed_close_reads_current_prefix(
    snapshot: Seq<usize>, cells: Seq<usize>, shared: bool, ordinal: int,
)
    requires snapshot.len() == cells.len(), 0 < ordinal <= snapshot.len(),
    ensures parked_prefix_values(snapshot, cells, shared)[ordinal - 1]
        == if shared { cells[ordinal - 1] } else { snapshot[ordinal - 1] },
{}

// A parked continuation keeps its slot count for writeback but, once
// the shared cells are installed, no prior value in that backing array.
fn clear_parked_backing(
    slots: &mut Vec<usize>, cells: &[usize], shared: bool, nil: usize,
)
    requires old(slots)@.len() == cells@.len(),
    ensures
        final(slots)@.len() == old(slots)@.len(),
        shared ==> forall|i: int| 0 <= i < final(slots)@.len()
            ==> (#[trigger] final(slots)@[i]) == nil,
        !shared ==> final(slots)@ =~= old(slots)@,
        parked_prefix_values(final(slots)@, cells@, shared)
            =~= parked_prefix_values(old(slots)@, cells@, shared),
{
    if shared {
        let mut i = 0;
        while i < slots.len()
            invariant
                i <= slots@.len(),
                slots@.len() == old(slots)@.len(),
                forall|j: int| 0 <= j < i ==> (#[trigger] slots@[j]) == nil,
            decreases slots@.len() - i,
        {
            slots.set(i, nil);
            i += 1;
        }
    }
}

fn cleared_backing_roundtrip(
    slots: &mut Vec<usize>, initial_cells: &[usize], current_cells: &[usize], nil: usize,
)
    requires old(slots)@.len() == initial_cells@.len() == current_cells@.len(),
    ensures final(slots)@ =~= current_cells@,
{
    clear_parked_backing(slots, initial_cells, true, nil);
    operator_writeback(slots, current_cells);
}

// The visitor sees the replacement instead of the old copy for this
// slot. Reachability from all other roots remains a separate question.
proof fn shared_trace_observes_replacement(
    backing: Seq<usize>, cells: Seq<usize>, index: int, replacement: usize,
)
    requires backing.len() == cells.len(), 0 <= index < cells.len(),
    ensures parked_prefix_values(backing, cells.update(index, replacement), true)[index]
        == replacement,
{}

// The held continuation keeps the return width. Its return values
// come from the newly activated slots, never the closer's own reply.
fn refresh_held_results(slots: &[usize], returning: &mut Vec<usize>)
    requires old(returning)@.len() <= slots@.len(),
    ensures
        final(returning)@.len() == old(returning)@.len(),
        final(returning)@ =~= slots@.skip((slots@.len() - old(returning)@.len()) as int),
{
    let start = slots.len() - returning.len();
    let mut i = 0;
    while i < returning.len()
        invariant
            i <= returning@.len(),
            returning@.len() == old(returning)@.len(),
            start + returning@.len() == slots@.len(),
            forall|j: int| 0 <= j < i ==> (#[trigger] returning@[j]) == slots@[start + j],
        decreases returning@.len() - i,
    {
        assert(start + i < slots.len());
        returning.set(i, slots[start + i]);
        i += 1;
    }
}

fn activate_held_shared_close(
    slots: &mut Vec<usize>, cells: &[usize], returning: &mut Vec<usize>,
    binding: &mut Option<usize>, parked: &mut bool, identity: usize, previous: usize,
)
    requires
        old(slots)@.len() == cells@.len(), old(returning)@.len() <= cells@.len(),
    ensures
        !*final(parked),
        *final(binding) == if *old(parked) && *old(binding) == Some(identity) {
            Some(previous)
        } else { *old(binding) },
        final(returning)@.len() == old(returning)@.len(),
        *old(parked) ==> final(slots)@ =~= cells@,
        *old(parked) ==> final(returning)@ =~=
            cells@.skip((cells@.len() - old(returning)@.len()) as int),
        !*old(parked) ==> final(returning)@ =~= old(returning)@,
        !*old(parked) ==> final(slots)@ =~= old(slots)@,
{
    if *parked {
        *parked = false;
        operator_writeback(slots, cells);
        refresh_held_results(slots, returning);
        if *binding == Some(identity) {
            *binding = Some(previous);
        }
    }
}

// Reparking transfers the stack payload to shared cells and keeps
// only the widths and close ordinals in the other stored arrays.
fn held_park_shape(
    target: bool, returning: bool, registered_caller: bool,
) -> (out: (bool, bool, bool))
    ensures
        out.0 == (target && returning),
        out.1 == (target && returning && registered_caller),
        out.2 == !(target && returning),
{
    let held = target && returning;
    (held, held && registered_caller, !held)
}

// Bare native yield has no continuation function. When its return
// remains held across a closer, append the incoming resume arguments
// to the stack before the result count is saved by finish_api.
fn stage_held_resume_results(
    slots: &mut Vec<usize>, values: &[usize], held: bool, pending_close: bool,
)
    requires old(slots)@.len() + values@.len() <= usize::MAX,
    ensures
        held && pending_close ==> {
            &&& final(slots)@ =~= old(slots)@ + values@
            &&& values@.len() <= final(slots)@.len()
            &&& final(slots)@.skip((final(slots)@.len() - values@.len()) as int) =~= values@
        },
        !(held && pending_close) ==> final(slots)@ =~= old(slots)@,
{
    if held && pending_close {
        let mut i = 0;
        while i < values.len()
            invariant
                i <= values@.len(),
                slots@ =~= old(slots)@ + values@.take(i as int),
                old(slots)@.len() + values@.len() <= usize::MAX,
            decreases values@.len() - i,
        {
            slots.push(values[i]);
            i += 1;
        }
    }
}

// Identity tokens denote stack addresses for the lifetime of the active
// registration. Values are the projection to GC object identities.
spec fn replace_host_stack_roots(
    rows: Seq<(usize, Seq<usize>)>, stack: usize, values: Seq<usize>,
) -> Seq<(usize, Seq<usize>)> {
    Seq::new(rows.len(), |i: int|
        if rows[i].0 == stack { (stack, values) } else { rows[i] })
}

spec fn retire_saved_call_roots(
    rows: Seq<(usize, usize, Option<usize>)>, thread: usize, depth: usize,
) -> Seq<(usize, usize, Option<usize>)> {
    Seq::new(rows.len(), |i: int|
        if rows[i].0 == thread && rows[i].1 == depth {
            (thread, depth, None)
        } else {
            rows[i]
        })
}

proof fn active_root_source_handoff(
    rows: Seq<(usize, Seq<usize>)>, callers: Seq<(usize, usize, Option<usize>)>,
    stack: usize, thread: usize, depth: usize, cells: Seq<usize>,
)
    ensures ({
        let cleared = replace_host_stack_roots(rows, stack, Seq::empty());
        let active_callers = retire_saved_call_roots(callers, thread, depth);
        let restored = replace_host_stack_roots(cleared, stack, cells);
        &&& cleared.len() == rows.len() && restored.len() == rows.len()
        &&& active_callers.len() == callers.len()
        &&& forall|i: int| 0 <= i < rows.len() ==> {
            &&& (#[trigger] cleared[i]).0 == rows[i].0
            &&& restored[i].0 == rows[i].0
            &&& rows[i].0 == stack ==> cleared[i].1.len() == 0 && restored[i].1 == cells
            &&& rows[i].0 != stack ==> cleared[i] == rows[i] && restored[i] == rows[i]
        }
        &&& forall|i: int| 0 <= i < callers.len() ==> {
            &&& (#[trigger] active_callers[i]).0 == callers[i].0
            &&& active_callers[i].1 == callers[i].1
            &&& callers[i].0 == thread && callers[i].1 == depth ==> active_callers[i].2.is_none()
            &&& (callers[i].0 != thread || callers[i].1 != depth) ==> active_callers[i] == callers[i]
        }
    }),
{}

// Truncating registrations made inside the callback does not restore
// the cleared contents. Rebuild only the original matching rows from
// the cells, after the callback edits have been written back.
proof fn rebuild_after_root_mark(
    original: Seq<(usize, Seq<usize>)>, nested: Seq<(usize, Seq<usize>)>,
    stack: usize, cells: Seq<usize>,
)
    ensures ({
        let cleared = replace_host_stack_roots(original, stack, Seq::empty());
        let active = cleared + nested;
        let surviving = active.take(original.len() as int);
        let restored = replace_host_stack_roots(surviving, stack, cells);
        &&& surviving =~= cleared
        &&& restored =~= replace_host_stack_roots(original, stack, cells)
    }),
{
    let cleared = replace_host_stack_roots(original, stack, Seq::empty());
    let surviving = (cleared + nested).take(original.len() as int);
    assert(surviving =~= cleared);
    let restored = replace_host_stack_roots(surviving, stack, cells);
    let expected = replace_host_stack_roots(original, stack, cells);
    assert forall|i: int| 0 <= i < restored.len()
        implies (#[trigger] restored[i]) == expected[i] by {};
}

// The caller's root prefix is owned by an enclosing scope. Only roots
// added after its mark are subject to the handoff or final rollback.
spec fn scoped_callback_mark(caller: Seq<usize>, callback: usize, through_receiver: bool)
    -> Seq<usize> {
    if through_receiver { caller } else { caller.push(callback) }
}

fn handoff_direct_callback_roots(
    roots: &mut Vec<usize>, caller_mark: usize, callback: usize,
)
    requires caller_mark <= old(roots)@.len(), caller_mark < usize::MAX,
    ensures final(roots)@ =~= old(roots)@.take(caller_mark as int).push(callback),
{
    roots.truncate(caller_mark);
    roots.push(callback);
}

// The worker has no guest checkpoint at the transport wait. Reentrant
// request scopes trace the row currently installed, not its entry copy.
proof fn direct_request_uses_live_row(
    caller: Seq<usize>, callback: usize, receiver: usize, arguments: Seq<usize>,
    row: Seq<usize>, upvalues: Seq<usize>, thread: usize, through_receiver: bool,
)
    ensures ({
        let original_target = if through_receiver { receiver } else { callback };
        let before = caller.push(original_target) + arguments;
        let mark = scoped_callback_mark(caller, callback, through_receiver);
        let after_handoff = mark.push(callback);
        let request = after_handoff.push(thread) + row + upvalues;
        &&& before.take(mark.len() as int) =~= mark
        &&& after_handoff =~= if through_receiver {
            caller.push(callback)
        } else {
            caller.push(callback).push(callback)
        }
        &&& request.subrange((after_handoff.len() + 1) as int,
            (after_handoff.len() + 1 + row.len()) as int) =~= row
        &&& request.take(after_handoff.len() as int) =~= after_handoff
    }),
{}

// Empty prefixes bypass the slot view, but the request's original
// snapshot still covers operands that have moved into the callee.
proof fn clear_empty_callback_prefix(
    rows: Seq<(usize, Seq<usize>)>, stack: usize, caller_prefix: Seq<usize>,
    receiver: usize, arguments: Seq<usize>,
)
    requires caller_prefix.len() == 0,
    ensures ({
        let updated = replace_host_stack_roots(rows, stack, Seq::empty());
        let redirected_arguments = seq![receiver] + arguments;
        &&& updated.len() == rows.len()
        &&& forall|i: int| 0 <= i < rows.len() ==> {
            let row = #[trigger] updated[i];
            if rows[i].0 == stack { row == (stack, Seq::<usize>::empty()) }
            else { row == rows[i] }
        }
        &&& redirected_arguments[0] == receiver
        &&& redirected_arguments.drop_first() =~= arguments
    }),
{}

// During cross-thread dispatch the caller's mutable row belongs to
// the parked thread; the other row is rooted as the request stack.
fn park_cross_thread_rows(
    caller: Vec<usize>, other: Vec<usize>, parked_caller: Vec<usize>,
) -> (out: (Vec<usize>, Vec<usize>, Vec<usize>))
    ensures out.0@ == parked_caller@, out.1@ == caller@, out.2@ == other@,
{
    (parked_caller, caller, other)
}

// Edits made through the parked caller's row return to its active
// stack. The refreshed snapshot uses that row, after the exchange.
fn restore_cross_thread_rows(
    parked_caller: Vec<usize>, caller_stash: Vec<usize>, other: Vec<usize>,
) -> (out: (Vec<usize>, Vec<usize>, Vec<usize>))
    ensures out.0@ == parked_caller@, out.1@ == caller_stash@, out.2@ == other@,
{
    (parked_caller, caller_stash, other)
}


// A shared cell contributes a value root until the continuation takes
// its payload. After the move it contributes only nil; the resumed
// stack carries the current values, in the original order.
fn move_continuation_cells(
    slots: &mut Vec<usize>, cells: &mut Vec<usize>, nil: usize,
)
    requires old(slots)@.len() == old(cells)@.len(),
    ensures
        final(slots)@ =~= old(cells)@,
        final(cells)@.len() == old(cells)@.len(),
        forall|i: int| 0 <= i < final(cells)@.len() ==> (#[trigger] final(cells)@[i]) == nil,
{
    let mut i = 0;
    while i < slots.len()
        invariant
            i <= slots@.len() == cells@.len() == old(cells)@.len() == old(slots)@.len(),
            forall|j: int| 0 <= j < i ==> (#[trigger] slots@[j]) == old(cells)@[j],
            forall|j: int| 0 <= j < i ==> (#[trigger] cells@[j]) == nil,
            forall|j: int| i <= j < cells@.len() ==> (#[trigger] cells@[j]) == old(cells)@[j],
        decreases slots@.len() - i,
    {
        let value = cells[i];
        cells.set(i, nil);
        slots.set(i, value);
        i += 1;
    }
}

proof fn continuation_root_sources(
    snapshots: Seq<(usize, Seq<usize>)>, stack: usize, slots: Seq<usize>, values: Seq<usize>,
    is_peer: bool,
)
    ensures ({
        let after = if is_peer {
            replace_host_stack_roots(snapshots, stack, Seq::empty())
        } else { snapshots };
        let added_value_roots = if is_peer { Seq::<usize>::empty() } else { values };
        let session_row = slots + values;
        &&& after.len() == snapshots.len()
        &&& forall|i: int| 0 <= i < snapshots.len() ==> {
            let row = #[trigger] after[i];
            if is_peer && snapshots[i].0 == stack { row == (stack, Seq::<usize>::empty()) }
            else { row == snapshots[i] }
        }
        &&& is_peer ==> added_value_roots.len() == 0
        &&& !is_peer ==> added_value_roots == values
        &&& session_row.take(slots.len() as int) =~= slots
        &&& session_row.skip(slots.len() as int) =~= values
    }),
{}

// Unary arithmetic publishes both the original operand and its duplicate
// before dispatch. Failure keeps both slots, including callback edits.
fn duplicate_operator_operand(slots: &mut Vec<usize>)
    requires old(slots)@.len() > 0, old(slots)@.len() < usize::MAX,
    ensures final(slots)@ =~= old(slots)@.push(old(slots)@.last()),
{
    let operand = slots[slots.len() - 1];
    slots.push(operand);
}

// The caller reads both operands without popping them. Only a
// successful binary operation permits removal of the operand suffix.
fn stage_pair(values:&mut Vec<Vec<u8>>,result:Result<Vec<u8>,()>)
    -> (out:Result<(usize,Vec<u8>),()>)
    requires old(values).len()>=2,
    ensures
        match result {
            Ok(bytes) => {
                &&& out==Ok(((old(values).len()-2) as usize,bytes))
                &&& final(values)@==old(values)@.take(old(values).len()-2)
            }
            Err(_) => out is Err && final(values)@==old(values)@,
        },
{
    let value=result?;
    let first=values.len()-2;
    values.truncate(first);
    Ok((first,value))
}

// API stack projection. Values are bytes or pre-rendered numbers;
// numeric distinguishes an untouched number from its byte spelling.
// strings and flags are the scan projections for ordinary operands.
fn host_window(values:&mut Vec<Vec<u8>>,numeric:&mut Vec<bool>,
               strings:&mut Vec<bool>,flags:&mut Vec<bool>,count:usize) -> (ok:bool)
    requires
        old(values).len()==old(numeric).len(), old(strings).len()==old(values).len(),
        old(flags).len()==old(values).len(), count==0 ==> old(values).len()<usize::MAX,
        count<=old(values).len() ==> ({
            let end=old(values)@.len() as int;
            &&& ordinary(old(strings)@,old(flags)@,end-count,end)
            &&& suffix(old(values)@,end-count,end).len()<=usize::MAX
        }),
    ensures
        ok==(count<=old(values).len()),
        final(values).len()==final(numeric).len(),final(values).len()==final(strings).len(),
        final(values).len()==final(flags).len(),
        !ok ==> final(values)@==old(values)@ && final(numeric)@==old(numeric)@,
        ok ==> ({
            let end=old(values)@.len() as int;
            let base=end-count;
            &&& final(values).len()==base+1
            &&& final(values)@[base]@==suffix(old(values)@,base,end)
            &&& final(numeric)@[base]==(count==1 && old(numeric)@[base])
            &&& final(values)@.take(base)==old(values)@.take(base)
            &&& final(numeric)@.take(base)==old(numeric)@.take(base)
        }),
{
    let Some(base)=values.len().checked_sub(count) else { return false; };
    let ghost init=values@;
    let ghost tags=numeric@;
    let ghost target=suffix(init,base as int,init.len() as int);
    if count==0 {
        values.push(Vec::<u8>::new());
        numeric.push(false);
        strings.push(true);
        flags.push(false);
        assert(values@.take(base as int) =~= init);
        assert(numeric@.take(base as int) =~= tags);
        assert(ordinary(strings@,flags@,base as int,values@.len() as int)) by {
            assert forall |i:int| base<=i<values.len() implies
                (#[trigger] strings@[i] && !flags@[i]) by { assert(i==base); }
        }
    }
    assert(values@.take(base as int) =~= init.take(base as int));
    assert(numeric@.take(base as int) =~= tags.take(base as int));
    assert(suffix(values@,base as int,values@.len() as int)==target);
    while values.len()-base>1
        invariant
            init==old(values)@, tags==old(numeric)@, base+count==init.len(),
            base<values.len(), values.len()==numeric.len(),
            strings.len()==values.len(),flags.len()==values.len(),
            ordinary(strings@,flags@,base as int,values@.len() as int),
            target==suffix(init,base as int,init.len() as int), target.len()<=usize::MAX,
            suffix(values@,base as int,values@.len() as int)==target,
            values@.take(base as int)==init.take(base as int),
            numeric@.take(base as int)==tags.take(base as int),
            count==1 ==> values.len()==base+1,
            values.len()==base+1 ==> numeric@[base as int]==(count==1 && tags[base as int]),
        decreases values.len(),
    {
        let end=values.len();
        let ghost before=values@;
        let ghost old_tags=numeric@;
        let ghost old_strings=strings@;
        let ghost old_flags=flags@;
        let (scan,run)=mixed_run(values,strings,flags,numeric,base,end);
        let (first,bytes)=match scan {
            Scan::Group(first,_) => {
                values.truncate(first);
                (first,run.unwrap())
            }
            Scan::Pair(_) => {
                let mut left=Vec::new();
                left.extend_from_slice(values[end-2].as_slice());
                assert(left@ =~= before[end-2]@);
                left.extend_from_slice(values[end-1].as_slice());
                assert(suffix(before,end-1,end as int)==before[end-1]@);
                assert(left@==suffix(before,end-2,end as int));
                let Ok(pair)=stage_pair(values,Ok(left)) else {
                    assert(false);
                    return false;
                };
                pair
            }
            Scan::Overflow(i) => {
                proof { shorter(before,base as int,i as int,end as int); }
                assert(false);
                return false;
            }
        };
        assert(base<=first && first+2<=end);
        assert(values@ =~= before.take(first as int));
        assert(bytes@==suffix(before,first as int,end as int));
        values.push(bytes);
        assert(values@[first as int]@==suffix(before,first as int,end as int));
        numeric.truncate(first);
        numeric.push(false);
        strings.truncate(first);
        strings.push(true);
        flags.truncate(first);
        flags.push(false);
        proof {
            assert forall |i:int| base<=i<first implies #[trigger] values@[i]==before[i] by {}
            collapse(before,values@,base as int,first as int,end as int);
            assert(values@.take(base as int) =~= before.take(base as int));
            assert(numeric@.take(base as int) =~= old_tags.take(base as int));
            assert forall |i:int| base<=i<values.len() implies
                (#[trigger] strings@[i] && !flags@[i]) by {
                if i<first {
                    assert(base<=i<end);
                    assert(ordinary(old_strings,old_flags,base as int,end as int));
                    ordinary_at(old_strings,old_flags,base as int,end as int,i);
                    assert(old_strings[i] && !old_flags[i]);
                } else {
                    assert(i==first);
                }
            }
        }
    }
    assert(values.len()==base+1);
    assert(values@[base as int]@==target);
    true
}
}

verus! {
proof fn ordinary_at(strings:Seq<bool>,flags:Seq<bool>,base:int,end:int,i:int)
    requires ordinary(strings,flags,base,end), 0<=base<=i<end, end<=strings.len(), end<=flags.len(),
    ensures strings[i], !flags[i],
{assert(strings[i]);}
}
