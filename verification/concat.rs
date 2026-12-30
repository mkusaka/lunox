//! Right-associative CONCAT on a nonempty window of byte strings.
//! No host callbacks, pending metamethod or observable allocation failure.
use vstd::prelude::*;

verus! {
    fn concat_pair(start: usize, end: usize) -> (out: (usize, usize, bool))
        requires start + 2 <= end,
        ensures out.0 + 2 == end, out.1 + 1 == end, start <= out.0,
                out.2 == (start < out.0),
    {
        // START RUST
        (end - 2, end - 1, end > start + 2)
        // END RUST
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
    // Snapshot of read(i): strings[i] distinguishes a byte string from
    // an operand that must be left to the pairwise dispatch.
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
        0<=base<=first<end<=before.len(), after.len()==before.len(),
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
        suffix(final(r)@,base as int,next as int)==suffix(old(r)@,base as int,end as int),
        forall |i:int| 0<=i<old(r).len() && (i<base || i>=end) ==>
            #[trigger] final(r)@[i]==old(r)@[i],
{
    let ghost init=r@;
    if end-base>2 {
        match grouped_step(r,strings,flags,base,end) {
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

fn execute(r:&mut Vec<Vec<u8>>,strings:&Vec<bool>,flags:&Vec<bool>,base:usize,end:usize)
    requires
        base+2<=end<=old(r).len(), strings.len()==old(r).len(), flags.len()==old(r).len(),
        ordinary(strings@,flags@,base as int,end as int),
        suffix(old(r)@,base as int,end as int).len()<=usize::MAX,
    ensures
        final(r).len()==old(r).len(),
        final(r)@[base as int]@==suffix(old(r)@,base as int,end as int),
        forall |i:int| 0<=i<old(r).len() && (i<base || i>=end) ==>
            #[trigger] final(r)@[i]==old(r)@[i],
{
    let ghost init=r@;
    let ghost target=suffix(init,base as int,end as int);
    let mut top=end;
    while top>base+1
        invariant
            init==old(r)@, r@.len()==init.len(), base<top<=end<=r.len(),
            strings.len()==r.len(), flags.len()==r.len(),
            ordinary(strings@,flags@,base as int,end as int),
            target==suffix(init,base as int,end as int), target.len()<=usize::MAX,
            suffix(r@,base as int,top as int)==target,
            forall |i:int| 0<=i<init.len() && (i<base || i>=end) ==> #[trigger] r@[i]==init[i],
        decreases top,
    {
        assert(ordinary(strings@,flags@,base as int,top as int));
        let ghost prior=r@;
        top=visit(r,strings,flags,base,top);
        assert forall |i:int| 0<=i<init.len() && (i<base || i>=end) implies
            #[trigger] r@[i]==init[i] by {
            assert(r@[i]==prior[i]);
            assert(prior[i]==init[i]);
        }
    }
    assert(top==base+1);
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
fn checked_concat(code:&[u32],pc:&mut usize,r:&mut Vec<Vec<u8>>,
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
        &&& !ok ==> final(r)@==old(r)@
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
    execute(r,strings,flags,a,a+b);
    true
}
}
