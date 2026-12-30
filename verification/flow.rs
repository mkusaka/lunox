//! Open-list flow and selected control transfers. The projected decoder
//! groups opcodes with identical behavior here into Other. Failures use
//! static strings. No properties of string allocation are claimed.
use vstd::prelude::*;

verus! {
type Result<T> = core::result::Result<T, &'static str>;

#[derive(Clone,Copy)]
struct Instruction(u32);
#[derive(Clone,Copy,PartialEq,Eq,Structural)]
enum Opcode { Jmp, Call, Tailcall, Return, Setlist, Vararg, Extraarg, Mmbin, Mmbini, Mmbink, Tforloop, Varargprep, Other }

spec fn tag(w:u32) -> u32 { w&127u32 }
spec fn base(w:u32) -> int { ((w>>7)&255u32) as int }
spec fn input(w:u32) -> Option<usize> {
    if 68<=tag(w)<=70 && ((w>>16)&255u32)==0 {
        if tag(w)==70 { Some(base(w) as usize) } else { Some((base(w)+1) as usize) }
    } else if tag(w)==78 && ((w>>16)&63u32)==0 {
        Some((base(w)+1) as usize)
    } else { None }
}
spec fn output(w:u32) -> Option<usize> {
    if tag(w)==69 || ((tag(w)==68 || tag(w)==80) && ((w>>24)&255u32)==0) {
        Some(base(w) as usize)
    } else { None }
}

spec fn bx_of(w:u32) -> int { ((w >> 15) & 131071u32) as int }
spec fn delta(w:u32) -> int { (((w >> 7) & 33554431u32) as int) - 16777215 }

impl Instruction {
    fn opcode(self) -> (op:Result<Opcode>)
        ensures op==match tag(self.0) {
            56 => Ok(Opcode::Jmp),
            46 => Ok(Opcode::Mmbin),
            47 => Ok(Opcode::Mmbini),
            48 => Ok(Opcode::Mmbink),
            77 => Ok(Opcode::Tforloop),
            83 => Ok(Opcode::Varargprep),
            84 => Ok(Opcode::Extraarg),
            68 => Ok(Opcode::Call),
            69 => Ok(Opcode::Tailcall),
            70 => Ok(Opcode::Return),
            78 => Ok(Opcode::Setlist),
            80 => Ok(Opcode::Vararg),
            n if n<85 => Ok(Opcode::Other),
            _ => Err("invalid opcode"),
        },
    {
        match self.0 & 127 {
            56 => Ok(Opcode::Jmp),
            46 => Ok(Opcode::Mmbin),
            47 => Ok(Opcode::Mmbini),
            48 => Ok(Opcode::Mmbink),
            77 => Ok(Opcode::Tforloop),
            83 => Ok(Opcode::Varargprep),
            84 => Ok(Opcode::Extraarg),
            68 => Ok(Opcode::Call),
            69 => Ok(Opcode::Tailcall),
            70 => Ok(Opcode::Return),
            78 => Ok(Opcode::Setlist),
            80 => Ok(Opcode::Vararg),
            n if n<85 => Ok(Opcode::Other),
            _ => Err("invalid opcode"),
        }
    }

    fn bx(self) -> (n:usize)
        ensures n == bx_of(self.0),
    {
        ((self.0 >> 15) & 131071) as usize
    }
    fn ax(self) -> (n:usize)
        ensures n == delta(self.0) + 16777215,
    {
        ((self.0 >> 7) & 33554431) as usize
    }
    fn sj(self) -> (n:i64)
        ensures n == delta(self.0),
    {
        self.ax() as i64 - 16777215
    }

    fn a(self) -> (n:usize)
        ensures n==base(self.0),
    {
        ((self.0 >> 7) & 255) as usize
    }

    fn b(self) -> (n:usize)
        ensures n==((self.0>>16)&255u32) as int,
    {
        ((self.0 >> 16) & 255) as usize
    }

    fn c(self) -> (n:usize)
        ensures n==((self.0>>24)&255u32) as int,
    {
        ((self.0 >> 24) & 255) as usize
    }

    fn vb(self) -> (n:usize)
        ensures n==((self.0>>16)&63u32) as int,
    {
        ((self.0 >> 16) & 63) as usize
    }
}

    fn top_flow(word: Instruction) -> (out: Result<(Option<usize>, Option<usize>)>)
        ensures
            out.is_ok()==(tag(word.0)<85),
            out.is_ok() ==> out.unwrap()==(input(word.0),output(word.0)),
    {
        proof {
            let w=word.0;
            assert(((w>>7)&255u32)<=255u32) by(bit_vector);
        }
        // START RUST
        let op = word.opcode()?;
        let input = match op {
            Opcode::Return if word.b() == 0 => Some(word.a()),
            Opcode::Call | Opcode::Tailcall => (word.b() == 0).then_some(word.a() + 1),
            Opcode::Setlist if word.vb() == 0 => Some(word.a() + 1),
            _ => None,
        };
        let output = match op {
            Opcode::Call | Opcode::Vararg => (word.c() == 0).then_some(word.a()),
            // Upstream emits a fallback RETURN after a tail call.
            Opcode::Tailcall => Some(word.a()),
            _ => None,
        };
        Ok((input, output))
        // END RUST
    }

    pub(crate) fn advance_top(
        previous: Option<usize>,
        word: Instruction,
    ) -> (out: std::result::Result<Option<usize>, &'static str>)
        ensures
            out.is_ok()==(tag(word.0)<85 && previous.is_some()==input(word.0).is_some()
                && (input(word.0).is_some() ==> previous.unwrap()>=input(word.0).unwrap())),
            out.is_ok() ==> out.unwrap()==output(word.0),
    {
        // START RUST
        let (input, output) = top_flow(word).map_err(|_| "invalid opcode")?;
        match (previous, input) {
            (None, None) => Ok(output),
            (Some(base), Some(start)) if base >= start => Ok(output),
            (Some(_), None) => Err("unused open results"),
            _ => Err("missing open results"),
        }
        // END RUST
    }

spec fn entry(w:u32) -> bool {
    tag(w)<85 && input(w).is_none() && !(46<=tag(w)<=48)
        && tag(w)!=77 && tag(w)!=83 && tag(w)!=84
}

    pub(crate) fn check_entry(dest: Instruction) -> (out: std::result::Result<(), &'static str>)
        ensures
            out.is_ok()==entry(dest.0),
    {
        // START RUST
        if top_flow(dest).map_err(|_| "invalid opcode")?.0.is_some() {
            return Err("branch skips open result producer");
        }
        match dest.opcode().map_err(|_| "invalid opcode")? {
            Opcode::Extraarg | Opcode::Mmbin | Opcode::Mmbink | Opcode::Mmbini | Opcode::Tforloop => {
                Err("branch into instruction pair")
            }
            Opcode::Varargprep => Err("branch into variadic prologue"),
            _ => Ok(()),
        }
        // END RUST
    }

spec fn prior(code:Seq<u32>,i:int) -> Option<usize> {
    if i==0 { None } else { output(code[i-1]) }
}

spec fn linked(code:Seq<u32>,i:int) -> bool {
    let incoming=prior(code,i);
    let start=input(code[i]);
    &&& tag(code[i])<85
    &&& incoming.is_some()==start.is_some()
    &&& start.is_some() ==> start.unwrap()<=incoming.unwrap()
}

spec fn admitted(code:Seq<u32>,count:int) -> bool {
    forall |i:int| 0<=i<count ==> #[trigger] linked(code,i)
}

// The terminal TAILCALL producer may have no following consumer.
fn scan(code:&Vec<u32>) -> (ok:bool)
    ensures ok==admitted(code@,code.len() as int),
{
    let mut pc=0usize;
    let mut pending=None;
    while pc<code.len()
        invariant
            pc<=code.len(), admitted(code@,pc as int),
            pending==prior(code@,pc as int),
        decreases code.len()-pc,
    {
        let word=Instruction(code[pc]);
        let Ok(output)=advance_top(pending,word) else {
            assert(!linked(code@,pc as int));
            return false;
        };
        assert(linked(code@,pc as int));
        pending=output;
        pc+=1;
    }
    true
}

// The structural pass consumes EXTRAARG or MMBIN* with the preceding
// instruction. Suffixes have no top effect and every two-word
// instruction (including open SETLIST) leaves no pending top.
spec fn wide(w:u32) -> bool {
    let op=tag(w);
    op==4 || op==19 || 21<=op<=45 || (op==78 && (w&32768u32)!=0)
}

spec fn suffix(w:u32) -> bool {
    tag(w)==84 || 46<=tag(w)<=48
}

spec fn paired(code:Seq<u32>,i:int) -> bool {
    &&& suffix(code[i])==(i>0 && wide(code[i-1]))
    &&& wide(code[i]) ==> i+1<code.len()
}

spec fn shaped(code:Seq<u32>) -> bool {
    forall |i:int| 0<=i<code.len() ==> #[trigger] paired(code,i)
}

// One local contract for check_op. Zero denotes an error. No condition
// on the word before a successful start is assumed. The proof below
// derives the global uniqueness of suffix ownership during the scan.
spec fn checked(code:Seq<u32>,widths:Seq<usize>,i:int) -> bool {
    widths[i]==0 || (
        !suffix(code[i]) &&
        if wide(code[i]) {
            widths[i]==2 && i+1<code.len() && suffix(code[i+1])
        } else {
            widths[i]==1
        }
    )
}

spec fn expected_extension(w:u32) -> u32 {
    let op=tag(w);
    if op==4 || op==19 || op==78 { 84 }
    else if 34<=op<=45 { 46 }
    else if 22<=op<=31 { 48 }
    else { 47 }
}

    fn instruction_width(code: &[u32], pc: usize) -> (out: Option<usize>)
        ensures
            out.is_some()==(pc<code.len() && tag(code@[pc as int])<85
                && !suffix(code@[pc as int])
                && (!wide(code@[pc as int]) || (pc+1<code.len()
                    && tag(code@[pc+1])==expected_extension(code@[pc as int])))),
            out.is_some() ==> pc<code.len() && tag(code@[pc as int])<85
                && !suffix(code@[pc as int]) &&
                (if wide(code@[pc as int]) {
                    out==Some(2usize) && pc+1<code.len() && suffix(code@[pc+1])
                } else { out==Some(1usize) }),
    {
        assert(code.len()<=usize::MAX);
        // START RUST
        let word = *code.get(pc)?;
        let tag = word & 127;
        if tag >= 84 || matches!(tag, 46..=48) {
            return None;
        }
        let suffix = match tag {
            4 | 19 => 84,
            78 if word & 32768 != 0 => 84,
            21 | 32 | 33 => 47,
            22..=31 => 48,
            34..=45 => 46,
            _ => return Some(1),
        };
        let next = *code.get(pc + 1)?;
        if next & 127 == suffix { Some(2) } else { None }
        // END RUST
    }

spec fn starts_ok(code:Seq<u32>,widths:Seq<usize>) -> bool {
    forall |i:int| 0<=i<code.len() && !suffix(code[i]) ==> #[trigger] widths[i]>0
}

fn scan_raw(code:&Vec<u32>,widths:&Vec<usize>) -> (ok:bool)
    requires
        widths.len()==code.len(),
        forall |i:int| 0<=i<code.len() ==> #[trigger] checked(code@,widths@,i),
    ensures ok==(admitted(code@,code.len() as int) && shaped(code@) && starts_ok(code@,widths@)),
{
    let mut pc=0usize;
    let mut pending=None;
    while pc<code.len()
        invariant
            widths.len()==code.len(),
            forall |j:int| 0<=j<code.len() ==> #[trigger] checked(code@,widths@,j),
            pc<=code.len(), admitted(code@,pc as int),
            pc>0 ==> !wide(code@[pc-1]),
            forall |j:int| 0<=j<pc ==> #[trigger] paired(code@,j),
            forall |j:int| 0<=j<pc && !suffix(code@[j]) ==> #[trigger] widths@[j]>0,
            pending==prior(code@,pc as int),
        decreases code.len()-pc,
    {
        let word=Instruction(code[pc]);
        let Ok(next)=advance_top(pending,word) else {
            assert(!linked(code@,pc as int));
            return false;
        };
        assert(linked(code@,pc as int));
        let width=widths[pc];
        if width==0 {
            proof {
                if suffix(code@[pc as int]) {
                    assert(!paired(code@,pc as int));
                }
            }
            return false;
        }
        assert(checked(code@,widths@,pc as int));
        assert(paired(code@,pc as int));
        if width==2 {
            assert(wide(word.0));
            assert(next.is_none());
            assert(suffix(code@[pc+1]));
            assert(paired(code@,pc+1));
            assert(linked(code@,pc+1));
            assert(!wide(code@[pc+1]));
        }
        pending=next;
        pc+=width;
    }
    true
}

    fn needs_successor(word: u32) -> (out: bool)
        ensures out==(tag(word)!=56 && !(69<=tag(word)<=72)),
    {
        // START RUST
        !matches!(word & 127, 56 | 69..=72)
        // END RUST
    }

spec fn complete_word(code:Seq<u32>,i:int) -> bool {
    &&& tag(code[i])<85
    &&& wide(code[i]) ==> i+1<code.len() && tag(code[i+1])==expected_extension(code[i])
}

spec fn sequential(code:Seq<u32>,i:int) -> bool {
    let op=tag(code[i]);
    op!=56 && !(69<=op<=72) ==> i+(if wide(code[i]) { 2int } else { 1int })<code.len()
}

// Success of the remaining operand checks can only restrict admission.
// This model materializes local decisions for the proof. The runtime
// computes widths only at PCs that the scanner actually visits.
fn checked_scan(code:&Vec<u32>,operands:&Vec<bool>) -> (ok:bool)
    requires operands.len()==code.len(),
    ensures ok ==> code.len()>0 && admitted(code@,code.len() as int) && shaped(code@)
        && (forall |i:int| 0<=i<code.len() && !suffix(code@[i]) ==> #[trigger] complete_word(code@,i))
        && (forall |i:int| 0<=i<code.len() && !suffix(code@[i]) ==> #[trigger] sequential(code@,i))
        && (forall |i:int| 0<=i<code.len() ==> #[trigger] local_edges(code@,i))
        && (forall |i:int| 0<=i<code.len() ==> #[trigger] safe_edges(code@,i))
        && (forall |i:int| 0<=i<code.len() && !suffix(code@[i]) ==> #[trigger] operands@[i]),
{
    if code.len()==0 { return false; }
    let mut widths:Vec<usize>=Vec::new();
    let mut i=0usize;
    while i<code.len()
        invariant
            operands.len()==code.len(), widths.len()==i, i<=code.len(),
            forall |j:int| 0<=j<i && #[trigger] widths@[j]>0 ==> complete_word(code@,j),
            forall |j:int| 0<=j<i && #[trigger] widths@[j]>0 ==> sequential(code@,j),
            forall |j:int| 0<=j<i ==> #[trigger] local_edges(code@,j),
            forall |j:int| 0<=j<i ==> #[trigger] checked(code@,widths@,j),
            forall |j:int| 0<=j<i && #[trigger] widths@[j]>0 ==> operands@[j],
        decreases code.len()-i,
    {
        if verify_edges(code.as_slice(),i).is_err() { return false; }
        let width=if operands[i] {
            instruction_width(code.as_slice(),i).unwrap_or(0)
        } else { 0 };
        if width>0 && needs_successor(code[i]) && width>=code.len()-i { return false; }
        assert(width>0 ==> complete_word(code@,i as int));
        assert(width>0 ==> sequential(code@,i as int));
        let ghost prior=widths@;
        widths.push(width);
        assert forall |j:int| 0<=j<=i implies #[trigger] checked(code@,widths@,j) by {
            if j<i { assert(checked(code@,prior,j)); }
        }
        i+=1;
    }
    assert forall |k:int| 0<=k<code.len() implies #[trigger] safe_edges(code@,k) by {
        compose_edges(code@,k);
    }
    let result=scan_raw(code,&widths);
    if result {
        assert forall |j:int| 0<=j<code.len() && !suffix(code@[j]) implies
            #[trigger] complete_word(code@,j) by { assert(widths@[j]>0); }
        assert forall |j:int| 0<=j<code.len() && !suffix(code@[j]) implies
            #[trigger] sequential(code@,j) by { assert(widths@[j]>0); }
        assert forall |j:int| 0<=j<code.len() && !suffix(code@[j]) implies
            #[trigger] operands@[j] by { assert(widths@[j]>0); }
    }
    result
}

// An open producer always establishes a top at or beyond the requested
// input, even if it returns zero values. The fixed prefix is retained.
proof fn consumer_range(code:Seq<u32>,i:int,n:nat)
    requires
        admitted(code,code.len() as int), 0<=i<code.len(), input(code[i]).is_some(),
    ensures
        i>0, output(code[i-1]).is_some(),
        input(code[i]).unwrap()+n<=output(code[i-1]).unwrap()+n,
{
    assert(linked(code,i));
}

    fn result_end(top: &mut Option<usize>, start: usize, count: usize) -> (out: Option<usize>)
        ensures
            count == 0 ==> out == *old(top) && final(top).is_none(),
            count != 0 ==> *final(top) == *old(top) && match out {
                Some(end) => end == start + count - 1,
                None => start + count - 1 > usize::MAX,
            },
    {
        // START RUST
        if count == 0 {
            top.take()
        } else {
            start.checked_add(count - 1)
        }
        // END RUST
    }

    fn open_top(start: usize, results: usize) -> (out: Option<usize>)
        ensures
            out.is_some()==(start+results<=usize::MAX),
            out.is_some() ==> out.unwrap()==start+results,
    {
        // START RUST
        start.checked_add(results)
        // END RUST
    }

// Each row is a raw PC and the actual number of
// returned values. A row includes the resolution of any suspension
// before its successor executes. Only successful stores are modeled.
spec fn permitted(code:Seq<u32>,path:Seq<(usize,usize)>,i:int) -> bool {
    let pc=path[i].0 as int;
    let produces=output(code[pc]);
    &&& pc<code.len()
    &&& produces.is_some() ==> produces.unwrap()+path[i].1<=usize::MAX
    &&& if i==0 {
        pc==0
    } else {
        let before=path[i-1].0 as int;
        let op=tag(code[before]);
        // Overapproximate the choice of jump distance, but not its
        // origin class or the checked destination restrictions.
        let branch=op==6 || 56<=op<=67 || 73<=op<=75 || op==77;
        pc==before+(if wide(code[before]) { 2int } else { 1int })
            || (branch && entry(code[pc]))
    }
}

// In the presence of arbitrary backwards branches, a consumer can
// only receive the immediately preceding dynamic producer's results.
// No assumption about the top at a consumer appears in permitted.
fn run_tops(code:&Vec<u32>,path:&Vec<(usize,usize)>)
    requires
        shaped(code@), admitted(code@,code.len() as int),
        forall |i:int| 0<=i<path.len() ==> #[trigger] permitted(code@,path@,i),
{
    let mut i=0usize;
    let mut top:Option<usize>=None;
    while i<path.len()
        invariant
            i<=path.len(),
            shaped(code@), admitted(code@,code.len() as int),
            forall |j:int| 0<=j<path.len() ==> #[trigger] permitted(code@,path@,j),
            i==0 ==> top.is_none(),
            i>0 ==> {
                let previous=path@[i-1];
                let produced=output(code@[previous.0 as int]);
                &&& top.is_some()==produced.is_some()
                &&& top.is_some() ==> top.unwrap()==produced.unwrap()+previous.1
            },
        decreases path.len()-i,
    {
        assert(permitted(code@,path@,i as int));
        let (pc,results)=path[i];
        assert(linked(code@,pc as int));
        assert(paired(code@,pc as int));
        proof {
            if i>0 {
                assert(permitted(code@,path@,i-1));
                let before=path@[i-1].0 as int;
                if wide(code@[before]) {
                    assert(paired(code@,before+1));
                    assert(suffix(code@[before+1]));
                    assert(!wide(code@[before+1]));
                }
            }
        }
        assert(!suffix(code@[pc as int]));
        let (consumer,producer)=top_flow(Instruction(code[pc])).unwrap();
        if let Some(start)=consumer {
            assert(i>0);
            assert(permitted(code@,path@,i-1));
            let ghost previous=path@[i-1];
            assert(!wide(code@[pc-1]));
            assert(!suffix(code@[pc-1]));
            assert(pc==previous.0+1);
            let ghost base=output(code@[previous.0 as int]).unwrap();
            assert(start<=base);
            let end=result_end(&mut top,start,0).unwrap();
            assert(start<=end);
            assert(end-start==base-start+previous.1);
        }
        assert(top.is_none());
        if let Some(base)=producer {
            top=Some(open_top(base,results).unwrap());
        }
        i+=1;
    }
}

mod validate {
    pub(crate) use crate::branch_target;
}

    pub(crate) fn branch_target(next: usize, offset: i64, code_len: usize) -> (out: Option<usize>)
        ensures match out {
            Some(pc) => pc == next + offset && pc < code_len,
            None => next + offset < 0 || next + offset >= code_len,
        },
    {
        // START RUST
        let distance = usize::try_from(offset.abs_diff(0)).ok()?;
        let pc = if offset < 0 {
            next.checked_sub(distance)?
        } else {
            next.checked_add(distance)?
        };
        (pc < code_len).then_some(pc)
        // END RUST
    }

    pub(crate) fn loop_matches(prep: Instruction, tail: Instruction, generic: bool) -> (out: bool)
        ensures
            out==(base(prep.0)==base(tail.0)
                && bx_of(prep.0)+(if generic {2int} else {1int})==bx_of(tail.0)),
    {
        proof {
            let w=prep.0;
            assert(((w>>15)&131071u32)<=131071u32) by(bit_vector);
        }
        // START RUST
        prep.a() == tail.a() && prep.bx() + if generic { 2 } else { 1 } == tail.bx()
        // END RUST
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

    fn fetch_extra(code: &[u32], pc: &mut usize) -> (out: Result<usize>)
        ensures
            out.is_ok()==(*old(pc)<code.len() && tag(code@[*old(pc) as int])==84),
            out.is_ok() ==> out.unwrap()==delta(code@[*old(pc) as int])+16777215,
            *final(pc)==*old(pc)+(if *old(pc)<code.len() {1int} else {0int}),
    {
        // START RUST
        let word = fetch_word(code, pc).ok_or("missing instruction")?;
        if word.opcode()? != Opcode::Extraarg {
            return Err("expected EXTRAARG".into());
        }
        Ok(word.ax())
        // END RUST
    }

    fn fetch_arithmetic(code: &[u32], pc: &mut usize) -> (out: Result<Instruction>)
        ensures
            out.is_ok()==(*old(pc)<code.len() && 46<=tag(code@[*old(pc) as int])<=48),
            out.is_ok() ==> out.unwrap().0==code@[*old(pc) as int],
            *final(pc)==*old(pc)+(if *old(pc)<code.len() {1int} else {0int}),
    {
        // START RUST
        let helper = fetch_word(code, pc).ok_or("missing instruction")?;
        if !matches!(
            helper.opcode()?,
            Opcode::Mmbin | Opcode::Mmbini | Opcode::Mmbink
        ) {
            return Err("arithmetic opcode missing metamethod instruction".into());
        }
        Ok(helper)
        // END RUST
    }

    fn jump_pc(pc: &mut usize, len: usize, offset: i64) -> (out: Result<()>)
        ensures
            out.is_ok()==(0<=*old(pc)+offset<len),
            out.is_ok() ==> *final(pc)==*old(pc)+offset,
            out.is_err() ==> *final(pc)==*old(pc),
    {
        // START RUST
        *pc = crate::validate::branch_target(*pc, offset, len).ok_or("invalid jump target")?;
        Ok(())
        // END RUST
    }

    fn paired_jump(code: &[u32], pc: &mut usize) -> (out: Result<()>)
        ensures
            out.is_ok()==(*old(pc)<code.len() && tag(code@[*old(pc) as int])==56
                && 0<=*old(pc)+1+delta(code@[*old(pc) as int])<code.len()),
            out.is_ok() ==> *final(pc)==*old(pc)+1+delta(code@[*old(pc) as int]),
            out.is_err() ==> *final(pc)==*old(pc)+(if *old(pc)<code.len() {1int} else {0int}),
    {
        // START RUST
        let branch = fetch_word(code, pc).ok_or("missing instruction")?;
        if branch.opcode()? != Opcode::Jmp {
            return Err("expected conditional jump".into());
        }
        jump_pc(pc, code.len(), branch.sj())
        // END RUST
    }

// Execution of a comparison after the opcode fetch. The caller has
// already selected the branch outcome, possibly after a suspension.
// A successful return includes the validator's target check.
fn conditional_edge(code:&[u32],pc:&mut usize,take:bool) -> (out:Result<()>)
    requires *old(pc)<code.len(), tag(code@[*old(pc) as int])==56,
    ensures
        out.is_ok()=={
            let next=*old(pc)+1+(if take { delta(code@[*old(pc) as int]) } else { 0int });
            0<=next<code.len() && entry(code@[next])
        },
        out.is_ok() ==> *final(pc)==*old(pc)+1+
            (if take { delta(code@[*old(pc) as int]) } else { 0int }),
        out.is_ok() ==> input(code@[*final(pc) as int]).is_none(),
{
    if take {
        paired_jump(code,pc)?;
    } else {
        jump_pc(pc,code.len(),1)?;
    }
    check_entry(Instruction(code[*pc]))
}

// Both directions use post-fetch PCs. The forward target of a generic
// loop is the call preceding its tail, even for an empty loop body.
fn loop_edges(prep:Instruction,tail:Instruction,generic:bool,header:usize,len:usize)
    requires header+bx_of(tail.0)+1<len,
{
    if !loop_matches(prep,tail,generic) {
        return;
    }
    let mut forward=header+1;
    let mut backward=header+tail.bx()+1;
    let extra=if generic { 0i64 } else { 1i64 };
    jump_pc(&mut forward,len,prep.bx() as i64+extra).unwrap();
    jump_pc(&mut backward,len,-(tail.bx() as i64)).unwrap();
    assert(forward==header+bx_of(tail.0)+(if generic { -1int } else { 1int }));
    assert(backward==header+1);
}
}

#[path = "fragments/continuation.rs"]
mod continuation;

#[path = "prototype.rs"]
mod prototype;
use prototype::Node;

verus! {
spec fn body_ok(p:&Node) -> bool {
    &&& p.code.len()>0
    &&& forall |i:int| 0<=i<p.code.len() && !suffix(p.code@[i]) ==> #[trigger] complete_word(p.code@,i)
    &&& forall |i:int| 0<=i<p.code.len() && !suffix(p.code@[i]) ==> #[trigger] sequential(p.code@,i)
    &&& admitted(p.code@,p.code.len() as int)
    &&& shaped(p.code@)
    &&& forall |i:int| 0<=i<p.code.len() ==> #[trigger] local_edges(p.code@,i)
    &&& forall |i:int| 0<=i<p.code.len() ==> #[trigger] safe_edges(p.code@,i)
    &&& p.flags!=0 ==> p.code.len()>0 && tag(p.code@[0])==83
    &&& p.operands.len()==p.code.len()
    &&& forall |i:int| 0<=i<p.code.len() && !suffix(p.code@[i]) ==> #[trigger] p.operands@[i]
}

spec fn bodies(p:&Node,budget:nat) -> bool
    decreases budget,
{
    &&& budget>0
    &&& body_ok(p)
    &&& forall |i:int| 0<=i<p.children.len() ==>
        bodies(&p.children@[i],(budget-1) as nat)
}

// Validation interleaves the descriptor checks and scans. Neither
// mutates the prototype, so successful validation supplies both facts.
fn scan_bodies(p:&Node,depth:usize) -> (ok:bool)
    requires depth<=101,
    ensures ok ==> bodies(p,(101-depth) as nat),
    decreases 101-depth,
{
    if depth>100 || p.code.len()!=p.operands.len() { return false; }
    if p.flags!=0 && (p.code.len()==0 || p.code[0]&127!=83) { return false; }
    if !checked_scan(&p.code,&p.operands) { return false; }
    assert(body_ok(p));
    let mut i=0usize;
    while i<p.children.len()
        invariant
            depth<=100, body_ok(p), i<=p.children.len(),
            forall |k:int| 0<=k<i ==> bodies(&p.children@[k],(100-depth) as nat),
        decreases p.children.len()-i,
    {
        if !scan_bodies(&p.children[i],depth+1) { return false; }
        i+=1;
    }
    true
}

fn validate_tree(p:&Node) -> (ok:bool)
    ensures ok ==> prototype::sound(p,101) && bodies(p,101),
{
    prototype::check_tree(p,0) && scan_bodies(p,0)
}

spec fn descendant<'a>(p:&'a Node,path:Seq<usize>) -> Option<&'a Node>
    decreases path.len(),
{
    if path.len()==0 { Some(p) }
    else if path.first()>=p.children.len() { None }
    else { descendant(&p.children@[path.first() as int],path.drop_first()) }
}

proof fn selected_body(p:&Node,path:Seq<usize>,budget:nat)
    requires bodies(p,budget),descendant(p,path).is_some(),
    ensures body_ok(descendant(p,path).unwrap()),path.len()<budget,
    decreases path.len(),
{
    if path.len()>0 {
        let i=path.first() as int;
        assert(bodies(&p.children@[i],(budget-1) as nat));
        selected_body(&p.children@[i],path.drop_first(),(budget-1) as nat);
    }
}
}

// Resolve a nested function by its sequence of CLOSURE child indices.
// A permitted trace may revisit a PC arbitrarily often. No static
// unrolling bound is imposed on the number of executed instructions.
verus! {
// Numeric destinations are derived from the words. There is no
// hypothesis about the contents of a branch destination.
spec fn follows_word(code:Seq<u32>,path:Seq<(usize,usize)>,i:int) -> bool {
    let pc=path[i].0 as int;
    &&& output(code[pc]).is_some() ==> output(code[pc]).unwrap()+path[i].1<=usize::MAX
    &&& if i==0 { pc==0 } else {
        let prev=path[i-1].0 as int;
        edge(code,prev,pc)
    }
}

// Induct on the executed prefix. Neither in-bounds PCs nor avoidance
// of auxiliary words is part of the input transition relation.
proof fn trace_prefix(node:&Node,path:Seq<(usize,usize)>,n:nat)
    requires
        body_ok(node), n<=path.len(),
        forall |i:int| 0<=i<path.len() ==> #[trigger] follows_word(node.code@,path,i),
    ensures
        forall |i:int| 0<=i<n ==> #[trigger] permitted(node.code@,path,i)
            && !suffix(node.code@[path[i].0 as int]),
    decreases n,
{
    if n==0 { return; }
    trace_prefix(node,path,(n-1) as nat);
    let k=n-1;
    let code=node.code@;
    let pc=path[k].0 as int;
    assert(follows_word(code,path,k));
    if k>0 {
        let prev=path[k-1].0 as int;
        assert(permitted(code,path,k-1));
        assert(safe_edges(code,prev));
        if transfers(code,prev,pc) {
            assert(entry(code[pc]));
        } else {
            assert(sequential(code,prev));
            assert(pc<code.len());
            if wide(code[prev]) { assert(paired(code,prev+1)); }
            assert(paired(code,pc));
        }
    } else {
        assert(paired(code,0));
    }
    assert(!suffix(code[pc]));
    assert(permitted(code,path,k));
    assert forall |i:int| 0<=i<n implies #[trigger] permitted(node.code@,path,i)
        && !suffix(node.code@[path[i].0 as int]) by {
        if i<k { assert(permitted(node.code@,path,i)); } else { assert(i==k); }
    }
}

fn nested_trace(root:&Node,indices:&[usize],trace:&Vec<(usize,usize)>)
    requires
        prototype::sound(root,101), bodies(root,101),
        descendant(root,indices@).is_some(),
        forall |i:int| 0<=i<trace.len() ==> #[trigger] follows_word(
            descendant(root,indices@).unwrap().code@,trace@,i),
{
    proof { selected_body(root,indices@,101); }
    let mut node=root;
    assert(indices@.skip(0) =~= indices@);
    let mut i=0usize;
    while i<indices.len()
        invariant
            i<=indices.len(),
            descendant(root,indices@).is_some(),
            descendant(node,indices@.skip(i as int))==descendant(root,indices@),
        decreases indices.len()-i,
    {
        let ghost rest=indices@.skip(i as int);
        assert(rest.first()==indices@[i as int]);
        assert(rest.drop_first() =~= indices@.skip(i+1));
        node=&node.children[indices[i]];
        i+=1;
    }
    assert(indices@.skip(i as int).len()==0);
    assert(descendant(root,indices@)==Some(node));
    let ghost code=node.code@;
    proof { trace_prefix(node,trace@,trace.len() as nat); }
    run_tops(&node.code,trace);
}
}

verus! {
    fn target(code: &[u32], next: usize, offset: i64) -> (out: std::result::Result<(), &'static str>)
        ensures out.is_ok()==(0<=next+offset<code.len() && entry(code@[next+offset])),
    {
        // START RUST
        let pc = branch_target(next, offset, code.len()).ok_or("invalid branch target")?;
        check_entry(Instruction(code[pc]))
        // END RUST
    }

// A concrete taken edge, or the skip when a condition fails. The JMP
// following a test is itself a checked instruction. The two post-fetch
// bases differ by one word.
spec fn transfers(code:Seq<u32>,i:int,j:int) -> bool {
    let w=code[i];
    let op=tag(w);
    if op==6 { j==i+2 }
    else if op==56 { j==i+1+delta(w) }
    else if 57<=op<=67 {
        i+1<code.len() && tag(code[i+1])==56 &&
            (j==i+2 || j==i+2+delta(code[i+1]))
    } else if op==73 || op==77 { j==i+1-bx_of(w) }
    else if op==74 { j==i+2+bx_of(w) }
    else if op==75 { j==i+1+bx_of(w) }
    else { false }
}

spec fn safe_edges(code:Seq<u32>,i:int) -> bool {
    forall |j:int| #[trigger] transfers(code,i,j) ==> 0<=j<code.len() && entry(code[j])
}

spec fn local_edges(code:Seq<u32>,i:int) -> bool {
    if 57<=tag(code[i])<=67 {
        i+2<code.len() && entry(code[i+2]) && tag(code[i+1])==56
    } else { safe_edges(code,i) }
}

proof fn compose_edges(code:Seq<u32>,i:int)
    requires 0<=i<code.len(), forall |j:int| 0<=j<code.len() ==> #[trigger] local_edges(code,j),
    ensures safe_edges(code,i),
{
    assert(local_edges(code,i));
    if 57<=tag(code[i])<=67 {
        assert(local_edges(code,i+1));
        assert(safe_edges(code,i+1));
        assert forall |j:int| #[trigger] transfers(code,i,j) implies 0<=j<code.len() && entry(code[j]) by {
            if j!=i+2 { assert(transfers(code,i+1,j)); }
        }
    }
}

    fn verify_edges(code: &[u32], i: usize) -> (out: std::result::Result<(), &'static str>)
        requires i<code.len(),
        ensures out.is_ok() ==> local_edges(code@,i as int),
    {
        assert(code.len()<=usize::MAX);
        // START RUST
        let w = Instruction(code[i]);
        let next = i + 1;
        match w.0 & 127 {
            6 => target(code, next, 1)?,
            56 => target(code, next, w.sj())?,
            57..=67 => {
                target(code, next, 1)?;
                if code[next] & 127 != 56 {
                    return Err("missing JMP");
                }
            }
            73 | 77 => target(code, next, -(w.bx() as i64))?,
            74 => target(code, next, w.bx() as i64 + 1)?,
            75 => target(code, next, w.bx() as i64)?,
            _ => {}
        }
        Ok(())
        // END RUST
    }
}

// Project the unbatched interpreter onto its program counter. The
// outcome of a test (possibly a resumed one) or loop is supplied by
// the caller. No destination PC or instruction length is supplied.
verus! {
spec fn open_return(code:Seq<u32>,pc:int,a:int) -> bool {
    &&& 0<=pc<code.len()
    &&& tag(code[pc])==70
    &&& base(code[pc])==a
    &&& ((code[pc]>>16)&255u32)==0
}

    fn native_tail_return(code: &[u32], pc: usize, base: usize) -> (out: Result<bool>)
        ensures
            out.is_ok()==(pc>=code.len() || tag(code@[pc as int])<85),
            out.is_ok() ==> out.unwrap()==open_return(code@,pc as int,base as int),
    {
        // START RUST
        let Some(&word) = code.get(pc) else {
            return Ok(false);
        };
        let ret = Instruction(word);
        Ok(ret.opcode()? == Opcode::Return && ret.a() == base && ret.b() == 0)
        // END RUST
    }

spec fn edge(code:Seq<u32>,i:int,j:int) -> bool {
    let op=tag(code[i]);
    let can_continue=op!=6 && !(56<=op<=67) && !(69<=op<=72) && op!=75;
    (can_continue && j==i+(if wide(code[i]) { 2int } else { 1int }))
        || (op==69 && j==i+1 && open_return(code,j,base(code[i])))
        || transfers(code,i,j)
}

fn dispatch_pc(node:&Node,start:usize,take:bool) -> (dest:Option<usize>)
    requires body_ok(node), start<node.code.len(), !suffix(node.code@[start as int]),
    ensures
        dest.is_none()=={
            let w=node.code@[start as int];
            70<=tag(w)<=72 || (tag(w)==69 && !(take && open_return(node.code@,start+1,base(w))))
        },
        dest.is_some() ==> edge(node.code@,start as int,dest.unwrap() as int),
        dest.is_some() ==> dest.unwrap()<node.code.len()
            && !suffix(node.code@[dest.unwrap() as int]),
{
    let code=node.code.as_slice();
    let ghost i=start as int;
    let ghost c=code@;
    assert(safe_edges(c,i));
    assert(sequential(c,i));
    assert(paired(c,i));
    let mut pc=start;
    let ins=fetch_word(code,&mut pc).unwrap();
    let op=ins.0&127;
    match op {
        70..=72 => return None,
        69 => {
            // For TAILCALL the decision denotes a native callee.
            if !take { return None; }
            if pc<code.len() { assert(linked(c,i+1)); }
            if !native_tail_return(code,pc,ins.a()).unwrap() { return None; }
            assert(open_return(c,i+1,base(ins.0)));
        }
        6 => {
            assert(transfers(c,i,i+2));
            jump_pc(&mut pc,code.len(),1).unwrap();
        }
        56 => {
            assert(transfers(c,i,i+1+delta(ins.0)));
            jump_pc(&mut pc,code.len(),ins.sj()).unwrap();
        }
        57..=67 => {
            // A conditional has a required JMP. Its presence comes
            // from the local validator, independently of the outcome.
            assert(local_edges(c,i));
            assert(transfers(c,i,i+2));
            assert(transfers(c,i,i+2+delta(c[i+1])));
            conditional_edge(code,&mut pc,take).unwrap();
        }
        _ if (op==73 || op==77) && take => {
            assert(transfers(c,i,i+1-bx_of(ins.0)));
            jump_pc(&mut pc,code.len(),-(ins.bx() as i64)).unwrap();
        }
        74 if take => {
            assert(transfers(c,i,i+2+bx_of(ins.0)));
            jump_pc(&mut pc,code.len(),ins.bx() as i64+1).unwrap();
        }
        75 => {
            assert(transfers(c,i,i+1+bx_of(ins.0)));
            jump_pc(&mut pc,code.len(),ins.bx() as i64).unwrap();
        }
        _ => {
            assert(complete_word(c,i));
            if op==4 || op==19 || (op==78 && ins.0&32768!=0) {
                fetch_extra(code,&mut pc).unwrap();
                assert(paired(c,i+1));
            } else if 21<=op && op<=45 {
                let helper=fetch_arithmetic(code,&mut pc).unwrap();
                assert(tag(helper.0)==expected_extension(ins.0));
                assert(paired(c,i+1));
            }
            assert(pc<code.len());
            assert(paired(c,pc as int));
            assert(!suffix(c[pc as int]));
        }
    }
    assert(edge(c,i,pc as int));
    proof { if transfers(c,i,pc as int) { assert(entry(c[pc as int])); } }
    Some(pc)
}
}

verus! {
// Construct a trace from abstract branch decisions and result counts.
// Counts leave room for any encoded 8-bit result base. The projection
// stops at the first return, tail call or the end of the supplied fuel.
spec fn valid_row(c:Seq<u32>,events:Seq<(bool,usize)>,path:Seq<(usize,usize)>,i:int) -> bool {
    &&& follows_word(c,path,i)
    &&& path[i].0<c.len()
    &&& !suffix(c[path[i].0 as int])
    &&& path[i].1==events[i].1
}

spec fn driven(c:Seq<u32>,events:Seq<(bool,usize)>,path:Seq<(usize,usize)>) -> bool {
    forall |i:int| 0<=i<path.len() ==> #[trigger] valid_row(c,events,path,i)
}

fn drive(node:&Node,events:&[(bool,usize)]) -> (path:Vec<(usize,usize)>)
    requires
        body_ok(node),
        forall |i:int| 0<=i<events.len() ==> #[trigger] events@[i].1<=usize::MAX-255,
    ensures
        path.len()<=events.len(),
        driven(node.code@,events@,path@),
        path.len()<events.len() ==> path.len()>0
            && 69<=tag(node.code@[path@.last().0 as int])<=72,
{
    let ghost c=node.code@;
    assert(paired(c,0));
    let mut pc=0usize;
    let mut path:Vec<(usize,usize)>=Vec::new();
    while path.len()<events.len()
        invariant
            c==node.code@, body_ok(node), pc<c.len(), !suffix(c[pc as int]),
            path.len()<=events.len(),
            if path.len()==0 { pc==0 } else { edge(c,path@.last().0 as int,pc as int) },
            forall |i:int| 0<=i<events.len() ==> #[trigger] events@[i].1<=usize::MAX-255,
            driven(node.code@,events@,path@),
        decreases events.len()-path.len(),
    {
        let k=path.len();
        let (take,count)=events[k];
        let ghost before=path@;
        path.push((pc,count));
        proof {
            let w=c[pc as int];
            assert(((w>>7)&255u32)<=255u32) by(bit_vector);
            assert(count<=usize::MAX-255);
            assert(follows_word(c,path@,k as int));
            assert forall |j:int| 0<=j<path.len() implies #[trigger] valid_row(c,events@,path@,j) by {
                if j<k { assert(valid_row(c,events@,before,j)); } else { assert(j==k); }
            }
            assert(driven(c,events@,path@));
        }
        match dispatch_pc(node,pc,take) {
            None => return path,
            Some(next) => pc=next,
        }
    }
    path
}

fn drive_tops(node:&Node,events:&[(bool,usize)])
    requires
        body_ok(node),
        forall |i:int| 0<=i<events.len() ==> #[trigger] events@[i].1<=usize::MAX-255,
{
    let path=drive(node,events);
    assert forall |j:int| 0<=j<path.len() implies #[trigger] follows_word(node.code@,path@,j) by {
        assert(valid_row(node.code@,events@,path@,j));
    }
    proof { trace_prefix(node,path@,path.len() as nat); }
    run_tops(&node.code,&path);
}
}

#[path = "open_results.rs"]
mod open_results;

// A matching trailing RETURN may reuse the callee's result allocation
// when the list exceeds the register window. The eligible path neither
// pads nor truncates the list, including nils and repeated identities.
verus! {
fn spilled_return(node:&Node,start:usize,regs:&mut Vec<open_results::Slot>,
                  values:&mut Vec<open_results::Slot>,prior_len:usize)
    requires
        body_ok(node),start<node.code.len(),
        ({
            let c=node.code@;
            let w=c[start as int];
            let a=base(w);
            &&& tag(w)==69 || (tag(w)==68 && ((w>>24)&255u32)==0)
            &&& open_return(c,start+1,a)
            &&& open_results::eligible(a as usize,old(values).len(),old(regs).len(),prior_len)
            &&& a+old(values).len()<=usize::MAX
        }),
    ensures
        final(values)@==old(values)@,
        ({
            let a=base(node.code@[start as int]);
            &&& final(regs)@.take(a)==old(regs)@.take(a)
            &&& final(regs)@.skip(a)==old(values)@.take(old(regs).len()-a)
        }),
{
    let next=dispatch_pc(node,start,true).unwrap();
    assert(next==start+1);
    let w=Instruction(node.code[start]);
    let ret=Instruction(node.code[next]);
    let a=w.a();
    let mut top=Some(open_top(a,values.len()).unwrap());
    let end=result_end(&mut top,ret.a(),ret.b()).unwrap();
    assert(end==a+values.len());
    assert(top.is_none());
    open_results::roundtrip(regs,a,values,prior_len);
}
}

verus! {
// Validated open CALL or VARARG feeding CALL or TAILCALL. Dispatch
// determines the successor and validation supplies the lower bound.
// Assume scalar adoption and no intervening debugger mutation.
fn spilled_call(node:&Node,start:usize,regs:&mut Vec<open_results::Slot>,
                values:&mut Vec<open_results::Slot>,previous:usize)
                -> (args:Vec<open_results::Slot>)
    requires
        body_ok(node),start+1<node.code.len(),
        ({
            let w=node.code@[start as int];
            let next=node.code@[start+1];
            &&& (tag(w)==68 || tag(w)==80) && ((w>>24)&255u32)==0
            &&& (tag(next)==68 || tag(next)==69) && ((next>>16)&255u32)==0
            &&& open_results::eligible(base(w) as usize,old(values).len(),old(regs).len(),previous)
            &&& base(w)+old(values).len()<=usize::MAX
        }),
    ensures ({
        let begin=base(node.code@[start+1])+1;
        let a=base(node.code@[start as int]);
        &&& args@==old(regs)@.subrange(begin,a)+old(values)@
        &&& final(regs)@.take(begin)==old(regs)@.take(begin)
        &&& final(regs)@.skip(begin)+final(values)@.skip(final(regs).len()-a)==args@
    }),
{
    let next=dispatch_pc(node,start,true).unwrap();
    assert(next==start+1);
    let w=Instruction(node.code[start]);
    let call=Instruction(node.code[next]);
    let a=w.a();
    let ghost word=call.0;
    assert(((word >> 7) & 255u32)<=255u32) by(bit_vector);
    let begin=call.a()+1;
    proof {consumer_range(node.code@,next as int,0);}
    assert(begin<=a);
    let mut top=Some(open_top(a,values.len()).unwrap());
    let end=result_end(&mut top,begin,call.b()).unwrap();
    assert(top.is_none());
    open_results::collect_after_store(regs,a,values,previous,begin,end)
}
}
