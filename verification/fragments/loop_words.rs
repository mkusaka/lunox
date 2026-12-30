//! Bx encodings and compiler-generated loop edges.
use super::*;

verus! {
proof fn decode(op:u32,base:u8,index:u32)
    requires op <= 127, index <= 131071,
    ensures ({
        let w = op | ((base as u32) << 7) | (index << 15);
        tag(w)==op && a_of(w)==base && bx_of(w)==index
    }),
{
    let w = op | ((base as u32) << 7) | (index << 15);
    assert(w & 127u32 == op && (w >> 7) & 255u32 == base as u32
        && (w >> 15) & 131071u32 == index) by(bit_vector)
        requires w == op | ((base as u32) << 7) | (index << 15),
            op <= 127u32, index <= 131071u32;
}

    pub(super) fn bx_word(op: u32, base: u8, index: usize) -> (out: Option<u32>)
        ensures out.is_some() == (op <= 127 && index <= 131071),
            out.is_some() ==> tag(out.unwrap()) == op && a_of(out.unwrap()) == base
                && bx_of(out.unwrap()) == index,
    {
        proof {
            if op <= 127 && index <= 131071 { decode(op,base,index as u32); }
        }
        // START RUST
        if op > 127 || index > 131_071 {
            return None;
        }
        Some(op | ((base as u32) << 7) | ((index as u32) << 15))
        // END RUST
    }

    pub(super) fn loop_words(base: u8, header: usize, end: usize, generic: bool) -> (out: Option<(u32, u32)>)
        ensures
            out.is_some() == (header < end && end-header + (generic as int) <= 131071),
            out.is_some() ==> ({
                let (prep,tail) = out.unwrap();
                tag(prep) == (if generic {75u32} else {74u32})
                && tag(tail) == (if generic {77u32} else {73u32})
                && a_of(prep)==base && a_of(tail)==base
                && header+1+bx_of(prep) == end
                && end+(generic as int)+1-bx_of(tail) == header+1
            }),
    {
        // START RUST
        let body = end.checked_sub(header)?.checked_sub(1)?;
        let (prep, tail, extra) = if generic { (75, 77, 2) } else { (74, 73, 1) };
        Some((
            bx_word(prep, base, body)?,
            bx_word(tail, base, body.checked_add(extra)?)?,
        ))
        // END RUST
    }

    pub(crate) fn loop_matches(prep: Instruction, tail: Instruction, generic: bool) -> (out: bool)
        ensures out == (a_of(prep.0) == a_of(tail.0)
            && bx_of(prep.0)+(if generic {2int} else {1int}) == bx_of(tail.0)),
    {
        proof {
            let w = prep.0;
            assert(((w>>15)&131071u32)<=131071u32) by(bit_vector);
        }
        // START RUST
        prep.a() == tail.a() && prep.bx() + if generic { 2 } else { 1 } == tail.bx()
        // END RUST
    }

spec fn control(regs:Seq<Value>,a:int,generic:bool,head:bool) -> bool {
    if generic {
        a+3 < regs.len() && (!head || !live(regs[a+3]))
    } else {
        a+2 < regs.len() && regs[a] is Int && regs[a+1] is Int && regs[a+2] is Int
        && if head { regs[a+2]->Int_0 != 0 } else { regs[a+1]->Int_0 != 0 }
    }
}

fn enter(r:&mut Frame,base:u8,end:usize,generic:bool) -> (out:Result<()>)
    requires
        old(r).pc < end, end-old(r).pc+(generic as int) <= 131071,
        end+1+(generic as int) < old(r).code.len(),
        generic ==> tag(old(r).code@[end as int]) == 76,
        control(old(r).regs@,base as int,generic,true),
    ensures
        out.is_ok(),
        final(r).pc == if generic { end as int }
            else if prepared(old(r).regs@,base as int).is_some() { old(r).pc+1 }
            else { end+1 },
        final(r).regs@ == if generic {
            let a = base as int;
            let regs = old(r).regs@;
            regs.update(a+3,regs[a+2]).update(a+2,regs[a+3])
        } else { prepare_regs(old(r).regs@,base as int) },
{
    let header = r.pc;
    let (prep,tail) = loop_words(base,header,end,generic).unwrap();
    if !loop_matches(Instruction(prep),Instruction(tail),generic) { return Err(()); }
    r.code[header] = prep;
    r.code[end+(generic as usize)] = tail;
    step(r)
}

fn back(r:&mut Frame,base:u8,header:usize,end:usize,generic:bool) -> (out:Result<()>)
    requires
        header < end, end-header+(generic as int) <= 131071,
        old(r).pc == end+(generic as int), old(r).pc+1 < old(r).code.len(),
        control(old(r).regs@,base as int,generic,false),
    ensures
        out.is_ok(),
        final(r).regs@ == if generic { old(r).regs@ } else { advance_regs(old(r).regs@,base as int) },
        ({
            let again = if generic { old(r).regs@[base+3] != Nil }
                else { old(r).regs@[base as int]->Int_0 != 0 };
            final(r).pc == if again { header+1 } else { old(r).pc+1 }
        }),
{
    let (_,tail) = loop_words(base,header,end,generic).unwrap();
    r.code[r.pc] = tail;
    proof {
        let count = r.regs@[base as int]->Int_0;
        if !generic { assert((count as u64 != 0u64) == (count != 0i64)) by(bit_vector); }
    }
    step(r)
}

fn integer_literal(r:&mut Frame,dest:u8,n:i64) -> (out:Result<()>)
    requires
        -65535 <= n <= 65536, dest < old(r).regs.len(),
        old(r).pc == old(r).code.len(), old(r).pc < usize::MAX,
    ensures
        out.is_ok(), final(r).pc == old(r).pc+1,
        final(r).regs@ == old(r).regs@.update(dest as int,Value::Int(n)),
{
    let w = bx_word(1,dest,(n+65535) as usize).unwrap();
    r.code.push(w);
    step(r)
}
}
