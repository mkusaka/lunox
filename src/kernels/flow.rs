//! Kernels proved by verification/flow.rs.
#[cfg(verus_keep_ghost)]
use super::*;
#[cfg(not(verus_keep_ghost))]
use crate::kernels::operands::branch_target;
#[cfg(not(verus_keep_ghost))]
use crate::kernels::suffix::{SuffixError, SuffixKind, extra_payload, next_suffix, raw_word};
#[cfg(not(verus_keep_ghost))]
use crate::opcode::Instruction;
#[cfg(not(verus_keep_ghost))]
use crate::opcode::Opcode;
#[cfg(not(verus_keep_ghost))]
type Result<T> = std::result::Result<T, String>;

// Only a matching Lua 5.5 suffix can extend an instruction. The operand
// checks below retain their specific diagnostics before we advance.
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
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
))]
pub(crate) fn instruction_width(code: &[u32], pc: usize) -> Option<usize> {
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(code.len()<=usize::MAX);
    }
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
}

// JMP, TAILCALL and the three return forms can end the code array.
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    ensures out==(tag(word)!=56 && !(69<=tag(word)<=72)),
))]
pub(crate) fn needs_successor(word: u32) -> bool {
    !matches!(word & 127, 56 | 69..=72)
}

// Each conditional checks the skip and requires the following JMP.
// The scanner validates that JMP at its own PC, including the target.
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    requires i<code.len(),
    ensures out.is_ok() ==> local_edges(code@,i as int),
))]
pub(crate) fn verify_edges(code: &[u32], i: usize) -> std::result::Result<(), &'static str> {
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(code.len()<=usize::MAX);
    }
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
}

// In Lua's register convention a variable-length list is passed straight
// to the next instruction. Its length may be zero. Even in that case the
// consumer must have a valid range, including any preceding fixed values.
// (first open input, first open output). A CALL may consume and
// produce an open list at the same instruction. SETLIST uses vB, not B.
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    ensures
        out.is_ok()==(tag(word.0)<85),
        out.is_ok() ==> out.unwrap()==(input(word.0),output(word.0)),
))]
pub(crate) fn top_flow(word: Instruction) -> Result<(Option<usize>, Option<usize>)> {
    #[cfg(verus_keep_ghost)]
    proof! {
        let w=word.0;
        assert(((w>>7)&255u32)<=255u32) by(bit_vector);
    }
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
}

#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    ensures
        out.is_ok()==(tag(word.0)<85 && previous.is_some()==input(word.0).is_some()
            && (input(word.0).is_some() ==> previous.unwrap()>=input(word.0).unwrap())),
        out.is_ok() ==> out.unwrap()==output(word.0),
))]
pub(crate) fn advance_top(
    previous: Option<usize>,
    word: Instruction,
) -> std::result::Result<Option<usize>, &'static str> {
    let (input, output) = top_flow(word).map_err(|_| "invalid opcode")?;
    match (previous, input) {
        (None, None) => Ok(output),
        (Some(base), Some(start)) if base >= start => Ok(output),
        (Some(_), None) => Err("unused open results"),
        _ => Err("missing open results"),
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    ensures
        out.is_ok()==entry(dest.0),
))]
pub(crate) fn check_entry(dest: Instruction) -> std::result::Result<(), &'static str> {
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
}

#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    ensures out.is_ok()==(0<=next+offset<code.len() && entry(code@[next+offset])),
))]
pub(crate) fn target(
    code: &[u32],
    next: usize,
    offset: i64,
) -> std::result::Result<(), &'static str> {
    let pc = branch_target(next, offset, code.len()).ok_or("invalid branch target")?;
    check_entry(Instruction(code[pc]))
}

#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    ensures
        out.is_ok()==(*old(pc)<code.len() && tag(code@[*old(pc) as int])==84),
        out.is_ok() ==> out.unwrap()==delta(code@[*old(pc) as int])+16777215,
        *final(pc)==*old(pc)+(if *old(pc)<code.len() {1int} else {0int}),
))]
pub(crate) fn fetch_extra(code: &[u32], pc: &mut usize) -> Result<usize> {
    match next_suffix(
        code,
        pc,
        SuffixKind::Extra,
        raw_word,
        #[cfg(verus_keep_ghost)]
        verus_exec_expr!(Ghost(code@)),
    ) {
        Ok(word) => Ok(extra_payload(word)),
        Err(SuffixError::Missing) => Err("missing instruction".into()),
        Err(SuffixError::Opcode) => Err("invalid opcode".into()),
        Err(SuffixError::Kind) => Err("expected EXTRAARG".into()),
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    ensures
        out.is_ok()==(*old(pc)<code.len() && 46<=tag(code@[*old(pc) as int])<=48),
        out.is_ok() ==> out.unwrap().0==code@[*old(pc) as int],
        *final(pc)==*old(pc)+(if *old(pc)<code.len() {1int} else {0int}),
))]
#[inline(always)]
pub(crate) fn fetch_arithmetic(code: &[u32], pc: &mut usize) -> Result<Instruction> {
    match next_suffix(
        code,
        pc,
        SuffixKind::Arithmetic,
        raw_word,
        #[cfg(verus_keep_ghost)]
        verus_exec_expr!(Ghost(code@)),
    ) {
        Ok(word) => Ok(Instruction(word)),
        Err(SuffixError::Missing) => Err("missing instruction".into()),
        Err(SuffixError::Opcode) => Err("invalid opcode".into()),
        Err(SuffixError::Kind) => Err("arithmetic opcode missing metamethod instruction".into()),
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    ensures
        out.is_ok()==(0<=*old(pc)+offset<len),
        out.is_ok() ==> *final(pc)==*old(pc)+offset,
        out.is_err() ==> *final(pc)==*old(pc),
))]
pub(crate) fn jump_pc(pc: &mut usize, len: usize, offset: i64) -> Result<()> {
    *pc = crate::validate::branch_target(*pc, offset, len).ok_or("invalid jump target")?;
    Ok(())
}

#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    ensures
        out.is_ok()==(*old(pc)<code.len() && tag(code@[*old(pc) as int])==56
            && 0<=*old(pc)+1+delta(code@[*old(pc) as int])<code.len()),
        out.is_ok() ==> *final(pc)==*old(pc)+1+delta(code@[*old(pc) as int]),
        out.is_err() ==> *final(pc)==*old(pc)+(if *old(pc)<code.len() {1int} else {0int}),
))]
pub(crate) fn paired_jump(code: &[u32], pc: &mut usize) -> Result<()> {
    match next_suffix(
        code,
        pc,
        SuffixKind::Jump,
        raw_word,
        #[cfg(verus_keep_ghost)]
        verus_exec_expr!(Ghost(code@)),
    ) {
        Ok(word) => jump_pc(pc, code.len(), Instruction(word).sj()),
        Err(SuffixError::Missing) => Err("missing instruction".into()),
        Err(SuffixError::Opcode) => Err("invalid opcode".into()),
        Err(SuffixError::Kind) => Err("expected conditional jump".into()),
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    ensures
        out.is_ok()==(pc>=code.len() || tag(code@[pc as int])<85),
        out.is_ok() ==> out.unwrap()==open_return(code@,pc as int,base as int),
))]
pub(crate) fn native_tail_return(code: &[u32], pc: usize, base: usize) -> Result<bool> {
    let Some(&word) = code.get(pc) else {
        return Ok(false);
    };
    let ret = Instruction(word);
    Ok(ret.opcode()? == Opcode::Return && ret.a() == base && ret.b() == 0)
}
