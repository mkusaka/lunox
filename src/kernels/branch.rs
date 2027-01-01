//! Kernels proved by verification/fragments/branch.rs.
#[cfg(verus_keep_ghost)]
use super::*;
#[cfg(not(verus_keep_ghost))]
use crate::{
    kernels::operands::branch_target,
    opcode::{Instruction, NAMES, Opcode},
};
#[cfg(not(verus_keep_ghost))]
const _: () = assert!(Opcode::Jmp as u8 == 56 && NAMES.len() == 85);

// The left operand of the fast comparisons must be a register.
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    requires known(op@),
    ensures known(out@), out@ == ordered_op(op@, swap),
        (op@=="=="@ || op@=="~="@) ==> out@ == op@,
        forall |x:i64,y:i64| #[trigger] holds(out@,x,y) ==
            if swap { holds(op@,y,x) } else { holds(op@,x,y) },
))]
pub(crate) fn comparison_order(op: &str, swap: bool) -> &str {
    #[cfg(verus_keep_ghost)]
    proof! {
        let result = if !swap { op@ } else if op@=="<"@ { ">"@ } else if op@=="<="@ { ">="@ }
            else if op@==">"@ { "<"@ } else if op@==">="@ { "<="@ } else { op@ };
        assert forall |x:i64,y:i64| #[trigger] holds(result,x,y) ==
            if swap { holds(op@,y,x) } else { holds(op@,x,y) } by {
            ordered(op@,result,swap,x,y);
        }
        ordered(op@,result,swap,0,0);
    }
    if !swap {
        op
    } else if op == "<" {
        ">"
    } else if op == "<=" {
        ">="
    } else if op == ">" {
        "<"
    } else if op == ">=" {
        "<="
    } else {
        op
    }
}

// EQI..GEI store the biased integer in B, and the numeric subtype in C.
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    ensures out.is_some() == (known(op@) && -127 <= n <= 128),
        out.is_some() ==> ({
            let w = out.unwrap();
            tag(w)==small_tag(op@) && a_of(w)==reg && b_of(w)-127==n && c_of(w)==float as int
            && (w & (1u32 << 15) != 0) == ((op@=="~="@) != jump)
        }),
))]
pub(crate) fn compare_small(op: &str, reg: u8, n: i64, float: bool, jump: bool) -> Option<u32> {
    #[cfg(verus_keep_ghost)]
    proof! {
        if -127 <= n <= 128 {
            decoded(small_tag(op@),reg,(n+127) as u32,(op@=="~="@) != jump,float);
        }
    }
    let tag = if op == "==" || op == "~=" {
        61
    } else if op == "<" {
        62
    } else if op == "<=" {
        63
    } else if op == ">" {
        64
    } else if op == ">=" {
        65
    } else {
        return None;
    };
    let b = match n {
        -127..=128 => (n + 127) as u32,
        _ => return None,
    };
    let k = (op == "~=") ^ jump;
    let base = tag | ((reg as u32) << 7) | ((k as u32) << 15);
    Some(base | (b << 16) | ((float as u32) << 24))
}

#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    ensures out.is_some() == (op@=="=="@ || op@=="~="@),
        out.is_some() ==> ({
            let w = out.unwrap();
            tag(w)==60 && a_of(w)==reg && b_of(w)==index && c_of(w)==0
            && (w & (1u32 << 15) != 0) == ((op@=="~="@) != jump)
        }),
))]
pub(crate) fn compare_pool(op: &str, reg: u8, index: u8, jump: bool) -> Option<u32> {
    #[cfg(verus_keep_ghost)]
    proof! {
        form_fields(60,reg,index,(op@=="~="@) != jump);
    }
    if op != "==" && op != "~=" {
        return None;
    }
    let k = (op == "~=") ^ jump;
    Some(60 | ((reg as u32) << 7) | ((k as u32) << 15) | ((index as u32) << 16))
}

// Lua JMP uses an sJ displacement from the following word. Widen both
// positions before subtraction, including for values above i64::MAX.
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    ensures
        out.is_some() == (-16777215 <= to-from-1 <= 16777216),
        out.is_some() ==> tag(out.unwrap()) == 56 && from+1+delta(out.unwrap()) == to,
))]
pub(crate) fn jump_word(from: usize, to: usize) -> Option<u32> {
    #[cfg(verus_keep_ghost)]
    proof! {
        let b = to as int - from as int - 1 + 16777215;
        if 0 <= b <= 33554431 { displacement(b as u32); }
    }
    let biased = to as i128 - from as i128 - 1 + 16_777_215;
    match biased {
        0..=33_554_431 => Some(56 | ((biased as u32) << 7)),
        _ => None,
    }
}

// Follow at most 100 jumps, as luaK_finish does. A cycle can run
// out of steps, so the resulting target need not terminate a chain.
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    requires pc < code.len(),
    ensures out.is_ok() ==> threaded_word(code@, pc as int, out.unwrap()),
))]
pub(crate) fn thread_word(code: &[u32], pc: usize) -> core::result::Result<u32, &'static str> {
    let mut target = pc;
    let mut steps = 0u8;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            pc < code.len(), target < code.len(),
            steps <= 100,
            jump_walk(code@, pc as int, steps as nat) == Some(target as int),
        ensures
            pc < code.len(), target < code.len(),
            steps <= 100,
            jump_walk(code@, pc as int, steps as nat) == Some(target as int),
            steps == 100 || tag(code@[target as int]) != 56,
        decreases 100 - steps,
    ))]
    while steps < 100 {
        let word = Instruction(code[target]);
        let tag = word.0 & 127;
        if tag >= 85 {
            return Err("invalid opcode");
        }
        if tag != 56 {
            break;
        }
        target = branch_target(target + 1, word.sj(), code.len()).ok_or("jump out of range")?;
        steps += 1;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(steps == 0 || tag(code@[pc as int]) == 56) by {
            if steps > 0 {
                jump_walk_starts_with_jump(code@, pc as int, steps as nat);
            }
        }
    }
    let replacement = if target == pc {
        code[pc]
    } else {
        jump_word(pc, target).ok_or("jump out of range")?
    };
    #[cfg(verus_keep_ghost)]
    proof! {
        if target != pc {
            assert(steps > 0);
        }
        assert(rewrites_at(code@, pc as int, replacement, steps as nat));
        assert(threaded_word(code@, pc as int, replacement));
    }
    Ok(replacement)
}

#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    ensures out.is_ok() ==> same_jump_exits(old(code)@, final(code)@),
))]
pub(crate) fn thread_jumps(code: &mut [u32]) -> core::result::Result<(), &'static str> {
    #[cfg(verus_keep_ghost)]
    proof! { same_original(code@); }
    let mut pc = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant pc <= code.len(), same_jump_exits(old(code)@, code@),
        decreases code.len() - pc,
    ))]
    while pc < code.len() {
        #[cfg(verus_keep_ghost)]
        proof_decl! { let ghost before = code@; }
        let word = thread_word(code, pc)?;
        code[pc] = word;
        #[cfg(verus_keep_ghost)]
        proof! {
            replace_jump(before, pc as int, word);
            compose_jump_exits(old(code)@, before, code@);
        }
        pc += 1;
    }
    Ok(())
}

#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    ensures out.is_some() == known(op@),
        out.is_some() ==> out.unwrap() == relation_word(op@,a,b,jump_on_true),
))]
pub(crate) fn relation(op: &str, a: u8, b: u8, jump_on_true: bool) -> Option<u32> {
    let (tag, x, y) = if op == "==" || op == "~=" {
        (57, a, b)
    } else if op == "<" {
        (58, a, b)
    } else if op == "<=" {
        (59, a, b)
    } else if op == ">" {
        (58, b, a)
    } else if op == ">=" {
        (59, b, a)
    } else {
        return None;
    };
    let k = (op == "~=") ^ jump_on_true;
    Some(tag | ((x as u32) << 7) | ((k as u32) << 15) | ((y as u32) << 16))
}

// JMP +1 reaches LOADTRUE. On fallthrough LFALSESKIP stores false
// and skips LOADTRUE. Both paths resume after the three words.
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    ensures tag(out[0]) == 56, delta(out[0]) == 1,
        tag(out[1]) == 6, a_of(out[1]) == dest,
        tag(out[2]) == 7, a_of(out[2]) == dest,
))]
pub(crate) fn boolean_words(dest: u8) -> [u32; 3] {
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(56u32 | (1u32 << 31) == 56u32 | (16777216u32 << 7)) by(bit_vector);
        displacement(16777216);
        let f = 6u32 | ((dest as u32) << 7);
        let t = 7u32 | ((dest as u32) << 7);
        assert(f & 127u32 == 6u32 && t & 127u32 == 7u32 &&
            (f >> 7) & 255u32 == dest as u32 && (t >> 7) & 255u32 == dest as u32)
            by(bit_vector)
            requires f == 6u32 | ((dest as u32) << 7), t == 7u32 | ((dest as u32) << 7);
    }
    let a = (dest as u32) << 7;
    [56 | (1 << 31), 6 | a, 7 | a]
}
