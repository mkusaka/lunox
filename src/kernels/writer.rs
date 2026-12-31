//! Kernels proved by verification/writer.rs.
#[cfg(verus_keep_ghost)]
use super::*;
#[cfg(not(verus_keep_ghost))]
use crate::opcode::Opcode;

// Specify writes using Lua's positive set of A-mode instructions,
// independently of the runtime's exclusion list. Ranges are mathematical.
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    ensures
        out == match op {
            Opcode::Loadnil => a <= reg && reg <= a as int + b as int,
            Opcode::Tforcall => a as int + 2 <= reg,
            Opcode::Call | Opcode::Tailcall => a <= reg,
            Opcode::Move | Opcode::Loadi | Opcode::Loadf | Opcode::Loadk | Opcode::Loadkx |
            Opcode::Loadfalse | Opcode::Lfalseskip | Opcode::Loadtrue | Opcode::Getupval |
            Opcode::Gettabup | Opcode::Gettable | Opcode::Geti | Opcode::Getfield |
            Opcode::Newtable | Opcode::SelfOp | Opcode::Addi | Opcode::Addk | Opcode::Subk |
            Opcode::Mulk | Opcode::Modk | Opcode::Powk | Opcode::Divk | Opcode::Idivk |
            Opcode::Bandk | Opcode::Bork | Opcode::Bxork | Opcode::Shli | Opcode::Shri |
            Opcode::Add | Opcode::Sub | Opcode::Mul | Opcode::Mod | Opcode::Pow | Opcode::Div |
            Opcode::Idiv | Opcode::Band | Opcode::Bor | Opcode::Bxor | Opcode::Shl | Opcode::Shr |
            Opcode::Unm | Opcode::Bnot | Opcode::Not | Opcode::Len | Opcode::Concat |
            Opcode::Testset | Opcode::Forloop | Opcode::Forprep | Opcode::Tforloop |
            Opcode::Closure | Opcode::Vararg | Opcode::Getvarg => a == reg,
            _ => false,
        },
))]
pub(crate) fn writes_register(op: Opcode, a: usize, b: usize, reg: usize) -> bool {
    // EXTRAARG after a table constructor often encodes a zero
    // payload. It does not write R0, nor do stores or test opcodes
    // with a coincidentally matching A field.
    if reg < a {
        return false;
    }
    match op {
        Opcode::Loadnil => reg - a <= b,
        Opcode::Tforcall => reg - a >= 2,
        Opcode::Call | Opcode::Tailcall => true,
        Opcode::Jmp
        | Opcode::Setupval
        | Opcode::Settabup
        | Opcode::Settable
        | Opcode::Seti
        | Opcode::Setfield
        | Opcode::Mmbin
        | Opcode::Mmbini
        | Opcode::Mmbink
        | Opcode::Close
        | Opcode::Tbc
        | Opcode::Eq
        | Opcode::Lt
        | Opcode::Le
        | Opcode::Eqk
        | Opcode::Eqi
        | Opcode::Lti
        | Opcode::Lei
        | Opcode::Gti
        | Opcode::Gei
        | Opcode::Test
        | Opcode::Return
        | Opcode::Return0
        | Opcode::Return1
        | Opcode::Tforprep
        | Opcode::Setlist
        | Opcode::Errnnil
        | Opcode::Varargprep
        | Opcode::Extraarg => false,
        _ => a == reg,
    }
}

// Lua only trusts an assignment if no earlier jump can skip it
// and still reach the use. A branch in a later argument therefore
// cannot erase a previously resolved function name.
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    ensures
        out.0==match jump {
            Some(t) if state.0<t<=stop=>t,
            _=>state.0,
        },
        out.1==if jump.is_some() || !writes { state.1 }
            else if pos<state.0 { None } else { Some(pos) },
))]
pub(crate) fn writer_step(
    state: (usize, Option<usize>),
    pos: usize,
    stop: usize,
    jump: Option<usize>,
    writes: bool,
) -> (usize, Option<usize>) {
    let (mut barrier, mut writer) = state;
    if let Some(target) = jump {
        if target <= stop {
            barrier = barrier.max(target);
        }
    } else if writes {
        writer = (pos >= barrier).then_some(pos);
    }
    (barrier, writer)
}

// Spec orders the locations just as arithmetic_operands orders the
// values, with None for detached constants and immediates.
// MMBIN has two registers and ignores k. For MMBINI/K the flip
// exchanges the sole register with an unnameable immediate or constant.
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    ensures ({
        let rhs = if registers { Some(b) } else { None };
        let pair = if flip && !registers { (rhs,Some(a)) } else { (Some(a),rhs) };
        out == if second { pair.1 } else { pair.0 }
    }),
))]
pub(crate) fn blame_register(
    a: usize,
    b: usize,
    registers: bool,
    flip: bool,
    second: bool,
) -> Option<usize> {
    if registers {
        Some(if second { b } else { a })
    } else if flip == second {
        Some(a)
    } else {
        None
    }
}
