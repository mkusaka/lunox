//! Structural checks for Lua 5.5 prototypes. This pass does not infer register
//! types, prove termination or replace the VM's runtime bounds checks.
use crate::chunk::{Constant, Proto, Upvalue};
use crate::opcode::{Instruction, Opcode};

type Result<T> = std::result::Result<T, String>;

/// Validate every instruction and child prototype, including unreachable code.
/// The outermost prototype can have externally supplied upvalues.
pub fn validate(proto: &Proto) -> Result<()> {
    check_proto(proto, 0)
}

const HIDDEN_ARGS: u8 = 1;
const TABLE_ARGS: u8 = 2;

fn valid_descriptor(
    params: u8,
    stack: u8,
    flags: u8,
    upvalues: usize,
    words: usize,
) -> std::result::Result<(), &'static str> {
    if words == 0 || stack < params || upvalues > 255 {
        return Err("invalid prototype descriptor");
    }
    if flags != 0 && (!matches!(flags, HIDDEN_ARGS | TABLE_ARGS) || stack <= params) {
        return Err("invalid variadic frame");
    }
    Ok(())
}

pub(crate) fn vararg_adjustment(flags: u8, params: u8) -> usize {
    if flags == HIDDEN_ARGS {
        usize::from(params) + 1
    } else {
        0
    }
}

// VARARG carries a table bit. Hidden bulk reads ignore B. GETVARG
// has no such bit and must name the hidden parameter slot in B.
fn vararg_register(
    flags: u8,
    params: u8,
    b: usize,
    table: Option<bool>,
) -> std::result::Result<(), &'static str> {
    if let Some(k) = table {
        if flags == 0 || k != (flags == TABLE_ARGS) {
            return Err("wrong vararg storage kind");
        }
        if k && b != usize::from(params) {
            return Err("wrong vararg table register");
        }
    } else if flags != HIDDEN_ARGS || b != usize::from(params) {
        return Err("invalid hidden vararg register");
    }
    Ok(())
}

fn valid_captures(items: &[Upvalue], registers: u8, inherited: usize) -> bool {
    let mut i = 0;
    while i < items.len() {
        let up = &items[i];
        let limit = if up.in_stack {
            usize::from(registers)
        } else {
            inherited
        };
        if usize::from(up.index) >= limit {
            return false;
        }
        i += 1;
    }
    true
}

fn check_proto(p: &Proto, depth: usize) -> Result<()> {
    if depth > 100 {
        return Err("function nesting limit".into());
    }
    valid_descriptor(
        p.num_params,
        p.max_stack,
        p.flags,
        p.upvalues.len(),
        p.code.len(),
    )?;
    if p.flags != 0 {
        require(p, 0, Opcode::Varargprep).map_err(|err| err.to_string())?;
    }
    let mut pc = 0;
    let mut open = None;
    while pc < p.code.len() {
        let word = Instruction(p.code[pc]);
        open = advance_top(open, word).map_err(|err| {
            if err == "invalid opcode" {
                err.to_owned()
            } else {
                format!("instruction {pc}: {err}")
            }
        })?;
        check_op(p, pc).map_err(|err| format!("instruction {pc}: {err}"))?;
        verify_edges(&p.code, pc).map_err(|err| format!("instruction {pc}: {err}"))?;
        let width = instruction_width(&p.code, pc)
            .ok_or_else(|| format!("instruction {pc}: invalid instruction width"))?;
        if needs_successor(word.0) && pc + width >= p.code.len() {
            return Err(format!("instruction {pc}: missing fallthrough instruction"));
        }
        pc += width;
    }
    for (index, child) in p.protos.iter().enumerate() {
        if !valid_captures(&child.upvalues, p.max_stack, p.upvalues.len()) {
            return Err(format!("prototype {index}: invalid captured variable"));
        }
        check_proto(child, depth + 1).map_err(|err| format!("prototype {index}: {err}"))?;
    }
    Ok(())
}

// Keep allocating and formatting the instruction diagnostic out of
// the per-operand checks. The scanner supplies its PC only on failure.
enum OperandError {
    Message(&'static str),
    Range(Opcode),
    Expected(Opcode, usize),
}

impl From<&'static str> for OperandError {
    fn from(message: &'static str) -> Self {
        Self::Message(message)
    }
}

impl std::fmt::Display for OperandError {
    #[cold]
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        use crate::opcode::NAMES;
        match self {
            Self::Message(text) => f.write_str(text),
            Self::Range(op) => write!(f, "{}: register range exceeds frame", NAMES[*op as usize]),
            Self::Expected(op, pc) => write!(f, "expected {} at {pc}", NAMES[*op as usize]),
        }
    }
}

type Checked<T> = std::result::Result<T, OperandError>;

fn require(p: &Proto, pc: usize, kind: Opcode) -> Checked<Instruction> {
    let instruction = Instruction(*p.code.get(pc).ok_or("missing instruction")?);
    if instruction.opcode().map_err(|_| "invalid opcode")? != kind {
        return Err(OperandError::Expected(kind, pc));
    }
    Ok(instruction)
}

// In Lua's register convention a variable-length list is passed straight
// to the next instruction. Its length may be zero. Even in that case the
// consumer must have a valid range, including any preceding fixed values.
// (first open input, first open output). A CALL may consume and
// produce an open list at the same instruction. SETLIST uses vB, not B.
fn top_flow(word: Instruction) -> Result<(Option<usize>, Option<usize>)> {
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

// Empty fixed result lists may start at the frame boundary. Neither
// arithmetic overflow nor an out-of-frame empty range should be accepted.
fn register_span(base: usize, len: usize, top: usize) -> bool {
    base <= top && len <= top - base
}

// next is the PC after fetching the branch. Use unsigned magnitude for
// backwards jumps, including the most negative representable offset.
pub(crate) fn branch_target(next: usize, offset: i64, code_len: usize) -> Option<usize> {
    let distance = usize::try_from(offset.abs_diff(0)).ok()?;
    let pc = if offset < 0 {
        next.checked_sub(distance)?
    } else {
        next.checked_add(distance)?
    };
    (pc < code_len).then_some(pc)
}

fn target(code: &[u32], next: usize, offset: i64) -> std::result::Result<(), &'static str> {
    let pc = branch_target(next, offset, code.len()).ok_or("invalid branch target")?;
    check_entry(Instruction(code[pc]))
}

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

pub(crate) fn loop_matches(prep: Instruction, tail: Instruction, generic: bool) -> bool {
    prep.a() == tail.a() && prep.bx() + if generic { 2 } else { 1 } == tail.bx()
}

// Numeric loop tails jump to the first instruction after FORPREP.
// Generic loops have an additional TFORCALL before their back edge.
// Check both directions so a second tail cannot borrow another loop's frame.
fn loop_header(p: &Proto, pc: usize, tail: Instruction, generic: bool) -> Checked<()> {
    let header = pc.checked_sub(tail.bx()).ok_or("invalid loop back edge")?;
    let prep = require(
        p,
        header,
        if generic {
            Opcode::Tforprep
        } else {
            Opcode::Forprep
        },
    )?;
    if !loop_matches(prep, tail, generic) {
        return Err("inconsistent loop bounds".into());
    }
    if generic {
        require(
            p,
            pc.checked_sub(1).ok_or("missing iterator call")?,
            Opcode::Tforcall,
        )?;
    }
    Ok(())
}

// lcode.c emits a fast numeric operation and a fallback metamethod.
// x - n and x << n may use ADDI/SHRI with the opposite immediate.
fn check_helper(name: Opcode, ins: Instruction, helper: Instruction) -> Checked<()> {
    use Opcode::*;
    let event = match name {
        Addi if helper.c() == 7 => 7,
        Shri if helper.c() == 16 => 16,
        Add | Addk | Addi => 6,
        Sub | Subk => 7,
        Mul | Mulk => 8,
        Mod | Modk => 9,
        Pow | Powk => 10,
        Div | Divk => 11,
        Idiv | Idivk => 12,
        Band | Bandk => 13,
        Bor | Bork => 14,
        Bxor | Bxork => 15,
        Shl | Shli => 16,
        Shr | Shri => 17,
        _ => return Err("unsupported arithmetic operation".into()),
    };
    let rhs_ok = match (name, event) {
        (Addi, 7) | (Shri, 16) => helper.sb() == -ins.sc(),
        _ => helper.b() == ins.c(),
    };
    if helper.a() != ins.b() || helper.c() != event || !rhs_ok {
        return Err("inconsistent arithmetic fallback".into());
    }
    Ok(())
}

// Only a matching Lua 5.5 suffix can extend an instruction. The operand
// checks below retain their specific diagnostics before we advance.
fn instruction_width(code: &[u32], pc: usize) -> Option<usize> {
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
fn needs_successor(word: u32) -> bool {
    !matches!(word & 127, 56 | 69..=72)
}

// Each conditional checks the skip and requires the following JMP.
// The scanner validates that JMP at its own PC, including the target.
fn verify_edges(code: &[u32], i: usize) -> std::result::Result<(), &'static str> {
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

fn check_op(p: &Proto, pc: usize) -> Checked<()> {
    let ins = Instruction(p.code[pc]);
    use Opcode::*;
    let name = ins.opcode().map_err(|_| "invalid opcode")?;
    let (a, b, c) = (ins.a(), ins.b(), ins.c());
    let next = pc + 1;
    let top = usize::from(p.max_stack);
    let span = |base: usize, len: usize| -> Checked<()> {
        if !register_span(base, len, top) {
            return Err(OperandError::Range(name));
        }
        Ok(())
    };
    let reg = |i| span(i, 1);
    let up = |i: usize| -> Checked<()> {
        if i >= p.upvalues.len() {
            return Err("invalid upvalue".into());
        }
        Ok(())
    };
    let constant = |i: usize| p.constants.get(i).ok_or("invalid constant index");
    let string = |i| -> Checked<()> {
        if !matches!(constant(i)?, Constant::Bytes(_)) {
            return Err("expected string constant".into());
        }
        Ok(())
    };
    let field = |i| -> Checked<()> {
        match constant(i)? {
            Constant::Bytes(key) if key.len() <= crate::chunk::MAX_SHORT_STRING => Ok(()),
            _ => Err("expected short string field name".into()),
        }
    };
    let value_c = || -> Checked<()> {
        if ins.k() {
            constant(c)?;
        } else {
            reg(c)?;
        }
        Ok(())
    };
    if matches!(name, Return | Tailcall) && c != vararg_adjustment(p.flags, p.num_params) {
        return Err("wrong return frame adjustment".into());
    }
    match name {
        Return0 => return Ok(()),
        Return1 => {
            reg(a)?;
            return Ok(());
        }
        Return => {
            // Both an empty fixed return and an open result list can start
            // one past the last fixed register.
            span(a, b.saturating_sub(1))?;
            return Ok(());
        }
        Jmp => {}
        Move | Unm | Bnot | Not | Len | Geti => {
            reg(a)?;
            reg(b)?;
        }
        Loadi | Loadf | Loadfalse | Loadtrue | Tbc => reg(a)?,
        Loadk => {
            reg(a)?;
            constant(ins.bx())?;
        }
        Loadkx => {
            reg(a)?;
            constant(require(p, next, Extraarg)?.ax())?;
        }
        Loadnil => span(a, b + 1)?,
        Lfalseskip => {
            reg(a)?;
            if require(p, next, Loadtrue)?.a() != a {
                return Err("boolean result uses different registers".into());
            }
        }
        Getupval | Setupval => {
            reg(a)?;
            up(b)?;
        }
        Gettabup => {
            reg(a)?;
            up(b)?;
            field(c)?;
        }
        Gettable => {
            reg(a)?;
            reg(b)?;
            reg(c)?;
        }
        Getfield | SelfOp => {
            span(a, if name == SelfOp { 2 } else { 1 })?;
            reg(b)?;
            field(c)?;
        }
        Settabup => {
            up(a)?;
            field(b)?;
            value_c()?;
        }
        Settable | Setfield | Seti => {
            reg(a)?;
            if name == Settable {
                reg(b)?;
            } else if name == Setfield {
                field(b)?;
            }
            value_c()?;
        }
        Newtable | Setlist => {
            reg(a)?;
            if name == Setlist {
                span(a + 1, ins.vb())?;
            }
            if name == Newtable && ins.vb() > u32::BITS as usize {
                return Err("invalid table hash exponent".into());
            }
            if name == Newtable || ins.k() {
                let high = require(p, next, Extraarg)?.ax();
                // Lua uses an unsigned int for the assembled size/offset.
                if high > (u32::MAX >> 10) as usize || ins.k() != (high != 0) {
                    return Err("inconsistent table extension".into());
                }
            }
        }
        Addi | Shli | Shri | Addk | Subk | Mulk | Modk | Powk | Divk | Idivk | Bandk | Bork
        | Bxork | Add | Sub | Mul | Mod | Pow | Div | Idiv | Band | Bor | Bxor | Shl | Shr => {
            reg(a)?;
            reg(b)?;
            let helper = if matches!(name, Addi | Shli | Shri) {
                require(p, next, Mmbini)?
            } else if matches!(
                name,
                Addk | Subk | Mulk | Modk | Powk | Divk | Idivk | Bandk | Bork | Bxork
            ) {
                // Lua's op_bitwiseK reads the integer payload directly.
                // Even an integral float has the wrong representation.
                match constant(c)? {
                    Constant::Int(_) => {}
                    Constant::Float(_) if !matches!(name, Bandk | Bork | Bxork) => {}
                    Constant::Float(_) => return Err("expected integer constant".into()),
                    _ => return Err("expected numeric constant".into()),
                }
                let helper = require(p, next, Mmbink)?;
                constant(helper.b())?;
                helper
            } else {
                reg(c)?;
                let helper = require(p, next, Mmbin)?;
                reg(helper.b())?;
                helper
            };
            reg(helper.a())?;
            check_helper(name, ins, helper)?;
        }
        Mmbin | Mmbini | Mmbink | Extraarg => {
            return Err("orphan instruction suffix".into());
        }
        Concat => {
            if b < 2 {
                return Err("concatenation needs at least two values".into());
            }
            span(a, b)?;
        }
        Close => span(a, 0)?,
        Eq | Lt | Le | Eqk | Eqi | Lti | Lei | Gti | Gei | Test | Testset => {
            reg(a)?;
            if matches!(name, Eq | Lt | Le | Testset) {
                reg(b)?;
            } else if name == Eqk {
                constant(b)?;
            }
            require(p, next, Jmp)?;
        }
        Call | Tailcall => {
            span(a, b.max(1))?;
            if name == Tailcall {
                return Ok(());
            }
            span(a, c.saturating_sub(1))?;
        }
        Forprep => {
            span(a, 3)?;
            let tail = require(p, next + ins.bx(), Forloop)?;
            if !loop_matches(ins, tail, false) {
                return Err("numeric loop uses different registers".into());
            }
        }
        Tforprep => {
            span(a, 4)?;
            let call = require(p, next + ins.bx(), Tforcall)?;
            let tail = require(p, next + ins.bx() + 1, Tforloop)?;
            if call.a() != a || !loop_matches(ins, tail, true) {
                return Err("iterator loop uses different registers".into());
            }
        }
        Tforcall => {
            if c == 0 {
                return Err("iterator requires a result register".into());
            }
            span(a, 3 + c)?;
            if require(p, next, Tforloop)?.a() != a {
                return Err("iterator loop uses different registers".into());
            }
        }
        Forloop | Tforloop => {
            span(a, if name == Forloop { 3 } else { 4 })?;
            loop_header(p, pc, ins, name == Tforloop)?;
        }
        Closure => {
            reg(a)?;
            p.protos.get(ins.bx()).ok_or("invalid nested prototype")?;
        }
        Vararg => {
            span(a, c.saturating_sub(1))?;
            vararg_register(p.flags, p.num_params, b, Some(ins.k()))?;
        }
        Getvarg => {
            reg(a)?;
            reg(b)?;
            reg(c)?;
            vararg_register(p.flags, p.num_params, b, None)?;
        }
        Errnnil => {
            reg(a)?;
            if ins.bx() != 0 {
                string(ins.bx() - 1)?;
            }
        }
        Varargprep => {
            if pc != 0 || p.flags == 0 {
                return Err("unexpected variadic prologue".into());
            }
        }
    }
    Ok(())
}

#[cfg(kani)]
#[path = "validate_proofs.rs"]
mod verification;

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn width_matches_opcode_families_for_all_suffixes() {
        use Opcode::*;
        for tag in 0..128 {
            for flag in [0, 1 << 15] {
                let word = Instruction(tag | flag);
                let expected = match word.opcode() {
                    Err(_) | Ok(Extraarg | Mmbin | Mmbink | Mmbini) => None,
                    Ok(Loadkx | Newtable) => Some(Extraarg),
                    Ok(Setlist) if word.k() => Some(Extraarg),
                    Ok(Addi | Shli | Shri) => Some(Mmbini),
                    Ok(Addk | Subk | Mulk | Modk | Powk | Divk | Idivk | Bandk | Bork | Bxork) => {
                        Some(Mmbink)
                    }
                    Ok(
                        Add | Sub | Mul | Mod | Pow | Div | Idiv | Band | Bor | Bxor | Shl | Shr,
                    ) => Some(Mmbin),
                    _ => {
                        assert_eq!(instruction_width(&[word.0], 0), Some(1));
                        continue;
                    }
                };
                assert_eq!(instruction_width(&[word.0], 0), None);
                for next in 0..128 {
                    let width = expected.filter(|&op| op as u32 == next).map(|_| 2);
                    assert_eq!(instruction_width(&[0, word.0, next], 1), width);
                }
            }
        }
        assert_eq!(instruction_width(&[], usize::MAX), None);
    }

    #[test]
    fn register_and_jump_boundaries() {
        assert!(register_span(255, 0, 255));
        assert!(register_span(254, 1, 255));
        assert!(!register_span(255, 1, 255));
        assert!(!register_span(256, 0, 255));
        assert!(!register_span(usize::MAX, 1, usize::MAX));
        assert_eq!(branch_target(4, -4, 4), Some(0));
        assert_eq!(branch_target(4, -5, 4), None);
        assert_eq!(branch_target(1, 2, 4), Some(3));
        assert_eq!(branch_target(1, 3, 4), None);
        assert_eq!(branch_target(0, 0, 0), None);
        assert_eq!(branch_target(usize::MAX, 1, usize::MAX), None);
        assert_eq!(branch_target(0, i64::MIN, usize::MAX), None);
    }

    fn op(name: &str, a: u8, b: u8, c: u8) -> Result<u32> {
        Ok(Instruction::abc(name, a, b, c, false)?.0)
    }

    fn prototype(code: Vec<u32>) -> Proto {
        Proto {
            max_stack: 2,
            code,
            ..Proto::default()
        }
    }

    #[test]
    fn validate_generated_functions() -> Result<()> {
        for source in [
            "local x=2; return function(y) return x+y end",
            "local s=0; for i=1,3 do s=s+i end return s",
            "local t={1,2}; if t[1] then print(t[2]) end",
            "return ...",
        ] {
            let syntax = crate::compiler::compile(source.as_bytes())?;
            validate(&crate::codegen::generate(&syntax)?)?;
        }
        Ok(())
    }

    #[test]
    fn check_open_result_flow() -> Result<()> {
        let open = op("CALL", 1, 1, 0)?;
        let call = op("CALL", 0, 0, 0)?;
        let ret = op("RETURN", 0, 0, 0)?;
        validate(&prototype(vec![open, call, ret]))?;
        assert!(validate(&prototype(vec![ret])).is_err());
        assert!(validate(&prototype(vec![open, op("MOVE", 0, 1, 0)?, ret])).is_err());
        assert!(validate(&prototype(vec![op("CALL", 0, 1, 0)?, call, ret])).is_err());
        let skip = op("JMP", 0, 0, 0)? | (16_777_216 << 7);
        assert!(validate(&prototype(vec![skip, open, ret])).is_err());
        Ok(())
    }

    #[test]
    fn check_fixed_and_empty_ranges() -> Result<()> {
        validate(&prototype(vec![op("RETURN", 2, 1, 0)?]))?;
        let end = op("RETURN0", 0, 0, 0)?;
        for bad in [
            op("MOVE", 0, 2, 0)?,
            op("LOADNIL", 1, 1, 0)?,
            op("CALL", 1, 2, 1)?,
            op("GETUPVAL", 0, 0, 0)?,
            op("CLOSURE", 0, 0, 0)?,
            op("LOADK", 0, 0, 0)?,
            op("EXTRAARG", 0, 0, 0)?,
            op("TEST", 1, 0, 0)?,
            op("ADD", 0, 0, 1)?,
        ] {
            assert!(validate(&prototype(vec![bad, end])).is_err());
        }
        Ok(())
    }

    #[test]
    fn branch_must_start_a_complete_instruction() -> Result<()> {
        let jmp = op("JMP", 0, 0, 0)?;
        let mut p = prototype(vec![
            jmp | (16_777_216 << 7),
            op("NEWTABLE", 0, 0, 0)?,
            op("EXTRAARG", 0, 0, 0)?,
            op("RETURN0", 0, 0, 0)?,
        ]);
        assert!(validate(&p).is_err());
        p.code[0] = jmp | (16_777_217 << 7);
        validate(&p)?;
        p.code[0] = jmp | (16_777_218 << 7);
        assert!(validate(&p).is_err());
        Ok(())
    }

    #[test]
    fn specialized_operands_match_their_lua_layout() -> Result<()> {
        let end = op("RETURN0", 0, 0, 0)?;
        let mut p = prototype(vec![op("GETFIELD", 0, 1, 0)?, end]);
        p.constants.push(Constant::Bytes(vec![0; 40].into()));
        validate(&p)?;
        p.constants[0] = Constant::Bytes(vec![0; 41].into());
        assert!(validate(&p).is_err());
        p.code = vec![op("LFALSESKIP", 0, 0, 0)?, op("LOADTRUE", 1, 0, 0)?, end];
        assert!(validate(&p).is_err());
        p.code = vec![op("NEWTABLE", 0, 0, 0)?, op("EXTRAARG", 1, 0, 0)?, end];
        assert!(validate(&p).is_err());
        p.code[0] |= 1 << 15;
        validate(&p)?;
        p.code[0] |= 33 << 16;
        assert!(validate(&p).is_err());
        Ok(())
    }

    #[test]
    fn loop_pairs_have_matching_back_edges_and_registers() -> Result<()> {
        for (prep, tail, distance) in [("FORPREP", "FORLOOP", 1), ("TFORPREP", "TFORLOOP", 2)] {
            let mut code = vec![op(prep, 0, 0, 0)?];
            if distance == 2 {
                code.push(op("TFORCALL", 0, 0, 1)?);
            }
            code.push(op(tail, 0, 0, 0)? | (distance << 15));
            code.push(op("RETURN0", 0, 0, 0)?);
            let mut p = prototype(code);
            p.max_stack = 4;
            validate(&p)?;
            p.code[distance as usize] ^= 1 << 15;
            assert!(validate(&p).is_err());
            p.code[distance as usize] ^= 1 << 15;
            p.code[0] = op("LOADTRUE", 0, 0, 0)?;
            assert!(validate(&p).is_err());
        }
        Ok(())
    }

    #[test]
    fn hidden_frame_adjustment_fits_the_last_byte() -> Result<()> {
        let mut p = prototype(vec![
            op("VARARGPREP", 0, 0, 0)?,
            op("TAILCALL", 0, 1, 255)?,
            op("RETURN", 0, 0, 255)?,
        ]);
        p.num_params = 254;
        p.max_stack = 255;
        p.flags = HIDDEN_ARGS;
        validate(&p)?;
        for pc in [1, 2] {
            p.code[pc] ^= 1 << 24;
            assert_eq!(
                validate(&p),
                Err(format!("instruction {pc}: wrong return frame adjustment"))
            );
            p.code[pc] ^= 1 << 24;
        }
        p.num_params = 255;
        assert_eq!(validate(&p), Err("invalid variadic frame".into()));
        p.num_params = 254;
        p.flags = TABLE_ARGS;
        p.code[1] = op("TAILCALL", 0, 1, 0)?;
        p.code[2] = op("RETURN", 0, 0, 0)?;
        validate(&p)?;
        assert_eq!(vararg_adjustment(0, 255), 0);
        assert_eq!(vararg_adjustment(HIDDEN_ARGS, 0), 1);
        Ok(())
    }

    #[test]
    fn variadic_reads_preserve_kind_and_register_error_order() -> Result<()> {
        let mut p = prototype(vec![
            op("VARARGPREP", 0, 0, 0)?,
            op("VARARG", 1, 255, 2)?,
            op("RETURN", 1, 2, 1)?,
        ]);
        p.flags = HIDDEN_ARGS;
        validate(&p)?; // The hidden bulk read has no table operand.
        p.flags = TABLE_ARGS;
        p.code[2] = op("RETURN", 1, 2, 0)?;
        assert_eq!(
            validate(&p),
            Err("instruction 1: wrong vararg storage kind".into())
        );
        p.code[1] = Instruction::abc("VARARG", 1, 1, 2, true)?.0;
        assert_eq!(
            validate(&p),
            Err("instruction 1: wrong vararg table register".into())
        );
        p.code[1] = Instruction::abc("VARARG", 1, 0, 2, true)?.0;
        validate(&p)?;
        p.code[1] = op("GETVARG", 1, 0, 1)?;
        assert_eq!(
            validate(&p),
            Err("instruction 1: invalid hidden vararg register".into())
        );
        p.code[1] = op("GETVARG", 1, 2, 1)?;
        assert!(
            validate(&p)
                .unwrap_err()
                .contains("register range exceeds frame")
        );
        p.flags = HIDDEN_ARGS | TABLE_ARGS;
        assert_eq!(validate(&p), Err("invalid variadic frame".into()));
        Ok(())
    }

    #[test]
    fn hidden_argument_frame_has_a_single_entry_point() -> Result<()> {
        let mut p = prototype(vec![
            op("VARARGPREP", 0, 0, 0)?,
            op("GETVARG", 1, 0, 1)?,
            op("RETURN", 1, 2, 1)?,
        ]);
        p.flags = HIDDEN_ARGS;
        validate(&p)?;
        for word in [
            op("VARARGPREP", 0, 0, 0)?,
            op("GETVARG", 1, 1, 1)?,
            op("GETVARG", 1, 2, 1)?,
            op("JMP", 0, 0, 0)? | (16_777_213 << 7),
        ] {
            p.code[1] = word;
            assert!(validate(&p).is_err());
        }
        Ok(())
    }

    #[test]
    fn bitwise_constants_require_integer_storage() -> Result<()> {
        for (opcode, event) in [("BANDK", 13), ("BORK", 14), ("BXORK", 15), ("ADDK", 6)] {
            let mut p = prototype(vec![
                op(opcode, 0, 1, 0)?,
                op("MMBINK", 1, 0, event)?,
                op("RETURN1", 0, 0, 0)?,
            ]);
            p.constants.push(Constant::Int(3));
            validate(&p)?;
            for n in [3.0, 1.5] {
                p.constants[0] = Constant::Float(n);
                if opcode == "ADDK" {
                    validate(&p)?;
                } else {
                    assert!(validate(&p).unwrap_err().contains("integer constant"));
                }
            }
        }
        Ok(())
    }

    #[test]
    fn enum_dispatch_preserves_instruction_diagnostics() -> Result<()> {
        let ret = op("RETURN0", 0, 0, 0)?;
        for (head, error) in [
            (op("MOVE", 2, 0, 0)?, "MOVE: register range exceeds frame"),
            (op("ADDI", 0, 0, 0)?, "expected MMBINI at 1"),
            (op("ADDK", 0, 0, 0)?, "expected MMBINK at 1"),
            (op("ADD", 0, 0, 0)?, "expected MMBIN at 1"),
        ] {
            let mut p = prototype(vec![head, ret]);
            p.constants.push(Constant::Int(1));
            assert_eq!(validate(&p), Err(format!("instruction 0: {error}")));
        }
        Ok(())
    }

    #[test]
    fn operand_errors_keep_prologue_suffix_and_child_locations() -> Result<()> {
        let ret = op("RETURN0", 0, 0, 0)?;
        let mut p = prototype(vec![ret]);
        p.flags = HIDDEN_ARGS;
        assert_eq!(validate(&p).unwrap_err(), "expected VARARGPREP at 0");
        let add = op("ADD", 0, 0, 0)?;
        let mut child = prototype(vec![add]);
        assert_eq!(
            validate(&child).unwrap_err(),
            "instruction 0: missing instruction"
        );
        child.code.push(127);
        assert_eq!(
            validate(&child).unwrap_err(),
            "instruction 0: invalid opcode"
        );
        child.code[1] = ret;
        let mut parent = prototype(vec![ret]);
        parent.protos.push(child);
        assert_eq!(
            validate(&parent).unwrap_err(),
            "prototype 0: instruction 0: expected MMBIN at 1"
        );
        Ok(())
    }

    #[test]
    fn arithmetic_helper_matches_fast_path() -> Result<()> {
        let mut p = prototype(vec![
            op("ADDI", 0, 1, 124)?,
            op("MMBINI", 1, 130, 7)?,
            op("RETURN1", 0, 0, 0)?,
        ]);
        validate(&p)?;
        for (a, b, event) in [(1, 130, 6), (0, 130, 7), (1, 130, 10), (1, 124, 7)] {
            p.code[1] = op("MMBINI", a, b, event)?;
            assert!(validate(&p).is_err());
        }
        Ok(())
    }

    #[test]
    fn captured_variables_are_relative_to_parent() -> Result<()> {
        let mut p = prototype(vec![op("RETURN0", 0, 0, 0)?]);
        let mut child = p.clone();
        child.upvalues.push(Upvalue {
            in_stack: true,
            index: 1,
            kind: 0,
        });
        p.protos.push(child);
        validate(&p)?;
        p.protos[0].upvalues[0].index = 2;
        assert!(validate(&p).is_err());
        Ok(())
    }
}
