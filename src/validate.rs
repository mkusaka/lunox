//! Structural checks for Lua 5.5 prototypes. This pass does not infer register
//! types, prove termination or replace the VM's runtime bounds checks.
use crate::chunk::{Constant, Proto};
use crate::opcode::Instruction;

type Result<T> = std::result::Result<T, String>;

/// Validate every instruction and child prototype, including unreachable code.
/// The outermost prototype can have externally supplied upvalues.
pub fn validate(proto: &Proto) -> Result<()> {
    check_proto(proto, 0)
}

fn check_proto(p: &Proto, depth: usize) -> Result<()> {
    if depth > 100 {
        return Err("function nesting limit".into());
    }
    if p.code.is_empty() || p.max_stack < p.num_params || p.upvalues.len() > 255 {
        return Err("invalid prototype descriptor".into());
    }
    let mut pc = 0;
    let mut open = None;
    while pc < p.code.len() {
        let word = Instruction(p.code[pc]);
        if let Some(start) = input_top(word)?
            && !open.is_some_and(|base| base >= start)
        {
            return Err(format!("instruction {pc}: missing open results"));
        }
        open = match word.name()? {
            "CALL" | "VARARG" if word.c() == 0 => Some(word.a()),
            // Upstream emits a fallback RETURN after a tail call.
            "TAILCALL" => Some(word.a()),
            _ => None,
        };
        let consumed = check_op(p, pc).map_err(|err| format!("instruction {pc}: {err}"))?;
        pc += consumed;
    }
    for (index, child) in p.protos.iter().enumerate() {
        for up in &child.upvalues {
            let limit = if up.in_stack { usize::from(p.max_stack) } else { p.upvalues.len() };
            if usize::from(up.index) >= limit {
                return Err(format!("prototype {index}: invalid captured variable"));
            }
        }
        check_proto(child, depth + 1).map_err(|err| format!("prototype {index}: {err}"))?;
    }
    Ok(())
}

fn at(p: &Proto, pc: usize) -> Result<Instruction> {
    p.code.get(pc).copied().map(Instruction).ok_or_else(|| "missing instruction".into())
}

fn require(p: &Proto, pc: usize, kind: &str) -> Result<Instruction> {
    let instruction = at(p, pc)?;
    if instruction.name()? != kind {
        return Err(format!("expected {kind} at {pc}"));
    }
    Ok(instruction)
}

// In Lua's register convention a variable-length list is passed straight
// to the next instruction. Its length may be zero. Even in that case the
// consumer must have a valid range, including any preceding fixed values.
fn input_top(word: Instruction) -> Result<Option<usize>> {
    Ok(match word.name()? {
        "RETURN" if word.b() == 0 => Some(word.a()),
        "CALL" | "TAILCALL" if word.b() == 0 => Some(word.a() + 1),
        "SETLIST" if word.vb() == 0 => Some(word.a() + 1),
        _ => None,
    })
}

fn target(p: &Proto, next: usize, offset: i64) -> Result<()> {
    let pc = next.checked_add_signed(offset as isize).ok_or("invalid branch target")?;
    let dest = at(p, pc)?;
    if input_top(dest)?.is_some() {
        return Err("branch skips open result producer".into());
    }
    match dest.name()? {
        "EXTRAARG" | "MMBIN" | "MMBINK" | "MMBINI" => Err("branch into instruction pair".into()),
        _ => Ok(()),
    }
}

fn check_op(p: &Proto, pc: usize) -> Result<usize> {
    let ins = Instruction(p.code[pc]);
    let name = ins.name()?;
    let (a, b, c) = (ins.a(), ins.b(), ins.c());
    let next = pc + 1;
    let top = usize::from(p.max_stack);
    let span = |base: usize, len: usize| -> Result<()> {
        if base + len > top {
            return Err(format!("{name}: register range exceeds frame"));
        }
        Ok(())
    };
    let reg = |i| span(i, 1);
    let up = |i: usize| -> Result<()> {
        if i >= p.upvalues.len() {
            return Err("invalid upvalue".into());
        }
        Ok(())
    };
    let constant = |i: usize| p.constants.get(i).ok_or("invalid constant index");
    let string = |i| -> Result<()> {
        if !matches!(constant(i)?, Constant::Bytes(_)) {
            return Err("expected string constant".into());
        }
        Ok(())
    };
    let value_c = || -> Result<()> {
        if ins.k() {
            constant(c)?;
        } else {
            reg(c)?;
        }
        Ok(())
    };
    let mut width = 1;
    match name {
        "RETURN0" => return Ok(1),
        "RETURN1" => {
            reg(a)?;
            return Ok(1);
        }
        "RETURN" => {
            // Both an empty fixed return and an open result list can start
            // one past the last fixed register.
            span(a, b.saturating_sub(1))?;
            return Ok(1);
        }
        "JMP" => {
            target(p, next, ins.sj())?;
            return Ok(1);
        }
        "MOVE" | "UNM" | "BNOT" | "NOT" | "LEN" | "GETI" => {
            reg(a)?;
            reg(b)?;
        }
        "LOADI" | "LOADF" | "LOADFALSE" | "LOADTRUE" | "TBC" => reg(a)?,
        "LOADK" => {
            reg(a)?;
            constant(ins.bx())?;
        }
        "LOADKX" => {
            reg(a)?;
            constant(require(p, next, "EXTRAARG")?.ax())?;
            width = 2;
        }
        "LOADNIL" => span(a, b + 1)?,
        "LFALSESKIP" => {
            reg(a)?;
            target(p, next, 1)?;
        }
        "GETUPVAL" | "SETUPVAL" => {
            reg(a)?;
            up(b)?;
        }
        "GETTABUP" => {
            reg(a)?;
            up(b)?;
            string(c)?;
        }
        "GETTABLE" => {
            reg(a)?;
            reg(b)?;
            reg(c)?;
        }
        "GETFIELD" | "SELF" => {
            span(a, if name == "SELF" { 2 } else { 1 })?;
            reg(b)?;
            string(c)?;
        }
        "SETTABUP" => {
            up(a)?;
            string(b)?;
            value_c()?;
        }
        "SETTABLE" | "SETFIELD" | "SETI" => {
            reg(a)?;
            if name == "SETTABLE" {
                reg(b)?;
            } else if name == "SETFIELD" {
                string(b)?;
            }
            value_c()?;
        }
        "NEWTABLE" | "SETLIST" => {
            reg(a)?;
            if name == "SETLIST" {
                span(a + 1, ins.vb())?;
            }
            if name == "NEWTABLE" || ins.k() {
                require(p, next, "EXTRAARG")?;
                width = 2;
            }
        }
        "ADDI" | "SHLI" | "SHRI" | "ADDK" | "SUBK" | "MULK" | "MODK" | "POWK"
        | "DIVK" | "IDIVK" | "BANDK" | "BORK" | "BXORK" | "ADD" | "SUB" | "MUL"
        | "MOD" | "POW" | "DIV" | "IDIV" | "BAND" | "BOR" | "BXOR" | "SHL" | "SHR" => {
            reg(a)?;
            reg(b)?;
            let helper = if name.ends_with('I') {
                require(p, next, "MMBINI")?
            } else if name.ends_with('K') {
                if !matches!(constant(c)?, Constant::Int(_) | Constant::Float(_)) {
                    return Err("expected numeric constant".into());
                }
                let helper = require(p, next, "MMBINK")?;
                constant(helper.b())?;
                helper
            } else {
                reg(c)?;
                let helper = require(p, next, "MMBIN")?;
                reg(helper.b())?;
                helper
            };
            reg(helper.a())?;
            if !(6..=17).contains(&helper.c()) {
                return Err("invalid binary metamethod".into());
            }
            width = 2;
        }
        "MMBIN" | "MMBINI" | "MMBINK" | "EXTRAARG" => {
            return Err("orphan instruction suffix".into());
        }
        "CONCAT" => {
            if b < 2 {
                return Err("concatenation needs at least two values".into());
            }
            span(a, b)?;
        }
        "CLOSE" => span(a, 0)?,
        "EQ" | "LT" | "LE" | "EQK" | "EQI" | "LTI" | "LEI" | "GTI" | "GEI" | "TEST"
        | "TESTSET" => {
            reg(a)?;
            if matches!(name, "EQ" | "LT" | "LE" | "TESTSET") {
                reg(b)?;
            } else if name == "EQK" {
                constant(b)?;
            }
            require(p, next, "JMP")?;
            target(p, next, 1)?;
        }
        "CALL" | "TAILCALL" => {
            span(a, b.max(1))?;
            if name == "TAILCALL" {
                return Ok(1);
            }
            span(a, c.saturating_sub(1))?;
        }
        "FORPREP" => {
            span(a, 3)?;
            if require(p, next + ins.bx(), "FORLOOP")?.a() != a {
                return Err("numeric loop uses different registers".into());
            }
            target(p, next, ins.bx() as i64 + 1)?;
        }
        "TFORPREP" => {
            span(a, 4)?;
            if require(p, next + ins.bx(), "TFORCALL")?.a() != a {
                return Err("iterator loop uses different registers".into());
            }
        }
        "TFORCALL" => {
            span(a, 3 + c.max(1))?;
            if require(p, next, "TFORLOOP")?.a() != a {
                return Err("iterator loop uses different registers".into());
            }
        }
        "FORLOOP" | "TFORLOOP" => {
            span(a, if name == "FORLOOP" { 3 } else { 4 })?;
            target(p, next, -(ins.bx() as i64))?;
        }
        "CLOSURE" => {
            reg(a)?;
            p.protos.get(ins.bx()).ok_or("invalid nested prototype")?;
        }
        "VARARG" => {
            span(a, c.saturating_sub(1))?;
            if ins.k() {
                reg(b)?;
            }
        }
        "GETVARG" => {
            reg(a)?;
            reg(c)?;
        }
        "ERRNNIL" => {
            reg(a)?;
            if ins.bx() != 0 {
                string(ins.bx() - 1)?;
            }
        }
        "VARARGPREP" => {}
        _ => return Err(format!("unclassified opcode {name}")),
    }
    if pc + width >= p.code.len() {
        return Err("missing fallthrough instruction".into());
    }
    Ok(width)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::chunk::Upvalue;

    fn op(name: &str, a: u8, b: u8, c: u8) -> Result<u32> {
        Ok(Instruction::abc(name, a, b, c, false)?.0)
    }

    fn prototype(code: Vec<u32>) -> Proto {
        Proto { max_stack: 2, code, ..Proto::default() }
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
        let open = op("VARARG", 1, 0, 0)?;
        let call = op("CALL", 0, 0, 0)?;
        let ret = op("RETURN", 0, 0, 0)?;
        validate(&prototype(vec![open, call, ret]))?;
        assert!(validate(&prototype(vec![ret])).is_err());
        assert!(validate(&prototype(vec![open, op("MOVE", 0, 1, 0)?, ret])).is_err());
        assert!(validate(&prototype(vec![op("VARARG", 0, 0, 0)?, call, ret])).is_err());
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
    fn captured_variables_are_relative_to_parent() -> Result<()> {
        let mut p = prototype(vec![op("RETURN0", 0, 0, 0)?]);
        let mut child = p.clone();
        child.upvalues.push(Upvalue { in_stack: true, index: 1, kind: 0 });
        p.protos.push(child);
        validate(&p)?;
        p.protos[0].upvalues[0].index = 2;
        assert!(validate(&p).is_err());
        Ok(())
    }
}
