//! Recover a call name only on demand. Register numbers for locals follow
//! the order of the debug records active at the instruction in question.
use crate::{
    chunk::{Constant, Proto},
    opcode::Instruction,
};

fn field(p: &Proto, k: usize) -> Option<&[u8]> {
    match p.constants.get(k)? {
        Constant::Bytes(b) => Some(b),
        _ => None,
    }
}

pub(super) fn call_site(p: &Proto, pc: usize) -> Option<(&[u8], &'static str)> {
    let call = Instruction(*p.code.get(pc)?);
    match call.name().ok()? {
        "TFORCALL" => return Some((b"for iterator", "for iterator")),
        "CALL" | "TAILCALL" => {}
        _ => return None,
    }
    register(p, pc, call.a())
}

pub(super) fn argument_site(p: &Proto, pc: usize) -> Option<(&[u8], &'static str)> {
    let call = Instruction(*p.code.get(pc)?);
    match call.name().ok()? {
        "CALL" | "TAILCALL" => register(p, pc, call.a()),
        _ => None,
    }
}

pub(super) fn index_error(p: &Proto, pc: usize, reg: usize, message: String) -> String {
    if message.ends_with(" value")
        && let Some((key, kind)) = register(p, pc, reg)
    {
        return format!("{message} ({kind} '{}')", String::from_utf8_lossy(key));
    }
    message
}

// Lua only trusts an assignment if no earlier jump can skip it
// and still reach the use. A branch in a later argument therefore
// cannot erase a previously resolved function name.
fn writer_step(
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

fn definition(p: &Proto, mut stop: usize, reg: usize) -> Option<usize> {
    if matches!(
        Instruction(*p.code.get(stop)?).name().ok()?,
        "MMBIN" | "MMBINI" | "MMBINK"
    ) {
        stop = stop.checked_sub(1)?;
    }
    let mut state = (0, None);
    for (pos, &word) in p.code[..stop].iter().enumerate() {
        let ins = Instruction(word);
        let op = ins.name().ok()?;
        // EXTRAARG after a table constructor often encodes a zero
        // payload. It does not write R0, nor do stores or test opcodes
        // with a coincidentally matching A field.
        let writes = match op {
            "LOADNIL" => (ins.a()..=ins.a() + ins.b()).contains(&reg),
            "TFORCALL" => reg >= ins.a() + 2,
            "CALL" | "TAILCALL" => reg >= ins.a(),
            "JMP" | "SETUPVAL" | "SETTABUP" | "SETTABLE" | "SETI" | "SETFIELD" | "MMBIN"
            | "MMBINI" | "MMBINK" | "CLOSE" | "TBC" | "EQ" | "LT" | "LE" | "EQK" | "EQI"
            | "LTI" | "LEI" | "GTI" | "GEI" | "TEST" | "RETURN" | "RETURN0" | "RETURN1"
            | "TFORPREP" | "SETLIST" | "ERRNNIL" | "VARARGPREP" | "EXTRAARG" => false,
            _ => ins.a() == reg,
        };
        let jump = if op == "JMP" {
            crate::validate::branch_target(pos + 1, ins.sj(), p.code.len())
        } else {
            None
        };
        state = writer_step(state, pos, stop, jump, writes);
    }
    state.1
}

pub(super) fn register(p: &Proto, mut pc: usize, mut reg: usize) -> Option<(&[u8], &'static str)> {
    loop {
        if let Some(local) = p
            .debug
            .locals
            .iter()
            .filter(|v| (v.start_pc..v.end_pc).contains(&(pc as u32)))
            .nth(reg)
        {
            return Some((local.name.as_deref()?, "local"));
        }
        let pos = definition(p, pc, reg)?;
        let ins = Instruction(p.code[pos]);
        return match ins.name().ok()? {
            "MOVE" if ins.b() < reg => {
                reg = ins.b();
                pc = pos;
                continue;
            }
            "GETUPVAL" => Some((p.debug.upvalue_names.get(ins.b())?.as_deref()?, "upvalue")),
            "GETTABUP" => {
                let name = p
                    .debug
                    .upvalue_names
                    .get(ins.b())
                    .and_then(Option::as_deref);
                let kind = if name.is_some_and(|n| n != b"_ENV") {
                    "field"
                } else {
                    "global"
                };
                Some((field(p, ins.c())?, kind))
            }
            "SELF" => Some((field(p, ins.c())?, "method")),
            "GETFIELD" => Some((field(p, ins.c())?, "field")),
            "GETI" => Some((b"integer index", "field")),
            "GETTABLE" | "GETVARG" => {
                // Wide global accesses materialize both _ENV and the key.
                // LOADKX stores its full index in the following EXTRAARG.
                let mut start = pos.checked_sub(1)?;
                // Wide method calls copy the receiver between the key load
                // and the lookup. That move does not overwrite the key.
                let copy = Instruction(p.code[start]);
                let method = copy.name() == Ok("MOVE")
                    && copy.a() == ins.a() + 1
                    && copy.b() == ins.b()
                    && ins.c() == ins.a() + 2;
                if method {
                    start = start.checked_sub(1)?;
                }
                let last = Instruction(p.code[start]);
                let index = match last.name().ok()? {
                    "LOADK" if last.a() == ins.c() => last.bx(),
                    "EXTRAARG" => {
                        start = start.checked_sub(1)?;
                        let key = Instruction(p.code[start]);
                        if key.name().ok()? != "LOADKX" || key.a() != ins.c() {
                            return Some((b"?", "field"));
                        }
                        last.ax()
                    }
                    _ => return Some((b"?", "field")),
                };
                let env = !method
                    && start
                        .checked_sub(1)
                        .map(|i| Instruction(p.code[i]))
                        .is_some_and(|load| {
                            load.name() == Ok("GETUPVAL")
                                && load.a() == ins.b()
                                && p.debug
                                    .upvalue_names
                                    .get(load.b())
                                    .and_then(Option::as_deref)
                                    == Some(b"_ENV")
                        });
                Some((
                    field(p, index).unwrap_or(b"?"),
                    if env { "global" } else { "field" },
                ))
            }
            _ => None,
        };
    }
}

#[test]
fn call_names_survive_serialization() -> Result<(), String> {
    use crate::{Lua, chunk, codegen};
    let src = br#"
        local g = {x = function()
            local a = debug.getinfo(2)
            assert(a.name == 'f' and a.namewhat == 'local')
            local b = debug.getinfo(1)
            assert(b.name == 'x' and b.namewhat == 'field')
            return 20
        end}
        local f = function() return g.x()+22 end
        assert(f() == 42)
        assert(debug.getinfo(f).namewhat == '')
    "#;
    Lua::new().run(src)?;
    let proto = codegen::compile_chunk(src, b"@symbols.lua")?;
    Lua::new().run_bytecode(&chunk::dump(&proto, false)?)?;
    Ok(())
}

#[test]
fn large_global_names_in_bytecode_errors() -> Result<(), String> {
    let data = (70_001..=70_300)
        .map(|n| n.to_string())
        .collect::<Vec<_>>()
        .join(",");
    let src = format!("local t={{{data}}} return missing[5]");
    let p = crate::codegen::compile_chunk(src.as_bytes(), b"=global")?;
    let error = crate::Lua::new()
        .run_bytecode(&crate::chunk::dump(&p, false)?)
        .expect_err("missing global");
    assert!(error.contains("global 'missing'"), "{error}");
    Ok(())
}
