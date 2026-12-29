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
        "CALL" => {}
        _ => return None,
    }
    register(p, pc, call.a())
}

pub(super) fn index_error(p: &Proto, pc: usize, reg: usize, message: String) -> String {
    if message.ends_with(" value")
        && let Some((key, kind)) = register(p, pc, reg)
    {
        return format!("{message} ({kind} '{}')", String::from_utf8_lossy(key));
    }
    message
}

fn register(p: &Proto, pc: usize, mut reg: usize) -> Option<(&[u8], &'static str)> {
    if let Some(local) = p
        .debug
        .locals
        .iter()
        .filter(|v| (v.start_pc..v.end_pc).contains(&(pc as u32)))
        .nth(reg)
    {
        return Some((local.name.as_deref()?, "local"));
    }
    for (pos, &word) in p.code[..pc].iter().enumerate().rev() {
        let ins = Instruction(word);
        let op = ins.name().ok()?;
        if matches!(op, "JMP" | "RETURN" | "RETURN0" | "TAILCALL") {
            return None;
        }
        if ins.a() != reg {
            continue;
        }
        return match op {
            "MOVE" => {
                reg = ins.b();
                if let Some(local) = p
                    .debug
                    .locals
                    .iter()
                    .filter(|v| (v.start_pc..v.end_pc).contains(&(pos as u32)))
                    .nth(reg)
                {
                    Some((local.name.as_deref()?, "local"))
                } else {
                    continue;
                }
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
            "GETTABLE" => {
                // Wide global accesses materialize both _ENV and the key.
                // LOADKX stores its full index in the following EXTRAARG.
                let mut start = pos.checked_sub(1)?;
                let last = Instruction(p.code[start]);
                let index = match last.name().ok()? {
                    "LOADK" if last.a() == ins.c() => last.bx(),
                    "EXTRAARG" => {
                        start = start.checked_sub(1)?;
                        let key = Instruction(p.code[start]);
                        if key.name().ok()? != "LOADKX" || key.a() != ins.c() {
                            return None;
                        }
                        last.ax()
                    }
                    _ => return None,
                };
                let env = start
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
                Some((field(p, index)?, if env { "global" } else { "field" }))
            }
            _ => None,
        };
    }
    None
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
