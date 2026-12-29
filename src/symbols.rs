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
    let mut reg = call.a();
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
            "GETTABUP" => Some((field(p, ins.c())?, "global")),
            "SELF" => Some((field(p, ins.c())?, "method")),
            "GETFIELD" => Some((field(p, ins.c())?, "field")),
            "GETTABLE" => {
                let key = Instruction(*p.code.get(pos.checked_sub(1)?)?);
                if key.name().ok()? != "LOADK" || key.a() != ins.c() {
                    return None;
                }
                Some((field(p, key.bx())?, "field"))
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
