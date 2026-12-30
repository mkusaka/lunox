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

enum Origin<'a> {
    Name(&'a [u8], &'static str),
    Operation(usize, Instruction),
}

fn upvalue(p: &Proto, index: usize) -> &[u8] {
    // Stripping the debug table removes the spelling, not the upvalue
    // origin. Lua still prefers this over registry names.
    p.debug
        .upvalue_names
        .get(index)
        .and_then(Option::as_deref)
        .unwrap_or(b"?")
}

// Follow only descending register moves. Table and key operands use
// these basic origins without recursively expanding earlier accesses.
fn origin(p: &Proto, mut pc: usize, mut reg: usize) -> Option<Origin<'_>> {
    loop {
        if let Some(name) = p
            .debug
            .locals
            .iter()
            .filter(|v| (v.start_pc..v.end_pc).contains(&(pc as u32)))
            .nth(reg)
            .and_then(|local| local.name.as_deref())
        {
            return Some(Origin::Name(name, "local"));
        }
        let pos = definition(p, pc, reg)?;
        let ins = Instruction(p.code[pos]);
        return Some(match ins.name().ok()? {
            "MOVE" if ins.b() < reg => {
                reg = ins.b();
                pc = pos;
                continue;
            }
            "GETUPVAL" => Origin::Name(upvalue(p, ins.b()), "upvalue"),
            "LOADK" => Origin::Name(field(p, ins.bx())?, "constant"),
            "LOADKX" => {
                let key = Instruction(*p.code.get(pos + 1)?);
                if key.name().ok()? != "EXTRAARG" {
                    return None;
                }
                Origin::Name(field(p, key.ax())?, "constant")
            }
            _ => Origin::Operation(pos, ins),
        });
    }
}

pub(super) fn register(p: &Proto, pc: usize, reg: usize) -> Option<(&[u8], &'static str)> {
    let (pos, ins) = match origin(p, pc, reg)? {
        Origin::Name(name, kind) => return Some((name, kind)),
        Origin::Operation(pos, ins) => (pos, ins),
    };
    let op = ins.name().ok()?;
    let key = match op {
        "GETTABUP" | "GETFIELD" => field(p, ins.c())?,
        "SELF" => return Some((field(p, ins.c())?, "method")),
        "GETI" => return Some((b"integer index", "field")),
        "GETTABLE" | "GETVARG" => match origin(p, pos, ins.c()) {
            Some(Origin::Name(key, "constant")) => key,
            _ => b"?",
        },
        _ => return None,
    };
    let environment = if op == "GETTABUP" {
        upvalue(p, ins.b()) == b"_ENV"
    } else {
        matches!(
            origin(p, pos, ins.b()),
            Some(Origin::Name(b"_ENV", "local" | "upvalue"))
        )
    };
    Some((key, if environment { "global" } else { "field" }))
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

#[test]
fn stripped_calls_keep_the_origin_without_inventing_upvalue_names() -> Result<(), String> {
    let source = br#"
local alias=table.move
local function fail() return alias({},false,1,2) end
local ok,e=xpcall(fail,debug.traceback)
assert(not ok and e:find("to '?'",1,true) and e:find("[C]: in upvalue '?'",1,true),e)
local function global() return type() end
ok,e=xpcall(global,debug.traceback)
assert(not ok and e:find("[C]: in field 'type'",1,true),e)
local seen={}
debug.sethook(function(event)
    local info=debug.getinfo(2,"nf")
    if info.func==table.move then seen[#seen+1]=info.namewhat..":"..info.name end
end,"cr")
local m=table.move
m({},1,0,1)
local function body() return m({},1,0,1) end
body()
debug.sethook()
assert(table.concat(seen,",")=="field:move,field:move,upvalue:?,upvalue:?")
"#;
    let p = crate::codegen::compile_chunk(source, b"=stripped-sites")?;
    crate::Lua::new().run_bytecode(&crate::chunk::dump(&p, true)?)?;
    Ok(())
}

#[test]
fn stripped_table_keys_follow_constant_moves_and_named_locals_hide_them() -> Result<(), String> {
    let source = br#"
local function fn()
 local t={copy=table.move}
 local key='copy'
 local ignored=1
 t[key]({},false)
end
local function alias()
 local t={copy=table.move}
 local key='copy'
 local k=key
 t[k]({},false)
end
local function label()
 local t={copy=table.move}
 local key='copy'
 t[key]({},false)
end
local function simple()
 local t={copy=table.move}
 local key='copy'
 local use=t[key]
 use({},false)
end
for _,v in ipairs{fn,alias,label,simple} do
 for _,strip in ipairs{false,true} do
   local f=assert(load(string.dump(v,strip)))
   local ok,msg=pcall(f)
   print(strip,msg:match("to '([^']+)'"))
 end
end
local function explicit()
 local _ENV={move=table.move}
 return move({},false)
end
for _,strip in ipairs{false,true} do
 local f=assert(load(string.dump(explicit,strip)))
 local ok,msg=xpcall(f,debug.traceback)
 print(strip,msg:match("\n\t([^\n]+)"))
end
"#;
    let p = crate::codegen::compile_chunk(source, b"=key-moves")?;
    let mut vm = crate::Lua::new();
    vm.run_bytecode(&crate::chunk::dump(&p, false)?)?;
    assert_eq!(vm.take_output(), b"false\t?\ntrue\tcopy\nfalse\t?\ntrue\tcopy\nfalse\t?\ntrue\tcopy\nfalse\tuse\ntrue\tcopy\nfalse\t[C]: in global 'move'\ntrue\t[C]: in field 'move'\n");
    Ok(())
}
