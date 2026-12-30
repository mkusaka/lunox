//! Opt-in prototype inspection following the table layouts in Lua 5.5 ltests.c.
//! This is intentionally a subset of the test library, not a C API emulator.
use super::{Key, Lua, Result, Value, Values, at, test_api::Dispatch};
use crate::chunk::{Constant, Proto};
use crate::opcode::{Instruction, NAMES};
use std::rc::Rc;

static INSPECTION: Dispatch = Dispatch {
    native: Lua::inspection_api,
    closure: None,
};

impl Lua {
    /// Install a test-only global `T` with `listcode`, `listk`, and `limits`.
    /// For tree closures the inspected prototype is what `string.dump` would emit.
    /// Loaded bytecode is inspected directly, including any stripped debug data.
    pub fn enable_test_inspection(&mut self) -> Result<()> {
        let table = self.guest_table()?;
        for (field, name) in [
            ("listcode", "T.listcode"),
            ("listk", "T.listk"),
            ("limits", "T.limits"),
        ] {
            self.set(
                table,
                Key::bytes(field.as_bytes().to_vec()),
                Value::Native(name),
            );
        }
        self.set(0, Key::bytes(b"T".to_vec()), Value::Table(table));
        // Saved test functions and closures remain callable after replacing T.
        self.test_dispatch.get_or_insert(&INSPECTION);
        Ok(())
    }

    fn inspection_api(&mut self, name: &str, args: Values) -> Result<Values> {
        match name {
            "T.listcode" | "T.listk" | "T.limits" => {
                Ok(vec![self.inspect_prototype(name, at(&args, 0))?])
            }
            _ => Err("test API disabled".into()),
        }
    }

    pub(super) fn inspect_prototype(&mut self, name: &str, arg: Value) -> Result<Value> {
        if name == "T.limits" {
            let table = self.guest_table()?;
            let max = Instruction(u32::MAX);
            for (field, value) in [
                ("IS32INT", i64::from(std::ffi::c_int::BITS >= 32)),
                ("MAXARG_Ax", max.ax() as i64),
                ("MAXARG_Bx", max.bx() as i64),
                ("OFFSET_sBx", -Instruction(0).sbx()),
                ("NUM_OPCODES", NAMES.len() as i64),
            ] {
                self.set(
                    table,
                    Key::bytes(field.as_bytes().to_vec()),
                    Value::Int(value),
                );
            }
            return Ok(Value::Table(table));
        }
        let Value::Function(id) = arg else {
            return Err("Lua function expected".into());
        };
        let function = if let Some(f) = self.byte_functions.get(&id) {
            f.clone()
        } else {
            let closure = self
                .functions
                .get(id)
                .and_then(Option::as_ref)
                .ok_or("Lua function expected")?;
            Rc::new(closure.compile_frame()?)
        };
        let p = &function.proto;
        let table = self.guest_table()?;
        if name == "T.listcode" {
            self.list_code(table, p)?;
        } else {
            for (index, k) in p.constants.iter().enumerate() {
                let value = match k {
                    Constant::Nil => Value::Nil,
                    Constant::Bool(b) => Value::Bool(*b),
                    Constant::Int(i) => Value::Int(*i),
                    Constant::Float(f) => Value::Float(*f),
                    Constant::Bytes(bytes) => Value::Bytes(bytes.clone()),
                };
                self.set(table, Key::Int(index as i64 + 1), value);
            }
        }
        Ok(Value::Table(table))
    }

    fn list_code(&mut self, table: usize, p: &Proto) -> Result<()> {
        self.set(
            table,
            Key::bytes(b"maxstack".to_vec()),
            Value::Int(p.max_stack.into()),
        );
        self.set(
            table,
            Key::bytes(b"numparams".to_vec()),
            Value::Int(p.num_params.into()),
        );
        let mut line = if p.debug.line_deltas.is_empty() {
            -1
        } else {
            i64::from(p.line_defined)
        };
        let mut anchors = p.debug.absolute_lines.iter();
        for (pc, &word) in p.code.iter().enumerate() {
            let delta = p.debug.line_deltas.get(pc).copied().unwrap_or(0);
            let marker = if delta == i8::MIN {
                let &(at, absolute) = anchors.next().ok_or("missing line anchor")?;
                if at as usize != pc {
                    return Err("invalid line anchor".into());
                }
                line = absolute.into();
                "__".to_string()
            } else {
                line += i64::from(delta);
                format!("{delta:2}")
            };
            let op = disassemble(Instruction(word))?;
            let text = format!("({marker} - {line:4}) {pc:4} - {op}");
            self.set(
                table,
                Key::Int(pc as i64 + 1),
                Value::bytes(text.into_bytes()),
            );
        }
        Ok(())
    }
}

fn disassemble(i: Instruction) -> Result<String> {
    let name = i.name()?;
    let k = if i.k() { " (k)" } else { "" };
    Ok(match name {
        "LOADI" | "LOADF" => format!("{name:<12}{:4} {:4}", i.a(), i.sbx()),
        "LOADK" | "LOADKX" | "FORLOOP" | "FORPREP" | "TFORPREP" | "TFORLOOP" | "CLOSURE"
        | "ERRNNIL" => format!("{name:<12}{:4} {:4}", i.a(), i.bx()),
        "JMP" => format!("{name:<12}{:4}", i.sj()),
        "EXTRAARG" => format!("{name:<12}{:4}", i.ax()),
        "NEWTABLE" | "SETLIST" => format!("{name:<12}{:4} {:4} {:4}{k}", i.a(), i.vb(), i.vc()),
        _ => format!("{name:<12}{:4} {:4} {:4}{k}", i.a(), i.b(), i.c()),
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn opt_in_lists_real_constants_and_registers() -> Result<()> {
        let mut lua = Lua::new();
        lua.run(b"assert(T==nil)")?;
        lua.enable_test_inspection()?;
        lua.run(
            br#"
            local function f(a,b) return a,b,100000,100000.0,"a\0b" end
            local blob = string.dump(f)
            local function inspect(g)
                local k, c = T.listk(g), T.listcode(g)
                assert(k[1]==100000 and math.type(k[1])=='integer')
                assert(k[2]==100000 and math.type(k[2])=='float')
                assert(k[3]=='a\0b' and #k==3)
                assert(c.numparams==2 and c.maxstack>=5)
                assert(c[1]:find("0 %- MOVE") and table.concat(c):find("LOADK"))
                return table.concat(c)
            end
            assert(inspect(f)==inspect(assert(load(blob))))
            local stripped=inspect(assert(load(string.dump(f,true))))
            assert(stripped:find("( 0 -   -1)",1,true))
            assert(not pcall(T.listcode, print) and not pcall(T.listk, 1))
            local l=T.limits()
            assert(l.NUM_OPCODES==85 and l.MAXARG_Ax==33554431)
            assert(l.MAXARG_Bx==131071 and l.OFFSET_sBx==65535)
        "#,
        )?;
        Ok(())
    }

    #[test]
    fn propagated_constants_keep_types_and_exceptions() -> Result<()> {
        let mut lua = Lua::new();
        lua.enable_test_inspection()?;
        lua.run(
            br#"
            local x <const> = 3.78
            local y <const> = x / 4
            local function folded() return y, -x/4, 100*1000, 100.0*1000 end
            local k = T.listk(folded)
            assert(#k==4 and k[1]==0.945 and k[2]==-0.945)
            assert(k[3]==100000 and math.type(k[3])=="integer")
            assert(k[4]==100000 and math.type(k[4])=="float")
            local function store(t,i)
                t[i]=1
                t[i]=1.0
                t[i]=1
                return t[i]
            end
            k=T.listk(store)
            assert(#k==2 and math.type(k[1])=="integer" and math.type(k[2])=="float")
            local function exceptions()
                return 1/(-0.0), function() return 42//0 end, function() return 3.5 & 1 end
            end
            for _,f in ipairs{exceptions, assert(load(string.dump(exceptions)))} do
                local n, zero, bits = f()
                assert(n == -math.huge and not pcall(zero) and not pcall(bits))
            end
            assert(assert(load(string.dump(store)))({},true)==1)
            do local y=7 assert(y==7) end
            assert(y==0.945)
        "#,
        )?;
        Ok(())
    }

    #[test]
    fn disassembly_preserves_operand_formats() -> Result<()> {
        let abc = Instruction::abc("SETTABLE", 7, 8, 9, true)?;
        assert_eq!(disassemble(abc)?, "SETTABLE       7    8    9 (k)");
        let list = Instruction::abc("SETLIST", 2, 65, 3, true)?;
        assert_eq!(disassemble(list)?, "SETLIST        2    1   13 (k)");
        Ok(())
    }
}
