//! Lua's string.dump serializes executable prototypes, never live upvalues.
use super::{Lua, Rc, Result, Value, bytevm::ByteFn};

impl Lua {
    pub(super) fn string_dump(&mut self, args: super::Values) -> Result<super::Values> {
        let Some(&Value::Function(id)) = args.first() else {
            return self.base_failure("string.dump", args, 1, None, "Lua function expected");
        };
        if !self.byte_functions.contains_key(&id) {
            return self.base_failure("string.dump", args, 1, None, "Lua function expected");
        }
        let strip = args.get(1).is_some_and(super::truth);
        #[cfg(all(feature = "c-host", target_os = "linux"))]
        if self.peer.is_some() {
            let mark = self.roots.mark();
            let result = self.host_string_dump(id, strip, args);
            self.roots.restore(mark);
            return result;
        }
        Ok(vec![self.dump_function(Value::Function(id), strip)?])
    }

    #[cfg(all(feature = "c-host", target_os = "linux"))]
    fn host_string_dump(
        &mut self,
        id: usize,
        strip: bool,
        mut args: super::Values,
    ) -> Result<super::Values> {
        // str_dump duplicates the function. luaU_dump pushes a scratch
        // table, then the first writer invocation initializes its buffer.
        args.push(Value::Function(id));
        let table = self.guest_table()?;
        if let Err(message) = self.host_new_table(table, 0, 0) {
            return self.primitive_failure(args, message);
        }
        self.roots.value(&Value::Table(table));
        args.push(Value::Table(table));
        let function = self
            .byte_functions
            .get(&id)
            .expect("checked Lua function")
            .clone();
        let encoded = crate::chunk::dump_indexed(&function.proto, strip, |literal, index| {
            self.checked_set(
                table,
                super::Key::bytes(literal.to_vec()),
                Value::Int(index),
            )
        });
        let value = match encoded {
            Ok(data) => Value::bytes(data),
            Err(message) => {
                let marker = self.host_buffer_marker()?;
                args.push(marker);
                self.host_error_frame(|| args)?;
                return Err(message);
            }
        };
        self.host_fixed_buffer(&value, &args)?;
        Ok(vec![value])
    }

    pub(super) fn dump_function(&self, function: Value, strip: bool) -> Result<Value> {
        self.dumped(&function)?.dump(strip).map(Value::bytes)
    }

    #[cfg(feature = "c-host")]
    pub(super) fn dump_blocks(&self, function: Value, strip: bool) -> Result<Vec<u8>> {
        crate::chunk::dump_blocks(&self.dumped(&function)?.proto, strip)
    }

    fn dumped(&self, function: &Value) -> Result<&Rc<ByteFn>> {
        let Value::Function(id) = function else {
            return Err("Lua function expected".into());
        };
        self.byte_functions
            .get(id)
            .ok_or_else(|| "unable to dump given function".into())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::compiler::{Expr, Stmt};

    #[test]
    fn dump_and_reload_source_and_bytecode_functions() -> Result<()> {
        let mut vm = Lua::new();
        let values = vm.run(
            br#"
            local function add(x, ...) return x+base, ... end
            local blob=string.dump(add)
            assert(blob==string.dump(add))
            local f=assert(load(blob,'first','b',{base=4}))
            assert(f(3)==7)
            local g=assert(load(string.dump(f,true),'second','b',{base=8}))
            return g(2,nil,5)
        "#,
        )?;
        assert_eq!(values, [Value::Int(10), Value::Nil, Value::Int(5)]);
        Ok(())
    }

    #[test]
    fn dumping_does_not_preserve_upvalue_values() -> Result<()> {
        let mut vm = Lua::new();
        vm.run(
            br#"
            local captured='not serialized'
            local function make()
                local x=base
                return function() return x,captured end
            end
            local dumped=string.dump(make,true)
            assert(not dumped:find(captured,1,true))
            local loaded=assert(load(dumped,'f','b',{base=42,captured='global'}))
            local x,y=loaded()()
            assert(x==42 and y==nil)
        "#,
        )?;
        Ok(())
    }

    #[test]
    fn strip_flag_controls_bytecode_source_and_debug_records() -> Result<()> {
        let mut vm = Lua::new();
        let mut proto = crate::codegen::generate(&vec![Stmt::Return(vec![Expr::Int(1)])])?;
        proto.source = Some(b"=sample".to_vec());
        proto.debug.upvalue_names = vec![Some(b"_ENV".to_vec())];
        let blob = crate::chunk::dump(&proto, false)?;
        let values = vm.run_script(
            b"local f=assert(load(...)); return string.dump(f),string.dump(f,true)",
            &[blob],
        )?;
        let [Value::Bytes(full), Value::Bytes(stripped)] = values.as_slice() else {
            return Err("expected serialized functions".into());
        };
        assert_eq!(crate::chunk::load(full)?, proto);
        proto.debug = Default::default();
        proto.source = None;
        assert_eq!(crate::chunk::load(stripped)?, proto);
        Ok(())
    }

    #[test]
    fn dump_rejects_host_functions_and_nonfunctions() -> Result<()> {
        let mut vm = Lua::new();
        vm.set_function("host", |_| Ok(Vec::new()));
        vm.run(
            br#"
            assert(not pcall(string.dump, print))
            assert(not pcall(string.dump, host))
            assert(not pcall(string.dump, nil))
        "#,
        )?;
        Ok(())
    }
}
