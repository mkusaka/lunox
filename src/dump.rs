//! Lua's string.dump serializes executable prototypes, never live upvalues.
use super::{Closure, Lua, Result, Value, bytevm::ByteFn};

impl Lua {
    pub(super) fn string_dump(&mut self, args: super::Values) -> Result<super::Values> {
        let Some(&Value::Function(id)) = args.first() else {
            return self.base_failure("string.dump", args, 1, None, "Lua function expected");
        };
        if !self.byte_functions.contains_key(&id)
            && self.functions.get(id).is_none_or(Option::is_none)
        {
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
        let byte = self.byte_functions.get(&id).cloned();
        let source;
        let proto = if let Some(byte) = &byte {
            &byte.proto
        } else {
            source = self.source_proto(id)?;
            &source
        };
        let encoded = crate::chunk::dump_indexed(proto, strip, |literal, index| {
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
        let Value::Function(id) = function else {
            return Err("Lua function expected".into());
        };
        if let Some(function) = self.byte_functions.get(&id) {
            return function.dump(strip).map(Value::bytes);
        }
        crate::chunk::dump(&self.source_proto(id)?, strip).map(Value::bytes)
    }

    #[cfg(feature = "c-host")]
    pub(super) fn dump_blocks(&self, function: Value, strip: bool) -> Result<Vec<u8>> {
        let Value::Function(id) = function else {
            return Err("Lua function expected".into());
        };
        if let Some(f) = self.byte_functions.get(&id) {
            return crate::chunk::dump_blocks(&f.proto, strip);
        }
        crate::chunk::dump_blocks(&self.source_proto(id)?, strip)
    }

    fn source_proto(&self, id: usize) -> Result<crate::chunk::Proto> {
        let closure = self
            .functions
            .get(id)
            .and_then(Option::as_ref)
            .ok_or("unable to dump given function")?;

        closure.lower_frame().map(|(lowered, _)| lowered.proto)
    }
}

impl Closure {
    fn field_pool(&self) -> Option<&crate::compiler::FieldPool> {
        self.identifiers.as_ref()?.fields(&self.lines)
    }

    pub(super) fn wide_field(&self, key: &[u8]) -> bool {
        let Some(pool) = self.field_pool() else {
            return false;
        };
        // Reuse prior dumps and register entries. If this source cannot
        // be lowered, preserve the source interpreter's short-key path.
        if pool.get().is_none() && self.lower_frame().is_err() {
            let _ = pool.set(None);
        }
        matches!(pool.get(), Some(Some(names)) if !names.contains(key))
    }

    fn lower_frame(&self) -> Result<(crate::codegen::Lowered, Vec<&str>)> {
        let result = self.lower_body()?;
        if let Some(pool) = self.field_pool() {
            pool.get_or_init(|| crate::codegen::inline_fields(&result.0.proto));
        }
        Ok(result)
    }

    fn lower_body(&self) -> Result<(crate::codegen::Lowered, Vec<&str>)> {
        if self.lines.first == 0 {
            let lowered = crate::codegen::lower_main(
                &self.body,
                Some(&self.lines),
                self.lines.source.as_deref().cloned(),
            )?;
            if !self.locals.contains_key("_ENV") {
                return Err("missing environment".into());
            }
            return Ok((lowered, Vec::new()));
        }
        let mut names: Vec<&str> = self
            .locals
            .keys()
            .map(AsRef::as_ref)
            .filter(|name| *name != "_ENV")
            .collect();
        names.sort_unstable();
        let lowered = crate::codegen::lower_closure(
            &names,
            &self.params,
            self.variadic.as_deref(),
            &self.body,
            &self.lines,
        )?;
        crate::validate::validate(&lowered.proto)?;
        Ok((lowered, names))
    }

    pub(super) fn compile_frame(&self) -> Result<ByteFn> {
        let (lowered, names) = self.lower_frame()?;
        let (proto, origin) = lowered.into_source(&self.lines, &self.identifiers);
        let mut upvalues = Vec::with_capacity(proto.upvalues.len());
        for capture in &proto.upvalues {
            let name = if self.lines.first != 0 && capture.in_stack {
                *names
                    .get(usize::from(capture.index))
                    .ok_or("missing captured local")?
            } else {
                "_ENV"
            };
            upvalues.push(
                self.locals
                    .get(name)
                    .ok_or("missing captured binding")?
                    .clone(),
            );
        }
        Ok(ByteFn {
            proto,
            upvalues,
            origin,
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::compiler::{Expr, Stmt};

    #[test]
    #[cfg_attr(not(feature = "tree-source"), ignore = "inspects tree closures")]
    fn serialized_closures_match_live_frames_without_copying_bindings() -> Result<()> {
        let mut vm = Lua::new();
        for source in [
            "local z,a=1,2 return function() return z,a,print end",
            "local x=3 return function(_ENV) return function() return x,print end end",
            "return function() return function() return print end end",
            "return assert(load('return print'))",
        ] {
            let values = vm.run(source.as_bytes())?;
            let [Value::Function(id)] = values.as_slice() else {
                return Err("expected closure".into());
            };
            let closure = vm.functions[*id].as_ref().unwrap();
            let live = closure.compile_frame()?;
            for (cell, name) in live.upvalues.iter().zip(&live.proto.debug.upvalue_names) {
                let key = std::str::from_utf8(name.as_ref().unwrap()).unwrap();
                assert!(std::rc::Rc::ptr_eq(cell, &closure.locals[key]));
            }
            for strip in [false, true] {
                let bytes = vm.dump_function(Value::Function(*id), strip)?;
                assert_eq!(bytes, Value::bytes(live.dump(strip)?));
            }
        }
        Ok(())
    }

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
