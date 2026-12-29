//! Lua's string.dump serializes executable prototypes, never live upvalues.
use super::{Closure, Expr, Lua, Result, Stmt, Value, bytevm::ByteFn};

impl Lua {
    pub(super) fn dump_function(&self, function: Value, strip: bool) -> Result<Value> {
        let Value::Function(id) = function else {
            return Err("Lua function expected".into());
        };
        if let Some(function) = self.byte_functions.get(&id) {
            return function.dump(strip).map(Value::bytes);
        }
        let closure = self
            .functions
            .get(id)
            .and_then(Option::as_ref)
            .ok_or("unable to dump given function")?;

        closure.compile_frame()?.dump(strip).map(Value::bytes)
    }
}

impl Closure {
    pub(super) fn compile_frame(&self) -> Result<ByteFn> {
        if self.lines.first == 0 {
            let proto = crate::codegen::lower(
                &self.body,
                Some(&self.lines.statements),
                self.lines.source.as_deref().cloned(),
            )?;
            let env = self
                .locals
                .get("_ENV")
                .ok_or("missing environment")?
                .clone();
            return Ok(ByteFn {
                proto,
                upvalues: vec![env],
            });
        }
        // Recreate the lexical names in a synthetic parent so that codegen
        // distinguishes captured locals from globals. The parent is discarded.
        // _ENV is already the generator's first upvalue.
        let mut names: Vec<_> = self
            .locals
            .keys()
            .filter(|name| name.as_str() != "_ENV")
            .cloned()
            .collect();
        names.sort_unstable();
        let mut parent = Vec::with_capacity(2);
        if !names.is_empty() {
            parent.push(Stmt::Local(names.clone(), vec![]));
        }
        parent.push(Stmt::Return(vec![Expr::Function(
            self.params.clone(),
            self.variadic.clone(),
            self.body.clone(),
            self.lines.clone(),
        )]));
        let proto = crate::codegen::generate(&parent)?
            .protos
            .pop()
            .ok_or("missing function prototype")?;
        crate::validate::validate(&proto)?;
        let mut upvalues = Vec::with_capacity(proto.upvalues.len());
        for capture in &proto.upvalues {
            let name = if capture.in_stack {
                names
                    .get(usize::from(capture.index))
                    .ok_or("missing captured local")?
                    .as_str()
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
        Ok(ByteFn { proto, upvalues })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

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
