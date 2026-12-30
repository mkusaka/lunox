//! Standalone interpreter behavior shared by CLI and embedding hosts.
use super::{Lua, Result, Value, Values, bytes};

impl Lua {
    /// The CLI will close this VM immediately after the next script.
    /// The final full collection can be deferred when no guest finalizers
    /// can observe it. Collections within the script are unaffected.
    #[doc(hidden)]
    pub fn mark_final_script(&mut self) {
        self.final_script = true;
    }

    /// Evaluate a script using the current Lua arg table after startup
    /// commands. Unlike argv, these values need not be byte strings.
    pub fn run_command_script(&mut self, data: &[u8], label: &[u8]) -> Result<Values> {
        let args = match self.command_args() {
            Ok(values) => values,
            Err(err) => {
                let message = self.command_error(err);
                self.collect_after_chunk(&[]);
                return Err(message);
            }
        };
        if data.starts_with(b"\x1bLua") {
            self.run_bytecode_values(data, args)
        } else {
            self.run_source_values(data, args, label)
        }
    }

    fn command_global(&mut self, name: &str) -> Result<Value> {
        self.lookup_identifier(Value::Table(0), name)?.finish(self)
    }

    fn command_args(&mut self) -> Result<Values> {
        // Read the current table after startup commands. A raw hit
        // with no length handler cannot run guest code or collect.
        if let Some(Value::Table(id)) = self.lookup_field(0, b"arg")
            && self.table_metatable(id).is_none()
        {
            return self.raw_arguments(id, self.len(id));
        }
        let mark = self.roots.mark();
        let result = self.hooked_command_args();
        self.roots.restore(mark);
        result
    }

    #[cold]
    fn hooked_command_args(&mut self) -> Result<Values> {
        // Lua resolves the global and its length through metamethods,
        // then reads each argument with raw integer indexing.
        let Value::Table(id) = self.command_global("arg")? else {
            return Err("'arg' is not a table".into());
        };
        let n = if self.table_metatable(id).is_some() {
            // A length handler can clear the global and run a collection.
            self.roots.value(&Value::Table(id));
            let length = self.unary_op("#", Value::Table(id))?;
            crate::stdlib::integer(&length).map_err(|_| "object length is not an integer")?
        } else {
            self.len(id)
        };
        self.raw_arguments(id, n)
    }

    fn raw_arguments(&self, id: usize, n: i64) -> Result<Values> {
        // The script and call bookkeeping also need space on Lua's stack.
        const MAX_STACK: i64 = 1_000_000;
        if !(0..=MAX_STACK - 3).contains(&n) {
            return Err("stack overflow (too many arguments to script)".into());
        }
        Ok((1..=n).map(|i| self.get(id, Value::Int(i))).collect())
    }

    /// Resolve _PROMPT or _PROMPT2 each time, including __tostring.
    pub fn repl_prompt(&mut self, continuation: bool) -> Result<Vec<u8>> {
        let mark = self.roots.mark();
        let name = if continuation { "_PROMPT2" } else { "_PROMPT" };
        let result = self.command_global(name).and_then(|value| {
            if value == Value::Nil {
                Ok(if continuation {
                    b">> ".to_vec()
                } else {
                    b"> ".to_vec()
                })
            } else {
                self.stringify(&value)
            }
        });
        self.roots.restore(mark);
        result
    }

    /// Send nonempty result lists to the current global print function.
    pub fn run_interactive_chunk(&mut self, code: &[u8]) -> Result<()> {
        let values = self.run_script_named(code, &[], b"=stdin")?;
        if values.is_empty() {
            return Ok(());
        }
        let mark = self.roots.mark();
        let result = self
            .command_global("print")
            .and_then(|print| self.call(print, values))
            .map_err(|err| format!("error calling 'print' ({err})"));
        self.roots.restore(mark);
        result.map(|_| ())
    }
}

impl Lua {
    /// Report an explicit readline request through the current warning sink.
    /// The portable REPL has no dynamic line editing dependency.
    pub fn warn_readline_unavailable(&mut self, name: &[u8]) -> Result<()> {
        self.warn(&[
            bytes("unable to load readline library '"),
            Value::bytes(name.to_vec()),
            bytes("'"),
        ])
        .map(|_| ())
    }

    /// Apply supplied search paths. The first double separator expands
    /// to the existing default. This does not install a file loader.
    pub fn configure_search_paths(&mut self, path: Option<&[u8]>, cpath: Option<&[u8]>) {
        for (field, setting) in [("path", path), ("cpath", cpath)] {
            let Some(path) = setting else { continue };
            let mut value = Vec::new();
            if let Some(pos) = path.windows(2).position(|s| s == b";;") {
                if pos > 0 {
                    value.extend_from_slice(&path[..=pos]);
                }
                let current = self.get_literal(self.modules[0], field.as_bytes());
                if let Value::Bytes(default) = current {
                    value.extend_from_slice(&default);
                }
                if pos + 2 < path.len() {
                    value.extend_from_slice(&path[pos + 1..]);
                }
            } else {
                value.extend_from_slice(path);
            }
            self.set(
                self.modules[0],
                super::Key::literal(field.as_bytes()),
                Value::bytes(value),
            );
        }
    }
}

impl Lua {
    /// Set the per-operation work budget for string patterns. Iterators
    /// capture the setting at creation and reset it on every invocation.
    pub fn set_pattern_work(&mut self, work: usize) {
        self.pattern_work = work;
    }

    /// Flush buffered standard output after every completed Lua `print`.
    /// The default embedding retains output until `take_output`.
    pub fn set_print_sink(&mut self, sink: impl std::io::Write + 'static) {
        self.print_sink = Some(Box::new(sink));
    }

    /// Enable standalone error messages. Uncaught non-string guest errors
    /// can run a __tostring metamethod. Protected calls keep the original value.
    pub fn enable_command_diagnostics(&mut self) {
        self.command_diagnostics = true;
    }

    pub(super) fn command_error(&mut self, original: String) -> String {
        if !self.command_diagnostics || self.exit_request.is_some() {
            return original;
        }
        let Some(value) = self.pending_error.take() else {
            return original;
        };
        if matches!(value, Value::Bytes(_) | Value::Int(_) | Value::Float(_)) {
            return original;
        }
        match self.command_message(value) {
            Ok(Value::Bytes(message)) => String::from_utf8_lossy(&message).into_owned(),
            Ok(_) => original,
            Err(err) => err,
        }
    }

    pub(super) fn command_message(&mut self, value: Value) -> Result<Value> {
        let kind = crate::stdlib::type_name(&value);
        if let Some(method) = self.metamethod(&value, "__tostring")
            && let Some(text @ Value::Bytes(_)) = self.call(method, vec![value])?.first()
        {
            return Ok(text.clone());
        }
        Ok(bytes(&format!("(error object is a {kind} value)")))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn command_nil_errors_and_protected_calls() -> Result<()> {
        let mut lua = Lua::new();
        lua.enable_command_diagnostics();
        assert_eq!(
            lua.run(b"error(nil)").unwrap_err(),
            "(error object is a nil value)"
        );
        assert_eq!(
            lua.run(br#"error("<no error object>",0)"#).unwrap_err(),
            "<no error object>"
        );
        lua.run(
            br#"
            local closed
            local function fail()
                local v <close> = setmetatable({}, {__close=function(_,e) closed=e end})
                error(nil)
            end
            local function check()
                local ok, msg = pcall(fail)
                assert(not ok and msg == "<no error object>" and closed == msg)
                ok, msg = xpcall(fail, type)
                assert(not ok and msg == "nil" and closed == msg)
                ok, msg = xpcall(fail, function() end)
                assert(not ok and msg == "<no error object>" and closed == msg)
                local outer, inner, value = xpcall(pcall, type, error, nil)
                assert(outer and not inner and value == "<no error object>")
            end
            check()
            assert(coroutine.resume(coroutine.create(check)))
            local ok, msg = coroutine.resume(coroutine.create(fail))
            assert(not ok and msg == "<no error object>")
        "#,
        )?;
        Ok(())
    }

    #[test]
    fn command_lookup_preserves_false_values_and_missing_global_hooks() -> Result<()> {
        let mut lua = Lua::new();
        lua.run(
            br#"
            arg = {false, 0, "last"}
            setmetatable(_G, {__index = function(_, key)
                collectgarbage()
                return key
            end})
            "#,
        )?;
        let expected = [Value::Bool(false), Value::Int(0), bytes("last")];
        assert_eq!(lua.run_command_script(b"return ...", b"=args")?, expected);
        assert_eq!(lua.repl_prompt(false)?, b"_PROMPT");
        assert_eq!(lua.repl_prompt(true)?, b"_PROMPT2");
        Ok(())
    }

    #[test]
    fn direct_arguments_observe_current_contents_and_replacement() -> Result<()> {
        let mut lua = Lua::new_command();
        lua.set_arg_bytes([b"lua".as_slice(), b"-", b"old"].into_iter(), 1);
        assert_eq!(lua.command_args()?, [bytes("old")]);
        lua.run(b"arg[1]='changed'; arg[2]=false; arg[3]=3")?;
        assert_eq!(
            lua.run_command_script(b"return ...", b"=args")?,
            [bytes("changed"), Value::Bool(false), Value::Int(3)]
        );
        lua.run(b"arg = {}")?;
        assert!(lua.command_args()?.is_empty());
        lua.run(b"arg = 0")?;
        assert_eq!(lua.command_args().unwrap_err(), "'arg' is not a table");
        Ok(())
    }

    #[test]
    fn script_args_use_length_but_ignore_index_for_elements() -> Result<()> {
        let mut lua = Lua::new();
        lua.run(
            br#"
            arg = setmetatable({11, 22}, {
                __len = function(t)
                    arg = nil
                    collectgarbage()
                    t[2] = 33
                    return "3"
                end,
                __index = function() return 44 end
            })
        "#,
        )?;
        assert_eq!(
            lua.run_command_script(b"return ...", b"=args")?,
            [Value::Int(11), Value::Int(33), Value::Nil]
        );
        lua.run(
            br#"
            setmetatable(_G, {__index=function(_, name)
                if name == "arg" then
                    return setmetatable({5, 6}, {__len=function() return 1 end})
                end
            end})
        "#,
        )?;
        let proto = crate::codegen::compile_chunk(b"return ...", b"=args")?;
        let chunk = crate::chunk::dump(&proto, true)?;
        assert_eq!(lua.run_command_script(&chunk, b"=args")?, [Value::Int(5)]);
        Ok(())
    }

    #[test]
    fn invalid_lengths_reject_before_script_execution_and_recover() -> Result<()> {
        let mut lua = Lua::new();
        lua.run(b"arg=setmetatable({}, {__len=function() return size end})")?;
        for value in ["1000000", "math.maxinteger", "-1", "1.5", "false"] {
            lua.run(format!("size={value}").as_bytes())?;
            let err = lua.run_command_script(b"ran=true", b"=args").unwrap_err();
            assert!(err.contains(if matches!(value, "1.5" | "false") {
                "object length is not an integer"
            } else {
                "too many arguments to script"
            }));
        }
        lua.run(b"size=0")?;
        assert_eq!(
            lua.run_command_script(b"return ran, ...", b"=args")?,
            [Value::Nil]
        );
        Ok(())
    }

    #[test]
    fn last_script_collects_guest_finalizers_before_close() -> Result<()> {
        let mut lua = Lua::new();
        lua.set_args(&[], 0);
        lua.mark_final_script();
        lua.run_command_script(
            br#"
        local mt={__gc=function(t) print(t.name) end}
        do local a=setmetatable({name='unreachable'},mt) end
        root=setmetatable({name='rooted'},mt)
        "#,
            b"=test",
        )?;
        assert_eq!(lua.take_output(), b"unreachable\n");
        assert_eq!(lua.close(), b"rooted\n");
        Ok(())
    }
}
