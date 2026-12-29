//! Standalone interpreter behavior shared by CLI and embedding hosts.
use super::{Lua, Result, Value, Values, bytes};

impl Lua {
    /// Evaluate a script using the current Lua arg table after startup
    /// commands. Unlike argv, these values need not be byte strings.
    pub fn run_command_script(&mut self, data: &[u8], label: &[u8]) -> Result<Values> {
        let Value::Table(id) = self.get(0, bytes("arg")) else {
            return Err("'arg' is not a table".into());
        };
        let args = (1..=self.len(id))
            .map(|n| self.get(id, Value::Int(n)))
            .collect();
        if data.starts_with(b"\x1bLua") {
            self.run_bytecode_values(data, args)
        } else {
            self.run_source_values(data, args, label)
        }
    }

    /// Resolve _PROMPT or _PROMPT2 each time, including __tostring.
    pub fn repl_prompt(&mut self, continuation: bool) -> Result<Vec<u8>> {
        let mark = self.roots.mark();
        let name = if continuation { "_PROMPT2" } else { "_PROMPT" };
        let result = self.lookup(Value::Table(0), bytes(name)).and_then(|value| {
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
            .lookup(Value::Table(0), bytes("print"))
            .and_then(|print| self.call(print, values))
            .map_err(|err| format!("error calling 'print' ({err})"));
        self.roots.restore(mark);
        result.map(|_| ())
    }
}

impl Lua {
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
                if let Value::Bytes(default) = self.get(self.modules[0], bytes(field)) {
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
                super::Key::bytes(field.as_bytes().to_vec()),
                Value::bytes(value),
            );
        }
    }
}

impl Lua {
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
        let kind = crate::stdlib::type_name(&value);
        if let Some(method) = self.metamethod(&value, "__tostring") {
            match self.call(method, vec![value]) {
                Ok(values) => {
                    if let Some(Value::Bytes(message)) = values.first() {
                        return String::from_utf8_lossy(message).into_owned();
                    }
                }
                Err(e) => return e,
            }
        }
        format!("(error object is a {kind} value)")
    }
}
