//! String iterators and replacements that need access to the Lua VM.
use super::{Lua, Result, Value, Values};

fn shared_arg(arg: Option<Value>) -> Result<std::rc::Rc<Vec<u8>>> {
    match arg {
        Some(Value::Bytes(s)) => Ok(s),
        _ => Err("string expected".into()),
    }
}

impl Lua {
    pub(super) fn pattern_library(&mut self, name: &str, mut args: Values) -> Result<Values> {
        // Both subject and pattern use luaL_checklstring before the
        // optional start index or replacement limit is inspected.
        for index in 0..2 {
            if self.argument_string(&mut args, index)?.is_none() {
                return self.base_argument(name, args, index + 1, Some("string"));
            }
        }
        let index = if name == "string.gsub" { 3 } else { 2 };
        if let Some(value) = args.get(index)
            && !matches!(value, Value::Nil)
            && let Err(reason) = crate::stdlib::integer(value)
        {
            return self.base_integer_error(name, args, index + 1, &reason);
        }
        if name == "string.gmatch" {
            return self.gmatch(args);
        }
        if name != "string.gsub" {
            return crate::stdlib::string(name, &args, self.pattern_work);
        }
        // Validate the replacement after the count. Keep a numeric
        // replacement unchanged until a match actually uses it.
        let results = match args.get(2) {
            Some(
                Value::Table(_)
                | Value::Function(_)
                | Value::Native(_)
                | Value::Int(_)
                | Value::Float(_),
            ) => self.gsub(&mut args)?,
            Some(Value::Bytes(_)) => crate::stdlib::string(name, &args, self.pattern_work)?,
            _ => return self.base_argument(name, args, 3, Some("string/function/table")),
        };
        #[cfg(all(feature = "c-host", target_os = "linux"))]
        if let Some(value @ Value::Bytes(text)) = results.first()
            && !matches!(&args[0],Value::Bytes(original) if std::rc::Rc::ptr_eq(original,text))
        {
            self.host_buffer_string(value, &args, None)?;
        }
        Ok(results)
    }

    // luaL_buffinit leaves a light-userdata placeholder on the stack.
    // Reuse the stable light identity catalog for a failed inline
    // buffer. Neither the worker nor the client exposes a stack address.
    #[cfg(all(feature = "c-host", target_os = "linux"))]
    pub(super) fn host_buffer_marker(&mut self) -> Result<Value> {
        self.upvalue_ids.get(&super::Slot::new(Value::Nil.into()))
    }

    #[cfg(all(feature = "c-host", target_os = "linux"))]
    pub(super) fn host_buffer_string(
        &mut self,
        value: &Value,
        slots: &[Value],
        extra: Option<Value>,
    ) -> Result<()> {
        if let Err(message) = self.host_string_result(value) {
            let marker = self.host_buffer_marker()?;
            self.host_error_frame(|| slots.iter().cloned().chain([marker]).chain(extra).collect())?;
            return Err(message);
        }
        Ok(())
    }

    fn gsub(&mut self, slots: &mut [Value]) -> Result<Values> {
        let mut args = slots.iter().cloned();
        let source = shared_arg(args.next())?;
        let pattern = shared_arg(args.next())?;
        let replacement = args.next().ok_or("missing replacement value")?;
        let limit = match args.next() {
            None | Some(Value::Nil) => source.len() + 1,
            Some(value) => {
                usize::try_from(crate::stdlib::integer(&value)?.max(0)).unwrap_or(usize::MAX)
            }
        };
        if matches!(replacement, Value::Int(_) | Value::Float(_)) {
            let template = std::rc::Rc::new(crate::ops::render(&replacement));
            return crate::pattern::gsub_template(
                source,
                &pattern,
                &template,
                limit,
                self.pattern_work,
                || {
                    let text = Value::Bytes(template.clone());
                    #[cfg(all(feature = "c-host", target_os = "linux"))]
                    self.host_buffer_string(&text, slots, None)?;
                    slots[2] = text;
                    Ok(())
                },
            );
        }
        crate::pattern::gsub_shared_with(source, &pattern, limit, self.pattern_work, |captures| {
            self.tick()?;
            let result = if matches!(replacement, Value::Table(_)) {
                let key = captures.into_iter().next().ok_or("missing match")?;
                #[cfg(all(feature = "c-host", target_os = "linux"))]
                self.host_string_result(&key)?;
                self.lookup(replacement.clone(), key)?
            } else {
                #[cfg(all(feature = "c-host", target_os = "linux"))]
                for capture in &captures {
                    self.host_string_result(capture)?;
                }
                let values = self.call(replacement.clone(), captures)?;
                values.into_iter().next().unwrap_or(Value::Nil)
            };
            #[cfg(all(feature = "c-host", target_os = "linux"))]
            if matches!(result, Value::Int(_) | Value::Float(_))
                && self.peer.as_ref().is_some_and(|p| p.custom_allocator)
            {
                let text = Value::bytes(crate::ops::render(&result));
                self.host_buffer_string(&text, slots, Some(result))?;
                return Ok(text);
            }
            Ok(result)
        })
    }

    fn gmatch(&mut self, args: Values) -> Result<Values> {
        let mut args = args.into_iter();
        let source = shared_arg(args.next())?;
        let pattern = shared_arg(args.next())?;
        let init = match args.next() {
            None | Some(Value::Nil) => 1,
            Some(v) => crate::stdlib::integer(&v)?,
        };
        let start = if init < 0 {
            source
                .len()
                .saturating_sub(usize::try_from(init.unsigned_abs()).unwrap_or(usize::MAX))
        } else {
            usize::try_from(init.saturating_sub(1).max(0)).unwrap_or(usize::MAX)
        };
        #[cfg(all(feature = "c-host", target_os = "linux"))]
        if self.peer.is_some()
            && let Some(values) = self.host_gmatch(&source, &pattern, start)?
        {
            return Ok(values);
        }
        let id = self.guest_function(None)?;
        // As in Lua, keep both strings alive through the iterator closure.
        self.callback_slots.insert(
            id,
            vec![
                super::Slot::new(Value::Bytes(source.clone()).into()),
                super::Slot::new(Value::Bytes(pattern.clone()).into()),
            ],
        );
        let iterator = crate::pattern::gmatch(source, pattern, start, self.pattern_work);
        self.callbacks
            .insert(id, super::Callback::Rust(Box::new(iterator)));
        Ok(vec![Value::Function(id)])
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn function_replacements_use_first_return_and_count_unchanged_matches() -> Result<()> {
        Lua::new().run(
            br#"
            local calls = 0
            local function replace(letter, digit)
                calls = calls + 1
                if letter == "a" then return false end
                if letter == "b" then return end
                if letter == "c" then return tonumber(digit) + 10, "ignored" end
                return "%1"
            end
            local out,n = string.gsub("a1b2c3d4e5", "(%a)(%d)", replace, 4)
            assert(out == "a1b213%1e5" and n == 4 and calls == 4)
            assert(string.gsub("hey!", "%a+", string.upper) == "HEY!")
        "#,
        )?;
        Ok(())
    }

    #[test]
    fn replacement_lookup_uses_first_capture_and_table_index_metamethod() -> Result<()> {
        Lua::new().run(
            br#"
            local t = setmetatable({bob = 7}, {
                __index = function(_, key)
                    if key == "sam" then return "S" end
                end
            })
            local out,n = string.gsub("bob:1 sam:2 y:3", "(%a+):(%d)", t)
            assert(out == "7 S y:3" and n == 3)
            local with_pos = string.gsub("ab", "()", {[1] = "A", [3] = "Z"})
            assert(with_pos == "AabZ")
            assert(not pcall(string.gsub, "a", ".", {a=true}))
        "#,
        )?;
        Ok(())
    }

    #[test]
    fn substitution_propagates_errors_and_allows_nested_matches() -> Result<()> {
        Lua::new().run(
            br#"
            local token = {}
            local ok,err = pcall(string.gsub, "abc", ".", function() error(token) end)
            assert(not ok and err == token)
            local out,n = string.gsub("a1 b2", "%w+", function(word)
                return string.gsub(word, "%d", {["1"]="A", ["2"]="B"})
            end)
            assert(out == "aA bB" and n == 2)
        "#,
        )?;
        Ok(())
    }

    #[test]
    fn iterate_captures_and_empty_matches() -> Result<()> {
        Lua::new().run(
            br#"
            local out = ""
            for position,word in string.gmatch("red blue", "()(%a+)") do
                out = out .. position .. word
            end
            assert(out == "1red5blue")
            local positions = string.gmatch("ab", "()")
            assert(positions() == 1 and positions() == 2 and positions() == 3)
            assert(select('#', positions()) == 0)
            assert(select('#', positions()) == 0)
            local iter = string.gmatch("ab", "a*")
            assert(iter() == "a" and iter() == "" and iter() == nil)
        "#,
        )?;
        Ok(())
    }

    #[test]
    fn iteration_is_lazy_and_does_not_treat_caret_as_an_anchor() -> Result<()> {
        Lua::new().run(
            br#"
            assert(string.gmatch("a^b", "^.")() == "^b")
            assert(string.gmatch("1234", ".", -2)() == "3")
            assert(string.gmatch("a", ".", 3)() == nil)
            local malformed = string.gmatch("abc", "[")
            assert(not pcall(malformed))
            assert(string.gmatch(123, "%d+")() == "123")
        "#,
        )?;
        Ok(())
    }

    #[test]
    fn iterator_state_follows_the_function_lifetime() -> Result<()> {
        let mut lua = Lua::new();
        let before = lua.callbacks.len();
        lua.run(b"it=string.gmatch('ab','.'); assert(it()=='a')")?;
        assert_eq!(lua.callbacks.len(), before + 1);
        lua.run(b"assert(it()=='b'); it=nil; collectgarbage()")?;
        assert_eq!(lua.callbacks.len(), before);
        Ok(())
    }
}
