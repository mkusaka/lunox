//! String formatting that can call the VM's __tostring metamethod.
use super::{Lua, Result, Value, Values, gc, locals::Bindings};
use crate::stdlib::format::{FormatError, FormatStep, apply_converting, opaque_pointer};

impl Lua {
    pub(super) fn native_pack(&mut self, name: &str, mut args: Values) -> Result<Values> {
        use crate::stdlib::pack;
        if self.argument_string(&mut args, 0)?.is_none() {
            return self.base_argument(name, args, 1, Some("string"));
        }
        let Value::Bytes(format) = args[0].clone() else {
            unreachable!()
        };
        if name == "string.unpack" {
            if self.argument_string(&mut args, 1)?.is_none() {
                return self.base_argument(name, args, 2, Some("string"));
            }
            let mut result = Vec::new();
            let outcome = pack::unpack_into(&format, &args[1..], &mut result, |step| {
                match step {
                    pack::UnpackStep::Reserve(_prior) => {
                        #[cfg(all(feature = "c-host", target_os = "linux"))]
                        if self.peer.is_some() && !self.host_result_space(args.len() + _prior, 2)? {
                            return Err("stack overflow (too many results)".into());
                        }
                    }
                    pack::UnpackStep::Publish(_value) => {
                        #[cfg(all(feature = "c-host", target_os = "linux"))]
                        self.host_string_result(_value)?;
                    }
                }
                Ok(())
            });
            return match outcome {
                Ok(()) => Ok(result),
                Err(reason) => {
                    args.extend(result);
                    #[cfg(all(feature = "c-host", target_os = "linux"))]
                    if self
                        .pending_error
                        .as_ref()
                        .is_some_and(|error| self.host_allocation_error(error))
                    {
                        self.host_error_frame(|| args)?;
                        return Err(reason);
                    }
                    self.pack_failure(name, args, 3, reason)
                }
            };
        }
        if name == "string.packsize" {
            return match pack::packsize(&format) {
                Ok(size) => Ok(vec![size]),
                Err(reason) => self.pack_failure(name, args, 1, reason),
            };
        }
        // str_pack places a nil between its arguments and the buffer.
        // A missing field therefore sees nil rather than an absent value.
        args.push(Value::Nil);
        #[cfg(all(feature = "c-host", target_os = "linux"))]
        if self.peer.is_some() {
            args.push(self.host_buffer_marker()?);
        }
        let mut index = 1;
        let mut interrupted = false;
        let mut out = Vec::new();
        let packed = pack::pack_with(&format, &mut out, |string| {
            let slot = index;
            index += 1;
            if string {
                self.argument_string(&mut args, slot)
                    .inspect_err(|_| interrupted = true)?;
            }
            Ok(super::at(&args, slot))
        });
        let value = match packed {
            Ok(()) => Value::bytes(out),
            Err(reason) if interrupted => return Err(reason),
            Err(reason) => {
                #[cfg(all(feature = "c-host", target_os = "linux"))]
                if self.peer.is_some() {
                    return self.host_partial_buffer(args, &out, |vm, slots| {
                        vm.pack_failure(name, slots, index, reason)
                    });
                }
                return self.pack_failure(name, args, index, reason);
            }
        };
        #[cfg(all(feature = "c-host", target_os = "linux"))]
        if self.peer.is_some() {
            args.pop();
            self.host_fixed_buffer(&value, &args)?;
        }
        if self.debug_state.return_slots() {
            // The separator remains below the result after buffer removal.
            self.debug_state.retain_native(args.into_iter());
        }
        Ok(vec![value])
    }

    #[cold]
    fn pack_failure(
        &mut self,
        name: &str,
        args: Values,
        index: usize,
        reason: String,
    ) -> Result<Values> {
        match reason.as_str() {
            "invalid next option for option 'X'"
            | "format asks for alignment not power of 2"
            | "variable-length format"
            | "format result too large" => self.base_failure(name, args, 1, None, &reason),
            "data string too short" | "unfinished string for format 'z'" => {
                self.base_failure(name, args, 2, None, &reason)
            }
            "initial position out of string" => self.base_failure(name, args, 3, None, &reason),
            "integer expected" | "number expected" => {
                self.base_argument(name, args, index, Some("number"))
            }
            "string expected" => self.base_argument(name, args, index, Some("string")),
            "integer overflow"
            | "unsigned overflow"
            | "string longer than given size"
            | "string contains zeros"
            | "string length does not fit in given size"
            | "number has no integer representation" => {
                self.base_failure(name, args, index, None, &reason)
            }
            _ => {
                // The parser uses char::from(byte) for invalid options.
                // luaL_error's %c writes exactly that original byte.
                let body = if reason.starts_with("invalid format option '") && !reason.is_ascii() {
                    reason.chars().map(|c| c as u8).collect()
                } else {
                    reason.into_bytes()
                };
                #[cfg(all(feature = "c-host", target_os = "linux"))]
                if self.peer.is_some() {
                    return self.host_located_error(args, body);
                }
                Err(self.caller_location(self.debug_state.argument_text(body)))
            }
        }
    }

    #[cold]
    fn format_syntax(&mut self, _args: Values, body: Vec<u8>) -> Result<Values> {
        #[cfg(all(feature = "c-host", target_os = "linux"))]
        if self.peer.is_some() {
            return self.host_located_error(_args, body);
        }
        Err(self.caller_location(self.debug_state.argument_text(body)))
    }

    // A conversion can edit any format operand while the parser retains
    // its original template. Once exposed, the row owns the live values.
    fn format_tostring(
        &mut self,
        value: &Value,
        args: &[Value],
        top: usize,
        visible: &mut Option<Values>,
        live: &mut Option<(usize, Bindings)>,
        caller: Option<gc::Mark>,
    ) -> Result<Value> {
        let Some(method) = self.metamethod(value, "__tostring") else {
            return self.tostring_result(value.clone(), Some(visible.as_deref().unwrap_or(args)));
        };
        let slots = visible.get_or_insert_with(|| args.to_vec());
        if live.is_none() {
            let Some(frame) = self.debug_state.locals.last() else {
                return self.tostring_result(value.clone(), Some(slots));
            };
            let base = frame.bindings.len();
            if slots.len() == top {
                slots.push(self.host_buffer_marker()?);
            }
            if let Some(caller) = caller {
                self.roots.restore(caller);
            }
            // A return hook may already own the argument prefix.
            self.debug_state
                .retain_native(slots.iter().skip(base).cloned());
            let frame = self.debug_state.locals.last().unwrap();
            frame.root_for_hook(&mut self.roots);
            *live = Some((base, frame.bindings.clone()));
        }
        let results = self.invoke_named_with_transfer(method, vec![value.clone()], None, true);
        let (_, cells) = live.as_ref().unwrap();
        for (value, (_, cell)) in slots.iter_mut().zip(cells.iter()) {
            *value = cell.borrow().clone();
        }
        self.tostring_metamethod_result(results?.into_iter().next(), Some(slots))
    }

    pub(super) fn string_format(
        &mut self,
        mut args: Values,
        caller: Option<gc::Mark>,
    ) -> Result<Values> {
        const NAME: &str = "string.format";
        if self.argument_string(&mut args, 0)?.is_none() {
            return self.base_argument(NAME, args, 1, Some("string"));
        }
        let top = args.len();
        #[cfg(all(feature = "c-host", target_os = "linux"))]
        if self.peer.is_some() {
            args.push(self.host_buffer_marker()?);
        }
        let Value::Bytes(template) = &args[0] else {
            unreachable!()
        };
        let mut temporary = None;
        #[cfg(all(feature = "c-host", target_os = "linux"))]
        let mut promoting = None;
        #[cfg(all(feature = "c-host", target_os = "linux"))]
        let mut active = None;
        let mut visible: Option<Values> = None;
        let mut live: Option<(usize, Bindings)> = None;
        let output = apply_converting(template, &args[1..top], |step| {
            let (kind, v, malformed, _room) = match step {
                FormatStep::Argument(index, current) => {
                    if let Some((_, cells)) = &live {
                        *current = cells.get(index).map(|(_, cell)| cell.borrow().clone());
                    }
                    return Ok(Vec::new());
                }
                FormatStep::Reserve(_size) => {
                    #[cfg(all(feature = "c-host", target_os = "linux"))]
                    if self.peer.is_some() {
                        let fresh = active.is_none();
                        let slots = visible.as_ref().unwrap_or(&args);
                        self.host_format_reserve(
                            &mut active,
                            &slots[..top],
                            _size,
                            promoting.take(),
                        )?;
                        if fresh && let Some((boxed, _)) = &active {
                            visible.get_or_insert_with(|| args.clone())[top] = boxed.clone();
                            if let Some((_, cells)) = &live {
                                cells[top].1.replace(boxed.clone());
                            }
                        }
                    }
                    return Ok(Vec::new());
                }
                FormatStep::Convert(kind, value, bad, room) => (kind, value, bad, room),
            };
            if kind == b'p' {
                #[cfg(all(feature = "c-host", target_os = "linux"))]
                if self.peer.is_some()
                    && let Some(text) = self.host_pointer(v)?
                {
                    return Ok(text);
                }
                return Ok(opaque_pointer(v));
            }
            let converted = self.format_tostring(v, &args, top, &mut visible, &mut live, caller);
            #[cfg(all(feature = "c-host", target_os = "linux"))]
            if let Some((closer, _)) = &mut active
                && let Some(slots) = &visible
            {
                closer.clone_from(&slots[top]);
            }
            let converted = converted?;
            let Value::Bytes(text) = converted else {
                unreachable!()
            };
            #[cfg(all(feature = "c-host", target_os = "linux"))]
            if self.peer.is_some() && _room.is_some_and(|room| text.len() > room) {
                let operand = Value::Bytes(text.clone());
                self.roots.value(&operand);
                promoting = Some(operand);
            }
            // A modified %s checks for embedded zeros before popping its
            // converted value. Leave it available for a rejected argument.
            if kind == b's' && (malformed || text.contains(&0)) {
                temporary = Some((Value::Bytes(text.clone()), malformed));
            }
            Ok(std::rc::Rc::unwrap_or_clone(text))
        });
        if let Some((base, cells)) = live {
            drop(cells);
            if let Some(frame) = self.debug_state.locals.last_mut() {
                std::rc::Rc::make_mut(&mut frame.bindings).truncate(base);
            }
        }
        if let Some(mut slots) = visible {
            slots.truncate(args.len());
            args = slots;
        }
        let result = match output {
            Ok(bytes) => {
                let value = Value::bytes(bytes);
                #[cfg(all(feature = "c-host", target_os = "linux"))]
                if let Some((_, id)) = active.take() {
                    self.host_format_publish(id, &value, args, top)?;
                } else {
                    self.host_buffer_string(&value, &args[..top], None)?;
                }
                return Ok(vec![value]);
            }
            Err(FormatError::Nested(message)) => Err(message),
            Err(FormatError::Syntax(body)) => {
                if let Some((text, true)) = temporary {
                    args.push(text);
                }
                self.format_syntax(args, body)
            }
            Err(FormatError::Argument(index, reason)) => {
                if reason == "string contains zeros"
                    && let Some((text, _)) = temporary
                {
                    args.push(text);
                }
                let expected = matches!(reason.as_str(), "integer expected" | "number expected")
                    .then_some("number");
                self.base_failure(NAME, args, index, expected, &reason)
            }
        };
        #[cfg(all(feature = "c-host", target_os = "linux"))]
        if let Some(boxed) = active {
            return self.host_format_cancel(boxed, top, result);
        }
        result
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn format_calls_only_string_conversion_metamethods() -> Result<()> {
        Lua::new().run(
            br#"
            local count = 0
            local t = setmetatable({}, {__name="box", __tostring=function()
                count = count + 1
                return "formatted"
            end})
            assert(string.format("%.4s", t) == "form")
            assert(string.format("%p", t) ~= "(null)" and count == 1)
            getmetatable(t).__tostring = nil
            assert(string.format("%.5s", t) == "box: ")
        "#,
        )?;
        Ok(())
    }

    #[test]
    fn opaque_ids_respect_lua_string_reuse() -> Result<()> {
        Lua::new().run(
            br#"
            local function id(v) return string.format("%p", v) end
            local s = string.rep("xyz", 24)
            assert(id(s) == id(s) and id(s) ~= id(string.rep("xyz", 24)))
            assert(id("ab") == id("a" .. "b"))
            assert(id(s) == id(string.gsub(s, "q", "other")))
            assert(id(s) == id(string.gsub(s, "x", function() return false end)))
            assert(id(s) ~= id(string.gsub(s, "x", "x")))
            assert(id(s) ~= id(string.gsub(s, "x", function(c) return c end)))
        "#,
        )?;
        Ok(())
    }
}
