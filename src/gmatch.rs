//! String iterators and replacements that need access to the Lua VM.
use super::{Lua, Result, Value, Values, gc, meta::Operation};
use crate::kernels::pattern_capture::unchanged_subject_slot;

fn shared_arg(arg: Option<Value>) -> Result<std::rc::Rc<Vec<u8>>> {
    match arg {
        Some(Value::Bytes(s)) => Ok(s),
        _ => Err("string expected".into()),
    }
}

fn substitution_limit(length: usize, value: Option<&Value>) -> Result<usize> {
    match value {
        None | Some(Value::Nil) => Ok(length + 1),
        Some(value) => {
            Ok(usize::try_from(crate::stdlib::integer(value)?.max(0)).unwrap_or(usize::MAX))
        }
    }
}

pub(crate) struct SubstitutionFrame {
    source: super::Rc<Vec<u8>>,
    pattern: super::Rc<Vec<u8>>,
    buffer: crate::pattern::Substitution,
    table: bool,
    args: Values,
    live: Option<super::locals::Bindings>,
    mark: gc::Mark,
    matched: std::ops::Range<usize>,
    pub charged: bool,
}

pub(super) enum SubstitutionStep {
    Call(Value, Values, Option<&'static str>),
    Return(Values),
}

impl SubstitutionFrame {
    pub(super) fn mark(&self) -> gc::Mark {
        self.mark
    }

    // A new field must be classified before this pattern compiles again.
    pub(super) fn trace(&self, visit: &mut impl FnMut(&Value)) {
        let Self {
            // Bytes and match positions hold no arena object.
            source: _,
            pattern: _,
            buffer: _,
            table: _,
            args: _,
            live: _,
            mark: _,
            matched: _,
            charged: _,
        } = self;
        if let Some(slots) = &self.live {
            for (_, cell) in slots.iter() {
                visit(&cell.borrow());
            }
        } else {
            self.args.iter().for_each(visit);
        }
    }

    pub(super) fn activate(&self, roots: &mut gc::Roots) {
        if let Some(slots) = &self.live {
            for (_, cell) in slots.iter() {
                roots.slot(cell);
            }
        } else {
            roots.values(&self.args);
        }
    }

    pub(super) fn accept(&mut self, vm: &Lua, value: Value) -> Result<()> {
        self.buffer
            .replace_callback(&self.source[self.matched.clone()], value)
            .map_err(|message| vm.caller_location(message))
    }

    pub(super) fn advance(&mut self, vm: &mut Lua) -> Result<SubstitutionStep> {
        loop {
            let next = self
                .buffer
                .next_callback(&self.source, &self.pattern, self.table, &mut None)
                .map_err(|message| vm.caller_location(message))?;
            let Some((matched, captures)) = next else {
                let (mut values, discarded) = self
                    .buffer
                    .finish(&self.source)
                    .map_err(|message| vm.caller_location(message))?;
                if let Some(slots) = &self.live {
                    if discarded.is_some() {
                        values[0] = slots[0].1.borrow().clone();
                    }
                    if !vm.debug_state.return_slots() || !matches!(discarded, Some(0..=1024)) {
                        vm.debug_state.locals.last_mut().unwrap().bindings = Default::default();
                        if vm.debug_state.return_slots() {
                            vm.debug_state.retain_native(
                                slots[..slots.len() - 1]
                                    .iter()
                                    .map(|(_, cell)| cell.borrow().clone()),
                            );
                        }
                    }
                } else if vm.debug_state.return_slots() {
                    let marker = if discarded.is_some() {
                        Some(vm.host_buffer_marker()?)
                    } else {
                        None
                    };
                    vm.debug_state
                        .retain_native(self.args.drain(..).chain(marker));
                }
                return Ok(SubstitutionStep::Return(values));
            };
            vm.tick()?;
            self.matched = matched;
            if self.live.is_none() {
                let marker = vm.host_buffer_marker()?;
                vm.roots.restore(self.mark);
                vm.debug_state
                    .retain_native(self.args.drain(..).chain([marker]));
                let frame = vm.debug_state.locals.last().unwrap();
                frame.root_for_hook(&mut vm.roots);
                self.live = Some(frame.bindings.clone());
            }
            let target = self.live.as_ref().unwrap()[2].1.borrow().clone();
            if !self.table {
                return Ok(SubstitutionStep::Call(target, captures, None));
            }
            let key = captures.into_iter().next().ok_or("missing match")?;
            match vm.lookup_op(target, key)? {
                Operation::Ready(value) => self.accept(vm, value)?,
                Operation::Call(function, args, event) => {
                    return Ok(SubstitutionStep::Call(function, args, Some(event)));
                }
            }
        }
    }
}

impl Lua {
    pub(super) fn standalone_substitution(&self, args: &[Value]) -> bool {
        #[cfg(all(feature = "c-host", target_os = "linux"))]
        if self.peer.is_some() {
            return false;
        }
        matches!(
            args.get(2),
            Some(Value::Table(_) | Value::Function(_) | Value::Native(_))
        )
    }

    pub(super) fn substitution_frame(
        &mut self,
        args: Values,
        caller: Option<gc::Mark>,
    ) -> Result<Box<SubstitutionFrame>> {
        let mut input = args.iter().cloned();
        let source = shared_arg(input.next())?;
        let pattern = shared_arg(input.next())?;
        let limit = substitution_limit(source.len(), args.get(3))?;
        let table = matches!(args.get(2), Some(Value::Table(_)));
        let mark = caller.unwrap_or_else(|| self.roots.mark());
        if caller.is_none() {
            self.roots.values(&args);
        }
        Ok(Box::new(SubstitutionFrame {
            source,
            pattern,
            buffer: crate::pattern::Substitution::new(limit, self.pattern_work),
            table,
            args,
            live: None,
            mark,
            matched: 0..0,
            charged: false,
        }))
    }

    pub(super) fn pattern_library(
        &mut self,
        name: &str,
        mut args: Values,
        caller: Option<gc::Mark>,
    ) -> Result<Values> {
        self.pattern_arguments(name, &mut args)?;
        if name == "string.gmatch" {
            return self.gmatch(args);
        }
        if name != "string.gsub" {
            let mut prefix = Vec::new();
            let result =
                crate::stdlib::string_with_prefix(name, &args, self.pattern_work, &mut prefix);
            return self.capture_result(&args, result, prefix);
        }
        if self.standalone_substitution(&args) {
            let frame = self.substitution_frame(args, caller)?;
            return self.run_substitution(frame);
        }
        self.substitute_inline(args, caller)
    }

    pub(super) fn pattern_arguments(&mut self, name: &str, args: &mut Values) -> Result<()> {
        // Both subject and pattern use luaL_checklstring before the
        // optional start index or replacement limit is inspected.
        for index in 0..2 {
            if self.argument_string(args, index)?.is_none() {
                return self
                    .base_argument(name, std::mem::take(args), index + 1, Some("string"))
                    .map(drop);
            }
        }
        let index = if name == "string.gsub" { 3 } else { 2 };
        if let Some(value) = args.get(index)
            && !matches!(value, Value::Nil)
            && let Err(reason) = crate::stdlib::integer(value)
        {
            return self
                .base_integer_error(name, std::mem::take(args), index + 1, &reason)
                .map(drop);
        }
        Ok(())
    }

    pub(super) fn substitute_inline(
        &mut self,
        mut args: Values,
        caller: Option<gc::Mark>,
    ) -> Result<Values> {
        // Validate the replacement after the count. Keep a numeric
        // replacement unchanged until a match actually uses it.
        let mut promoting = None;
        let results = match args.get(2) {
            Some(
                Value::Table(_)
                | Value::Function(_)
                | Value::Native(_)
                | Value::Int(_)
                | Value::Float(_),
            ) => self.gsub(&mut args, &mut promoting, caller)?,
            #[cfg(all(feature = "c-host", target_os = "linux"))]
            Some(Value::Bytes(_)) if self.peer.is_some() => {
                self.gsub(&mut args, &mut promoting, caller)?
            }
            Some(Value::Bytes(_)) => {
                match crate::stdlib::string("string.gsub", &args, self.pattern_work) {
                    Ok(values) => values,
                    Err(message) => return self.pattern_error(&args, true, None, message),
                }
            }
            _ => return self.base_argument("string.gsub", args, 3, Some("string/function/table")),
        };
        if self.debug_state.return_slots()
            && self
                .debug_state
                .locals
                .last()
                .is_some_and(|frame| frame.bindings.is_empty())
        {
            // A promoted host box has already exposed its real slots.
            // An unchanged inline buffer keeps the light placeholder.
            let marker = if matches!((&args[0], results.first()),
                (Value::Bytes(a), Some(Value::Bytes(b))) if std::rc::Rc::ptr_eq(a, b))
            {
                Some(self.host_buffer_marker()?)
            } else {
                None
            };
            self.debug_state
                .retain_native(args.into_iter().chain(marker));
        }
        Ok(results)
    }

    pub(super) fn capture_result(
        &mut self,
        args: &[Value],
        result: Result<Values>,
        prefix: Values,
    ) -> Result<Values> {
        // Both a complete match and an unfinished capture publish
        // all preceding captures in order. A denied string interrupts
        // that sequence before any later capture can raise.
        #[cfg(all(feature = "c-host", target_os = "linux"))]
        if self.peer.as_ref().is_some_and(|p| p.custom_allocator) {
            let pushed = result.as_ref().unwrap_or(&prefix);
            for (i, capture) in pushed.iter().enumerate() {
                self.host_error_part(capture, || {
                    args.iter().chain(&pushed[..i]).cloned().collect()
                })?;
            }
        }
        match result {
            Ok(values) => Ok(values),
            Err(message) => self.pattern_error(args, false, prefix, message),
        }
    }

    // Pattern errors come from luaL_error. A replacement callback
    // can throw any Lua value and must bypass this path unchanged.
    #[cold]
    fn pattern_error(
        &mut self,
        _args: &[Value],
        _buffered: bool,
        _extra: impl IntoIterator<Item = Value>,
        message: String,
    ) -> Result<Values> {
        #[cfg(all(feature = "c-host", target_os = "linux"))]
        if self.peer.is_some() {
            let mut slots = _args.to_vec();
            if _buffered {
                slots.push(self.host_buffer_marker()?);
            }
            slots.extend(_extra);
            return self.host_located_error(slots, message.into_bytes());
        }
        Err(self.caller_location(message))
    }

    // luaL_buffinit leaves a light-userdata placeholder on the stack.
    // Reuse the stable light identity catalog for a failed inline
    // buffer. Neither the worker nor the client exposes a stack address.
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
        self.host_buffer_operand(value, slots, None, extra)
    }

    // A refused capture or numeric conversion leaves the current buffer
    // in place. The pending closer belongs to this precise slot.
    #[cfg(all(feature = "c-host", target_os = "linux"))]
    fn host_buffer_operand(
        &mut self,
        value: &Value,
        slots: &[Value],
        marker: Option<&Value>,
        extra: impl IntoIterator<Item = Value>,
    ) -> Result<()> {
        if let Err(message) = self.host_string_result(value) {
            let marker = match marker {
                Some(value) => value.clone(),
                None => self.host_buffer_marker()?,
            };
            self.host_error_frame(|| slots.iter().cloned().chain([marker]).chain(extra).collect())?;
            return Err(message);
        }
        Ok(())
    }

    #[cfg(all(feature = "c-host", target_os = "linux"))]
    fn host_capture_args(
        &mut self,
        slots: &[Value],
        marker: Option<&Value>,
        replacement: &Value,
        captures: &[Value],
    ) -> Result<()> {
        for (i, capture) in captures.iter().enumerate() {
            self.host_buffer_operand(
                capture,
                slots,
                marker,
                std::iter::once(replacement).chain(&captures[..i]).cloned(),
            )?;
        }
        Ok(())
    }

    #[cold]
    fn substitution_error(
        &mut self,
        slots: &[Value],
        _prefix: &[u8],
        extra: impl IntoIterator<Item = Value>,
        message: String,
    ) -> Result<Values> {
        #[cfg(all(feature = "c-host", target_os = "linux"))]
        if self.peer.is_some() && _prefix.len() > 1024 {
            let mut args = slots.to_vec();
            args.push(self.host_buffer_marker()?);
            return self.host_partial_buffer(args, _prefix, |vm, args| {
                vm.pattern_error(&args, false, extra, message)
            });
        }
        self.pattern_error(slots, true, extra, message)
    }

    fn gsub_result(
        &mut self,
        outcome: Result<(Values, Option<usize>)>,
        slots: &[Value],
        _promoting: &mut Option<Value>,
    ) -> Result<Values> {
        let (mut values, discarded) = outcome?;
        #[cfg(all(feature = "c-host", target_os = "linux"))]
        if self.peer.is_some() {
            return self.host_substitution(values, discarded, slots, _promoting.take());
        }
        if let Some(index) = unchanged_subject_slot(discarded) {
            // Lua returns its current first slot when no match changed.
            values[0].clone_from(&slots[index]);
        }
        Ok(values)
    }

    // Keep the actual callback slots editable while the raw reservation
    // handle stays private. A replacement of the last slot redirects
    // only the closer, even if the replacement itself triggers a GC.
    fn substitution_callback(
        &mut self,
        args: &mut [Value],
        boxed: &mut Value,
        live: &mut Option<(usize, super::locals::Bindings)>,
        caller: Option<gc::Mark>,
        call: impl FnOnce(&mut Self) -> Result<Value>,
    ) -> Result<Value> {
        // Reuse the cells and their GC roots across every match.
        if live.is_none() {
            let Some(frame) = self.debug_state.locals.last() else {
                return call(self);
            };
            let base = frame.bindings.len();
            if let Some(caller) = caller {
                // The editable row now owns the replacement slot. The
                // matcher still holds the original subject and pattern.
                self.roots.restore(caller);
            }
            self.debug_state
                .retain_native(args.iter().cloned().chain([boxed.clone()]));
            let frame = self.debug_state.locals.last().unwrap();
            frame.root_for_hook(&mut self.roots);
            *live = Some((base, frame.bindings.clone()));
        }
        let (base, cells) = live.as_ref().unwrap();
        // A later match may have promoted the inline placeholder.
        cells[*base + args.len()].1.borrow_mut().clone_from(boxed);
        let outcome = call(self);
        for (value, (_, cell)) in args.iter_mut().chain([boxed]).zip(&cells[*base..]) {
            *value = cell.borrow().clone();
        }
        outcome
    }

    fn gsub(
        &mut self,
        slots: &mut [Value],
        _promoting: &mut Option<Value>,
        caller: Option<gc::Mark>,
    ) -> Result<Values> {
        let mut args = slots.iter().cloned();
        let source = shared_arg(args.next())?;
        let pattern = shared_arg(args.next())?;
        let replacement = args.next().ok_or("missing replacement value")?;
        let limit = substitution_limit(source.len(), args.next().as_ref())?;
        let mut buffer = crate::pattern::Substitution::new(limit, self.pattern_work);
        #[cfg(all(feature = "c-host", target_os = "linux"))]
        if let Value::Bytes(template) = &replacement {
            let mut refused = false;
            let outcome = crate::pattern::gsub_template(
                source,
                &pattern,
                template,
                &mut buffer,
                || Ok(()),
                |offset, position, bytes| {
                    // A position capture is pushed as an integer, then
                    // converted in place by luaL_addvalue. A refusal
                    // precedes any later malformed template directive.
                    let crosses = offset <= 1024 && offset + bytes.len() > 1024;
                    if crosses || self.peer.as_ref().is_some_and(|p| p.custom_allocator) {
                        let text = Value::bytes(bytes.to_vec());
                        self.host_buffer_string(&text, slots, Some(Value::Int(position as i64)))
                            .inspect_err(|_| refused = true)?;
                        if crosses {
                            self.roots.value(&text);
                            *_promoting = Some(text);
                        }
                    }
                    Ok(())
                },
            );
            return match outcome {
                Err(message) if !refused => {
                    self.substitution_error(slots, &buffer.prefix, None, message)
                }
                other => self.gsub_result(other, slots, _promoting),
            };
        }
        if matches!(replacement, Value::Int(_) | Value::Float(_)) {
            let template = std::rc::Rc::new(crate::ops::render(&replacement));
            let mut matched = false;
            let outcome = crate::pattern::gsub_template(
                source,
                &pattern,
                &template,
                &mut buffer,
                || {
                    matched = true;
                    let text = Value::Bytes(template.clone());
                    #[cfg(all(feature = "c-host", target_os = "linux"))]
                    self.host_buffer_string(&text, slots, None)?;
                    slots[2] = text;
                    Ok(())
                },
                |_, _, _| Ok(()),
            );
            return match outcome {
                // A match with the original numeric slot still in place
                // failed during conversion and already has its own frame.
                Err(message) if !matched || matches!(slots[2], Value::Bytes(_)) => {
                    self.substitution_error(slots, &buffer.prefix, None, message)
                }
                other => self.gsub_result(other, slots, _promoting),
            };
        }
        #[cfg(all(feature = "c-host", target_os = "linux"))]
        let mut active = None;
        #[cfg(all(feature = "c-host", target_os = "linux"))]
        let mut capacity = 1024;
        let mut live = None;
        let mut inline = None;
        let mut in_callback = false;
        let mut rejected = Vec::new();
        let table = matches!(replacement, Value::Table(_));
        let mut failed = None;
        let outcome = crate::pattern::gsub_shared_with(
            source,
            &pattern,
            &mut buffer,
            table,
            &mut failed,
            |captures, _offset| {
                in_callback = true;
                #[cfg(all(feature = "c-host", target_os = "linux"))]
                if self.peer.is_some() && _offset > capacity {
                    capacity =
                        self.host_format_reserve(&mut active, slots, _offset, _promoting.take())?;
                }
                self.tick()?;
                let target = slots[2].clone();
                #[cfg(all(feature = "c-host", target_os = "linux"))]
                {
                    let marker = active.as_ref().map(|(v, _)| v).or(inline.as_ref());
                    if table {
                        if let Some(key) = captures.first() {
                            self.host_buffer_operand(key, slots, marker, None)?;
                        }
                    } else {
                        self.host_capture_args(slots, marker, &target, &captures)?;
                    }
                }
                let call = |vm: &mut Self| -> Result<Value> {
                    if table {
                        let key = captures.into_iter().next().ok_or("missing match")?;
                        match vm.lookup_op(target, key)? {
                            Operation::Ready(value) => Ok(value),
                            Operation::Call(function, args, event) => {
                                vm.library_metamethod(function, args, event, true)
                            }
                        }
                    } else {
                        let values = vm.native_library_transfer(target, captures, true)?;
                        Ok(values.into_iter().next().unwrap_or(Value::Nil))
                    }
                };
                #[cfg(all(feature = "c-host", target_os = "linux"))]
                let promoted = active.as_mut().map(|(boxed, _)| boxed);
                #[cfg(not(all(feature = "c-host", target_os = "linux")))]
                let promoted = None;
                let boxed = if let Some(boxed) = promoted {
                    boxed
                } else {
                    if inline.is_none() {
                        inline = Some(self.host_buffer_marker()?);
                    }
                    inline.as_mut().unwrap()
                };
                let result = self.substitution_callback(slots, boxed, &mut live, caller, call)?;
                #[cfg(all(feature = "c-host", target_os = "linux"))]
                let result =
                    if matches!(result, Value::Int(_) | Value::Float(_)) && self.peer.is_some() {
                        let text = Value::bytes(crate::ops::render(&result));
                        let marker = active.as_ref().map(|(v, _)| v).or(inline.as_ref());
                        self.host_buffer_operand(&text, slots, marker, Some(result))?;
                        text
                    } else {
                        result
                    };
                #[cfg(all(feature = "c-host", target_os = "linux"))]
                if self.peer.is_some()
                    && let Value::Bytes(text) = &result
                    && _offset <= 1024
                    && _offset + text.len() > 1024
                {
                    self.roots.value(&result);
                    *_promoting = Some(result.clone());
                }
                in_callback = false;
                if !matches!(
                    result,
                    Value::Nil
                        | Value::Bool(false)
                        | Value::Bytes(_)
                        | Value::Int(_)
                        | Value::Float(_)
                ) {
                    rejected.push(result.clone());
                }
                Ok(result)
            },
        );
        if let Some((base, cells)) = live {
            drop(cells);
            let keep =
                self.debug_state.return_slots() && matches!(&outcome, Ok((_, Some(0..=1024))));
            if !keep
                && !(outcome.is_err() && self.unrecoverable())
                && let Some(frame) = self.debug_state.locals.last_mut()
            {
                std::rc::Rc::make_mut(&mut frame.bindings).truncate(base);
            }
        }
        #[cfg(all(feature = "c-host", target_os = "linux"))]
        if active.is_some() {
            // Only a changed result moves out the prefix vector. A
            // failed conversion or unchanged result still owns it.
            let size = match &outcome {
                Ok((values, None)) => match values.first() {
                    Some(Value::Bytes(text)) => text.len(),
                    _ => unreachable!(),
                },
                _ => buffer.prefix.len(),
            };
            if size > capacity {
                self.host_format_reserve(&mut active, slots, size, None)?;
            }
            if let Some(active) = active {
                let outcome = match outcome {
                    Err(message) if !in_callback => {
                        let mut args = slots.to_vec();
                        args.push(active.0.clone());
                        if let Some(captures) = failed
                            && !table
                        {
                            if let Err(error) =
                                self.host_capture_args(slots, Some(&active.0), &slots[2], &captures)
                            {
                                return self.finish_substitution(
                                    active,
                                    slots,
                                    &buffer.prefix,
                                    Err(error),
                                );
                            }
                            rejected.push(slots[2].clone());
                            rejected.extend(captures);
                        }
                        self.pattern_error(&args, false, rejected, message)
                            .map(|v| (v, None))
                    }
                    other => other,
                };
                return self.finish_substitution(active, slots, &buffer.prefix, outcome);
            }
        }
        match outcome {
            Err(message) if !in_callback => {
                if let Some(captures) = failed
                    && !table
                {
                    #[cfg(all(feature = "c-host", target_os = "linux"))]
                    self.host_capture_args(slots, inline.as_ref(), &slots[2], &captures)?;
                    rejected.push(slots[2].clone());
                    rejected.extend(captures);
                }
                self.substitution_error(slots, &buffer.prefix, rejected, message)
            }
            other => self.gsub_result(other, slots, _promoting),
        }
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
        let id = self.guest_function()?;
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
            .insert(id, super::Callback::Gmatch(Box::new(iterator)));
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
            assert(string.gsub("abcd", "(ab)(", {ab="Z"}) == "Zcd")
            assert(not pcall(string.gsub,"abcd","(ab)(",function() return "Z" end))
        "#,
        )?;
        Ok(())
    }

    #[test]
    fn only_consumed_captures_must_be_closed() -> Result<()> {
        Lua::new().run(
            br#"
            -- A replacement table only reads the first capture. A callback
            -- consumes every capture before entering its body.
            local subject, pattern = "abcd", "(ab)("
            local out, count = subject:gsub(pattern, {ab = "Z"})
            assert(out == "Zcd" and count == 1)
            local called = false
            local ok, why = pcall(string.gsub, subject, pattern, function()
                called = true
            end)
            assert(not ok and not called and why:find("unfinished capture", 1, true))
            assert(subject:gsub(pattern, "Z") == "Zcd")
            assert(subject:gsub(pattern, "<%1>") == "<ab>cd")
            assert(subject:gsub(pattern, "<%0>") == "<ab>cd")
            assert(not pcall(string.gsub, subject, pattern, "%2"))
            assert(not pcall(string.match, subject, pattern))
            assert(not pcall(string.find, subject, pattern))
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
            local broken=string.gmatch("abcd","(ab)(")
            assert(not pcall(broken))
            assert(broken()==nil)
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
