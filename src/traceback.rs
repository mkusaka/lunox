//! Render suspended and active threads, preserving failed frames across unwind.
use super::{
    DebugState, FailedActivation, FailedFrame, Lua, Position, Result, Value, at, error_source,
    render,
};

enum TraceRow {
    Gap(usize),
    Host,
    Failed(usize),
    Live(usize),
}

// A gap consumes its own frame, then skips all intervening levels.
// Failed positions were recorded from the innermost frame outwards.
fn trace_row(count: usize, n: usize, host: usize, start: usize, failed: usize) -> TraceRow {
    if count > 22 && n == 10 {
        return TraceRow::Gap(count - 22);
    }
    let index = count - 1 - n;
    if index < host {
        return TraceRow::Host;
    }
    let i = index - host;
    if i < start {
        TraceRow::Live(i)
    } else if i < start + failed {
        TraceRow::Failed(start + failed - i - 1)
    } else {
        TraceRow::Live(i - failed)
    }
}

impl Lua {
    pub(in crate::vm) fn traceback(&self, args: &[Value]) -> Result<Value> {
        let level_arg = if matches!(args.first(), Some(Value::Thread(_))) {
            3
        } else {
            2
        };
        let (debug, args, default) = match args {
            [Value::Thread(id), tail @ ..] if *id != self.threads.current => {
                (self.threads.saved_debug(*id), tail, 0)
            }
            [Value::Thread(_), tail @ ..] => (Some(&self.debug_state), tail, 1),
            _ => (Some(&self.debug_state), args, 1),
        };
        let message = at(args, 0);
        let mut text = match message {
            Value::Nil => Vec::new(),
            Value::Bytes(_) | Value::Int(_) | Value::Float(_) => {
                // luaL_traceback receives the message as a C string.
                let mut s = render(&message);
                if let Some(end) = s.iter().position(|&byte| byte == 0) {
                    s.truncate(end);
                }
                s.push(b'\n');
                s
            }
            _ => return Ok(message),
        };
        let level = match args.get(1) {
            None | Some(Value::Nil) => default,
            // lua_getstack refuses a negative C int level.
            Some(v) => {
                usize::try_from(self.debug_position("debug.traceback", level_arg, Some(v))?)
                    .unwrap_or(usize::MAX)
            }
        };
        text.extend_from_slice(b"stack traceback:");
        let Some(debug) = debug else {
            return Ok(Value::bytes(text));
        };
        // Failed positions unwind before the handler runs. Apply Lua's
        // head/tail truncation to the combined trace, including heap frames.
        let failed = debug.failed.as_deref().unwrap_or_default();
        let host = usize::from(self.threads.current == 0 && std::ptr::eq(debug, &self.debug_state));
        #[cfg(feature = "c-host")]
        let host = if self.peer.is_some() { 0 } else { host };
        let start = if failed.is_empty() {
            0
        } else {
            debug
                .stack
                .iter()
                .rposition(|f| matches!(f, Value::Native("xpcall")))
                .or_else(|| {
                    debug
                        .stack
                        .iter()
                        .rposition(|f| matches!(f, Value::Native("load")))
                })
                .map_or(0, |i| i + 1)
                .max(debug.failed_at.unwrap_or(0).min(debug.stack.len()))
        };
        let count = (host + failed.len() + debug.stack.len()).saturating_sub(level);
        let mut n = 0;
        while n < count {
            text.extend_from_slice(b"\n\t");
            match trace_row(count, n, host, start, failed.len()) {
                TraceRow::Gap(skip) => {
                    text.extend_from_slice(format!("...\t(skipping {skip} levels)").as_bytes());
                    n += skip;
                }
                TraceRow::Host => text.extend_from_slice(b"[C]: in ?"),
                TraceRow::Failed(i) => text.extend_from_slice(&failed[i].text),
                TraceRow::Live(i) => self.describe_frame(debug, i, &mut text),
            }
            n += 1;
        }
        Ok(Value::bytes(text))
    }

    // Called inside the handler's root mark. Its normal cleanup pops
    // these restored slots together with any failed recursive handlers.
    pub(in crate::vm) fn restore_handler_frames(&mut self) {
        let state = &mut self.debug_state;
        let Some(trace) = &mut state.failed else {
            return;
        };
        if state.failed_at.is_some() || trace.iter().any(|entry| entry.activation.is_none()) {
            return;
        }
        // Failed frames arrive innermost first. Materialize shared slots
        // before publishing the frame so a handler can edit a binding,
        // collect, and inspect the new value again.
        while let Some(entry) = trace.pop() {
            let Some(mut frame) = entry.activation else {
                break;
            };
            frame.locals.materialize();
            frame.locals.root_for_hook(&mut self.roots);
            self.roots.value(&frame.function);
            state.stack.push(frame.function);
            state.positions.push(frame.position);
            state.locals.push(frame.locals);
            state.names.push(frame.name);
        }
    }

    pub(in crate::vm) fn captures_failures(&self) -> bool {
        // A retry runs one level deeper than the original protected call.
        // pcall and finalizers remove the trace for their own dispatch.
        self.debug_state.retry_depth == Some(self.native_depth)
            || self.close_handler.as_ref().is_some_and(|h| {
                h.thread == self.threads.current && h.depth == self.native_depth && !h.transformed
            })
    }

    pub(in crate::vm) fn record_failed_call(&mut self) {
        if let Some(index) = self.debug_state.stack.len().checked_sub(1) {
            let mut frame = Vec::new();
            self.describe_frame(&self.debug_state, index, &mut frame);
            let capture = self.captures_failures();
            let state = &mut self.debug_state;
            if let Some(trace) = &mut state.failed {
                let activation = if !state.native_yield && capture {
                    Some(Box::new(FailedActivation {
                        function: state.stack[index].clone(),
                        position: std::mem::replace(
                            &mut state.positions[index],
                            Position::Line(-1),
                        ),
                        locals: std::mem::take(&mut state.locals[index]),
                        name: state.names[index].take(),
                    }))
                } else {
                    None
                };
                trace.push(FailedFrame {
                    text: frame,
                    activation,
                });
            }
        }
    }

    // luaL_traceback searches only _LOADED and one table level below
    // it, by raw identity. Reading the registry again observes replacements
    // made after bootstrap and avoids invoking guest code while unwinding.
    fn loaded_name(&self, target: &Value) -> Option<Vec<u8>> {
        let Value::Table(loaded) = self.tables.get(self.registry)?.get_name(b"_LOADED")? else {
            return None;
        };
        for (module, value) in self.tables.get(loaded)?.named_entries() {
            if value == target {
                return Some(module.to_vec());
            }
            if let Value::Table(id) = value
                && let Some((key, _)) = self
                    .tables
                    .get(*id)?
                    .named_entries()
                    .find(|(_, v)| *v == target)
            {
                return Some([module, b".", key].concat());
            }
        }
        None
    }

    // luaL_argerror and luaL_traceback share the loaded-name fallback.
    // lua_getinfo itself exposes only the original lexical name.
    pub(in crate::vm) fn display_name<'a>(
        &self,
        debug: &'a DebugState,
        index: usize,
        main: bool,
    ) -> Option<(super::Cow<'a, [u8]>, &'static str)> {
        if let Some((label, kind)) = self.inspected_name(debug, index) {
            return Some((super::Cow::Borrowed(label), kind));
        }
        let caller = debug.stack.get(index)?;
        if main || !matches!(caller, Value::Native(_) | Value::Function(_)) {
            return None;
        }
        let mut label = self.loaded_name(caller)?;
        if label.starts_with(b"_G.") {
            label.drain(..3);
        }
        label.truncate(crate::stdlib::option_name(&label).len());
        Some((super::Cow::Owned(label), "function"))
    }

    fn describe_frame(&self, debug: &DebugState, index: usize, out: &mut Vec<u8>) {
        let caller = &debug.stack[index];
        let position = &debug.positions[index];
        let location = match position {
            Position::Byte(f, _) => Some((f.proto.source.as_deref(), f.proto.line_defined)),
            _ => match caller {
                Value::Function(id) => self
                    .functions
                    .get(*id)
                    .and_then(Option::as_ref)
                    .map(|f| (f.lines.source.as_deref().map(Vec::as_slice), f.lines.first)),
                Value::Nil => Some((debug.root_source.as_deref().map(Vec::as_slice), 0)),
                _ => None,
            },
        };
        let resolved = self.display_name(debug, index, matches!(location, Some((_, 0))));
        let name = resolved
            .as_ref()
            .map(|(label, kind)| (label.as_ref(), *kind));
        if let Some((source, first)) = location {
            describe_lua(source, first, position, name, out);
        } else if let Some((label, kind)) = name {
            out.extend_from_slice(format!("[C]: in {kind} '").as_bytes());
            out.extend_from_slice(label);
            out.push(39);
        } else {
            out.extend_from_slice(b"[C]: in ?");
        }
    }
}

impl DebugState {
    pub(in crate::vm) fn record_failed_frame(
        &mut self,
        frame: &super::super::bytevm::Frame,
        caller: Option<(std::rc::Rc<super::super::bytevm::ByteFn>, usize)>,
        inspectable: bool,
    ) {
        if let Some(trace) = &mut self.failed
            && let Some((f, pc)) = frame.last_instruction()
        {
            let mut line = Vec::new();
            let name = caller
                .as_ref()
                .and_then(|(parent, pc)| super::super::symbols::call_site(&parent.proto, *pc));
            describe_lua(
                f.proto.source.as_deref(),
                f.proto.line_defined,
                &Position::Byte(f.clone(), pc),
                name,
                &mut line,
            );
            let activation = if inspectable && let Some(id) = frame.owner {
                Some(Box::new(FailedActivation {
                    function: Value::Function(id),
                    position: Position::Byte(f, pc),
                    locals: frame.failed_locals(pc),
                    name: name.map(|(key, kind)| (super::Cow::Owned(key.to_owned()), kind)),
                }))
            } else {
                None
            };
            trace.push(FailedFrame {
                text: line,
                activation,
            });
        }
    }
}

fn describe_lua(
    source: Option<&[u8]>,
    first: u32,
    position: &Position,
    name: Option<(&[u8], &'static str)>,
    out: &mut Vec<u8>,
) {
    let source = error_source(source.unwrap_or(b"=?"));
    out.extend_from_slice(&source);
    let line = position.line();
    if line > 0 {
        out.extend_from_slice(format!(":{line}").as_bytes());
    }
    if let Some((name, kind)) = name {
        out.extend_from_slice(format!(": in {kind} '").as_bytes());
        out.extend_from_slice(crate::stdlib::option_name(name));
        out.push(b'\'');
    } else if first == 0 {
        out.extend_from_slice(b": in main chunk");
    } else {
        out.extend_from_slice(b": in function <");
        out.extend_from_slice(&source);
        out.extend_from_slice(format!(":{first}>").as_bytes());
    }
}

#[test]
fn inspect_suspended_and_failed_coroutines() -> Result<()> {
    Lua::new().run(
        br#"
        assert(debug.traceback('left\0right',-1)=='left\nstack traceback:')
        assert(debug.traceback(nil,4294967295)=='stack traceback:')
        local function worker(x)
            local a=1
            coroutine.yield(debug.getinfo(1,'l').currentline)
            assert(a==2 and x==10)
            error(1)
        end
        local thread=coroutine.create(worker)
        local ok,line=coroutine.resume(thread,10)
        assert(ok)
        local info=debug.getinfo(thread,1,'lf')
        assert(info.func==worker and info.currentline==line)
        assert(debug.traceback(thread):match("'yield'"))
        assert(not debug.traceback(thread,nil,1):match("'yield'"))
        assert(debug.setlocal(thread,1,2,2)=='a')
        assert(not coroutine.resume(thread))
        assert(debug.traceback(thread):match("'error'"))
        assert(not coroutine.close(thread))
        assert(debug.traceback(thread)=='stack traceback:')
    "#,
    )?;
    Ok(())
}

#[test]
fn traceback_spans_recursive_source_and_heap_frames() -> Result<()> {
    let source = br#"
        local function recurse(n)
            if n == 0 then error('bottom') end
            recurse(n - 1)
        end
        local ok, message = xpcall(recurse, debug.traceback, 100)
        assert(not ok and message:find("bottom"))
        assert(message:find("[C]: in global 'error'", 1, true), message)
        assert(message:find("probe:3: in upvalue 'recurse'", 1, true), message)
        local _, occurrences = message:gsub("probe:4:", "")
        assert(occurrences == 16, message)
        assert(message:find("skipping 83 levels", 1, true), message)
        assert(message:find("in function <probe:2>", 1, true), message)
        assert(message:find("[C]: in global 'xpcall'", 1, true), message)
        assert(message:find("probe:6: in main chunk", 1, true), message)
        assert(message:sub(-9) == "[C]: in ?", message)
        local function inspect()
            local all = debug.traceback("handler", 0)
            assert(all:find("traceback") and all:find("recurse"))
            return "caught"
        end
        local _, result = xpcall(recurse, inspect, 3)
        assert(result == "caught", result)
    "#;
    Lua::new().run_script_named(source, &[], b"=probe")?;
    let proto = crate::codegen::compile_chunk(source, b"=probe")?;
    Lua::new().run_bytecode(&crate::chunk::dump(&proto, false)?)?;
    Ok(())
}

#[test]
fn overflow_trace_keeps_live_callers_below_the_heap_segment() -> Result<()> {
    let source = br#"local function recurse() recurse() end
local function enter()
    recurse()
end
local ok, trace = xpcall(enter, debug.traceback)
assert(not ok and trace:find("stack overflow"), trace)
local calls = 0
for line in trace:gmatch("overflow:(%d+):") do
    if line == "3" then break end
    assert(line == "1", trace)
    calls = calls + 1
end
assert(calls > 15 and trace:find("overflow:3:", 1, true), trace)
"#;
    let mut vm = Lua::new();
    vm.enable_test_api()?;
    vm.run_script_named(source, &[], b"=overflow")?;
    let proto = crate::codegen::compile_chunk(source, b"=overflow")?;
    vm.run_bytecode(&crate::chunk::dump(&proto, false)?)?;
    assert_eq!(vm.debug_state.failed_at, None);
    Ok(())
}
