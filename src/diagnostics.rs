//! Resolve lexical names only when a Lua operation fails or calls a function.
use super::{Env, Expr, Lua, NATIVE_LIMIT, Rc, Value};
use crate::stdlib::type_name;

// A method expression names the method being invoked, but the value
// it returns has no lexical name in an immediately chained call.
pub(super) fn call_symbol<'a>(env: &Env, call: &'a Expr) -> Option<(&'a [u8], &'static str)> {
    let Expr::Call(target, _, _) = call else {
        return symbol(env, call);
    };
    let mut target = target.as_ref();
    while let Expr::Paren(inner) = target {
        target = inner.as_ref();
    }
    if matches!(target, Expr::Method(..)) {
        return None;
    }
    symbol(env, target)
}

fn symbol<'a>(env: &Env, expr: &'a Expr) -> Option<(&'a [u8], &'static str)> {
    match expr {
        Expr::Bytes(text) => Some((text.as_slice(), "constant")),
        Expr::Var(name) => {
            let kind = if !env.locals.contains_key(name.as_str()) {
                "global"
            } else if env
                .captured
                .as_ref()
                .and_then(|f| f.locals.get(name.as_str()))
                .is_some_and(|slot| Rc::ptr_eq(slot, &env.locals[name.as_str()]))
            {
                "upvalue"
            } else {
                "local"
            };
            Some((name.as_bytes(), kind))
        }
        Expr::Index(base, key) => {
            let mut base = base.as_ref();
            while let Expr::Paren(inner) = base {
                base = inner.as_ref();
            }
            let kind = if matches!(base, Expr::Var(name) if name == "_ENV") {
                "global"
            } else {
                "field"
            };
            match key.as_ref() {
                Expr::Bytes(key) => Some((key.as_slice(), kind)),
                // GETVARG reads a register key. Unlike GETI, even a
                // small integer key has no embedded field name.
                Expr::Int(_) if matches!(base, Expr::Var(name) if env.hidden_argument(name)) => {
                    Some((b"?", kind))
                }
                Expr::Int(i) if u8::try_from(*i).is_ok() => Some((b"integer index", "field")),
                _ => Some((b"?", kind)),
            }
        }
        Expr::Method(_, name, _, _) => {
            // Lua lowers long keys through GETTABLE. Only SELF identifies
            // a method for argument numbers and debug tracebacks.
            let kind = if name.len() <= crate::chunk::MAX_SHORT_STRING {
                "method"
            } else {
                "field"
            };
            Some((name.as_bytes(), kind))
        }
        Expr::Paren(inner) => symbol(env, inner),
        _ => None,
    }
}

// SELF encodes the method name in one byte. If it cannot fit, Lua
// loads the key separately and reports the resulting call as a field.
// Resolve the slot only during inspection or failure. Preserve this
// function's own parameter and upvalue scopes when lowering its body.
pub(super) fn uses_field(caller: Option<&super::Closure>, name: &[u8]) -> bool {
    if name.len() > crate::chunk::MAX_SHORT_STRING {
        return true;
    }
    let Some(frame) = caller.and_then(|closure| closure.compile_frame().ok()) else {
        return false;
    };
    frame
        .proto
        .constants
        .iter()
        .position(|c| matches!(c,crate::chunk::Constant::Bytes(key) if key.as_slice()==name))
        .is_some_and(|index| !crate::codegen::can_emit_self(index, name.len()))
}

// Hidden __call receivers keep their own ordinals. In a method call
// the first argument after those receivers is self, represented by 0.
fn argument_position(index: usize, extra: usize, method: bool) -> Option<usize> {
    if index <= extra {
        None
    } else if method {
        Some(index - extra - 1)
    } else {
        Some(index - extra)
    }
}

fn next_redirect(count: u8) -> Option<u8> {
    if count >= 15 { None } else { Some(count + 1) }
}

// At the limit Lua raises a new error before entering guest code. Its
// handler runs one level deeper, in the emergency reserve. Exhausting
// that reserve bypasses all further attempts (Lua 5.5 luaE_checkcstack).
fn next_handler_depth(depth: usize) -> Option<(usize, bool)> {
    if depth >= NATIVE_LIMIT / 10 * 11 - 1 {
        None
    } else if depth + 1 == NATIVE_LIMIT {
        Some((depth + 2, true))
    } else {
        Some((depth + 1, false))
    }
}

impl Lua {
    // Lua passes the original object (even nil) into the message handler.
    // Only the final error returned from protection substitutes a missing value.
    pub(super) fn protected_error(value: Value) -> Value {
        if value == Value::Nil {
            super::bytes("<no error object>")
        } else {
            value
        }
    }

    // The VM creates a diagnostic only when there is no existing
    // thrown object. Keep an allocator failure as its own error value.
    pub(super) fn generated_diagnostic(&mut self, message: &str) -> Value {
        self.diagnostic_value(super::bytes(message))
    }

    pub(super) fn diagnostic_value(&mut self, value: Value) -> Value {
        #[cfg(all(feature = "c-host", target_os = "linux"))]
        if let Err(reason) = self.host_string_result(&value) {
            return self
                .pending_error
                .take()
                .unwrap_or_else(|| super::bytes(&reason));
        }
        value
    }

    pub(super) fn take_protected_error(&mut self, message: &str) -> Value {
        match self.pending_error.take() {
            Some(Value::Nil) => self.generated_diagnostic("<no error object>"),
            Some(value) => value,
            None => self.generated_diagnostic(message),
        }
    }

    pub(super) fn apply_handler(&mut self, handler: Value, message: &str) -> Value {
        self.retry_handler(handler, None, message)
    }

    // Keep the original protected frame's cell across nested attempts.
    // A debugger can replace its contents while a handler is running.
    pub(super) fn retry_handler(
        &mut self,
        handler: Value,
        slot: Option<super::Slot>,
        message: &str,
    ) -> Value {
        let previous = self.threads.overflow_handler;
        // Explicit error objects can have the same text as a VM overflow.
        if self.pending_error.is_none() && message == super::coroutine::STACK_OVERFLOW {
            self.threads.overflow_handler = Some(self.threads.current);
        }
        let mut error = self
            .pending_error
            .take()
            .unwrap_or_else(|| self.generated_diagnostic(message));
        #[cfg(feature = "c-host")]
        if self.host_allocation_error(&error) {
            self.threads.overflow_handler = previous;
            return error;
        }
        if let Some(heap) = &mut self.test_heap
            && matches!(&error, Value::Bytes(s) if s.as_slice() == b"not enough memory")
        {
            heap.handler_outcome = None;
            self.threads.overflow_handler = previous;
            return error;
        }
        let initial = self.native_depth;
        let mut exhausted = true;
        let mut result = super::bytes("error in error handling");
        let mark = self.roots.mark();
        let base = self.debug_state.stack.len();
        self.restore_handler_frames();
        // A suspended protected call already has its original frames live.
        // It still needs somewhere to collect failures during retries.
        let temporary = self.debug_state.failed.is_none();
        if temporary {
            self.debug_state.failed = Some(Vec::new());
        }
        self.roots.value(&handler);
        if let Some(cell) = &slot {
            self.roots.slot(cell);
        }
        let mut current = initial;
        while let Some((depth, overflow)) = next_handler_depth(current) {
            current = depth;
            self.native_depth = depth;
            if overflow {
                let mut text = self.debug_state.overflow_site.take().unwrap_or_default();
                text.extend_from_slice(b"C stack overflow");
                error = Value::bytes(text);
            } else if depth == NATIVE_LIMIT - 1 {
                self.debug_state.overflow_site = None;
            }
            let before = self.debug_state.stack.len();
            let retry = self.debug_state.retry_depth.replace(depth);
            let target = match &slot {
                Some(cell) => cell.borrow().clone(),
                None => handler.clone(),
            };
            let attempt = self.invoke_scoped(target, vec![error], None, true);
            self.debug_state.retry_depth = retry;
            match attempt {
                Ok(results) => {
                    exhausted = false;
                    result = Self::protected_error(super::at(&results, 0));
                    break;
                }
                Err(msg) => {
                    // Root the live cells, not the original argument. The
                    // handler may have overwritten its parameter before failing.
                    if self.debug_state.stack.len() > before
                        && let Some(frame) = self.debug_state.locals.last_mut()
                    {
                        frame.materialize();
                        frame.root_for_hook(&mut self.roots);
                    }
                    // The handler stays live. Restore children above it
                    // before the next attempt observes the stack.
                    self.restore_handler_frames();
                    error = self
                        .pending_error
                        .take()
                        .unwrap_or_else(|| super::bytes(&msg))
                }
            }
        }
        #[cfg(feature = "c-host")]
        {
            self.handler_exhausted = exhausted;
        }
        if let Some(heap) = &mut self.test_heap {
            heap.handler_outcome = Some(exhausted);
        }
        while self.debug_state.stack.len() > base {
            self.debug_state.pop();
        }
        if temporary {
            self.debug_state.failed = None;
        }
        self.roots.restore(mark);
        self.roots.value(&result);
        self.native_depth = initial;
        self.threads.overflow_handler = previous;
        result
    }

    pub(super) fn context(&mut self, message: String, env: &Env, expr: &Expr) -> String {
        self.context_at(message, env, expr, None)
    }

    #[cold]
    pub(super) fn context_at(
        &mut self,
        message: String,
        env: &Env,
        expr: &Expr,
        line: Option<u32>,
    ) -> String {
        if self.test_heap.is_some() && message == "not enough memory" {
            return message;
        }
        let label = symbol(env, expr).map(|(name, kind)| {
            let kind = if kind == "method" && uses_field(env.captured.as_deref(), name) {
                "field"
            } else {
                kind
            };
            (name, kind)
        });
        if self.unrecoverable()
            && let Some(line) = line.or_else(|| super::debug::current_statement_line(env))
        {
            self.debug_state.source_line(line);
        }
        let prefix = super::debug::statement_location(env, line).or_else(|| self.error_location(0));
        if self.native_depth == NATIVE_LIMIT - 1 && self.debug_state.overflow_site.is_none() {
            self.debug_state.overflow_site = prefix.clone();
        }
        self.operand_error(prefix, message, label)
    }

    // A lexical label is a Lua byte string read as a C string. Keep the
    // original bytes in the protected error even if Rust cannot render them.
    #[cold]
    pub(super) fn operand_error(
        &mut self,
        prefix: Option<Vec<u8>>,
        message: String,
        label: Option<(&[u8], &'static str)>,
    ) -> String {
        let mut raw = prefix.unwrap_or_default();
        let original = self.debug_state.operand_bytes(&message);
        let body = original.as_deref().unwrap_or(message.as_bytes());
        let conversion = message == "number has no integer representation";
        if let Some((name, kind)) = label
            && (conversion || message.ends_with(" value"))
        {
            let (start, end) = if conversion {
                body.split_at("number".len())
            } else {
                (body, &b""[..])
            };
            raw.extend_from_slice(start);
            raw.extend_from_slice(b" (");
            raw.extend_from_slice(kind.as_bytes());
            raw.extend_from_slice(b" '");
            raw.extend_from_slice(crate::stdlib::option_name(name));
            raw.extend_from_slice(b"')");
            raw.extend_from_slice(end);
        } else if raw.is_empty() && original.is_none() {
            return message;
        } else {
            raw.extend_from_slice(body);
        }
        self.diagnostic_bytes(raw)
    }

    #[cold]
    pub(super) fn for_error(
        &mut self,
        prefix: Option<Vec<u8>>,
        err: crate::ops::ForError,
    ) -> String {
        let mut raw = prefix.unwrap_or_default();
        use crate::ops::ForError;
        let operand = match err {
            ForError::Initial(value) => Some(("initial value", value)),
            ForError::Limit(value) => Some(("limit", value)),
            ForError::Step(value) => Some(("step", value)),
            ForError::ZeroStep => {
                raw.extend_from_slice(b"'for' step is zero");
                None
            }
            ForError::InvalidLimit => {
                raw.extend_from_slice(b"invalid numeric limit");
                None
            }
            ForError::InvalidLoop => {
                raw.extend_from_slice(b"invalid numeric loop");
                None
            }
        };
        if let Some((which, value)) = operand {
            raw.extend_from_slice(format!("bad 'for' {which} (number expected, got ").as_bytes());
            raw.extend_from_slice(&self.type_bytes(&value));
            raw.push(b')');
        }
        self.diagnostic_bytes(raw)
    }

    #[cold]
    fn diagnostic_bytes(&mut self, raw: Vec<u8>) -> String {
        match String::from_utf8(raw) {
            Ok(text) => text,
            Err(error) => {
                let bytes = error.into_bytes();
                let text = String::from_utf8_lossy(&bytes).into_owned();
                if self.pending_error.is_none() {
                    self.pending_error = Some(Value::bytes(bytes));
                }
                text
            }
        }
    }

    #[cold]
    pub(super) fn type_bytes(&self, value: &Value) -> Vec<u8> {
        if matches!(value, Value::Table(_) | Value::Userdata(_))
            && let Some(Value::Bytes(name)) = self.metamethod(value, "__name")
        {
            return crate::stdlib::option_name(&name).to_vec();
        }
        type_name(value).as_bytes().to_vec()
    }

    #[cold]
    pub(super) fn typed_message(&self, before: &[u8], value: &Value, after: &[u8]) -> String {
        let mut raw = before.to_vec();
        raw.extend_from_slice(&self.type_bytes(value));
        raw.extend_from_slice(after);
        self.debug_state.argument_text(raw)
    }

    #[cold]
    pub(super) fn bad_argument(
        &self,
        name: &str,
        index: usize,
        expected: &str,
        value: &Value,
    ) -> String {
        self.base_type_error(name, index, expected, Some(value))
    }

    #[cold]
    pub(super) fn caller_location(&self, message: String) -> String {
        match self.error_location(1) {
            Some(prefix) => self.debug_state.located_argument(prefix, message),
            None => message,
        }
    }

    #[cold]
    pub(super) fn argument_error(&self, name: &str, index: usize, detail: &str) -> String {
        self.argument_detail(name, index, detail.as_bytes())
    }

    #[cold]
    pub(super) fn argument_detail(&self, name: &str, index: usize, detail: &[u8]) -> String {
        self.debug_state
            .argument_text(self.argument_parts(name, index, detail).0)
    }

    // Only a name found by searching the loaded modules is pushed onto
    // the Lua stack. A lexical name comes directly from debug metadata.
    #[cold]
    pub(super) fn argument_parts(
        &self,
        name: &str,
        index: usize,
        detail: &[u8],
    ) -> (Vec<u8>, Option<Vec<u8>>) {
        let extra = self
            .debug_state
            .locals
            .last()
            .map_or(0, |frame| usize::from(frame.redirects));
        let position = self.debug_state.stack.len().checked_sub(1);
        let site = position.and_then(|i| self.display_name(&self.debug_state, i, false));
        let (label, method) = match &site {
            Some((label, kind)) => (label.as_ref(), *kind == "method"),
            None if position.is_some() => (b"?".as_slice(), false),
            None => (name.as_bytes(), false),
        };
        let arg = argument_position(index, extra, method);
        let mut message = match arg {
            None => format!("bad extra argument #{index} to '"),
            Some(0) => String::from("calling '"),
            Some(n) => format!("bad argument #{n} to '"),
        }
        .into_bytes();
        message.extend_from_slice(crate::stdlib::option_name(label));
        if arg == Some(0) {
            message.extend_from_slice(b"' on bad self (");
        } else {
            message.extend_from_slice(b"' (");
        }
        message.extend_from_slice(detail);
        message.push(b')');
        let loaded = site.and_then(|(text, kind)| (kind == "function").then(|| text.into_owned()));
        (message, loaded)
    }

    #[cold]
    pub(super) fn operand_message(&self, message: String, value: &Value) -> String {
        if message.ends_with(" value")
            && matches!(
                value,
                Value::Table(_) | Value::Userdata(_) | Value::UpvalueId(_)
            )
            && let Some(prefix) = message.strip_suffix(&format!("{} value", type_name(value)))
        {
            return self.typed_message(prefix.as_bytes(), value, b" value");
        }
        message
    }

    // Test for a missing handler before consuming another redirect.
    // Lua permits exactly fifteen successful __call links. A missing
    // sixteenth handler still reports a type error, not a long chain.
    pub(super) fn call_redirect(&self, value: &Value, redirects: &mut u8) -> Result<Value, String> {
        let next = self
            .metamethod(value, "__call")
            .ok_or_else(|| self.typed_message(b"attempt to call a ", value, b" value"))?;
        *redirects = next_redirect(*redirects).ok_or("'__call' chain too long")?;
        Ok(next)
    }

    // Diagnose non-functions in the original caller before a tail
    // transfer discards the line and symbol. Raw handler lookup never
    // invokes guest code. The dispatcher still roots and passes each
    // receiver when it builds the actual argument sequence.
    #[inline]
    pub(super) fn check_callable(&self, value: &Value) -> Result<(), String> {
        match value {
            Value::Function(_) | Value::Native(_) => Ok(()),
            _ => self.check_call_chain(value).map(drop),
        }
    }

    // Both engines have already published the line of the iterator call.
    pub(super) fn check_iterator(&mut self, value: &Value) -> Result<(), String> {
        self.check_callable(value).map_err(|err| {
            let prefix = self.error_location(0);
            self.operand_error(prefix, err, Some((b"for iterator", "for iterator")))
        })
    }

    // Keep the attempted receiver slots only for a rejected searcher.
    // Raw __call lookup is side-effect free. Let the normal dispatcher
    // produce the diagnostic, including arbitrary bytes in __name.
    #[cfg(all(feature = "c-host", target_os = "linux"))]
    pub(super) fn rejected_searcher(&self, target: &Value) -> Option<super::Values> {
        if !self.unrecoverable() || matches!(target, Value::Function(_) | Value::Native(_)) {
            return None;
        }
        let mut chain = vec![target.clone()];
        let mut redirects = 0;
        while let Some(next) = self.metamethod(chain.last()?, "__call") {
            chain.push(next);
            // The receiver is already on the stack at the chain limit.
            let Some(depth) = next_redirect(redirects) else {
                break;
            };
            if matches!(chain.last()?, Value::Function(_) | Value::Native(_)) {
                return None;
            }
            redirects = depth;
        }
        chain.reverse();
        Some(chain)
    }

    #[inline(never)]
    pub(super) fn check_call_chain(&self, value: &Value) -> Result<Value, String> {
        let mut redirects = 0;
        let mut receiver = self.call_redirect(value, &mut redirects)?;
        while !matches!(receiver, Value::Function(_) | Value::Native(_)) {
            receiver = self.call_redirect(&receiver, &mut redirects)?;
        }
        Ok(receiver)
    }
}

#[cfg(test)]
#[test]
fn nested_overflow_is_scoped_to_the_active_error_handler() -> super::Result<()> {
    Lua::new().run(
        br#"
        local function recurse() return 1 + recurse() end
        local ok, result = xpcall(recurse, function(err)
            local success, nested = pcall(recurse)
            return not success and nested
        end)
        assert(not ok and result == "error in error handling")
        local again, msg = pcall(recurse)
        assert(not again and msg:find("stack overflow"))
        local _, explicit = xpcall(function() error(msg, 0) end, function()
            return select(2, pcall(recurse))
        end)
        assert(explicit == msg)
    "#,
    )?;
    Ok(())
}

#[cfg(test)]
#[test]
fn recursive_message_handlers_have_one_overflow_and_a_bounded_reserve() -> super::Result<()> {
    let source = br#"
        local function run(expected)
            local first = {}
            local function raise() error(first,0) end
            local function attempt(stop)
                local n,overflow = 0,nil
                local function handler(e)
                    n = n+1
                    if n==1 then
                        assert(e==first)
                    elseif e=="C stack overflow" then
                        overflow=n
                    else
                        assert(e.previous==n-1)
                    end
                    if stop==n then return e,"discard" end
                    error({previous=n},0)
                end
                local ok,result=xpcall(raise,handler)
                assert(not ok)
                if stop==5 then
                    assert(n==5 and result.previous==4 and overflow==nil)
                else
                    assert(overflow==expected, tostring(overflow))
                    if stop then
                        assert(result=="C stack overflow" and n==expected)
                    else
                        assert(result=="error in error handling" and n==expected+18)
                    end
                end
            end
            attempt(5)
            attempt(expected)
            attempt(nil)
            attempt(expected)
        end
        run(197)
        coroutine.wrap(run)(196)
        assert(pcall(run,196))
    "#;
    Lua::new().run(source)?;
    let p = crate::codegen::compile_chunk(source, b"=message-handler")?;
    crate::validate::validate(&p)?;
    Lua::new().run_bytecode(&crate::chunk::dump(&p, false)?)?;
    Ok(())
}

#[cfg(test)]
#[test]
fn recursive_handlers_retain_live_slots_until_recovery() -> super::Result<()> {
    let source = br#"
        local function run(clear)
            local weak=setmetatable({},{__mode="v"})
            local count=0
            local function handler(v)
                count=count+1
                weak[count]=v
                if clear then v=nil end
                collectgarbage()
                if count<8 then error({count+1},0) end
                for i=1,7 do
                    if clear then
                        assert(weak[i]==nil)
                    else
                        assert(weak[i][1]==i)
                    end
                end
                return {handled=true}
            end
            local ok,result=xpcall(function()error({1},0)end,handler)
            assert(not ok and result.handled and count==8)
            collectgarbage()
            assert(next(weak)==nil)
        end
        run(false)
        run(true)
        coroutine.wrap(run)(false)
        coroutine.wrap(run)(true)
    "#;
    Lua::new().run(source)?;
    let p = crate::codegen::compile_chunk(source, b"=handler-roots")?;
    crate::validate::validate(&p)?;
    Lua::new().run_bytecode(&crate::chunk::dump(&p, false)?)?;
    Ok(())
}

#[cfg(test)]
#[test]
fn native_overflow_uses_the_innermost_throwing_location() -> super::Result<()> {
    let source = br#"local function run(kind)
    local n=0
    local function helper() local a; return a+1 end
    local function h(e)
        n=n+1
        if tostring(e):find("C stack overflow",1,true) then return e end
        if kind==1 then error("e",0) end
        if kind==2 then local a;return a+1 end
        if kind==3 then assert(false) end
        if kind==4 then string.byte({}) end
        if kind==5 then local x=helper();return x end
        if kind==6 then pcall(error,"e");local a;return a+1 end
        if kind==7 then local a;return a() end
    end
    local ok,r=xpcall(function()error("body")end,h)
    local line=({[2]=8,[5]=3,[6]=12,[7]=13})[kind]
    local expected=(line and ("origin:"..line..": ") or "").."C stack overflow"
    assert(not ok and r==expected, kind.." "..r)
end
for i=1,7 do run(i);coroutine.wrap(run)(i) end
"#;
    Lua::new().run_script_named(source, &[], b"=origin")?;
    let p = crate::codegen::compile_chunk(source, b"=origin")?;
    crate::validate::validate(&p)?;
    Lua::new().run_bytecode(&crate::chunk::dump(&p, false)?)?;
    Ok(())
}

#[cfg(test)]
#[test]
fn callable_preflight_keeps_redirect_order_and_error_precedence() -> super::Result<()> {
    Lua::new().run(
        br#"
        local function f(a, b, n)
            assert(a.tag == 1 and b.tag == 2)
            return n + 1
        end
        local a = setmetatable({tag = 1}, { __call = f })
        local b = setmetatable({tag = 2}, { __call = a })
        assert(b(9) == 10)
        local bad = setmetatable({}, { __call = {} })
        local ok, message = pcall(function() bad(1) end)
        assert(not ok and message:find("attempt to call a table value", 1, true))
        "#,
    )?;
    Ok(())
}
