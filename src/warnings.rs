//! Control messages apply only to single-part warnings.
use super::{Lua, Result, Value, Values, render};
type Handler = Box<dyn FnMut(&[u8])>;

#[derive(Default)]
pub(super) struct Warnings {
    enabled: bool,
    store: bool,
    handler: Option<Handler>,
    #[cfg(feature = "c-host")]
    pub(super) parts: Option<fn(&[u8], bool)>,
}

impl Lua {
    /// Install a sink for complete warning messages, without a prefix or newline.
    pub fn set_warning_handler(&mut self, sink: impl FnMut(&[u8]) + 'static) {
        self.warnings.handler = Some(Box::new(sink));
    }

    pub fn enable_warnings(&mut self, enabled: bool) {
        self.warnings.enabled = enabled;
    }

    pub(super) fn warn_finalizer(&mut self, error: &str) {
        #[cfg(feature = "c-host")]
        if let Some(sink) = self.warnings.parts {
            let detail = match &self.pending_error {
                Some(Value::Bytes(text)) => text.as_slice(),
                Some(_) => b"error object is not a string",
                None => error.as_bytes(),
            };
            sink(b"error in ", true);
            sink(b"__gc", true);
            sink(b" (", true);
            sink(detail.split(|&b| b == 0).next().unwrap_or_default(), true);
            sink(b")", false);
            return;
        }
        if self.warnings.store || (self.warnings.enabled && self.warnings.handler.is_some()) {
            let detail = match &self.pending_error {
                Some(Value::Bytes(text)) => text.as_slice(),
                Some(Value::Nil) => b"<no error object>",
                Some(_) => b"error object is not a string",
                None => error.as_bytes(),
            };
            let mut message = b"error in __gc (".to_vec();
            message.extend_from_slice(detail.split(|&b| b == 0).next().unwrap_or_default());
            message.push(b')');
            self.emit_warning(message);
        }
    }

    fn emit_warning(&mut self, message: Vec<u8>) {
        if self.warnings.store {
            self.set(
                0,
                super::Key::bytes(b"_WARN".to_vec()),
                Value::bytes(message),
            );
        } else if self.warnings.enabled
            && let Some(handler) = &mut self.warnings.handler
        {
            handler(&message)
        }
    }

    pub(super) fn warn(&mut self, args: &[Value]) -> Result<Values> {
        if args.is_empty() {
            return Err("bad argument #1 to 'warn' (string expected, got no value)".into());
        }
        #[cfg(feature = "c-host")]
        if let Some(sink) = self.warnings.parts {
            // Validate all arguments before emitting even the first part.
            for (i, v) in args.iter().enumerate() {
                if !matches!(v, Value::Bytes(_) | Value::Int(_) | Value::Float(_)) {
                    return Err(self.bad_argument("warn", i + 1, "string", v));
                }
            }
            for (i, v) in args.iter().enumerate() {
                let more = i + 1 < args.len();
                if let Value::Bytes(s) = v {
                    sink(s.split(|&b| b == 0).next().unwrap_or_default(), more);
                } else {
                    sink(&render(v), more);
                }
            }
            return Ok(vec![]);
        }
        let mut message = Vec::new();
        for (i, v) in args.iter().enumerate() {
            if !matches!(v, Value::Bytes(_) | Value::Int(_) | Value::Float(_)) {
                return Err(self.bad_argument("warn", i + 1, "string", v));
            }
            if args.len() == 1
                || self.warnings.store
                || (self.warnings.enabled && self.warnings.handler.is_some())
            {
                if let Value::Bytes(bytes) = v {
                    message.extend_from_slice(bytes.split(|b| *b == 0).next().unwrap_or_default());
                } else {
                    message.extend(render(v));
                }
            }
        }
        if args.len() == 1 && message.first() == Some(&b'@') {
            match message.as_slice() {
                b"@on" => self.enable_warnings(true),
                b"@off" => self.enable_warnings(false),
                b"@store" if self.test_heap.is_some() => self.warnings.store = true,
                b"@normal" | b"@allow" if self.test_heap.is_some() => self.warnings.store = false,
                _ => {}
            }
        } else {
            self.emit_warning(message);
        }
        Ok(vec![])
    }
}
