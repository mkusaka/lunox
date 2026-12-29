//! Control messages apply only to single-part warnings.
use super::{Lua, Result, Value, Values, render};
type Handler = Box<dyn FnMut(&[u8])>;

#[derive(Default)]
pub(super) struct Warnings {
    enabled: bool,
    handler: Option<Handler>,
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
        if self.warnings.enabled
            && let Some(handler) = self.warnings.handler.as_mut()
        {
            let detail = match &self.pending_error {
                Some(Value::Bytes(text)) => text.as_slice(),
                Some(Value::Nil) => b"<no error object>",
                Some(_) => b"error object is not a string",
                None => error.as_bytes(),
            };
            let mut message = b"error in __gc (".to_vec();
            message.extend_from_slice(detail.split(|&b| b == 0).next().unwrap_or_default());
            message.push(b')');
            handler(&message);
        }
    }

    pub(super) fn warn(&mut self, args: &[Value]) -> Result<Values> {
        if args.is_empty() {
            return Err("bad argument #1 to 'warn' (string expected, got no value)".into());
        }
        let mut message = Vec::new();
        for (i, v) in args.iter().enumerate() {
            if !matches!(v, Value::Bytes(_) | Value::Int(_) | Value::Float(_)) {
                return Err(self.bad_argument("warn", i + 1, "string", v));
            }
            if args.len() == 1 || (self.warnings.enabled && self.warnings.handler.is_some()) {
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
                _ => {}
            }
        } else if self.warnings.enabled
            && let Some(handler) = self.warnings.handler.as_mut()
        {
            handler(&message);
        }
        Ok(vec![])
    }
}
