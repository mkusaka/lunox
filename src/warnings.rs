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

    pub(super) fn warn(&mut self, args: &[Value]) -> Result<Values> {
        if args.is_empty() {
            return Err("bad argument #1 to 'warn' (string expected, got no value)".into());
        }
        let mut message = Vec::new();
        for (i, v) in args.iter().enumerate() {
            if !matches!(v, Value::Bytes(_) | Value::Int(_) | Value::Float(_)) {
                return Err(format!(
                    "bad argument #{} to 'warn' (string expected)",
                    i + 1
                ));
            }
            let part = render(v);
            message.extend_from_slice(part.split(|b| *b == 0).next().unwrap_or_default());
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
