//! io.lines and file:lines have one native entry point. Each invocation
//! consults the current C closure slots, including replacements via the
//! debug API and closures rebuilt with lua_pushcclosure.
use super::*;

pub(super) const NAME: &str = "io.lines iterator";

impl Lua {
    #[cfg(target_os = "linux")]
    pub(in crate::vm) fn host_line_iterator(&mut self, id: usize, slots: usize) -> Result<()> {
        let handle = self.native_id(NAME)?;
        self.host_register_object(super::super::gc::Object::Function(id), [slots as u64, 1])?;
        self.callbacks.insert(id, Callback::Peer(handle));
        Ok(())
    }

    pub(super) fn call_lines(
        &mut self,
        slots: &[super::super::Slot],
        _control: Option<&Value>,
    ) -> Result<Values> {
        let [owner, n, auto, formats @ ..] = slots else {
            return Err("missing line iterator state".into());
        };
        let file = owner.borrow().clone();
        if self.readers.file_type(&file) != Some("file") {
            return Err(self.caller_location("file is already closed".into()));
        }
        // io_readline uses lua_tointeger and an int loop bound. An
        // unconvertible or nonpositive count selects the default line.
        let raw = integer(&n.borrow()).unwrap_or(0) as i32;
        let count = line_fields(raw)
            .ok_or_else(|| self.caller_location("stack overflow (too many arguments)".into()))?;
        // lua_pushvalue on an absent upvalue yields nil. Keep the full
        // callback frame, but validate each format only after earlier reads.
        let mut args = Vec::with_capacity(count + 1);
        args.push(file);
        args.extend(formats.iter().take(count).map(|v| v.borrow().clone()));
        args.resize(count + 1, Nil);
        #[cfg(target_os = "linux")]
        let result = self.read_io_inner(
            "reader.read",
            &args,
            super::super::reader::FileCall::Lines(_control.cloned().unwrap_or(Nil), slots.to_vec()),
        )?;
        #[cfg(not(target_os = "linux"))]
        let result = self.read_io("reader.read", &args)?;
        if result.first() != Some(&Nil) {
            return Ok(result);
        }
        if let Some(message) = result.get(1) {
            return Err(
                self.caller_location(String::from_utf8_lossy(&render(message)).into_owned())
            );
        }
        if truth(&auto.borrow()) {
            // A stdio callback can redirect the iterator during the read.
            let file = owner.borrow().clone();
            self.read_io("reader.close", &[file])?;
        }
        Ok(vec![])
    }
}

// The generator has its control argument and n formats. g_read checks
// room for n results and LUA_MINSTACK before consuming any input.
fn line_fields(raw: i32) -> Option<usize> {
    if raw <= 0 {
        return Some(0);
    }
    let n = raw as usize;
    if n > (MAX - 2 - 20) / 2 {
        None
    } else {
        Some(n)
    }
}
