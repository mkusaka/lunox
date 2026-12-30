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

    // io_readline and g_read grow independently. Retain a successful
    // first growth even if the allocator refuses the second one.
    #[cfg(target_os = "linux")]
    fn line_stack(&mut self, values: usize, extra: usize) -> Result<bool> {
        self.library_stack(values, extra, 0)
    }

    // A direct C call records its function slot in call_bases. A new
    // coroutine keeps that slot and any leading values in peer_prefix.
    #[cfg(target_os = "linux")]
    pub(in crate::vm) fn host_result_space(&mut self, values: usize, extra: usize) -> Result<bool> {
        self.library_stack(
            values,
            extra,
            self.threads.resumed_prefix(self.threads.current),
        )
    }

    #[cfg(target_os = "linux")]
    pub(in crate::vm) fn host_slice_space(&mut self, args: &[Value], utf8: bool) -> Result<bool> {
        let Some(Bytes(source)) = args.first() else {
            return Ok(true);
        };
        let len = source.len() as i64;
        let Ok([start, end]) = crate::stdlib::slice_positions(args, len, false) else {
            return Ok(true);
        };
        // UTF-8 checks both endpoints before reserving one result per
        // byte, even if decoding later fails or returns fewer values.
        if utf8 && (start < 1 || end > len) {
            return Ok(true);
        }
        let start = start.max(1);
        let end = end.min(len);
        if start > end {
            return Ok(true);
        }
        self.host_result_space(args.len(), (end - start + 1) as usize)
    }

    #[cfg(target_os = "linux")]
    fn library_stack(&mut self, values: usize, extra: usize, fallback: usize) -> Result<bool> {
        let id = self.threads.current;
        let peer = self.peer.as_mut().ok_or("no host")?;
        let prefix = thread_prefix(&peer.call_bases, id);
        let prefix = if prefix == 0 { fallback } else { prefix };
        let sizes = peer.stack_bytes.entry(id).or_insert((720, 0));
        let capacity = (sizes.0 / 16).checked_sub(5).ok_or("invalid stack size")?;
        let Some(target) = frame_target(prefix, values, extra, capacity) else {
            return Ok(false);
        };
        if target == capacity {
            return Ok(true);
        }
        self.grow_host_stack(id, target)
    }

    // Both callers have checked the target against the current capacity.
    // Commit the allocator's actual size even when it refused to grow.
    #[cfg(target_os = "linux")]
    pub(super) fn grow_host_stack(&mut self, id: usize, target: usize) -> Result<bool> {
        let tid = i64::try_from(id).map_err(|_| "invalid stack thread")?;
        send(Reply::LineStack, target as i64, &tid.to_le_bytes())?;
        let (op, actual, _, data) = receive().map_err(|e| e.to_string())?;
        if op != "linestack"
            || !data.is_empty()
            || !(416..=16_000_080).contains(&actual)
            || actual % 16 != 0
        {
            return Err("invalid line stack reply".into());
        }
        let sizes = self
            .peer
            .as_mut()
            .unwrap()
            .stack_bytes
            .entry(id)
            .or_insert((720, 0));
        sizes.0 = actual as usize;
        Ok(sizes.0 >= (target + 5) * 16)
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
        #[cfg(target_os = "linux")]
        if !self.line_stack(1, count)? || (count > 0 && !self.line_stack(count + 1, count + 20)?) {
            return Err(self.caller_location("stack overflow (too many arguments)".into()));
        }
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
