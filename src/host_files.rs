//! Linux cookie streams share the VM's bounded, in-memory file storage.
//! Only files supplied by C admit synchronous nested API calls. VM-owned
//! cookies run under a FILE lock and use the restricted storage path.
use super::super::reader::FileCall;
use super::*;

const FILE_BLOCK: usize = 1024;

// Only the first growth relocates inline bytes. A virtual reader can
// keep its prefix on the VM side and send a zero-length reservation.
fn promotion_request(used: usize, prior: usize, capacity: usize) -> Option<(i64, usize)> {
    if used < FILE_BLOCK
        || used > capacity
        || used as u64 > i64::MAX as u64
        || (prior != 0 && prior != used)
    {
        None
    } else {
        let inline = if used == FILE_BLOCK { prior } else { 0 };
        Some((used as i64, inline))
    }
}

// Negative file handles distinguish caller-owned streams. Thread zero
// is the main stack. A thread must fit the signed LP64 wire word.
fn read_binding(raw: i64, thread: usize) -> Option<(i64, i64)> {
    if raw <= 0 || thread as u64 > i64::MAX as u64 {
        None
    } else {
        Some((-raw, thread as i64))
    }
}

// Exclude missing, empty and preallocated memory-error sentinels.
// A negative handle refers to an external string.
fn write_binding(wire: i64, len: usize) -> Option<(i64, i64)> {
    if wire == i64::MIN
        || matches!(wire, 0 | 1)
        || len <= FILE_BLOCK
        || len as u64 > i64::MAX as u64
    {
        None
    } else {
        Some((wire, len as i64))
    }
}

// Zero identifies the end of the line. Each argument carries a length
// and a flag indicating whether a tab should precede it.
fn print_binding(wire: i64, len: usize, tab: bool) -> Option<(i64, i64)> {
    if wire == 0 || len as u64 > i64::MAX as u64 {
        None
    } else {
        Some((len as i64, if tab { 1 } else { 0 }))
    }
}

fn block_fits(used: usize, capacity: usize) -> bool {
    used <= capacity && FILE_BLOCK <= capacity - used
}

impl Lua {
    pub(in crate::vm) fn external_file_open(raw: i64) -> Result<bool> {
        send(Reply::FileState, raw, &[])?;
        let (op, state, _, data) = receive().map_err(|e| e.to_string())?;
        if op != "foreign" || !data.is_empty() {
            return Err("invalid stream state".into());
        }
        match state {
            0 => Ok(false),
            1 => Ok(true),
            _ => Err("recursive file stream".into()),
        }
    }

    pub(in crate::vm) fn close_c_file(&mut self, raw: i64, args: &[Value]) -> Result<Values> {
        let mut stack = ApiStack::new(&[], vec![])?;
        stack.registry = Table(self.registry);
        stack.values = args.to_vec();
        send(
            Reply::CloseFile,
            raw,
            &(self.threads.current as i64).to_le_bytes(),
        )?;
        self.host_session(&mut stack)
    }

    // A foreign stream can be backed by fopencookie. Enter the normal
    // API loop until libc has returned the pending file response. Each
    // write request fits in the client's receive buffer: the entire
    // payload must be drained before a callback reads another reply.
    fn file_exchange(
        &mut self,
        stack: &mut ApiStack,
        request: Reply,
        header: i64,
        payload: &[u8],
    ) -> Result<(i64, i64, Vec<u8>)> {
        if matches!(request, Reply::BufferedInput | Reply::WriteString) && payload.len() != 16 {
            return Err("invalid file binding".into());
        }
        if matches!(request, Reply::WriteFile) && payload.len() > FILE_BLOCK {
            return Err("oversized file block".into());
        }
        let mut response = FileReply {
            marker: matches!(request, Reply::BufferedInput),
            name: if matches!(request, Reply::Input | Reply::BufferedInput) {
                "stdin"
            } else {
                "temporary"
            },
            received: None,
        };
        send(request, header, payload)?;
        self.host_run(stack, vec![], Some(&mut response))?;
        response
            .received
            .ok_or_else(|| "missing file response".into())
    }

    // luaB_print writes to the current process stdout, independently of
    // io.output. Leave the converted value on the active callback stack
    // until both fwrite calls have completed.
    pub(in crate::vm) fn host_print(
        &mut self,
        args: &[Value],
        slots: &mut super::super::meta::NativeCallbackSlots,
    ) -> Result<bool> {
        if !CHANNEL.with(|ch| ch.get().is_some()) {
            return Ok(false);
        }
        self.flush_print_output()?;
        let mut stack = ApiStack::new(&[], args.to_vec())?;
        stack.registry = Table(self.registry);
        for i in 0..args.len() {
            let Bytes(text) = slots.convert(self, stack.values[i].clone(), &mut stack.values)?
            else {
                return Err("invalid print value".into());
            };
            let wire = self.host_string_handle(&text)?;
            let (len, tab) =
                print_binding(wire, text.len(), i != 0).ok_or("invalid print binding")?;
            stack.values.push(Bytes(text));
            let mut payload = [0; 16];
            payload[..8].copy_from_slice(&len.to_le_bytes());
            payload[8..].copy_from_slice(&tab.to_le_bytes());
            self.print_exchange(&mut stack, wire, &payload)?;
            if stack.values.len() != args.len() + 1 {
                return Err("unbalanced print callback".into());
            }
            stack.values.pop();
        }
        self.print_exchange(&mut stack, 0, &[])?;
        Ok(true)
    }

    fn print_exchange(&mut self, stack: &mut ApiStack, wire: i64, payload: &[u8]) -> Result<()> {
        let (result, written, data) = self.file_exchange(stack, Reply::Print, wire, payload)?;
        if result != 0 || written != 0 || !data.is_empty() {
            return Err("invalid print reply".into());
        }
        Ok(())
    }

    pub(in crate::vm) fn caller_input(
        &mut self,
        raw: i64,
        stack: &mut ApiStack,
        request: i64,
        buffered: bool,
    ) -> std::io::Result<Vec<u8>> {
        let (file, thread) = read_binding(raw, self.threads.current)
            .ok_or_else(|| std::io::Error::other("invalid file and thread binding"))?;
        let top = stack.values.len();
        let response = if buffered {
            // The C caller can be resuming a different coroutine in Lua.
            // The buffer and its API stack belong to the running thread.
            let mut payload = [0; 16];
            payload[..8].copy_from_slice(&file.to_le_bytes());
            payload[8..].copy_from_slice(&thread.to_le_bytes());
            self.file_exchange(stack, Reply::BufferedInput, request, &payload)
        } else {
            self.file_exchange(stack, Reply::Input, request, &file.to_le_bytes())
        };
        // A callback may have observed the C buffer's light-userdata
        // placeholder. Drop its slot before adding the result or unwinding.
        if matches!(stack.values.get(top), Some(UpvalueId(_))) {
            stack.values.truncate(top);
        }
        let (error, _, data) = response.map_err(std::io::Error::other)?;
        input_result(request, error, data)
    }

    pub(in crate::vm) fn caller_operation(
        &mut self,
        raw: i64,
        stack: &mut ApiStack,
        op: i64,
        value: i64,
    ) -> Result<i64> {
        let mut payload = [0; 16];
        payload[..8].copy_from_slice(&op.to_le_bytes());
        payload[8..].copy_from_slice(&value.to_le_bytes());
        let (result, _, data) = self.file_exchange(stack, Reply::FileOperation, -raw, &payload)?;
        if result < -4096 || !data.is_empty() {
            return Err("invalid file operation reply".into());
        }
        Ok(result)
    }

    pub(in crate::vm) fn caller_write(
        &mut self,
        raw: i64,
        stack: &mut ApiStack,
        value: &Value,
        bytes: &[u8],
        count: &mut i64,
    ) -> Result<i64> {
        // A single Lua argument must issue one fwrite. For large values
        // borrow the published C string. The argument keeps its owner
        // alive across reentrant calls, including a nested collection.
        let (result, written, data) = if bytes.len() > FILE_BLOCK {
            let Bytes(text) = value else {
                return Err("oversized numeric write".into());
            };
            let wire = self.host_string_handle(text)?;
            let (id, len) = write_binding(wire, bytes.len()).ok_or("invalid write binding")?;
            let mut payload = [0; 16];
            payload[..8].copy_from_slice(&id.to_le_bytes());
            payload[8..].copy_from_slice(&len.to_le_bytes());
            self.file_exchange(stack, Reply::WriteString, -raw, &payload)?
        } else {
            self.file_exchange(stack, Reply::WriteFile, -raw, bytes)?
        };
        if !(-4096..=0).contains(&result) || !data.is_empty() {
            return Err("invalid file write reply".into());
        }
        *count = super::super::reader::write_progress(*count, bytes.len(), written, result == 0)
            .ok_or("invalid file count")?;
        Ok(result)
    }

    pub(in crate::vm) fn temporary_operation(id: i64, op: i64, value: i64) -> Result<i64> {
        let mut payload = [0; 16];
        payload[..8].copy_from_slice(&op.to_le_bytes());
        payload[8..].copy_from_slice(&value.to_le_bytes());
        send(Reply::FileOperation, id, &payload)?;
        Self::temporary_result(0, &mut 0)
    }

    pub(in crate::vm) fn temporary_write(id: i64, data: &[u8], count: &mut i64) -> Result<i64> {
        send(Reply::WriteFile, id, data)?;
        Self::temporary_result(data.len(), count)
    }

    fn temporary_result(requested: usize, count: &mut i64) -> Result<i64> {
        let (op, result, written, data) = receive().map_err(|e| e.to_string())?;
        if op != "temporary" || result < -4096 || !data.is_empty() {
            return Err("invalid temporary file reply".into());
        }
        *count = super::super::reader::write_progress(*count, requested, written, result >= 0)
            .ok_or("invalid file count")?;
        Ok(result)
    }

    fn read_box_status() -> Result<i64> {
        let (op, raw, _, data) = receive().map_err(|e| e.to_string())?;
        if op != "readbox" || !data.is_empty() {
            return Err("invalid read buffer reply".into());
        }
        Ok(raw)
    }

    fn read_box_reply(&mut self) -> Result<i64> {
        match Self::read_box_status()? {
            -2 => Err("resulting string too large".into()),
            // luaL_Buffer raises the interned memory-error message.
            -1 | 0 => self.host_quota_error().map(|_| 0),
            raw => Ok(raw),
        }
    }

    pub(in crate::vm) fn host_read_box(&mut self, count: usize) -> Result<bool> {
        // LUAL_BUFFERSIZE on the supported LP64 ABI.
        if count <= 1024 {
            return Ok(false);
        }
        let count = i64::try_from(count).map_err(|_| "resulting string too large")?;
        send(Reply::BeginRead, count, &[])?;
        if self.read_box_reply()? != 1 {
            return Err("invalid read buffer acknowledgement".into());
        }
        Ok(true)
    }

    pub(in crate::vm) fn host_read_chunk(
        &mut self,
        used: usize,
        capacity: &mut usize,
        prefix: &[u8],
    ) -> Result<()> {
        if block_fits(used, *capacity) {
            return Ok(());
        }
        let (count, inline) =
            promotion_request(used, prefix.len(), *capacity).ok_or("invalid read prefix")?;
        send(Reply::GrowRead, count, &prefix[..inline])?;
        *capacity = usize::try_from(self.read_box_reply()?).map_err(|_| "invalid read capacity")?;
        if !block_fits(used, *capacity) {
            return Err("short read capacity".into());
        }
        Ok(())
    }

    pub(in crate::vm) fn host_publish_read(&mut self, result: Option<&Value>) -> Result<()> {
        let text = match result {
            Some(Bytes(text)) => text.clone(),
            _ => Rc::new(Vec::new()),
        };
        send(Reply::PublishRead, text.len() as i64, &text)?;
        let raw = self.read_box_reply()?;
        self.own_buffer(&text, raw)
    }

    fn own_buffer(&mut self, text: &Rc<Vec<u8>>, raw: i64) -> Result<()> {
        let handle = Handle::new(raw).ok_or("invalid read buffer owner")?;
        self.peer
            .as_mut()
            .ok_or("no host")?
            .external
            .push((handle, Rc::downgrade(text), true));
        Ok(())
    }

    // One reserve followed by one publication, with no guest call
    // between them. The nested scope installs the same userdata and
    // registry metatable used by C luaL_Buffer operations.
    pub(in crate::vm) fn host_fixed_buffer(&mut self, value: &Value, args: &[Value]) -> Result<()> {
        self.host_result_buffer(value, args, None)
    }

    pub(in crate::vm) fn host_result_buffer(
        &mut self,
        value: &Value,
        args: &[Value],
        promoting: Option<Value>,
    ) -> Result<()> {
        self.host_reserved_buffer(value, args, promoting, 0)
    }

    pub(in crate::vm) fn host_reserved_buffer(
        &mut self,
        value: &Value,
        args: &[Value],
        promoting: Option<Value>,
        minimum: usize,
    ) -> Result<()> {
        let Bytes(text) = value else {
            return Err("invalid buffer result".into());
        };
        let size = text.len().max(minimum);
        if size <= FILE_BLOCK || !CHANNEL.with(|ch| ch.get().is_some()) {
            return self.host_buffer_string(value, args, None);
        }
        self.host_boxed_result(size, Some(text), args, promoting, None)
    }

    pub(in crate::vm) fn host_substitution(
        &mut self,
        mut values: Values,
        discarded: Option<usize>,
        args: &[Value],
        promoting: Option<Value>,
    ) -> Result<Values> {
        let Some(value @ Bytes(text)) = values.first() else {
            return Err("missing substitution result".into());
        };
        let unchanged = discarded.is_some();
        let size = discarded.unwrap_or(text.len());
        if size <= FILE_BLOCK || !CHANNEL.with(|ch| ch.get().is_some()) {
            if unchanged {
                values[0].clone_from(&args[0]);
            } else {
                self.host_buffer_string(value, args, None)?;
            }
        } else {
            let text = (!unchanged).then(|| text.clone());
            self.host_boxed_result(size, text.as_ref(), args, promoting, Some(&mut values))?;
        }
        Ok(values)
    }

    // A changed substitution calls lua_closeslot with only the new
    // string above the box. An unchanged substitution returns through
    // a pending close with both results already on its caller's stack.
    fn close_result_box(
        &mut self,
        boxed: Value,
        args: &[Value],
        substitution: Option<&mut [Value]>,
        unchanged: bool,
    ) -> Result<()> {
        let Some(values) = substitution else {
            return self.unwind(vec![boxed], Ok(()));
        };
        if unchanged {
            // lua_pushvalue(L, 1) sees an edit made by a callback.
            values[0].clone_from(&args[0]);
        }
        let Some(frame) = self.debug_state.locals.last() else {
            return self.unwind(vec![boxed], Ok(()));
        };
        let base = frame.bindings.len();
        let first = base + args.len() + 1;
        let visible = if unchanged { values.len() } else { 1 };
        self.debug_state.retain_native(
            args.iter()
                .cloned()
                .chain([boxed.clone()])
                .chain(values[..visible].iter().cloned()),
        );
        let frame = self.debug_state.locals.last().unwrap();
        frame.root_for_hook(&mut self.roots);
        let slots = frame.bindings.clone();
        self.unwind(vec![boxed], Ok(()))?;
        for (value, (_, slot)) in values.iter_mut().zip(&slots[first..]) {
            *value = slot.borrow().clone();
        }
        drop(slots);
        if let Some(frame) = self.debug_state.locals.last_mut() {
            Rc::make_mut(&mut frame.bindings).truncate(base + args.len() + usize::from(unchanged));
        }
        Ok(())
    }

    // A failed pack or substitution retains only the bytes already written. Reserve
    // their box before building the diagnostic so an earlier allocation
    // failure has priority. Never repeat value conversions.
    pub(in crate::vm) fn host_partial_buffer(
        &mut self,
        mut args: Values,
        prefix: &[u8],
        diagnose: impl FnOnce(&mut Self, Values) -> Result<Values>,
    ) -> Result<Values> {
        if prefix.len() <= FILE_BLOCK || !CHANNEL.with(|ch| ch.get().is_some()) {
            return diagnose(self, args);
        }
        args.pop().ok_or("missing inline buffer slot")?;
        let top = args.len();
        let count = i64::try_from(prefix.len()).map_err(|_| "resulting string too large")?;
        let (stack, status) = self.begin_host_buffer(Reply::BeginResult, count, &args)?;
        if status != 1 {
            self.host_buffer_failure(stack.values, top, status == -1, status)?;
            return Err("missing partial buffer".into());
        }
        let Some(boxed @ Userdata(_)) = stack.values.get(top).cloned() else {
            return Err("missing partial buffer".into());
        };
        send(Reply::ScratchResult, count, prefix)?;
        if Self::read_box_status()? != 1 {
            return Err("invalid scratch buffer reply".into());
        }
        self.roots.value(&boxed);
        let outcome = diagnose(self, stack.values);
        if self.host_format_marker(top, &boxed) {
            outcome
        } else {
            self.unwind(vec![boxed], outcome)
        }
    }

    fn host_boxed_result(
        &mut self,
        size: usize,
        text: Option<&Rc<Vec<u8>>>,
        args: &[Value],
        promoting: Option<Value>,
        substitution: Option<&mut [Value]>,
    ) -> Result<()> {
        let count = i64::try_from(size).map_err(|_| "resulting string too large")?;
        // No replacement changed the subject, so every discarded byte
        // is the matching byte of its original prefix. Validate this
        // before reserving a box or entering any nested host operation.
        let scratch = if text.is_none() {
            // The first argument may have been replaced by debug.setlocal.
            // Until lua_pushvalue, the matcher keeps the original subject.
            let Some(Bytes(source)) = substitution.as_deref().and_then(|v| v.first()) else {
                return Err("missing substitution subject".into());
            };
            Some(source.get(..size).ok_or("invalid substitution prefix")?)
        } else {
            None
        };
        let (mut stack, status) = self.begin_host_buffer(Reply::BeginResult, count, args)?;
        let promoted = matches!(status, 1 | -1);
        // Before newbox succeeds the operand follows the arguments.
        // Once the box moves into its slot the operand sits above it.
        // A successful reserve consumes it before final publication.
        if status != 1
            && let Some(operand) = promoting
        {
            let index = args.len() + usize::from(promoted);
            if index > stack.values.len() {
                return Err("missing buffer slot".into());
            }
            stack.values.insert(index, operand);
        }
        let status = if status == 1 {
            let Some(boxed @ Userdata(_)) = stack.values.get(args.len()).cloned() else {
                return Err("missing result box".into());
            };
            if let Some(prefix) = scratch {
                // Detach the active exchange before __close can reenter
                // gsub. The registered userdata owns these mutable bytes.
                send(Reply::ScratchResult, count, prefix)?;
                if Self::read_box_status()? != 1 {
                    return Err("invalid scratch buffer reply".into());
                }
                return self.close_result_box(boxed, args, substitution, true);
            }
            let text = text.ok_or("missing buffer result")?;
            // A formatter can request more scratch space than it writes.
            // Transfer and shrink to the actual text length.
            send(Reply::PublishRead, text.len() as i64, text)?;
            let owner = Self::read_box_status()?;
            if owner > 0 {
                self.own_buffer(text, owner)?;
                // Publication transferred ownership to the string. The
                // registered box is empty but its closer can be replaced.
                return self.close_result_box(boxed, args, substitution, false);
            }
            owner
        } else {
            status
        };
        self.host_buffer_failure(stack.values, args.len(), promoted, status)
    }

    fn begin_host_buffer(
        &mut self,
        request: Reply,
        count: i64,
        args: &[Value],
    ) -> Result<(ApiStack, i64)> {
        let tid = i64::try_from(self.threads.current).map_err(|_| "invalid result thread")?;
        let mut stack = ApiStack::new(&[], args.to_vec())?;
        stack.registry = Table(self.registry);
        let mut reply = FileReply {
            marker: false,
            name: "readbox",
            received: None,
        };
        send(request, count, &tid.to_le_bytes())?;
        self.host_run(&mut stack, vec![], Some(&mut reply))?;
        let status = match reply.received {
            Some((code, 0, data)) if data.is_empty() => code,
            _ => return Err("invalid result buffer reply".into()),
        };
        Ok((stack, status))
    }

    // Keep each registered box rooted across conversions, including a
    // reentrant __tostring. The client validates the innermost handle.
    pub(in crate::vm) fn host_format_reserve(
        &mut self,
        active: &mut Option<(Value, i64)>,
        args: &[Value],
        size: usize,
        operand: Option<Value>,
    ) -> Result<usize> {
        let count = i64::try_from(size).map_err(|_| "format too large")?;
        let (mut slots, status) = if let Some((boxed, id)) = active.as_ref() {
            send(Reply::GrowFormat, count, &id.to_le_bytes())?;
            let status = Self::read_box_status()?;
            if status > count {
                return Ok(status as usize);
            }
            let mut slots = args.to_vec();
            slots.push(boxed.clone());
            *active = None;
            (slots, status)
        } else {
            let (stack, status) = self.begin_host_buffer(Reply::OpenFormat, count, args)?;
            if status > count {
                let Some(boxed @ Userdata(id)) = stack.values.get(args.len()) else {
                    return Err("missing format slot".into());
                };
                let raw = self
                    .peer
                    .as_ref()
                    .and_then(|p| p.objects.get(id))
                    .ok_or("missing format handle")?
                    .0
                    .wire(Kind::Userdata);
                self.roots.value(boxed);
                *active = Some((boxed.clone(), raw));
                return Ok(status as usize);
            }
            (stack.values, status)
        };
        if let Some(text) = operand {
            let index = args.len() + usize::from(status == -1);
            if index > slots.len() {
                return Err("missing format slot".into());
            }
            slots.insert(index, text);
        }
        self.host_buffer_failure(slots, args.len(), status == -1, status)?;
        Err("missing format buffer".into())
    }

    // A replacement callback observed a promoted box. Complete exactly
    // that reservation, even on an unchanged result or a thrown value.
    pub(in crate::vm) fn finish_substitution(
        &mut self,
        (boxed, id): (Value, i64),
        args: &[Value],
        prefix: &[u8],
        outcome: Result<(Values, Option<usize>)>,
    ) -> Result<Values> {
        if let Ok((values, None)) = &outcome {
            let Some(value @ Bytes(text)) = values.first() else {
                return Err("missing substitution result".into());
            };
            send(Reply::EndFormat, id, text)?;
            let status = Self::read_box_status()?;
            if status <= 0 {
                let mut stack = args.to_vec();
                stack.push(boxed);
                self.host_buffer_failure(stack, args.len(), true, status)?;
                return Err("missing substitution string".into());
            }
            self.own_buffer(text, status)?;
            self.roots.value(value);
        } else {
            send(Reply::ScratchFormat, id, prefix)?;
            if Self::read_box_status()? != 1 {
                return Err("invalid substitution cancellation".into());
            }
        }
        match outcome {
            Ok((mut values, discarded)) => {
                self.close_result_box(boxed, args, Some(&mut values), discarded.is_some())?;
                Ok(values)
            }
            Err(message) if self.host_format_marker(args.len(), &boxed) => Err(message),
            Err(message) => self.unwind(vec![boxed], Err(message)),
        }
    }

    pub(in crate::vm) fn host_format_publish(
        &mut self,
        id: i64,
        value: &Value,
        slots: Values,
        top: usize,
    ) -> Result<()> {
        let Bytes(text) = value else {
            return Err("missing formatted text".into());
        };
        send(Reply::EndFormat, id, text)?;
        let status = Self::read_box_status()?;
        if status > 0 {
            self.own_buffer(text, status)?;
            self.roots.value(value);
            let boxed = slots.get(top).ok_or("missing format slot")?.clone();
            return self.unwind(vec![boxed], Ok(()));
        }
        self.host_buffer_failure(slots, top, true, status)
    }

    pub(in crate::vm) fn host_format_cancel(
        &mut self,
        (boxed, id): (Value, i64),
        top: usize,
        outcome: Result<Values>,
    ) -> Result<Values> {
        send(Reply::EndFormat, id, &[])?;
        if Self::read_box_status()? != 1 {
            return Err("invalid format cancellation".into());
        }
        if self.host_format_marker(top, &boxed) {
            outcome
        } else {
            self.unwind(vec![boxed], outcome)
        }
    }

    fn host_buffer_failure(
        &mut self,
        mut slots: Values,
        top: usize,
        promoted: bool,
        status: i64,
    ) -> Result<()> {
        if !matches!(status, -1 | 0) {
            return Err("invalid result buffer status".into());
        }
        // resizebox raises the interned memory error explicitly. A
        // failed object constructor leaves no such intermediate slot.
        let outcome = self.host_quota_error();
        if status == -1
            && let Some(error) = self.pending_error.as_ref()
        {
            slots.push(error.clone());
        }
        if promoted && let Some(boxed @ Userdata(_)) = slots.get(top).cloned() {
            // lua_toclose precedes the first payload allocation. A
            // protected call closes now; an unprotected failed thread
            // keeps the editable slot and its payload until reset.
            if !self.host_error_with_marker(Some(top + 1), || slots)? {
                return self.unwind(vec![boxed], outcome);
            }
        } else {
            self.host_error_frame(|| slots)?;
        }
        outcome
    }

    pub(in super::super) fn host_file_description(&mut self, id: usize) -> Result<Option<Value>> {
        let Some(peer) = self.peer.as_ref() else {
            return Ok(None);
        };
        let Some((handle, _, _)) = peer.objects.get(&id) else {
            return Ok(None);
        };
        let raw = handle.wire(Kind::Userdata);
        if !self.readers.host_streams.contains_key(&id)
            && peer.files.get(&raw) != Some(&id)
            && self.readers.c_files.get(&id) != Some(&raw)
        {
            return Ok(None);
        }
        let suffix = self.host_suffix(raw, 10, false)?;
        let mut text = b"file (".to_vec();
        text.extend_from_slice(&suffix);
        text.push(b')');
        let value = Value::bytes(text);
        self.host_string_result(&value)?;
        Ok(Some(value))
    }

    // An IO opener captures its own FILE pointers. Retrieve the userdata
    // handle, never a pointer or a fresh lookup of the process globals.
    pub(in super::super) fn standard_handle(&self, id: usize) -> Option<i64> {
        let peer = self.peer.as_ref()?;
        Some(peer.objects.get(&id)?.0.wire(Kind::Userdata))
    }

    pub(in super::super) fn flush_print_output(&mut self) -> Result<()> {
        if !self.output.is_empty() {
            send(Reply::Output, 0, &self.take_output())?;
        }
        Ok(())
    }

    pub(in super::super) fn host_file_handle(&self, file: &Value) -> Option<i64> {
        let Userdata(id) = file else {
            return None;
        };
        let peer = self.peer.as_ref()?;
        let raw = peer.objects.get(id)?.0.wire(Kind::Userdata);
        (peer.files.get(&raw) == Some(id)).then_some(raw)
    }

    pub(in super::super) fn close_host_file(raw: i64) -> Result<()> {
        send(Reply::DetachStream, raw, &[])
    }

    pub(super) fn host_file(
        &mut self,
        op: &str,
        raw: i64,
        b: i64,
        data: Vec<u8>,
    ) -> (i64, Vec<u8>) {
        let Some(&id) = self.peer.as_ref().and_then(|p| p.files.get(&raw)) else {
            return (-9, vec![]);
        };
        let file = Userdata(id);
        if self.host_file_handle(&file) != Some(raw)
            || self.readers.file_type(&file) != Some("file")
        {
            return (-9, vec![]);
        }
        let len = data.len();
        let result = match op {
            "vread" if (1..=65536).contains(&b) => {
                self.read_io_inner("reader.read", &[file, Int(b)], FileCall::Cookie)
            }
            "vwrite" if len <= 65536 => self.read_io_inner(
                "reader.write",
                &[file, Value::bytes(data)],
                FileCall::Cookie,
            ),
            "vseek" => {
                let origin = match data.as_slice() {
                    [0] => "set",
                    [1] => "cur",
                    [2] => "end",
                    _ => return (-22, vec![]),
                };
                self.read_io_inner(
                    "reader.seek",
                    &[file, bytes(origin), Int(b)],
                    FileCall::Cookie,
                )
            }
            "vclose" => self.read_io_inner("reader.close", &[file], FileCall::Cookie),
            _ => return (-22, vec![]),
        };
        let Ok(result) = result else {
            return (-5, vec![]);
        };
        let code = match result.as_slice() {
            [Nil, _, Int(errno @ 1..=4095), ..] => -*errno,
            [Bytes(buf)] if op == "vread" => return (buf.len() as i64, buf.as_ref().clone()),
            [Nil] if op == "vread" => 0,
            [Userdata(_)] if op == "vwrite" => len as i64,
            [Int(pos)] if op == "vseek" => *pos,
            [Bool(true)] if op == "vclose" => 0,
            _ => -5,
        };
        (code, vec![])
    }
}
