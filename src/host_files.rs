//! Linux cookie streams share the VM's bounded, in-memory file storage.
//! File operations never run the VM dispatch loop or invoke C callbacks.
use super::*;

impl Lua {
    pub(in crate::vm) fn external_file_open(raw: i64) -> Result<bool> {
        send(HostReply::FileIsOpen as i64, raw, &[])?;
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
            HostReply::FileClose as i64,
            raw,
            &(self.threads.current as i64).to_le_bytes(),
        )?;
        self.host_session(&mut stack)
    }

    pub(in crate::vm) fn temporary_operation(id: i64, op: i64, value: i64) -> Result<i64> {
        let mut payload = [0; 16];
        payload[..8].copy_from_slice(&op.to_le_bytes());
        payload[8..].copy_from_slice(&value.to_le_bytes());
        send(HostReply::TemporaryControl as i64, id, &payload)?;
        Self::temporary_result()
    }

    pub(in crate::vm) fn temporary_write(id: i64, data: &[u8]) -> Result<i64> {
        send(HostReply::TemporaryWrite as i64, id, data)?;
        Self::temporary_result()
    }

    fn temporary_result() -> Result<i64> {
        let (op, result, _, data) = receive().map_err(|e| e.to_string())?;
        if op != "temporary" || result < -4095 || !data.is_empty() {
            return Err("invalid temporary file reply".into());
        }
        Ok(result)
    }

    fn read_box_reply(&mut self) -> Result<i64> {
        let (op, raw, _, data) = receive().map_err(|e| e.to_string())?;
        if op != "readbox" || !data.is_empty() {
            return Err("invalid read buffer reply".into());
        }
        match raw {
            -2 => Err("resulting string too large".into()),
            // luaL_Buffer raises the interned memory-error message.
            -1 | 0 => self.host_quota_error().map(|_| 0),
            _ => Ok(raw),
        }
    }

    pub(in crate::vm) fn host_read_box(&mut self, count: usize) -> Result<bool> {
        // LUAL_BUFFERSIZE on the supported LP64 ABI.
        if count <= 1024 {
            return Ok(false);
        }
        let count = i64::try_from(count).map_err(|_| "resulting string too large")?;
        send(HostReply::ReadBegin as i64, count, &[])?;
        if self.read_box_reply()? != 1 {
            return Err("invalid read buffer acknowledgement".into());
        }
        Ok(true)
    }

    pub(in crate::vm) fn host_read_chunk(
        &mut self,
        used: usize,
        capacity: &mut usize,
    ) -> Result<()> {
        if capacity.saturating_sub(used) >= 1024 {
            return Ok(());
        }
        let count = i64::try_from(used).map_err(|_| "resulting string too large")?;
        send(HostReply::ReadGrow as i64, count, &[])?;
        *capacity = usize::try_from(self.read_box_reply()?).map_err(|_| "invalid read capacity")?;
        if capacity.saturating_sub(used) < 1024 {
            return Err("short read capacity".into());
        }
        Ok(())
    }

    pub(in crate::vm) fn host_publish_read(&mut self, result: Option<&Value>) -> Result<()> {
        let text = match result {
            Some(Bytes(text)) => text.clone(),
            _ => Rc::new(Vec::new()),
        };
        send(HostReply::ReadPublish as i64, text.len() as i64, &text)?;
        let handle = Handle::new(self.read_box_reply()?).ok_or("invalid read buffer owner")?;
        self.peer
            .as_mut()
            .ok_or("no host")?
            .external
            .push((handle, Rc::downgrade(&text), true));
        Ok(())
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

    pub(in super::super) fn host_file_handle(&self, file: &Value) -> Option<i64> {
        let Userdata(id) = file else {
            return None;
        };
        let peer = self.peer.as_ref()?;
        let raw = peer.objects.get(id)?.0.wire(Kind::Userdata);
        (peer.files.get(&raw) == Some(id)).then_some(raw)
    }

    pub(in super::super) fn close_host_file(raw: i64) -> Result<()> {
        send(128, raw, &[])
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
                self.read_io_inner("reader.read", &[file, Int(b)], true)
            }
            "vwrite" if len <= 65536 => {
                self.read_io_inner("reader.write", &[file, Value::bytes(data)], true)
            }
            "vseek" => {
                let origin = match data.as_slice() {
                    [0] => "set",
                    [1] => "cur",
                    [2] => "end",
                    _ => return (-22, vec![]),
                };
                self.read_io_inner("reader.seek", &[file, bytes(origin), Int(b)], true)
            }
            "vclose" => self.read_io_inner("reader.close", &[file], true),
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
