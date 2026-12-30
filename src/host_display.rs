//! Display identity with the same C formatter used by luaL_tolstring.
//! Only the client's printable representation comes back to the VM.
use super::*;

impl Lua {
    pub(super) fn host_cfunction(&self, value: &Value) -> Result<i64> {
        if let Native(name) = value {
            let index = self
                .peer
                .as_ref()
                .ok_or("no host")?
                .natives
                .binary_search(name)
                .map_err(|_| "unknown builtin")?;
            return Ok(-(index as i64 + 1));
        }
        if let Function(id) = value
            && let Some(Callback::Peer(handle)) = self.callbacks.get(id)
        {
            return Ok(*handle);
        }
        Ok(0)
    }

    #[cfg(target_os = "linux")]
    pub(in crate::vm) fn host_pointer(&mut self, value: &Value) -> Result<Option<Vec<u8>>> {
        self.host_address(value, true)
    }

    #[cfg(target_os = "linux")]
    fn host_address(&mut self, value: &Value, raw: bool) -> Result<Option<Vec<u8>>> {
        use super::super::gc::Object;
        if !CHANNEL.with(|ch| ch.get().is_some()) {
            return Ok(None);
        }
        let mut tag = kind(value) as u8;
        let peer = self.peer.as_mut().ok_or("no host")?;
        let wire = match value {
            Table(id) => peer.identity(Object::Table(*id))?,
            Function(id) => {
                if let Some(Callback::Peer(handle)) = self.callbacks.get(id)
                    && self.callback_slots.get(id).is_some_and(Vec::is_empty)
                {
                    tag = 9;
                    *handle
                } else {
                    peer.identity(Object::Function(*id))?
                }
            }
            Native(_) => {
                tag = 9;
                self.host_cfunction(value)?
            }
            Thread(id) => {
                peer.thread_handles.insert(*id);
                *id as i64
            }
            Userdata(id) => peer
                .objects
                .get(id)
                .map_or(0, |obj| obj.0.wire(Kind::Userdata)),
            UpvalueId(id) => *id as i64,
            Bytes(text) => self.host_string_handle(text)?,
            _ if raw => return Ok(Some(b"(null)".to_vec())),
            _ => return Ok(Some(host_text(value))),
        };
        self.host_suffix(wire, tag, raw).map(Some)
    }

    #[cfg(target_os = "linux")]
    pub(super) fn host_suffix(&mut self, wire: i64, tag: u8, raw: bool) -> Result<Vec<u8>> {
        send(Reply::Display, wire, &[tag])?;
        let (op, id, null, suffix) = receive().map_err(|e| e.to_string())?;
        if op != "pointertext" || id != wire {
            return Err("invalid pointer display reply".into());
        }
        if suffix.is_empty() {
            return self.host_quota_error().map(|_| vec![]);
        }
        // Lua spells a null %p as "(null)" in string.format but
        // tostring uses the platform representation from snprintf.
        if raw && null != 0 {
            return Ok(b"(null)".to_vec());
        }
        Ok(suffix)
    }

    #[cfg(target_os = "linux")]
    pub(in crate::vm) fn host_display(&mut self, value: &Value) -> Result<Option<Vec<u8>>> {
        let Some(suffix) = self.host_address(value, false)? else {
            return Ok(None);
        };
        if matches!(value, Nil | Bool(_) | Int(_) | Float(_)) {
            return Ok(Some(suffix));
        }
        let mut bytes = match self.metamethod(value, "__name") {
            Some(Bytes(name)) => name.split(|&b| b == 0).next().unwrap_or_default().to_vec(),
            _ => crate::stdlib::type_name(value).as_bytes().to_vec(),
        };
        bytes.extend_from_slice(b": ");
        bytes.extend_from_slice(&suffix);
        Ok(Some(bytes))
    }
}
