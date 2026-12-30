//! C-facing pattern iterator. Keep the cursor in the worker and use
//! the userdata handle to share it across closures made by the caller.
use super::*;

pub(super) const NAME: &str = "string.gmatch iterator";

impl Lua {
    #[cfg(target_os = "linux")]
    pub(in crate::vm) fn host_gmatch(
        &mut self,
        source: &Rc<Vec<u8>>,
        pattern: &Rc<Vec<u8>>,
        start: usize,
    ) -> Result<Option<Values>> {
        if !CHANNEL.with(|ch| ch.get().is_some()) {
            return Ok(None);
        }
        // LP64: seven pointers, two ints, and 32 pairs of pointer
        // and ptrdiff_t. The C block contains no Rust addresses.
        const SIZE: usize = 7 * 8 + 2 * 4 + 32 * 16;
        let state = self.guest_table()?;
        send(Reply::NewPattern, SIZE as i64, &[])?;
        let (op, raw, _, payload) = receive().map_err(|e| e.to_string())?;
        if op != "matchready" || raw < 0 || !payload.is_empty() {
            return Err("invalid pattern state reply".into());
        }
        let Some(handle) = Handle::new(raw) else {
            return self.host_quota_error().map(|_| None);
        };
        let peer = self.peer.as_mut().ok_or("no host")?;
        peer.objects.insert(state, (handle, SIZE, 0));
        let index = peer
            .natives
            .binary_search(&NAME)
            .map_err(|_| "missing pattern iterator")?;
        let id = self.guest_function(None)?;
        self.host_register_object(super::super::gc::Object::Function(id), [3, 1])?;
        let iterator =
            crate::pattern::gmatch(source.clone(), pattern.clone(), start, self.pattern_work);
        self.peer
            .as_mut()
            .unwrap()
            .patterns
            .insert(raw, Box::new(iterator));
        self.callbacks
            .insert(id, Callback::Peer(-(index as i64 + 1)));
        self.callback_slots.insert(
            id,
            vec![
                Rc::new(RefCell::new(Bytes(source.clone()))),
                Rc::new(RefCell::new(Bytes(pattern.clone()))),
                Rc::new(RefCell::new(Userdata(state))),
            ],
        );
        Ok(Some(vec![Function(id)]))
    }

    pub(super) fn call_gmatch(&mut self, state: Value) -> Result<Values> {
        let Userdata(id) = state else {
            return Err("pattern state expected".into());
        };
        let peer = self.peer.as_ref().ok_or("no host")?;
        let (handle, _, _) = peer.objects.get(&id).ok_or("missing pattern state")?;
        let iterator = peer
            .patterns
            .get(&handle.wire(Kind::Userdata))
            .ok_or("invalid pattern state")?;
        // Advance before exporting, including when a capture is refused.
        let values = iterator(&[])?;
        #[cfg(target_os = "linux")]
        for value in &values {
            self.host_string_result(value)?;
        }
        Ok(values)
    }
}
