//! io.lines and file:lines have one native entry point. Each invocation
//! consults the current C closure slots, including replacements via the
//! debug API and closures rebuilt with lua_pushcclosure.
use super::*;

pub(super) const NAME: &str = "io.lines iterator";

impl Lua {
    #[cfg(target_os = "linux")]
    pub(in crate::vm) fn host_line_iterator(&mut self, id: usize, slots: usize) -> Result<()> {
        let index = self
            .peer
            .as_ref()
            .ok_or("no host")?
            .natives
            .binary_search(&NAME)
            .map_err(|_| "missing line iterator")?;
        self.host_register_object(super::super::gc::Object::Function(id), [slots as u64, 1])?;
        self.callbacks
            .insert(id, Callback::Peer(-(index as i64 + 1)));
        Ok(())
    }

    pub(super) fn call_lines(
        &mut self,
        slots: &[super::super::Slot],
        _control: Option<&Value>,
    ) -> Result<Values> {
        let [file, n, auto, formats @ ..] = slots else {
            return Err("missing line iterator state".into());
        };
        let file = file.borrow().clone();
        if self.readers.file_type(&file) != Some("file") {
            return Err(self.file_location("file is already closed".into()));
        }
        let count = count(integer(&n.borrow())?)?;
        let formats = formats.get(..count).ok_or("missing line iterator format")?;
        let mut args = vec![file];
        args.extend(formats.iter().map(|v| v.borrow().clone()));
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
            return Err(self.file_location(String::from_utf8_lossy(&render(message)).into_owned()));
        }
        if truth(&auto.borrow()) {
            self.read_io("reader.close", &args[..1])?;
        }
        Ok(vec![])
    }
}
