//! Each luaopen_math call creates two C closures, with separate upvalue
//! slots referring to the same userdata. The stream runs in Rust until
//! a client obtains its address. Subsequent calls read and write the
//! exposed words so changes through that address are visible to Lua.
use super::*;
use crate::random::Random;

pub(super) struct Stream {
    pub(super) rng: Random,
    pub(super) exposed: bool,
}

impl Lua {
    #[cfg(target_os = "linux")]
    pub(super) fn install_random(&mut self, table: usize) -> Result<()> {
        if !CHANNEL.with(|ch| ch.get().is_some()) {
            return Ok(());
        }
        let state = self.guest_table()?;
        let rng = Random::default();
        send(Reply::NewRandom, 0, &rng.host_bytes())?;
        let (op, raw, _, data) = receive().map_err(|e| e.to_string())?;
        if op != "rngready" || raw < 0 || !data.is_empty() {
            return Err("invalid random state reply".into());
        }
        let Some(handle) = Handle::new(raw) else {
            let msg = Rc::new(b"not enough memory".to_vec());
            self.mark_allocation_error(&msg);
            return self.raise(Bytes(msg)).map(|_| ());
        };
        let peer = self.peer.as_mut().ok_or("no host")?;
        peer.objects.insert(state, (handle, 32, 0));
        peer.streams.insert(
            raw,
            Stream {
                rng,
                exposed: false,
            },
        );
        for name in ["math.random", "math.randomseed"] {
            let index = self
                .peer
                .as_ref()
                .unwrap()
                .natives
                .binary_search(&name)
                .map_err(|_| "missing math builtin")?;
            let id = self.alloc_function(None);
            self.host_register_object(super::super::gc::Object::Function(id), [1, 1])?;
            // Negative callback handles identify VM builtins. The same
            // handle resolves to the same callable C address in all states.
            self.callbacks
                .insert(id, Callback::Peer(-(index as i64 + 1)));
            self.callback_slots
                .insert(id, vec![Rc::new(RefCell::new(Userdata(state)))]);
            self.checked_set(table, Key::literal(&name.as_bytes()[5..]), Function(id))?;
        }
        Ok(())
    }

    pub(super) fn call_random(
        &mut self,
        name: &str,
        state: Value,
        args: &[Value],
    ) -> Result<Values> {
        let Userdata(id) = state else {
            return Err("random state expected".into());
        };
        let peer = self.peer.as_mut().ok_or("no host")?;
        let &(handle, 32, _) = peer.objects.get(&id).ok_or("missing random state")? else {
            return Err("invalid random state size".into());
        };
        let raw = handle.wire(Kind::Userdata);
        let stream = peer.streams.entry(raw).or_insert_with(|| Stream {
            rng: Random::default(),
            exposed: true,
        });
        if stream.exposed {
            send(Reply::ReadRandom, raw, &[])?;
            let (op, source, _, data) = receive().map_err(|e| e.to_string())?;
            if op != "rngdata" || source != raw {
                return Err("invalid random state response".into());
            }
            stream.rng =
                Random::from_host_bytes(data.try_into().map_err(|_| "invalid random state")?);
        }
        let out = match name {
            "math.random" => stream.rng.random(args),
            "math.randomseed" => stream.rng.randomseed(args),
            _ => return Err("invalid random function".into()),
        };
        // A range error may still have advanced the generator.
        if stream.exposed {
            send(Reply::WriteRandom, raw, &stream.rng.host_bytes())?;
        }
        out
    }
}
