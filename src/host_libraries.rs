//! C hosts open libraries explicitly. The private bootstrap catalog is
//! a template, so changes to a module never affect a subsequent opener.
use super::super::reader::stream_pair;
use super::*;
#[cfg(target_os = "linux")]
use crate::kernels::host_entries::search_thread;

const SEARCHERS: [&str; 4] = [
    "package.preloader",
    "package.lua_searcher",
    "package.native_searcher",
    "package.root_searcher",
];

#[cfg(target_os = "linux")]
enum FreshOpenSuffix {
    StringMetatable,
    LastField(&'static [u8]),
}

#[cfg(target_os = "linux")]
struct FreshLibraryOpen {
    name: &'static [u8],
    suffix: FreshOpenSuffix,
    globals: usize,
    slow_globals: bool,
    slow_loaded: bool,
}

pub(super) fn package_entry(name: &str) -> bool {
    name == "require" || SEARCHERS.contains(&name)
}

impl Lua {
    fn package_function(&mut self, name: &str, table: usize) -> Result<Value> {
        let function = self.alloc_function();
        self.capture_native(function, name, Table(table))?;
        Ok(Function(function))
    }

    // Every luaopen_package invocation captures its own export table.
    // The preload and loaded caches are read from the registry at call time.
    pub(super) fn call_package(
        &mut self,
        name: &str,
        cell: &super::super::Slot,
        args: &[Value],
    ) -> Result<Values> {
        if !matches!(args.first(), Some(Bytes(_) | Int(_) | Float(_))) {
            return self.base_argument(name, args.to_vec(), 1, Some("string"));
        }
        let module = self.module_name(name, args.first())?;
        let table = || cell.borrow().clone();
        let result = match name {
            "require" => {
                let argument = self.require_argument(&module, args);
                let loaded = self.lookup(Table(self.registry), bytes("_LOADED"))?;
                self.require_from(table, loaded, module, argument)?
            }
            "package.preloader" => {
                let preload = self.lookup(Table(self.registry), bytes("_PRELOAD"))?;
                let loader = self.lookup(preload, module.clone())?;
                self.preload_result(module, loader)
            }
            "package.lua_searcher" => self.file_searcher_from(table(), module)?,
            "package.native_searcher" | "package.root_searcher" => {
                self.native_searcher_from(table(), module, name == "package.root_searcher")?
            }
            _ => return Err("unknown package entry".into()),
        };
        #[cfg(target_os = "linux")]
        self.host_native_result(name, &result)?;
        Ok(result)
    }

    // The client enters a nested exchange with a stack-local luaL_Buffer.
    // No pointer crosses the channel. Even a failing search must acknowledge
    // that exchange before propagating its error to the calling API frame.
    #[cfg(target_os = "linux")]
    pub(in crate::vm) fn host_search_start(&mut self) -> Result<Option<Value>> {
        if !CHANNEL.with(|ch| ch.get().is_some()) {
            return Ok(None);
        }
        let tid = search_thread(self.threads.current).ok_or("invalid search thread")?;
        send(Reply::Search, tid, &[])?;
        let (op, id, b, data) = receive().map_err(|e| e.to_string())?;
        if op != "findloader" || id > 0 || b != 0 || !data.is_empty() {
            return Err("invalid search buffer".into());
        }
        if id == 0 {
            self.host_quota_error()?;
        }
        Ok(Some(UpvalueId(id as u64)))
    }

    #[cfg(target_os = "linux")]
    pub(in crate::vm) fn host_search_end() -> Result<()> {
        send(Reply::Done, 0, &[])
    }

    #[cfg(target_os = "linux")]
    pub(in crate::vm) fn host_search_step(
        &mut self,
        marker: &super::super::Slot,
        promoted: &mut bool,
        reason: Option<Value>,
    ) -> Result<()> {
        let finish = reason.is_none();
        let mut stack = ApiStack::new(&[], vec![marker.borrow().clone()])?;
        stack.registry = Table(self.registry);
        stack.values.extend(reason);
        let closing = if *promoted { vec![1] } else { vec![] };
        let mut response = FileReply {
            marker: false,
            name: "searchstep",
            received: None,
        };
        send(Reply::SearchStep, i64::from(finish), &[])?;
        self.host_run(&mut stack, closing, Some(&mut response))?;
        let saved = at(&stack.values, 0);
        *promoted = matches!(saved, Userdata(_));
        marker.replace(saved);
        match response.received {
            Some((0, 0, data)) if data.is_empty() && stack.values.len() == 1 => Ok(()),
            Some((4, 0, data)) if data.is_empty() => self.host_quota_error(),
            Some((2, 0, data)) if data.is_empty() => self.raise(stack.get(-1)).map(|_| ()),
            _ => Err("invalid search step".into()),
        }
    }

    // Defaults come from the same headers as the embedding application.
    // The client publishes real external strings and a registry __index
    // can call back into Lua while deciding whether to use the environment.
    #[cfg(target_os = "linux")]
    fn package_paths(&mut self, table: usize) -> Result<()> {
        if !CHANNEL.with(|ch| ch.get().is_some()) {
            return Ok(());
        }
        let mut stack = ApiStack::new(&[], vec![Table(table)])?;
        stack.registry = Table(self.registry);
        let mut response = FileReply {
            marker: false,
            name: "pathready",
            received: None,
        };
        let tid = search_thread(self.threads.current).ok_or("invalid package thread")?;
        send(Reply::SearchPath, tid, &[])?;
        let closing = self.host_run(&mut stack, vec![], Some(&mut response))?;
        let result = match response.received {
            Some((0, 0, data)) if data.is_empty() && stack.values == [Table(table)] => Ok(()),
            Some((4, 0, data)) if data.is_empty() => self.host_quota_error(),
            Some((2, 0, data)) if data.is_empty() => self.raise(stack.get(-1)).map(|_| ()),
            _ => Err("invalid package path response".into()),
        };
        self.unwind(closing, result)
    }

    pub(in crate::vm) fn library_table(&mut self, fields: usize) -> Result<usize> {
        let id = self.guest_table()?;
        #[cfg(target_os = "linux")]
        self.host_new_table(id, 0, fields)?;
        self.tables[id].reserve(0, fields)?;
        Ok(id)
    }

    // Private templates are not guest allocations. Register short names
    // as each library publishes them, so later pushes can reuse the copy.
    pub(in crate::vm) fn library_name(&mut self, _name: &[u8]) -> Result<()> {
        #[cfg(target_os = "linux")]
        if self.peer.as_ref().is_some_and(|peer| peer.custom_allocator) {
            self.host_copy_string(_name, None)?;
        }
        Ok(())
    }

    fn copy_library(&mut self, template: usize) -> Result<usize> {
        let entries: Vec<_> = self.tables[template]
            .stored_entries()
            .map(|(key, value)| (key, value.clone()))
            .collect();
        let table = self.library_table(entries.len())?;
        #[cfg(target_os = "linux")]
        let paths = template == self.modules[0] && CHANNEL.with(|ch| ch.get().is_some());
        for (key, value) in entries {
            #[cfg(target_os = "linux")]
            if paths && (key == Key::literal(b"path") || key == Key::literal(b"cpath")) {
                continue;
            }
            #[cfg(target_os = "linux")]
            if self.peer.as_ref().is_some_and(|peer| peer.custom_allocator) {
                self.host_string_result(&key.value())?;
                self.host_string_result(&value)?;
            }
            self.checked_set(table, key, value)?;
        }
        Ok(table)
    }

    fn module_registry(&mut self, field: &'static [u8]) -> Result<usize> {
        self.library_name(field)?;
        let table =
            if let Table(id) = self.lookup(Table(self.registry), Key::literal(field).value())? {
                id
            } else {
                let id = self.library_table(0)?;
                self.assign(self.registry, Key::literal(field), Table(id))?;
                id
            };
        self.roots.value(&Table(table));
        Ok(table)
    }

    fn install_base(&mut self, catalog: usize) -> Result<Value> {
        let globals = table_id(self.host_globals())?;
        // Global __newindex can observe both the registration order and
        // luaL_setfuncs' false placeholders before the final assignments.
        const BASE: &[&str] = &[
            "assert",
            "collectgarbage",
            "dofile",
            "error",
            "getmetatable",
            "ipairs",
            "loadfile",
            "load",
            "next",
            "pairs",
            "pcall",
            "print",
            "warn",
            "rawequal",
            "rawlen",
            "rawget",
            "rawset",
            "select",
            "setmetatable",
            "tonumber",
            "tostring",
            "type",
            "xpcall",
        ];
        #[cfg(target_os = "linux")]
        if !self
            .peer
            .as_ref()
            .ok_or("no host")?
            .identities
            .contains_key(&super::super::gc::Object::Table(globals))
        {
            self.host_new_table(globals, 0, BASE.len() + 2)?;
        }
        for &name in BASE {
            self.library_name(name.as_bytes())?;
            let value = self.get_literal(catalog, name.as_bytes());
            self.assign(globals, Key::literal(name.as_bytes()), value)?;
        }
        for name in [b"_G".as_slice(), b"_VERSION"] {
            self.library_name(name)?;
            self.assign(globals, Key::literal(name), Bool(false))?;
        }
        self.assign(globals, Key::literal(b"_G"), Table(globals))?;
        let version = self.get_literal(catalog, b"_VERSION");
        #[cfg(target_os = "linux")]
        self.host_string_result(&version)?;
        self.assign(globals, Key::literal(b"_VERSION"), version)?;
        Ok(Table(globals))
    }

    pub(in super::super) fn host_write_stream(
        &mut self,
        role: i64,
        flush: bool,
        data: &[u8],
        count: &mut i64,
    ) -> std::io::Result<()> {
        // Keep print output ahead of explicitly flushed or redirected I/O.
        if !self.output.is_empty() {
            send(Reply::Output, 0, &self.take_output()).map_err(std::io::Error::other)?;
        }
        let command = stream_pair(role, i64::from(flush))
            .ok_or_else(|| std::io::Error::other("invalid output stream"))?;
        send(Reply::WriteStream, command, data).map_err(std::io::Error::other)?;
        Self::stream_result(data.len(), count)
    }

    #[cfg(target_os = "linux")]
    pub(in super::super) fn host_setvbuf(
        &mut self,
        role: i64,
        mode: i64,
        size: i64,
    ) -> std::io::Result<()> {
        send(
            Reply::BufferStream,
            stream_pair(role, mode).ok_or_else(|| std::io::Error::other("invalid buffer mode"))?,
            &size.to_le_bytes(),
        )
        .map_err(std::io::Error::other)?;
        Self::stream_result(0, &mut 0)
    }

    fn stream_result(requested: usize, count: &mut i64) -> std::io::Result<()> {
        let (op, error, written, reply) = receive()?;
        if op != "streamdone" || !reply.is_empty() {
            return Err(std::io::Error::other("invalid stream reply"));
        }
        *count = super::super::reader::write_progress(*count, requested, written, error == 0)
            .ok_or_else(|| std::io::Error::other("invalid stream count"))?;
        if error != 0 {
            return Err(std::io::Error::from_raw_os_error(stream_errno(error)));
        }
        Ok(())
    }

    #[cfg(target_os = "linux")]
    pub(in super::super) fn allocate_host_stream(&mut self, id: usize, role: i64) -> Result<()> {
        if self.prepare_host_stream(id, role)?.is_some() {
            return Err("unexpected stream refusal".into());
        }
        Ok(())
    }

    #[cfg(target_os = "linux")]
    pub(in super::super) fn prepare_host_stream(
        &mut self,
        id: usize,
        role: i64,
    ) -> Result<Option<i64>> {
        send(Reply::NewStream, role, &[])?;
        let (op, raw, size, data) = receive().map_err(|e| e.to_string())?;
        if op != "streamready"
            || (raw < 0 && (role != 4 || raw < -4095))
            || size != std::mem::size_of::<[usize; 2]>() as i64
            || !data.is_empty()
        {
            return Err("invalid stream reply".into());
        }
        if raw < 0 {
            return Ok(Some(raw));
        }
        let Some(handle) = Handle::new(raw) else {
            return self.host_quota_error().map(|_| None);
        };
        self.peer
            .as_mut()
            .unwrap()
            .objects
            .insert(id, (handle, size as usize, 0));

        if role >= 3 {
            self.peer.as_mut().unwrap().files.insert(raw, id);
        }
        Ok(None)
    }

    #[cfg(target_os = "linux")]
    fn install_streams(&mut self, table: usize) -> Result<()> {
        let template = self.peer.as_ref().ok_or("no host")?.file_methods;
        let mt = if let Table(id) = self.lookup(Table(self.registry), bytes("FILE*"))? {
            id
        } else {
            let id = self.library_table(5)?;
            self.assign(id, Key::literal(b"__name"), bytes("FILE*"))?;
            self.assign(self.registry, Key::literal(b"FILE*"), Table(id))?;
            id
        };
        self.readers.file_metatable = Some(mt);
        for (key, name) in [
            ("__gc", "reader.finish"),
            ("__close", "reader.finish"),
            ("__tostring", "reader.describe"),
        ] {
            self.assign(mt, Key::literal(key.as_bytes()), Native(name))?;
        }
        let methods = self.copy_library(template)?;
        self.assign(mt, Key::literal(b"__index"), Table(methods))?;
        for (role, key, field) in [
            (0, "stdin", Some("_IO_input")),
            (1, "stdout", Some("_IO_output")),
            (2, "stderr", None),
        ] {
            let Userdata(target) = self.get_literal(table, key.as_bytes()) else {
                return Err("missing standard stream".into());
            };
            let id = self.guest_table()?;
            self.allocate_host_stream(id, role)?;
            self.readers.host_streams.insert(id, target);
            self.install_metatable(id, mt);
            self.checked_set(table, Key::literal(key.as_bytes()), Userdata(id))?;
            if let Some(field) = field {
                self.assign(self.registry, Key::literal(field.as_bytes()), Userdata(id))?;
            }
        }
        Ok(())
    }

    pub(super) fn peer_library(&mut self, name: Value) -> Result<Value> {
        let Bytes(key) = name else {
            return Err("library name expected".into());
        };
        let peer = self.peer.as_ref().ok_or("no host")?;
        let (catalog, string_mt) = (peer.catalog, peer.string_mt);
        if key.as_slice() == b"_G" {
            return self.install_base(catalog);
        }
        if !LIBRARIES.contains(&key.as_slice()) {
            return Err("unknown library".into());
        }
        let template = table_id(self.get(catalog, Bytes(key.clone())))?;
        if key.as_slice() == b"package" {
            // Lua creates this registry table even without dynamic linking.
            self.module_registry(b"_CLIBS")?;
        }
        let table = self.copy_library(template)?;
        match key.as_slice() {
            #[cfg(target_os = "linux")]
            b"math" => self.install_random(table)?,
            b"string" => {
                let mt = self.copy_library(string_mt)?;
                // The official opener pushes the empty string to set its metatable.
                self.library_name(b"")?;
                self.checked_set(mt, Key::literal(b"__index"), Table(table))?;
                self.set_raw_metatable(&bytes(""), Some(mt));
            }
            b"package" => {
                // Registry and global metamethods may collect during the open.
                // Retain these tables only for the duration of this request.
                self.roots.value(&Table(table));
                let searchers = self.guest_table()?;
                #[cfg(target_os = "linux")]
                self.host_new_table(searchers, SEARCHERS.len(), 0)?;
                self.tables[searchers].reserve(SEARCHERS.len(), 0)?;
                for (i, name) in SEARCHERS.into_iter().enumerate() {
                    let entry = self.package_function(name, table)?;
                    self.checked_set(searchers, Key::Int(i as i64 + 1), entry)?;
                }
                self.checked_set(table, Key::literal(b"searchers"), Table(searchers))?;
                #[cfg(target_os = "linux")]
                self.package_paths(table)?;
                let loaded = self.module_registry(b"_LOADED")?;
                let preload = self.module_registry(b"_PRELOAD")?;
                self.checked_set(table, Key::literal(b"loaded"), Table(loaded))?;
                self.checked_set(table, Key::literal(b"preload"), Table(preload))?;
                let require = self.package_function("require", table)?;
                self.library_name(b"require")?;
                self.assign_value(self.host_globals(), Key::literal(b"require"), require)?;
            }
            #[cfg(target_os = "linux")]
            b"io" if CHANNEL.with(|ch| ch.get().is_some()) => {
                let mark = self.roots.mark();
                self.roots.value(&Table(table));
                let result = self.install_streams(table);
                self.roots.restore(mark);
                result?;
            }
            b"io" => {
                self.assign(
                    self.registry,
                    Key::literal(b"_IO_output"),
                    Userdata(self.stdout_id),
                )?;
            }
            _ => {}
        }
        Ok(Table(table))
    }

    #[cfg(target_os = "linux")]
    fn host_open_empty(&mut self, top: usize, frame: usize) -> Result<()> {
        let thread = self.threads.current;
        let registry = Table(self.registry);
        let field = Key::literal(b"_PRELOAD");
        let old = self.get(self.registry, field.value());
        let plain = self.raw_metatable(&registry).is_none();
        let slow_insert =
            plain && old == Nil && !self.tables[self.registry].fast_vacancy(&field, false);
        let opened = self.module_registry(b"_PRELOAD");
        let windows = &mut self.peer.as_mut().unwrap().windows;
        if let (true, Ok(table)) = (plain, &opened) {
            // luaL_getsubtable leaves its result at the current top, and
            // when creating a table it also pushes a copy. A slow
            // insertion pushes the field and anchors the target table.
            if old == Nil {
                windows.discard_api(thread, frame);
            }
            let table = Table(*table);
            let count = if slow_insert {
                4
            } else if matches!(old, Table(_)) {
                1
            } else {
                2
            };
            windows.save_api(
                thread,
                frame,
                top,
                &[table.clone(), table, field.value(), registry][..count],
            );
        } else {
            windows.discard_api(thread, frame);
        }
        opened.map(|_| ())
    }

    #[cfg(target_os = "linux")]
    pub(super) fn host_open_base(&mut self, mask: i64, top: usize, frame: usize) -> Result<()> {
        let mask = mask & ((1 << LIBRARIES.len()) - 1);
        if mask == 0 {
            return self.host_open_empty(top, frame);
        }

        let footprint = self.cached_open_footprint(mask);
        let fresh = self.fresh_library_open(mask);
        let fresh_standard = frame == 0 && self.fresh_standard_open(mask);
        let stopped = fresh_standard && self.host_gc_stopped_between_cycles();
        let automatic = fresh_standard && self.host_gc_running_incrementally();
        let thread = self.threads.current;
        if footprint.is_none() && fresh.is_none() {
            self.peer
                .as_mut()
                .unwrap()
                .windows
                .discard_api(thread, frame);
        }
        let result = if automatic {
            self.host_open_libraries(mask, |vm, name| {
                if name == b"string"
                    && let Some(values) = vm.standard_open_string_suffix()
                {
                    // The later openers use the lower scratch slots.
                    // Atomic GC may still clear these two before return.
                    vm.peer
                        .as_mut()
                        .unwrap()
                        .windows
                        .save_api(thread, frame, top + 6, &values);
                }
            })
        } else {
            self.host_open(mask)
        };
        let fresh_footprint = result.as_ref().ok().and_then(|_| {
            if stopped {
                self.fresh_standard_open_footprint()
                    .map(|values| (values, 8))
            } else {
                self.fresh_library_open_footprint(fresh.as_ref()?)
            }
        });
        let windows = &mut self.peer.as_mut().unwrap().windows;
        match (result.is_ok(), footprint, fresh_footprint) {
            (true, Some(values), _) => windows.save_api(thread, frame, top, &values),
            (true, None, Some((values, count))) => {
                windows.save_api(thread, frame, top, &values[..count]);
            }
            (false, _, _) => windows.discard_api(thread, frame),
            (true, None, None) if fresh.is_some() || stopped => {
                windows.discard_api(thread, frame);
            }
            (true, None, None) => {}
        }
        result
    }

    #[cfg(target_os = "linux")]
    fn fresh_standard_open(&self, mask: i64) -> bool {
        mask == (1 << LIBRARIES.len()) - 1
            && self.debug_state.hook_mask == 0
            && self.raw_metatable(&Table(self.registry)).is_none()
            && self.get(self.registry, bytes("_PRELOAD")) == Nil
            && self.get(self.registry, bytes("_LOADED")) == Nil
            && matches!(self.host_globals(), Table(0))
            && self.tables[0].storage_bytes() == 0
            && self.raw_metatable(&Table(0)).is_none()
    }

    #[cfg(target_os = "linux")]
    fn fresh_standard_open_footprint(&self) -> Option<[Value; 8]> {
        let preload @ Table(_) = self.get(self.registry, bytes("_PRELOAD")) else {
            return None;
        };
        let Table(loaded) = self.get(self.registry, bytes("_LOADED")) else {
            return None;
        };
        let utf8 @ Table(utf8_id) = self.get(loaded, bytes("utf8")) else {
            return None;
        };
        let [string, string_metatable] = self.standard_open_string_suffix()?;
        // The final UTF-8 opener overwrites the lower scratch slots and
        // leaves its last field above the copies made by requiref. The
        // string opener's two deeper slots remain below the physical top
        // reached by its metatable initializer.
        Some([
            preload,
            utf8.clone(),
            utf8.clone(),
            utf8.clone(),
            utf8,
            self.get(utf8_id, bytes("charpattern")),
            string,
            string_metatable,
        ])
    }

    #[cfg(target_os = "linux")]
    fn standard_open_string_suffix(&self) -> Option<[Value; 2]> {
        let Table(loaded) = self.get(self.registry, bytes("_LOADED")) else {
            return None;
        };
        let string @ Table(_) = self.get(loaded, bytes("string")) else {
            return None;
        };
        Some([string, Table(self.raw_metatable(&bytes(""))?)])
    }

    #[cfg(target_os = "linux")]
    fn fresh_library_open(&self, mask: i64) -> Option<FreshLibraryOpen> {
        if mask.count_ones() != 1
            || !self.host_gc_stopped_between_cycles()
            || self.peer.as_ref()?.custom_allocator
            || self.debug_state.hook_mask != 0
            || self.raw_metatable(&Table(self.registry)).is_some()
        {
            return None;
        }
        let name = LIBRARIES[mask.trailing_zeros() as usize];
        let suffix = match name {
            b"string" => FreshOpenSuffix::StringMetatable,
            b"coroutine" => FreshOpenSuffix::LastField(b"close"),
            b"debug" => FreshOpenSuffix::LastField(b"traceback"),
            b"os" => FreshOpenSuffix::LastField(b"tmpname"),
            b"table" => FreshOpenSuffix::LastField(b"sort"),
            b"utf8" => FreshOpenSuffix::LastField(b"charpattern"),
            _ => return None,
        };
        let Table(globals) = self.host_globals() else {
            return None;
        };
        if globals == self.registry
            || self.raw_metatable(&Table(globals)).is_some()
            || self.tables[globals].len() != 0
        {
            return None;
        }
        let key = Key::literal(name);
        let slow_loaded = match self.get(self.registry, bytes("_LOADED")) {
            Nil => true,
            Table(id)
                if id != self.registry
                    && id != globals
                    && self.raw_metatable(&Table(id)).is_none()
                    && self.tables[id].len() == 0 =>
            {
                !self.tables[id].fast_vacancy(&key, false)
            }
            _ => return None,
        };
        let slow_globals = !self.tables[globals].fast_vacancy(&key, false);
        Some(FreshLibraryOpen {
            name,
            suffix,
            globals,
            slow_globals,
            slow_loaded,
        })
    }

    #[cfg(target_os = "linux")]
    fn fresh_library_open_footprint(&self, open: &FreshLibraryOpen) -> Option<([Value; 8], usize)> {
        let preload @ Table(_) = self.get(self.registry, bytes("_PRELOAD")) else {
            return None;
        };
        let loaded @ Table(id) = self.get(self.registry, bytes("_LOADED")) else {
            return None;
        };
        let key = Key::literal(open.name).value();
        let module @ Table(module_id) = self.get(id, key.clone()) else {
            return None;
        };
        let (last, count) = match open.suffix {
            FreshOpenSuffix::StringMetatable => (Table(self.raw_metatable(&key)?), 8),
            FreshOpenSuffix::LastField(name) => {
                (self.get(module_id, Key::literal(name).value()), 6)
            }
        };
        // A slow setfield leaves its key and the target table in the
        // next two slots. The final global write overlaps the earlier
        // loaded-table write by one slot. The string opener also leaves
        // another copy of its table and the string metatable above them.
        let [fourth, fifth] = if open.slow_globals {
            [key, Table(open.globals)]
        } else {
            [
                module.clone(),
                if open.slow_loaded {
                    key
                } else {
                    module.clone()
                },
            ]
        };
        let sixth = if open.slow_loaded {
            loaded
        } else {
            last.clone()
        };
        Some((
            [
                preload,
                module.clone(),
                module.clone(),
                fourth,
                fifth,
                sixth,
                module,
                last,
            ],
            count,
        ))
    }

    #[cfg(target_os = "linux")]
    fn cached_open_footprint(&self, mask: i64) -> Option<[Value; 3]> {
        let Table(preload) = self.get(self.registry, bytes("_PRELOAD")) else {
            return None;
        };
        let Table(loaded) = self.get(self.registry, bytes("_LOADED")) else {
            return None;
        };
        let globals = self.host_globals();
        let Table(global_table) = globals else {
            return None;
        };
        if [self.registry, loaded, global_table]
            .into_iter()
            .any(|id| self.raw_metatable(&Table(id)).is_some())
        {
            return None;
        }
        let mut last = Nil;
        for (i, &name) in LIBRARIES.iter().enumerate() {
            if mask & (1 << i) != 0 {
                let key = Key::literal(name);
                last = self.get(loaded, key.value());
                // An opener, metamethod or table growth can write deeper
                // scratch slots. Restrict this footprint to cache hits
                // that replace entries already present in the globals.
                if !truth(&last) || self.get(global_table, key.value()) == Nil {
                    return None;
                }
            }
        }
        // requiref rotates LOADED below the result out of the stack.
        // Setting the global then overwrites that slot with the result.
        Some([Table(preload), last.clone(), last])
    }

    pub(super) fn host_open(&mut self, mask: i64) -> Result<()> {
        self.host_open_libraries(mask, |_, _| {})
    }

    fn host_open_libraries(
        &mut self,
        mask: i64,
        mut after_open: impl FnMut(&mut Self, &[u8]),
    ) -> Result<()> {
        // Even an empty selection creates PRELOAD. LOADED appears only
        // when the first module is required. Use the registry's current
        // tables so a C host may populate them before opening libraries.
        self.module_registry(b"_PRELOAD")?;
        for (i, &name) in LIBRARIES.iter().enumerate() {
            if mask & (1 << i) == 0 {
                continue;
            }
            let loaded = self.module_registry(b"_LOADED")?;
            self.library_name(name)?;
            let mut value = self.lookup(Table(loaded), Key::literal(name).value())?;
            if !truth(&value) {
                value = self.peer_library(Value::bytes(name.to_vec()))?;
                self.assign(loaded, Key::literal(name), value.clone())?;
            }
            self.assign_value(self.host_globals(), Key::literal(name), value)?;
            after_open(self, name);
        }
        Ok(())
    }
}
