//! C hosts open libraries explicitly. The private bootstrap catalog is
//! a template, so changes to a module never affect a subsequent opener.
use super::*;

impl Lua {
    fn library_table(&mut self, fields: usize) -> Result<usize> {
        let id = self.guest_table()?;
        #[cfg(target_os = "linux")]
        self.host_new_table(id, 0, fields)?;
        self.tables[id].reserve(0, fields)?;
        Ok(id)
    }

    fn copy_library(&mut self, template: usize) -> Result<usize> {
        let entries: Vec<_> = self.tables[template]
            .stored_entries()
            .map(|(key, value)| (key, value.clone()))
            .collect();
        let table = self.library_table(entries.len())?;
        for (key, value) in entries {
            self.checked_set(table, key, value)?;
        }
        Ok(table)
    }

    fn module_registry(&mut self, index: usize, field: &'static [u8]) -> Result<usize> {
        let table =
            if let Table(id) = self.lookup(Table(self.registry), Key::literal(field).value())? {
                id
            } else {
                let id = self.library_table(0)?;
                self.assign(self.registry, Key::literal(field), Table(id))?;
                id
            };
        self.modules[index] = table;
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
            let value = self.get_literal(catalog, name.as_bytes());
            self.assign(globals, Key::literal(name.as_bytes()), value)?;
        }
        for name in [b"_G".as_slice(), b"_VERSION"] {
            self.assign(globals, Key::literal(name), Bool(false))?;
        }
        self.assign(globals, Key::literal(b"_G"), Table(globals))?;
        self.assign(
            globals,
            Key::literal(b"_VERSION"),
            self.get_literal(catalog, b"_VERSION"),
        )?;
        Ok(Table(globals))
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
        let table = self.copy_library(template)?;
        match key.as_slice() {
            #[cfg(target_os = "linux")]
            b"math" => self.install_random(table)?,
            b"string" => {
                let mt = self.copy_library(string_mt)?;
                self.checked_set(mt, Key::literal(b"__index"), Table(table))?;
                self.set_raw_metatable(&bytes(""), Some(mt));
            }
            b"package" => {
                let loaded = self.module_registry(2, b"_LOADED")?;
                let preload = self.module_registry(1, b"_PRELOAD")?;
                self.checked_set(table, Key::literal(b"loaded"), Table(loaded))?;
                self.checked_set(table, Key::literal(b"preload"), Table(preload))?;
                if let Table(original) = self.get_literal(template, b"searchers") {
                    let searchers = self.copy_library(original)?;
                    self.checked_set(table, Key::literal(b"searchers"), Table(searchers))?;
                }
                self.modules[0] = table;
                self.assign_value(
                    self.host_globals(),
                    Key::literal(b"require"),
                    Native("require"),
                )?;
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

    pub(super) fn host_open(&mut self, mask: i64) -> Result<()> {
        // Even an empty selection creates PRELOAD. LOADED appears only
        // when the first module is required. Use the registry's current
        // tables so a C host may populate them before opening libraries.
        self.module_registry(1, b"_PRELOAD")?;
        for (i, &name) in LIBRARIES.iter().enumerate() {
            if mask & (1 << i) == 0 {
                continue;
            }
            let loaded = self.module_registry(2, b"_LOADED")?;
            let mut value = self.lookup(Table(loaded), Key::literal(name).value())?;
            if !truth(&value) {
                value = self.peer_library(Value::bytes(name.to_vec()))?;
                self.assign(loaded, Key::literal(name), value.clone())?;
            }
            self.assign_value(self.host_globals(), Key::literal(name), value)?;
        }
        Ok(())
    }
}
