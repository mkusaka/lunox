//! Lua module searchers. There is no implicit host filesystem access.
use super::{Key, Lua, Result, Value, Values, at, bytes, truth};

use std::{borrow::Cow, cell::RefCell, rc::Rc};

struct Require {
    argument: super::Slot,
    loaded: super::Slot,
    searchers: super::Slot,
    marker: super::Slot,
    #[cfg(all(feature = "c-host", target_os = "linux"))]
    hosted: bool,
    #[cfg(all(feature = "c-host", target_os = "linux"))]
    promoted: bool,
}

enum Search {
    Found(Vec<u8>, Vec<u8>),
    Missing(Value),
}

fn replace(mut input: &[u8], pattern: &[u8], replacement: &[u8]) -> Result<Vec<u8>> {
    if pattern.is_empty() {
        return Ok(input.to_vec());
    }
    let mut output = Vec::new();
    while let Some(pos) = input
        .windows(pattern.len())
        .position(|window| window == pattern)
    {
        output
            .try_reserve(pos.saturating_add(replacement.len()))
            .map_err(|_| "path too long")?;
        output.extend_from_slice(&input[..pos]);
        output.extend_from_slice(replacement);
        input = &input[pos + pattern.len()..];
    }
    output.extend_from_slice(input);
    Ok(output)
}

fn string_arg<'a>(value: Option<&'a Value>, default: Option<&'a [u8]>) -> Option<Cow<'a, [u8]>> {
    match value {
        Some(Value::Bytes(data)) => Some(Cow::Borrowed(crate::stdlib::option_name(data))),
        Some(n @ (Value::Int(_) | Value::Float(_))) => Some(Cow::Owned(super::render(n))),
        None | Some(Value::Nil) => default.map(Cow::Borrowed),
        _ => None,
    }
}

impl Lua {
    pub(super) fn module_name(&self, name: &str, first: Option<&Value>) -> Result<Value> {
        match first {
            Some(Value::Bytes(s)) if !s.contains(&0) => Ok(Value::Bytes(s.clone())),
            Some(Value::Bytes(s)) => Ok(Value::bytes(crate::stdlib::option_name(s).to_vec())),
            Some(n @ (Value::Int(_) | Value::Float(_))) => Ok(Value::bytes(super::render(n))),
            _ => Err(self.caller_location(self.base_type_error(name, 1, "string", first))),
        }
    }

    pub(super) fn install_file_searcher(&mut self) {
        let package = self.modules[0];
        self.set(
            package,
            Key::literal(b"searchpath"),
            Value::Native("package.searchpath"),
        );
        if self.get_literal(package, b"path") == Value::Nil {
            self.set(
                package,
                Key::literal(b"path"),
                bytes("./?.lua;./?/init.lua"),
            );
        }
        if let Value::Table(searchers) = self.get_literal(package, b"searchers") {
            for (index, name) in [
                (2, "package.lua_searcher"),
                (3, "package.native_searcher"),
                (4, "package.root_searcher"),
            ] {
                if self.get(searchers, Value::Int(index)) == Value::Nil {
                    self.set(searchers, Key::Int(index), Value::Native(name));
                }
            }
        }
    }

    fn find_module(&mut self, name: &[u8], path: &[u8], sep: &[u8], dir: &[u8]) -> Result<Search> {
        let transformed = replace(name, sep, dir)?;
        let mut message = Vec::new();
        for template in path.split(|&b| b == b';') {
            let expanded = replace(template, b"?", &transformed)?;
            // Lua expands every mark before iterating the path list. A
            // separator in the name or directory substitution therefore
            // introduces additional candidates, including empty fields.
            for candidate in expanded.split(|&b| b == b';') {
                self.tick()?;
                let reader = self.file_loader.as_ref().ok_or("file loading disabled")?;
                if !candidate.is_empty()
                    && let Ok(data) = reader(Some(candidate))
                {
                    if !self.input_fits(data.len()) {
                        return Err("file data limit exceeded".into());
                    }
                    return Ok(Search::Found(candidate.to_vec(), data));
                }
                if !message.is_empty() {
                    message.extend_from_slice(b"\n\t");
                }
                message.extend_from_slice(b"no file '");
                message.extend_from_slice(candidate);
                message.push(b'\'');
            }
        }
        Ok(Search::Missing(Value::bytes(message)))
    }

    // luaL_checkstring converts numbers in their original slots. This
    // matters if checking another argument later fails on a resumed stack.
    fn library_arguments(
        &mut self,
        name: &str,
        mut args: Values,
        order: &[usize],
    ) -> Result<Values> {
        for &position in order {
            let index = position - 1;
            match args.get(index) {
                Some(Value::Bytes(_)) => {}
                Some(value @ (Value::Int(_) | Value::Float(_))) => {
                    let text = Value::bytes(super::render(value));
                    #[cfg(all(feature = "c-host", target_os = "linux"))]
                    if self.peer.is_some() {
                        self.host_error_part(&text, || args.clone())?;
                    }
                    args[index] = text;
                }
                None | Some(Value::Nil) if position > 2 => {}
                _ => return self.base_argument(name, args, position, Some("string")),
            }
        }
        Ok(args)
    }

    // Match Lua's generic build. A caller may prepopulate the registry
    // cache. Recognize opaque entries without loading or dereferencing them.
    pub(super) fn load_library(&mut self, args: Values) -> Result<Values> {
        let args = self.library_arguments("loadlib", args, &[1, 2])?;
        let path = self.module_name("loadlib", args.first())?;
        let global = matches!(args.get(1), Some(Value::Bytes(init)) if init.first() == Some(&b'*'));
        let registered = self.registered_library(path)?;
        if registered && global {
            return Ok(vec![Value::Bool(true)]);
        }
        Ok(vec![
            Value::Nil,
            bytes("dynamic libraries not enabled; check your Lua installation"),
            bytes(if registered { "init" } else { "absent" }),
        ])
    }

    fn registered_library(&mut self, path: Value) -> Result<bool> {
        let catalog = self.lookup(Value::Table(self.registry), bytes("_CLIBS"))?;
        // Only explicit package openers install the C library registry.
        #[cfg(feature = "c-host")]
        let optional = self.peer.is_none();
        #[cfg(not(feature = "c-host"))]
        let optional = true;
        Ok(if optional && catalog == Value::Nil {
            false
        } else {
            match self.lookup(catalog, path)? {
                Value::UpvalueId(id) => id != 0,
                Value::Userdata(_) => true,
                _ => false,
            }
        })
    }

    fn module_error(&mut self, name: &[u8], filename: &[u8], reason: &[u8]) -> Result<Values> {
        let mut error = self.error_location(1).unwrap_or_default();
        error.extend_from_slice(b"error loading module '");
        error.extend_from_slice(name);
        error.extend_from_slice(b"' from file '");
        error.extend_from_slice(filename);
        error.extend_from_slice(b"':\n\t");
        error.extend_from_slice(crate::stdlib::option_name(reason));
        self.raise(Value::bytes(error))
    }

    pub(super) fn search_path(&mut self, args: Values) -> Result<Values> {
        // The pinned GCC reference evaluates the four nested string
        // checks from right to left. C itself leaves this order unspecified.
        let args = self.library_arguments("searchpath", args, &[4, 3, 2, 1])?;
        let field = |index: usize, default: &'static [u8]| match args.get(index) {
            Some(Value::Bytes(data)) => crate::stdlib::option_name(data),
            _ => default,
        };
        let name = field(0, b"");
        let path = field(1, b"");
        let sep = field(2, b".");
        let dir = field(3, std::path::MAIN_SEPARATOR_STR.as_bytes());
        Ok(match self.find_module(name, path, sep, dir)? {
            Search::Found(filename, _) => vec![Value::bytes(filename)],
            Search::Missing(reason) => vec![Value::Nil, reason],
        })
    }

    // Generic Lua still searches cpath before reporting that dynamic
    // linking is disabled. Never load, decode or execute these bytes.
    pub(super) fn native_searcher(&mut self, name: Value, root: bool) -> Result<Values> {
        self.native_searcher_from(Value::Table(self.modules[0]), name, root)
    }

    pub(super) fn native_searcher_from(
        &mut self,
        package: Value,
        name: Value,
        root: bool,
    ) -> Result<Values> {
        let name = string_arg(Some(&name), None).ok_or("string expected")?;
        let key = if root {
            // The all-in-one searcher only handles submodules. The candidate
            // uses the first segment, but diagnostics retain the full name.
            let Some(dot) = name.iter().position(|&b| b == b'.') else {
                return Ok(Vec::new());
            };
            &name[..dot]
        } else {
            name.as_ref()
        };
        let raw = self.lookup(package, bytes("cpath"))?;
        let path = string_arg(Some(&raw), None)
            .ok_or_else(|| self.caller_location("'package.cpath' must be a string".into()))?;
        if path.is_empty() {
            return Ok(vec![bytes("no file ''")]);
        }
        let dir = std::path::MAIN_SEPARATOR_STR.as_bytes();
        match self.find_module(key, &path, b".", dir)? {
            Search::Missing(reason) => Ok(vec![reason]),
            Search::Found(filename, _) => {
                let path = Rc::new(filename);
                // For names with an ignore mark, Lua tries the legacy
                // symbol only after a symbol miss. Each lookup re-reads
                // the registry because __index can change its contents.
                let mut known = self.registered_library(Value::Bytes(path.clone()))?;
                if known && name.contains(&b'-') {
                    known = self.registered_library(Value::Bytes(path.clone()))?;
                }
                if root && known {
                    return Ok(vec![Value::bytes(
                        [
                            b"no module '".as_slice(),
                            &name,
                            b"' in file '",
                            &path,
                            b"'",
                        ]
                        .concat(),
                    )]);
                }
                self.module_error(
                    &name,
                    &path,
                    b"dynamic libraries not enabled; check your Lua installation",
                )
            }
        }
    }

    pub(super) fn file_searcher(&mut self, name: Value) -> Result<Values> {
        self.file_searcher_from(Value::Table(self.modules[0]), name)
    }

    pub(super) fn file_searcher_from(&mut self, package: Value, name: Value) -> Result<Values> {
        let name = string_arg(Some(&name), None).ok_or("string expected")?;
        let raw = self.lookup(package, bytes("path"))?;
        let path = string_arg(Some(&raw), None)
            .ok_or_else(|| self.caller_location("'package.path' must be a string".into()))?;
        let dir = std::path::MAIN_SEPARATOR_STR.as_bytes();
        match self.find_module(&name, &path, b".", dir)? {
            Search::Missing(reason) => Ok(vec![reason]),
            Search::Found(filename, data) => {
                // A file chunk has an @ source name. The second result of
                // require remains the exact path returned by the searcher.
                let source = Value::bytes([b"@".as_slice(), &filename].concat());
                let loaded =
                    self.load_value(&[Value::bytes(super::files::script(data)), source])?;
                match at(&loaded, 0) {
                    Value::Nil => {
                        let reason = super::render(&at(&loaded, 1));
                        self.module_error(&name, &filename, &reason)
                    }
                    loader => Ok(vec![loader, Value::bytes(filename)]),
                }
            }
        }
    }
}

impl Lua {
    pub(super) fn open_package(&mut self, command: bool) {
        use super::{Builtin, Table, TableSlot};
        fn loaded(command: bool) -> Table {
            let mut cache = Table::new();
            cache.reserve_fields(9);
            cache.install_field(b"_G", Value::Table(0));
            for (name, slot) in [
                ("io", Builtin::Io),
                ("debug", Builtin::Debug),
                ("coroutine", Builtin::Coroutine),
                ("package", Builtin::Package),
                ("math", Builtin::Math),
                ("table", Builtin::TableLib),
                ("string", Builtin::StringLib),
                ("utf8", Builtin::Utf8),
            ] {
                cache.install_field(name.as_bytes(), Value::Table(slot.id()));
            }
            if command {
                cache.install_field(b"os", Value::Table(Builtin::Os.id()));
            }
            cache
        }

        self.tables[Builtin::Searchers.id()] = TableSlot::new(|| {
            let mut table = Table::new();
            table.install_array([Value::Native("package.preloader")]);
            table
        });
        self.tables[Builtin::Package.id()] = TableSlot::new(|| {
            let mut table = Table::new();
            table.reserve_fields(7);
            for (name, slot) in [
                ("preload", Builtin::Preload),
                ("loaded", Builtin::Loaded),
                ("searchers", Builtin::Searchers),
            ] {
                table.install_field(name.as_bytes(), Value::Table(slot.id()));
            }
            let config = [std::path::MAIN_SEPARATOR_STR, "\n;\n?\n!\n-\n"].concat();
            table.install_field(b"loadlib", Value::Native("package.loadlib"));
            table.install_field(b"config", Value::bytes(config.into_bytes()));
            table.install_field(b"cpath", bytes(""));
            table.install_field(b"path", bytes("./?.lua;./?/init.lua"));

            table
        });
        self.tables[Builtin::Loaded.id()] = if command {
            TableSlot::new(|| loaded(true))
        } else {
            TableSlot::new(|| loaded(false))
        };
        let globals: &mut Table = &mut self.tables[0];
        globals.install_field(b"package", Value::Table(Builtin::Package.id()));
        globals.install_field(b"require", Value::Native("require"));
        self.modules = [
            Builtin::Package.id(),
            Builtin::Preload.id(),
            Builtin::Loaded.id(),
        ];
    }

    // Until the registry has been materialized its original cache IDs
    // cannot have changed. Afterwards a script can replace either field,
    // or supply it through the registry's __index metamethod.
    fn module_cache(&mut self, field: &str, original: usize) -> Result<Value> {
        if super::TableSlot::get(&self.tables[self.registry]).is_none() {
            return Ok(Value::Table(original));
        }
        self.lookup(Value::Table(self.registry), bytes(field))
    }

    pub(super) fn preload_searcher(&mut self, name: Value) -> Result<Values> {
        let preload = self.module_cache("_PRELOAD", self.modules[1])?;
        let loader = self.lookup(preload, name.clone())?;
        Ok(self.preload_result(name, loader))
    }

    pub(super) fn preload_result(&self, name: Value, loader: Value) -> Values {
        if loader == Value::Nil {
            vec![Value::bytes(
                [
                    b"no field package.preload['".as_slice(),
                    &super::render(&name),
                    b"']",
                ]
                .concat(),
            )]
        } else {
            vec![loader, bytes(":preload:")]
        }
    }

    fn require_slot(&mut self, value: Value) -> super::Slot {
        let slot = Rc::new(RefCell::new(value));
        self.roots.slot(&slot);
        if let Some(frame) = self.debug_state.locals.last_mut() {
            frame.materialize();
            Rc::make_mut(&mut frame.bindings).push((Rc::from("(C temporary)"), slot.clone()));
        }
        slot
    }

    // ll_require keeps the entire checked argument in slot 1. Its C
    // string view, truncated at NUL, is the cache key and searcher input.
    pub(super) fn require_argument(&mut self, name: &Value, args: &[Value]) -> super::Slot {
        let value = match args.first() {
            Some(v @ Value::Bytes(_)) => v.clone(),
            _ => name.clone(),
        };
        self.require_slot(value)
    }

    pub(super) fn require_module(&mut self, args: &[Value]) -> Result<Values> {
        let name = self.module_name("require", args.first())?;
        let argument = self.require_argument(&name, args);
        let [package, _, loaded] = self.modules;
        let loaded = self.module_cache("_LOADED", loaded)?;
        self.require_from(|| Value::Table(package), loaded, name, argument)
    }

    fn require_error(&mut self, _slots: impl FnOnce() -> Values, body: Vec<u8>) -> Result<Values> {
        #[cfg(all(feature = "c-host", target_os = "linux"))]
        if self.peer.is_some() {
            return self.host_located_error(_slots(), body);
        }
        let mut message = self.error_location(1).unwrap_or_default();
        message.extend(body);
        self.raise(Value::bytes(message))
    }

    pub(super) fn require_from(
        &mut self,
        package: impl FnOnce() -> Value,
        loaded: Value,
        name: Value,
        argument: super::Slot,
    ) -> Result<Values> {
        let cache = self.require_slot(loaded.clone());
        let cached = self.lookup(loaded.clone(), name.clone());
        #[cfg(all(feature = "c-host", target_os = "linux"))]
        if let Err(message) = &cached
            && self.peer.is_some()
            && self.pending_error.is_none()
            && !matches!(loaded, Value::Table(_))
            && self.metamethod(&loaded, "__index").is_none()
        {
            // A failed getfield leaves its key above the invalid cache.
            // A failed allocation did not push the diagnostic itself.
            let error = self.generated_diagnostic(message);
            let pushed = !self.host_allocation_error(&error);
            self.host_error_frame(|| {
                let mut slots = vec![argument.borrow().clone(), loaded, name];
                if pushed {
                    slots.push(error.clone());
                }
                slots
            })?;
            return self.raise(error);
        }
        let cached = cached?;
        if truth(&cached) {
            return Ok(vec![cached]);
        }
        // A registry or cache __index may have redirected require's
        // upvalue. Resolve it only after the cache miss, like findloader.
        let searchers = self.lookup(package(), bytes("searchers"))?;
        if !matches!(searchers, Value::Table(_)) {
            return self.require_error(
                || vec![argument.borrow().clone(), cache.borrow().clone(), searchers],
                b"'package.searchers' must be a table".to_vec(),
            );
        }
        let searchers = self.require_slot(searchers);
        let marker = self.require_slot(Value::Nil);
        #[cfg(all(feature = "c-host", target_os = "linux"))]
        let token = self.host_search_start()?;
        #[cfg(not(all(feature = "c-host", target_os = "linux")))]
        let token: Option<Value> = None;
        #[cfg(all(feature = "c-host", target_os = "linux"))]
        let hosted = token.is_some();
        marker.replace(match token {
            Some(id) => id,
            None => self.upvalue_ids.get(&marker)?,
        });
        let mut frame = Require {
            argument,
            loaded: cache,
            searchers,
            marker,
            #[cfg(all(feature = "c-host", target_os = "linux"))]
            hosted,
            #[cfg(all(feature = "c-host", target_os = "linux"))]
            promoted: false,
        };
        let result = self.find_loader(name, &mut frame);
        #[cfg(all(feature = "c-host", target_os = "linux"))]
        if hosted {
            Self::host_search_end()?;
            if frame.promoted {
                // A failed unprotected search retains the promoted box in
                // its live C slot. A later debug.setlocal redirects __close.
                if result.is_err()
                    && self.debug_state.require_base.is_some()
                    && self.debug_state.retry_depth == Some(self.native_depth)
                    && self.debug_state.failed.is_some()
                    && !self.threads.closing_self()
                    && self.threads.peer_failure.as_ref().is_some_and(|failure| {
                        failure.id == self.threads.current && failure.deferred.is_empty()
                    })
                {
                    self.debug_state.require_closers.push(frame.marker);
                    return result;
                }
                return self.unwind(vec![frame.marker], result);
            }
        }
        result
    }

    fn find_loader(&mut self, name: Value, frame: &mut Require) -> Result<Values> {
        let Value::Bytes(ref text) = name else {
            return Err("module name must be a string".into());
        };
        let mut reasons = Vec::new();
        for index in 1.. {
            self.tick()?;
            let Value::Table(searchers) = *frame.searchers.borrow() else {
                return Err("table expected".into());
            };
            let searcher = self.get(searchers, Value::Int(index));
            if searcher == Value::Nil {
                break;
            }
            #[cfg(all(feature = "c-host", target_os = "linux"))]
            let rejected = self.rejected_searcher(&searcher);
            let found = self.call(searcher, vec![name.clone()]);
            #[cfg(all(feature = "c-host", target_os = "linux"))]
            if let Err(message) = &found
                && let Some(chain) = rejected
            {
                let error = self.take_protected_error(message);
                let pushed = !self.host_allocation_error(&error);
                let marker = frame.promoted.then_some(4);
                if self.host_error_with_marker(marker, || {
                    let mut slots = vec![
                        frame.argument.borrow().clone(),
                        frame.loaded.borrow().clone(),
                        frame.searchers.borrow().clone(),
                        frame.marker.borrow().clone(),
                    ];
                    slots.extend(chain);
                    slots.push(name.clone());
                    if pushed {
                        slots.push(error.clone());
                    }
                    slots
                })? {
                    // Reset now owns the promoted box through API slot four.
                    frame.promoted = false;
                }
                return self.raise(error);
            }
            let found = found?;
            match at(&found, 0) {
                func @ (Value::Function(_) | Value::Native(_)) => {
                    let data = self.require_slot(at(&found, 1));
                    // Drop the cell borrows before callbacks. The loader may
                    // change its caller's slots independently of its arguments.
                    let args = vec![frame.argument.borrow().clone(), data.borrow().clone()];
                    let result = self.call(func, args)?;
                    let value = at(&result, 0);
                    let loaded = || frame.loaded.borrow().clone();
                    if value != Value::Nil {
                        self.assign_value(loaded(), Key::shared(text.clone()), value)?;
                    }
                    let mut module = self.lookup(loaded(), name.clone())?;
                    if module == Value::Nil {
                        module = Value::Bool(true);
                        self.assign_value(loaded(), Key::shared(text.clone()), module.clone())?;
                    }
                    // The last two slots rotate into the return transfer.
                    if let Some(locals) = self.debug_state.locals.last_mut() {
                        Rc::make_mut(&mut locals.bindings).pop();
                    }
                    return Ok(vec![module, data.borrow().clone()]);
                }
                reason @ (Value::Bytes(_) | Value::Int(_) | Value::Float(_)) => {
                    #[cfg(all(feature = "c-host", target_os = "linux"))]
                    if frame.hosted {
                        self.host_search_step(&frame.marker, &mut frame.promoted, Some(reason))?;
                        continue;
                    }
                    reasons.extend_from_slice(b"\n\t");
                    reasons.extend_from_slice(&super::render(&reason));
                }
                _ => {}
            }
        }
        #[cfg(all(feature = "c-host", target_os = "linux"))]
        if frame.hosted {
            self.host_search_step(&frame.marker, &mut frame.promoted, None)?;
        }
        let message = frame.marker.borrow().clone();
        #[cfg(all(feature = "c-host", target_os = "linux"))]
        let reasons = match &message {
            Value::Bytes(text) if frame.hosted => text.as_slice(),
            _ => reasons.as_slice(),
        };
        #[cfg(not(all(feature = "c-host", target_os = "linux")))]
        let reasons = reasons.as_slice();
        let mut error = b"module '".to_vec();
        error.extend_from_slice(text);
        error.extend_from_slice(b"' not found:");
        error.extend_from_slice(crate::stdlib::option_name(reasons));
        self.require_error(
            || {
                vec![
                    frame.argument.borrow().clone(),
                    frame.loaded.borrow().clone(),
                    frame.searchers.borrow().clone(),
                    message,
                ]
            },
            error,
        )
    }
}

impl Lua {
    /// Resolve a module using this VM's current require function, then
    /// assign the first returned value to the requested global.
    pub fn require_as(&mut self, module: &[u8], global: &[u8]) -> Result<()> {
        let require = self.get(0, Value::bytes(b"require".to_vec()));
        let result = self.call(require, vec![Value::bytes(module.to_vec())]);
        if let Ok(values) = &result {
            self.set(
                0,
                Key::bytes(global.to_vec()),
                values.first().cloned().unwrap_or(Value::Nil),
            );
        }
        self.collect_after_chunk(&[]);
        result.map(|_| ())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn initial_config_and_string_library_match_the_host() -> Result<()> {
        let expected = format!("{}\n;\n?\n!\n-\n", std::path::MAIN_SEPARATOR);
        let values = Lua::new().run(b"return package.config, ('abc'):upper()")?;
        assert_eq!(values, [bytes(&expected), bytes("ABC")]);
        Ok(())
    }

    #[test]
    fn searchers_stay_unopened_until_first_use() -> Result<()> {
        let mut vm = Lua::new();
        let Value::Table(id) = vm.get_literal(vm.modules[0], b"searchers") else {
            panic!("missing searchers")
        };
        vm.run(b"assert(require('math') == math); collectgarbage()")?;
        assert!(super::super::TableSlot::get(&vm.tables[id]).is_none());
        vm.run(
            br#"
            local searchers = package.searchers
            assert(type(searchers[1]) == "function")
            package.preload.first = function() return 17 end
            assert(require("first") == 17)
            searchers[1] = function() return function() return 23 end end
            assert(require("second") == 23)
            "#,
        )?;
        Ok(())
    }

    #[test]
    fn only_first_require_returns_loader_data() -> Result<()> {
        let mut vm = Lua::new();
        vm.run(
            br#"
            package.preload.example = function(name, origin)
                return { name = name, origin = origin }
            end
            local m, origin = require("example")
            assert(m.name == "example" and m.origin == origin and origin == ":preload:")
            assert(select('#', require("example")) == 1)
            assert(require("math") == math)
        "#,
        )?;
        vm.run(b"assert(require('example') == package.loaded.example)")?;
        Ok(())
    }

    #[test]
    fn module_names_paths_and_binary_reasons() -> Result<()> {
        let source = br#"
            local function fail(expected, call, ...)
                local ok, err = pcall(call, ...)
                assert(not ok and err == expected, err)
            end
            local entries = package.searchers
            do
                local cache={}
                local loader=function(name,data)
                    assert(name=="later" and data==41)
                    local n,v=debug.getlocal(2,5)
                    assert(n=="(C temporary)" and v==41 and debug.getlocal(2,6)==nil)
                    assert(debug.setlocal(2,2,cache)=="(C temporary)")
                    assert(debug.setlocal(2,5,{x=56})=="(C temporary)")
                    collectgarbage()
                    return 73
                end
                local nextset={[2]=function(k)
                    assert(k=="fresh")
                    local n,v=debug.getlocal(2,4)
                    assert(n=="(C temporary)" and type(v)=="userdata")
                    return loader,41
                end}
                package.searchers={function(k)
                    assert(k=="fresh")
                    local n,v=debug.getlocal(2,1)
                    assert(n=="(C temporary)" and v=="fresh\0tail")
                    n,v=debug.getlocal(2,2)
                    assert(n=="(C temporary)" and v==package.loaded)
                    n,v=debug.getlocal(2,3)
                    assert(n=="(C temporary)" and v==package.searchers)
                    n,v=debug.getlocal(2,4)
                    assert(n=="(C temporary)" and type(v)=="userdata" and debug.getlocal(2,5)==nil)
                    assert(debug.setlocal(2,1,"later")=="(C temporary)")
                    assert(debug.setlocal(2,3,nextset)=="(C temporary)")
                    collectgarbage()
                    return "miss"
                end}
                local v,d=require("fresh\0tail", "discarded")
                assert(v==73 and d.x==56 and cache.fresh==73 and package.loaded.fresh==nil)
                package.searchers={function(k) return function(name) return name end end}
                assert(require("raw\0suffix")=="raw\0suffix" and package.loaded.raw=="raw\0suffix")
                assert(require(53)=="53")
            end
            package.searchers = entries
            local value, why, kind = package.loadlib("unavailable", "*")
            assert(value == nil and kind == "absent")
            assert(why == "dynamic libraries not enabled; check your Lua installation")
            fail("bad argument #2 to 'package.loadlib' (string expected, got no value)", package.loadlib, "x")
            fail("bad argument #1 to 'require' (string expected, got no value)", require)
            fail("bad argument #1 to 'package.searchpath' (string expected, got boolean)", package.searchpath, false, "")
            fail("bad argument #2 to 'package.searchpath' (string expected, got no value)", package.searchpath, "x")
            fail("bad argument #2 to 'package.searchpath' (string expected, got no value)", package.searchpath)
            fail("bad argument #4 to 'package.searchpath' (string expected, got boolean)", package.searchpath, nil, nil, false, true)
            fail("bad argument #3 to 'package.searchpath' (string expected, got boolean)", package.searchpath, "x", "", false)
            fail("bad argument #4 to 'package.searchpath' (string expected, got boolean)", package.searchpath, "x", "", nil, false)
            package.path, package.cpath = false, false
            fail("'package.path' must be a string", entries[2], "x")
            fail("'package.cpath' must be a string", entries[3], "x")
            package.path, package.cpath = 473, 491
            assert(entries[2]("x") == "no file '473'")
            assert(entries[3]("x") == "no file '491'")
            package.path, package.cpath = "A?\0B?", "C?\0D?"
            assert(entries[2]("x") == "no file 'Ax'")
            assert(entries[3]("x") == "no file 'Cx'")
            package.preload["42"] = function(name) return name end
            assert(require(42) == "42")
            assert(require("42\0more") == "42")
            package.searchers = false
            fail("'package.searchers' must be a table", require, "z")
            package.searchers = {}
            fail("module 'z' not found:", require, "z")
            package.searchers = {function() return 43 end, function() return "\254a\0b" end}
            fail("module 'z\255' not found:\n\t43\n\t\254a", require, "z\255")
        "#;
        let proto = crate::codegen::compile_chunk(source, b"=pkg")?;
        for strip in [None, Some(false), Some(true)] {
            let mut vm = Lua::new();
            vm.set_file_loader(|_| Err("not found".into()));
            if let Some(strip) = strip {
                vm.run_bytecode(&crate::chunk::dump(&proto, strip)?)?;
            } else {
                vm.run_script_named(source, &[], b"=pkg")?;
            }
        }
        Ok(())
    }

    #[test]
    fn require_uses_live_registry_until_the_cache_is_selected() -> Result<()> {
        let source = br#"
            local r=debug.getregistry()
            local original,preload=r._LOADED,r._PRELOAD
            local cache={old=17}
            local calls=0
            local function lookup(_,name)
                calls=calls+1
                assert(name=="hit")
                return function(k,data)
                    assert(k==name and data==":preload:")
                    r._LOADED={hit=29}
                    collectgarbage()
                    return 23
                end
            end
            r._LOADED=cache
            r._PRELOAD=setmetatable({},{__index=lookup})
            assert(require("old")==17 and calls==0)
            local v,source=require("hit")
            assert(v==23 and cache.hit==23 and source==":preload:")
            assert(require("hit")==29 and calls==1)
            assert(package.loaded==original and package.preload==preload)
            r._LOADED=nil
            local ok,why=pcall(require,"absent")
            assert(not ok and why=="attempt to index a nil value",why)
            local mt=getmetatable(r)
            setmetatable(r,{__index=function(t,k)
                if k=="_LOADED" then return cache end
                if k=="_PRELOAD" then return {once=function() return 31 end} end
            end})
            r._PRELOAD=nil
            assert(require("once")==31 and cache.once==31)
            setmetatable(r,mt)
            r._LOADED,r._PRELOAD=original,preload
        "#;
        Lua::new().run(source)?;
        let proto = crate::codegen::compile_chunk(source, b"=registry")?;
        for strip in [false, true] {
            Lua::new().run_bytecode(&crate::chunk::dump(&proto, strip)?)?;
        }
        Ok(())
    }

    #[test]
    fn custom_searcher_and_missing_modules() -> Result<()> {
        Lua::new().run(
            br#"
            assert(not pcall(require, "missing"))
            package.searchers[2] = function(name)
                return function(key, value) package.loaded[key] = value end, 42
            end
            assert(require("answer") == 42)
        "#,
        )?;
        Ok(())
    }

    #[test]
    fn only_opted_in_loaders_can_search() -> Result<()> {
        let mut vm = Lua::new();
        vm.run(b"assert(package.searchpath == nil and package.searchers[2] == nil)")?;
        vm.set_file_loader(|path| match path {
            Some(b"dir/a/b.lua") => Ok(b"return 1".to_vec()),
            Some(b"a.b.lua") => Ok(b"return 2".to_vec()),
            _ => Err("denied".into()),
        });
        vm.run(
            br#"
            local search = package.searchpath
            assert(search("a::b", "?.lua;dir/?.lua", "::", "/") == "dir/a/b.lua")
            assert(search("a.b", "?.lua", "") == "a.b.lua")
            assert(search("missing;a.b", "?.lua", "") == "a.b.lua")
            assert(search("missingXa.b", "?.lua", "X", ";") == "a.b.lua")
            local _, misses = search("a;;b", "x?y")
            assert(misses == "no file 'xa'\n\tno file ''\n\tno file 'by'")
            local path, message = search("x", "?.lua;?/init.lua")
            assert(path == nil and message == "no file 'x.lua'\n\tno file 'x/init.lua'")
            assert(not pcall(require, "missing"))
        "#,
        )?;
        Ok(())
    }

    #[test]
    fn require_uses_first_file_and_caches_result() -> Result<()> {
        let mut vm = Lua::new();
        let reads = std::rc::Rc::new(std::cell::Cell::new(0));
        let count = reads.clone();
        vm.set_file_loader(move |path| {
            count.set(count.get() + 1);
            match path {
                Some(b"lib/example.lua") => {
                    Ok(b"#!/lua\nlocal name, path = ...; return name .. path".to_vec())
                }
                Some(b"lib/broken.lua") => Ok(b"local =".to_vec()),
                Some(b"broken.lua") => Ok(b"return 9".to_vec()),
                _ => Err("not found".into()),
            }
        });
        vm.run(
            br#"
            package.path = "lib/?.lua;?.lua"
            local value, path = require("example")
            assert(path == "lib/example.lua" and value == "example" .. path)
            assert(select('#', require("example")) == 1)
            assert(not pcall(require, "broken"))
            package.preload.test = function() return 42 end
            assert(require("test") == 42)
        "#,
        )?;
        assert_eq!(reads.get(), 2);
        Ok(())
    }
}
