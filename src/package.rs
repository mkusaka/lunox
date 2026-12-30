//! Lua module searchers. There is no implicit host filesystem access.
use super::{Key, Lua, Result, Value, Values, at, bytes, truth};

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

fn string_arg(value: Option<Value>, default: Option<&[u8]>) -> Result<Vec<u8>> {
    match value {
        Some(Value::Bytes(data)) => Ok(std::rc::Rc::unwrap_or_clone(data)),
        Some(n @ (Value::Int(_) | Value::Float(_))) => Ok(super::render(&n)),
        None | Some(Value::Nil) if default.is_some() => Ok(default.unwrap_or_default().to_vec()),
        _ => Err("string expected".into()),
    }
}

impl Lua {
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
            self.tick()?;
            let candidate = replace(template, b"?", &transformed)?;
            let reader = self.file_loader.as_ref().ok_or("file loading disabled")?;
            if let Ok(data) = reader(Some(&candidate)) {
                if !self.input_fits(data.len()) {
                    return Err("file data limit exceeded".into());
                }
                return Ok(Search::Found(candidate, data));
            }
            if !message.is_empty() {
                message.extend_from_slice(b"\n\t");
            }
            message.extend_from_slice(b"no file '");
            message.extend_from_slice(&candidate);
            message.push(b'\'');
        }
        Ok(Search::Missing(Value::bytes(message)))
    }

    pub(super) fn search_path(&mut self, args: Values) -> Result<Values> {
        let mut args = args.into_iter();
        let name = string_arg(args.next(), None)?;
        let path = string_arg(args.next(), None)?;
        let sep = string_arg(args.next(), Some(b"."))?;
        let dir = string_arg(args.next(), Some(std::path::MAIN_SEPARATOR_STR.as_bytes()))?;
        Ok(match self.find_module(&name, &path, &sep, &dir)? {
            Search::Found(filename, _) => vec![Value::bytes(filename)],
            Search::Missing(reason) => vec![Value::Nil, reason],
        })
    }

    // Generic Lua still searches cpath before reporting that dynamic
    // linking is disabled. Never load, decode or execute these bytes.
    pub(super) fn native_searcher(&mut self, name: Value, root: bool) -> Result<Values> {
        let name = string_arg(Some(name), None)?;
        let key = if root {
            // The all-in-one searcher only handles submodules. The candidate
            // uses the first segment, but diagnostics retain the full name.
            let Some(dot) = name.iter().position(|&b| b == b'.') else {
                return Ok(Vec::new());
            };
            &name[..dot]
        } else {
            name.as_slice()
        };
        let path = string_arg(Some(self.get_literal(self.modules[0], b"cpath")), None)
            .map_err(|_| "package.cpath must be a string")?;
        if path.is_empty() {
            return Ok(vec![bytes("no file ''")]);
        }
        let dir = std::path::MAIN_SEPARATOR_STR.as_bytes();
        match self.find_module(key, &path, b".", dir)? {
            Search::Missing(reason) => Ok(vec![reason]),
            Search::Found(filename, _) => Err(format!(
                "error loading module '{}' from file '{}':\n\tdynamic libraries not enabled; check your Lua installation",
                String::from_utf8_lossy(&name),
                String::from_utf8_lossy(&filename)
            )),
        }
    }

    pub(super) fn file_searcher(&mut self, name: Value) -> Result<Values> {
        let name = string_arg(Some(name), None)?;
        let Value::Bytes(path) = self.get_literal(self.modules[0], b"path") else {
            return Err("package.path must be a string".into());
        };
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
                        self.raise(Value::bytes(
                            [
                                b"error loading module '".as_slice(),
                                &name,
                                b"' from file '",
                                &filename,
                                b"':\n\t",
                                &reason,
                            ]
                            .concat(),
                        ))
                    }
                    loader => Ok(vec![loader, Value::bytes(filename)]),
                }
            }
        }
    }
}

impl Lua {
    pub(super) fn open_package(&mut self, libraries: super::BuiltinIds, io: usize) {
        let package = self.alloc();
        let preload = self.alloc();
        let loaded = self.alloc();
        // The preloader is a native scalar without any GC references.
        // Cached require calls need only package.loaded.
        let searchers = self.tables.len();
        self.tables.push(super::TableSlot::new(|| {
            let mut table = super::Table::new();
            table.install_array([Value::Native("package.preloader")]);
            table
        }));
        let table: &mut super::Table = &mut self.tables[package];
        table.reserve_fields(7);
        for (name, id) in [
            ("preload", preload),
            ("loaded", loaded),
            ("searchers", searchers),
        ] {
            table.install_field(name.as_bytes(), Value::Table(id));
        }
        let config = [std::path::MAIN_SEPARATOR_STR, "\n;\n?\n!\n-\n"].concat();
        table.install_field(b"loadlib", Value::Native("package.loadlib"));
        table.install_field(b"config", Value::bytes(config.into_bytes()));
        table.install_field(b"cpath", bytes(""));
        table.install_field(b"path", bytes("./?.lua;./?/init.lua"));

        let globals: &mut super::Table = &mut self.tables[0];
        globals.install_field(b"package", Value::Table(package));
        globals.install_field(b"require", Value::Native("require"));
        let cache: &mut super::Table = &mut self.tables[loaded];
        cache.reserve_fields(9);
        for (name, id) in [
            ("_G", 0),
            ("io", io),
            ("debug", libraries.debug),
            ("coroutine", libraries.coroutine),
            ("package", package),
            ("math", libraries.math),
            ("table", libraries.table),
            ("string", libraries.string),
            ("utf8", libraries.utf8),
        ] {
            cache.install_field(name.as_bytes(), Value::Table(id));
        }
        self.modules = [package, preload, loaded];
    }

    pub(super) fn preload_searcher(&self, name: Value) -> Values {
        let loader = self.get(self.modules[1], name.clone());
        if loader == Value::Nil {
            vec![bytes(&format!(
                "no field package.preload['{}']",
                String::from_utf8_lossy(&super::render(&name))
            ))]
        } else {
            vec![loader, bytes(":preload:")]
        }
    }

    pub(super) fn require_module(&mut self, name: Value) -> Result<Values> {
        let Value::Bytes(ref text) = name else {
            return Err("module name must be a string".into());
        };
        let [package, _, loaded] = self.modules;
        let cached = self.get(loaded, name.clone());
        if truth(&cached) {
            return Ok(vec![cached]);
        }
        let Value::Table(searchers) = self.get_literal(package, b"searchers") else {
            return Err("package.searchers must be a table".into());
        };
        self.roots.value(&Value::Table(searchers));
        let mut reasons = vec![format!(
            "module '{}' not found:",
            String::from_utf8_lossy(text)
        )];
        for index in 1.. {
            self.tick()?;
            let searcher = self.get(searchers, Value::Int(index));
            if searcher == Value::Nil {
                break;
            }
            let found = self.call(searcher, vec![name.clone()])?;
            match at(&found, 0) {
                func @ (Value::Function(_) | Value::Native(_)) => {
                    let data = at(&found, 1);
                    let result = self.call(func, vec![name.clone(), data.clone()])?;
                    let mut module = at(&result, 0);
                    if module == Value::Nil {
                        module = self.get(loaded, name.clone());
                        if module == Value::Nil {
                            module = Value::Bool(true);
                        }
                    }
                    self.set(loaded, Key::shared(text.clone()), module.clone());
                    return Ok(vec![module, data]);
                }
                Value::Bytes(reason) => reasons.push(String::from_utf8_lossy(&reason).into_owned()),
                _ => {}
            }
        }
        Err(reasons.join("\n\t"))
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
