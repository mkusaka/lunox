//! In-memory Lua module searchers. There is no implicit host filesystem access.
use super::{Key, Lua, Result, Value, Values, at, bytes, truth};

impl Lua {
    pub(super) fn open_package(&mut self) {
        let package = self.alloc();
        let preload = self.alloc();
        let loaded = self.alloc();
        let searchers = self.alloc();
        self.set(0, Key::Bytes(b"package".to_vec()), Value::Table(package));
        self.set(0, Key::Bytes(b"require".to_vec()), Value::Native("require"));
        for (name, id) in [("preload", preload), ("loaded", loaded), ("searchers", searchers)] {
            self.set(package, Key::Bytes(name.as_bytes().to_vec()), Value::Table(id));
        }
        for name in ["_G", "package", "math", "table", "string", "utf8"] {
            self.set(loaded, Key::Bytes(name.as_bytes().to_vec()), self.get(0, bytes(name)));
        }
        self.set(searchers, Key::Int(1), Value::Native("package.preloader"));
        self.modules = [package, preload, loaded];
    }

    pub(super) fn preload_searcher(&self, name: Value) -> Values {
        let loader = self.get(self.modules[1], name);
        if loader == Value::Nil {
            vec![bytes("no field package.preload")]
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
        let Value::Table(searchers) = self.get(package, bytes("searchers")) else {
            return Err("package.searchers must be a table".into());
        };
        let mut reasons = vec![format!("module '{}' not found", String::from_utf8_lossy(text))];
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
                    self.set(loaded, Key::Bytes(text.clone()), module.clone());
                    return Ok(vec![module, data]);
                }
                Value::Bytes(reason) => reasons.push(String::from_utf8_lossy(&reason).into_owned()),
                _ => {}
            }
        }
        Err(reasons.join("\n\t"))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn only_first_require_returns_loader_data() -> Result<()> {
        let mut vm = Lua::new();
        vm.run(br#"
            package.preload.example = function(name, origin)
                return { name = name, origin = origin }
            end
            local m, origin = require("example")
            assert(m.name == "example" and m.origin == origin and origin == ":preload:")
            assert(select("#", require("example")) == 1)
            assert(require("math") == math)
        "#)?;
        vm.run(b"assert(require('example') == package.loaded.example)")?;
        Ok(())
    }

    #[test]
    fn custom_searcher_and_missing_modules() -> Result<()> {
        Lua::new().run(br#"
            assert(not pcall(require, "missing"))
            package.searchers[2] = function(name)
                return function(key, value) package.loaded[key] = value end, 42
            end
            assert(require("answer") == 42)
        "#)?;
        Ok(())
    }
}
