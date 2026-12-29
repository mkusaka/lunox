//! Table metatables. Metamethod lookup itself must always use raw access.
use super::{Key, Lua, Result, Value, at, binary, bytes, render, table_id, truth, unary};

impl Lua {
    pub(super) fn metamethod(&self, v: &Value, field: &str) -> Option<Value> {
        let Value::Table(id) = v else { return None };
        let mt = *self.metatables.get(id)?;
        self.tables[mt].get(&Key::bytes(field.as_bytes().to_vec())).cloned()
    }

    pub(super) fn metatable_of(&self, value: &Value) -> Value {
        if let Value::Table(id) = value
            && let Some(&mt) = self.metatables.get(id)
        {
            return self.metamethod(value, "__metatable").unwrap_or(Value::Table(mt));
        }
        Value::Nil
    }

    pub(super) fn stringify(&mut self, v: &Value) -> Result<Vec<u8>> {
        if let Some(method) = self.metamethod(v, "__tostring") {
            match self.call(method, vec![v.clone()])?.into_iter().next() {
                Some(Value::Bytes(s)) => Ok(std::rc::Rc::unwrap_or_clone(s)),
                _ => Err("'__tostring' must return a string".into()),
            }
        } else if let (Value::Table(id), Some(Value::Bytes(name))) = (v, self.metamethod(v, "__name")) {
            let mut name = std::rc::Rc::unwrap_or_clone(name);
            name.extend_from_slice(format!(": {id:#x}").as_bytes());
            Ok(name)
        } else {
            Ok(render(v))
        }
    }

    pub(super) fn lookup(&mut self, mut base: Value, key: Value) -> Result<Value> {
        for _ in 0..2000 {
            if matches!(base, Value::Bytes(_)) {
                base = self.get(0, bytes("string"));
            }
            let id = table_id(base.clone())?;
            let raw = self.get(id, key.clone());
            if raw != Value::Nil {
                return Ok(raw);
            }
            match self.metamethod(&base, "__index") {
                None => return Ok(Value::Nil),
                Some(f @ (Value::Function(_) | Value::Native(_))) => {
                    return Ok(at(&self.call(f, vec![base, key])?, 0));
                }
                Some(other) => base = other,
            }
        }
        Err("'__index' chain too long".into())
    }

    pub(super) fn assign(&mut self, mut id: usize, key: Key, value: Value) -> Result<()> {
        for _ in 0..2000 {
            let method = if self.tables[id].contains_key(&key) {
                None
            } else {
                self.metamethod(&Value::Table(id), "__newindex")
            };
            match method {
                None => {
                    self.set(id, key, value);
                    return Ok(());
                }
                Some(f @ (Value::Function(_) | Value::Native(_))) => {
                    self.call(f, vec![Value::Table(id), key.value(), value])?;
                    return Ok(());
                }
                Some(other) => id = table_id(other)?,
            }
        }
        Err("'__newindex' chain too long".into())
    }

    pub(super) fn unary_op(&mut self, op: &str, value: Value) -> Result<Value> {
        let event = match op {
            "#" => "__len",
            "-" => "__unm",
            "~" => "__bnot",
            _ => return unary(op, value),
        };
        if let Some(method) = self.metamethod(&value, event) {
            return Ok(at(&self.call(method, vec![value.clone(), value])?, 0));
        }
        match (op, value) {
            ("#", Value::Table(id)) => Ok(Value::Int(self.len(id))),
            (_, v) => unary(op, v),
        }
    }

    pub(super) fn binary_op(&mut self, op: &str, mut a: Value, mut b: Value) -> Result<Value> {
        if !matches!(a, Value::Table(_)) && !matches!(b, Value::Table(_)) {
            return binary(op, a, b);
        }
        if matches!(op, ">" | ">=") {
            std::mem::swap(&mut a, &mut b);
        }
        let event = match op {
            "==" | "~=" if a == b || !matches!((&a, &b), (Value::Table(_), Value::Table(_))) => {
                return binary(op, a, b);
            }
            "==" | "~=" => "__eq",
            "<" | ">" => "__lt",
            "<=" | ">=" => "__le",
            "+" => "__add",
            "-" => "__sub",
            "*" => "__mul",
            "/" => "__div",
            "//" => "__idiv",
            "^" => "__pow",
            "%" => "__mod",
            "&" => "__band",
            "|" => "__bor",
            "~" => "__bxor",
            "<<" => "__shl",
            ">>" => "__shr",
            ".." => "__concat",
            _ => return binary(op, a, b),
        };
        let Some(f) = self.metamethod(&a, event).or_else(|| self.metamethod(&b, event)) else {
            return binary(op, a, b);
        };
        let result = at(&self.call(f, vec![a, b])?, 0);
        Ok(match event {
            "__eq" | "__lt" | "__le" => Value::Bool(truth(&result) != (op == "~=")),
            _ => result,
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn raw_access_and_metamethods() -> Result<()> {
        let mut lua = Lua::new();
        lua.run(br#"
            local methods = {}
            function methods:sum(n) return self.x+n end
            obj = setmetatable({x=7}, {
                __index=methods,
                __newindex=function(t,k,v) rawset(t,k,v*2) end,
                __len=function(t) return t.x end,
                __add=function(t,n) return t.x+n end,
                __call=function(t,n) return t:sum(n) end,
                __tostring=function(t) return 'test' end
            })
        "#)?;
        lua.run(br#"
            obj.y=3
            assert(obj.y==6 and obj(4)==11 and #obj==7 and obj+2==9)
            assert(rawlen(obj)==0 and rawget(obj,'sum')==nil)
            assert(tostring(obj)=='test')
        "#)?;
        Ok(())
    }

    #[test]
    fn metatable_protection_and_index_cycle() -> Result<()> {
        Lua::new().run(br#"
            local t={}
            setmetatable(t,{__index=t,__metatable=false})
            assert(getmetatable(t)==false)
            assert(not pcall(setmetatable,t,{}))
            assert(not pcall(function() return t.x end))
        "#)?;
        Ok(())
    }
}
