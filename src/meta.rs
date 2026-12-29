//! Table metatables. Metamethod lookup itself must always use raw access.
use super::{Key, Lua, Result, Value, at, binary, bytes, render, truth, unary};

/// The register VM can suspend at a metamethod and continue the original
/// instruction with its results. Tree evaluation resolves it immediately.
pub(super) enum Operation {
    Ready(Value),
    Call(Value, Vec<Value>, &'static str),
}

impl Operation {
    pub(super) fn finish(self, vm: &mut Lua) -> Result<Value> {
        match self {
            Self::Ready(v) => Ok(v),
            Self::Call(f, args, event) => {
                Ok(at(&vm.call_named(f, args, Some((event, "metamethod")))?, 0))
            }
        }
    }
}

fn index_error(v: &Value) -> String {
    let kind = match v {
        Value::Nil => "nil",
        Value::Bool(_) => "boolean",
        Value::Int(_) | Value::Float(_) => "number",
        Value::Function(_) | Value::Native(_) => "function",
        Value::Bytes(_) => "string",
        Value::Thread(_) => "thread",
        Value::Table(_) => "table",
        Value::Userdata(_) | Value::UpvalueId(_) => "userdata",
    };
    format!("attempt to index a {kind} value")
}

// A Lua state has one metatable per primitive type. Numbers and
// functions each share one slot across both internal representations.
fn primitive(v: &Value) -> usize {
    match v {
        Value::Nil => 0,
        Value::Bool(_) => 1,
        Value::Int(_) | Value::Float(_) => 2,
        Value::Bytes(_) => 3,
        Value::Native(_) | Value::Function(_) => 4,
        Value::Thread(_) => 5,
        Value::UpvalueId(_) => 6,
        Value::Table(_) | Value::Userdata(_) => unreachable!("tables have individual metatables"),
    }
}

impl Lua {
    pub(super) fn init_string_metatable(&mut self) {
        let mt = self.alloc();
        self.set(
            mt,
            Key::bytes(b"__index".to_vec()),
            self.get(0, bytes("string")),
        );
        self.set_raw_metatable(&bytes(""), Some(mt));
    }

    pub(super) fn raw_metatable(&self, v: &Value) -> Option<usize> {
        match v {
            Value::Table(id) | Value::Userdata(id) => self.metatables.get(id).copied(),
            _ => self.primitive_metatables[primitive(v)],
        }
    }

    pub(super) fn set_raw_metatable(&mut self, v: &Value, mt: Option<usize>) {
        match v {
            Value::Table(id) | Value::Userdata(id) => match mt {
                Some(mt) => self.install_metatable(*id, mt),
                None => {
                    self.metatables.remove(id);
                }
            },
            _ => self.primitive_metatables[primitive(v)] = mt,
        }
    }

    pub(super) fn metamethod(&self, v: &Value, field: &str) -> Option<Value> {
        let mt = self.raw_metatable(v)?;
        self.tables[mt]
            .get(&Key::bytes(field.as_bytes().to_vec()))
            .cloned()
    }

    pub(super) fn metatable_of(&self, value: &Value) -> Value {
        match self.raw_metatable(value) {
            Some(mt) => self
                .metamethod(value, "__metatable")
                .unwrap_or(Value::Table(mt)),
            None => Value::Nil,
        }
    }

    pub(super) fn stringify(&mut self, v: &Value) -> Result<Vec<u8>> {
        if let Some(method) = self.metamethod(v, "__tostring") {
            match self.call(method, vec![v.clone()])?.into_iter().next() {
                Some(Value::Bytes(s)) => Ok(std::rc::Rc::unwrap_or_clone(s)),
                _ => Err("'__tostring' must return a string".into()),
            }
        } else if let (Value::Table(id) | Value::Userdata(id), Some(Value::Bytes(name))) =
            (v, self.metamethod(v, "__name"))
        {
            let mut name = std::rc::Rc::unwrap_or_clone(name);
            name.extend_from_slice(format!(": {id:#x}").as_bytes());
            Ok(name)
        } else {
            Ok(render(v))
        }
    }

    pub(super) fn lookup(&mut self, base: Value, key: Value) -> Result<Value> {
        self.lookup_op(base, key)?.finish(self)
    }

    pub(super) fn lookup_op(&self, mut base: Value, key: Value) -> Result<Operation> {
        for _ in 0..2000 {
            if let Value::Table(id) = base {
                let raw = self.get(id, key.clone());
                if raw != Value::Nil {
                    return Ok(Operation::Ready(raw));
                }
            }
            match self.metamethod(&base, "__index") {
                None if matches!(base, Value::Table(_)) => return Ok(Operation::Ready(Value::Nil)),
                None => return Err(index_error(&base)),
                Some(f @ (Value::Function(_) | Value::Native(_))) => {
                    return Ok(Operation::Call(f, vec![base, key], "index"));
                }
                Some(other) => base = other,
            }
        }
        Err("'__index' chain too long".into())
    }

    pub(super) fn assign(&mut self, id: usize, key: Key, value: Value) -> Result<()> {
        self.assign_value(Value::Table(id), key, value)
    }

    pub(super) fn assign_value(&mut self, base: Value, key: Key, value: Value) -> Result<()> {
        self.assign_op(base, key, value)?.finish(self).map(|_| ())
    }

    pub(super) fn assign_op(
        &mut self,
        mut base: Value,
        key: Key,
        value: Value,
    ) -> Result<Operation> {
        for _ in 0..2000 {
            if let Value::Table(id) = base
                && self.tables[id].contains_key(&key)
            {
                self.set(id, key, value);
                return Ok(Operation::Ready(Value::Nil));
            }
            match self.metamethod(&base, "__newindex") {
                None => {
                    let Value::Table(id) = base else {
                        return Err(index_error(&base));
                    };
                    self.set(id, key, value);
                    return Ok(Operation::Ready(Value::Nil));
                }
                Some(f @ (Value::Function(_) | Value::Native(_))) => {
                    return Ok(Operation::Call(
                        f,
                        vec![base, key.value(), value],
                        "newindex",
                    ));
                }
                Some(other) => base = other,
            }
        }
        Err("'__newindex' chain too long".into())
    }

    pub(super) fn unary_op(&mut self, op: &str, value: Value) -> Result<Value> {
        self.prepare_unary(op, value)?.finish(self)
    }

    pub(super) fn prepare_unary(&self, op: &str, value: Value) -> Result<Operation> {
        if matches!(
            (op, &value),
            ("#", Value::Bytes(_)) | ("-" | "~", Value::Int(_) | Value::Float(_))
        ) {
            return unary(op, value).map(Operation::Ready);
        }
        let event = match op {
            "#" => "__len",
            "-" => "__unm",
            "~" => "__bnot",
            _ => return unary(op, value).map(Operation::Ready),
        };
        if let Some(method) = self.metamethod(&value, event) {
            return Ok(Operation::Call(
                method,
                vec![value.clone(), value],
                &event[2..],
            ));
        }
        match (op, value) {
            ("#", Value::Table(id)) => Ok(Value::Int(self.len(id))),
            (_, v @ (Value::Table(_) | Value::Userdata(_) | Value::UpvalueId(_))) => {
                unary(op, v.clone()).map_err(|err| self.operand_message(err, &v))
            }
            (_, v) => unary(op, v),
        }
        .map(Operation::Ready)
    }

    pub(super) fn binary_op(&mut self, op: &str, a: Value, b: Value) -> Result<Value> {
        let operation = self.prepare_binary(op, a, b)?;
        self.finish_binary(op, operation)
    }

    pub(super) fn finish_binary(&mut self, op: &str, operation: Operation) -> Result<Value> {
        if let Operation::Ready(value) = operation {
            return Ok(value);
        }
        let result = operation.finish(self)?;
        Ok(match op {
            "==" | "<" | ">" | "<=" | ">=" => Value::Bool(truth(&result)),
            "~=" => Value::Bool(!truth(&result)),
            _ => result,
        })
    }

    pub(super) fn prepare_binary(&self, op: &str, mut a: Value, mut b: Value) -> Result<Operation> {
        let number = |v: &Value| matches!(v, Value::Int(_) | Value::Float(_));
        let stringlike = |v: &Value| number(v) || matches!(v, Value::Bytes(_));
        if (number(&a) && number(&b))
            || (op == ".." && stringlike(&a) && stringlike(&b))
            || (matches!(op, "<" | "<=" | ">" | ">=")
                && matches!((&a, &b), (Value::Bytes(_), Value::Bytes(_))))
            || (self.raw_metatable(&a).is_none() && self.raw_metatable(&b).is_none())
        {
            return binary(op, a, b).map(Operation::Ready);
        }
        if matches!(op, ">" | ">=") {
            std::mem::swap(&mut a, &mut b);
        }
        let event = match op {
            "==" | "~=" if a == b || !matches!((&a, &b), (Value::Table(_), Value::Table(_))) => {
                return binary(op, a, b).map(Operation::Ready);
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
            _ => return binary(op, a, b).map(Operation::Ready),
        };
        let Some(f) = self
            .metamethod(&a, event)
            .or_else(|| self.metamethod(&b, event))
        else {
            if matches!(op, ">" | ">=") {
                std::mem::swap(&mut a, &mut b);
            }
            if matches!(op, "<" | ">" | "<=" | ">=") {
                let (left, right) = (self.diagnostic_type(&a), self.diagnostic_type(&b));
                return Err(if left == right {
                    format!("attempt to compare two {left} values")
                } else {
                    format!("attempt to compare {left} with {right}")
                });
            }
            let operand = if stringlike(&a) { &b } else { &a };
            if matches!(
                operand,
                Value::Table(_) | Value::Userdata(_) | Value::UpvalueId(_)
            ) {
                let value = operand.clone();
                return binary(op, a, b)
                    .map(Operation::Ready)
                    .map_err(|err| self.operand_message(err, &value));
            }
            return binary(op, a, b).map(Operation::Ready);
        };
        self.check_callable(&f)
            .map_err(|err| format!("{err} (metamethod '{}')", &event[2..]))?;
        Ok(Operation::Call(f, vec![a, b], &event[2..]))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn raw_access_and_metamethods() -> Result<()> {
        let mut lua = Lua::new();
        lua.run(
            br#"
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
        "#,
        )?;
        lua.run(
            br#"
            obj.y=3
            assert(obj.y==6 and obj(4)==11 and #obj==7 and obj+2==9)
            assert(rawlen(obj)==0 and rawget(obj,'sum')==nil)
            assert(tostring(obj)=='test')
        "#,
        )?;
        Ok(())
    }

    #[test]
    fn metatable_protection_and_index_cycle() -> Result<()> {
        Lua::new().run(
            br#"
            local t={}
            setmetatable(t,{__index=t,__metatable=false})
            assert(getmetatable(t)==false)
            assert(not pcall(setmetatable,t,{}))
            assert(not pcall(function() return t.x end))
        "#,
        )?;
        Ok(())
    }

    #[test]
    fn shared_primitive_metatables_survive_collection() -> Result<()> {
        let mut vm = Lua::new();
        vm.run(
            br#"
            debug.setmetatable(1, {__index=function(n,k) return n+k end})
            debug.setmetatable(false, {__newindex={}})
            debug.setmetatable(nil, {__add=function(a,b) return (a or 0)+(b or 0) end})
            collectgarbage()
        "#,
        )?;
        vm.run(
            br#"
            assert((1.5)[2]==3.5 and getmetatable(1)==getmetatable(1.5))
            local v=true
            v.k=42
            assert(getmetatable(false).__newindex.k==42)
            assert(nil+1==1 and 1+nil==1)
            debug.setmetatable(1.5,nil)
            assert(getmetatable(1)==nil)
            getmetatable("").__band=function() return 77 end
            assert(("x" & 9)==77)
        "#,
        )?;
        Ok(())
    }
}
