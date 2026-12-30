//! String formatting that can call the VM's __tostring metamethod.
use super::{Lua, Result, Value, Values, render};

impl Lua {
    pub(super) fn string_format(&mut self, args: &[Value]) -> Result<Values> {
        let numeric;
        let template = match args.first() {
            Some(Value::Bytes(bytes)) => bytes.as_slice(),
            Some(n @ (Value::Int(_) | Value::Float(_))) => {
                numeric = render(n);
                &numeric
            }
            _ => return Err("string expected".into()),
        };
        let output = crate::stdlib::format::apply_converting(template, &args[1..], |kind, v| {
            if kind != b'p' {
                return self.stringify(v);
            }
            #[cfg(all(feature = "c-host", target_os = "linux"))]
            if self.peer.is_some()
                && let Some(text) = self.host_pointer(v)?
            {
                return Ok(text);
            }
            Ok(crate::stdlib::format::opaque_pointer(v))
        })?;
        Ok(vec![Value::bytes(output)])
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn format_calls_only_string_conversion_metamethods() -> Result<()> {
        Lua::new().run(
            br#"
            local count = 0
            local t = setmetatable({}, {__name="box", __tostring=function()
                count = count + 1
                return "formatted"
            end})
            assert(string.format("%.4s", t) == "form")
            assert(string.format("%p", t) ~= "(null)" and count == 1)
            getmetatable(t).__tostring = nil
            assert(string.format("%.5s", t) == "box: ")
        "#,
        )?;
        Ok(())
    }

    #[test]
    fn opaque_ids_respect_lua_string_reuse() -> Result<()> {
        Lua::new().run(
            br#"
            local function id(v) return string.format("%p", v) end
            local s = string.rep("xyz", 24)
            assert(id(s) == id(s) and id(s) ~= id(string.rep("xyz", 24)))
            assert(id("ab") == id("a" .. "b"))
            assert(id(s) == id(string.gsub(s, "q", "other")))
            assert(id(s) == id(string.gsub(s, "x", function() return false end)))
            assert(id(s) ~= id(string.gsub(s, "x", "x")))
            assert(id(s) ~= id(string.gsub(s, "x", function(c) return c end)))
        "#,
        )?;
        Ok(())
    }
}
