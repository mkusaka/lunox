//! Resolve side-effect-free calls without a temporary debug frame. Resolve
//! bindings anew on every call, including after a collector callback.
use super::{Env, Expr, Key, Lua, Value, Values, bytes};

impl Lua {
    pub(super) fn simple_string_call(
        &self,
        env: &Env,
        target: &Expr,
        args: &[Expr],
    ) -> Option<Values> {
        let [Expr::Var(arg)] = args else { return None };
        let input = env.locals.get(arg)?.borrow();
        if !matches!(*input, Value::Bytes(_)) {
            return None;
        }
        let raw = |name: &str| {
            if let Some(slot) = env.locals.get(name) {
                return Some(slot.borrow().clone());
            }
            let Value::Table(id) = *env.locals.get("_ENV")?.borrow() else {
                return None;
            };
            Some(self.get(id, bytes(name)))
        };
        // Never execute an __index here. If the field isn't present the
        // ordinary path must invoke any metamethod exactly once.
        let callee = match target {
            Expr::Var(name) => raw(name)?,
            Expr::Index(base, key) => {
                let (Expr::Var(name), Expr::Bytes(field)) = (base.as_ref(), key.as_ref()) else {
                    return None;
                };
                let Value::Table(id) = raw(name)? else {
                    return None;
                };
                self.tables[id].get(&Key::Bytes(field.clone()))?.clone()
            }
            _ => return None,
        };
        let Value::Native(op @ ("string.lower" | "string.upper" | "string.reverse" | "string.len")) =
            callee
        else {
            return None;
        };
        // Use the standard implementation. Lua::eval still accounts for
        // string allocations and roots the adjusted result as usual.
        crate::stdlib::call(op, vec![input.clone()]).ok()
    }
}
