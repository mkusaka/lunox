//! Resolve lexical names only when a Lua operation fails or calls a function.
use super::{Env, Expr, Lua, Rc, Value};
use crate::stdlib::type_name;

pub(super) fn symbol<'a>(env: &Env, expr: &'a Expr) -> Option<(&'a str, &'static str)> {
    match expr {
        Expr::Var(name) => {
            let kind = if !env.locals.contains_key(name) {
                "global"
            } else if env
                .captured
                .as_ref()
                .and_then(|f| f.locals.get(name))
                .is_some_and(|slot| Rc::ptr_eq(slot, &env.locals[name]))
            {
                "upvalue"
            } else {
                "local"
            };
            Some((name.as_str(), kind))
        }
        Expr::Index(_, key) => match key.as_ref() {
            Expr::Bytes(key) => str::from_utf8(key).ok().map(|s| (s, "field")),
            _ => None,
        },
        Expr::Method(_, name, _, _) => Some((name.as_str(), "method")),
        Expr::Paren(inner) => symbol(env, inner),
        _ => None,
    }
}

fn describe(message: String, env: &Env, expr: &Expr) -> String {
    let Some((name, kind)) = symbol(env, expr) else {
        return message;
    };
    if message == "number has no integer representation" {
        format!("number ({kind} '{name}') has no integer representation")
    } else if message.ends_with(" value") {
        format!("{message} ({kind} '{name}')")
    } else {
        message
    }
}

impl Lua {
    pub(super) fn context(&self, message: String, env: &Env, expr: &Expr) -> String {
        let message = describe(message, env, expr);
        if let Some(prefix) = super::debug::statement_location(env).or_else(|| self.error_location(0)) {
            format!("{}{message}", String::from_utf8_lossy(&prefix))
        } else {
            message
        }
    }

    pub(super) fn check_callable(&self, value: &Value) -> Result<(), String> {
        if matches!(value, Value::Function(_) | Value::Native(_))
            || self.metamethod(value, "__call").is_some()
        {
            Ok(())
        } else {
            Err(format!("attempt to call a {} value", type_name(value)))
        }
    }
}
