//! Only direct reads of a named vararg parameter can use the argument
//! slice. Escapes, captures and writes to the parameter need the table.
use crate::compiler::{Block, Expr, Stmt};

pub(crate) fn indexed_only(name: &str, body: &Block) -> bool {
    !name.is_empty() && scan(name, body, None)
}

fn scan(name: &str, body: &Block, test: Option<&Expr>) -> bool {
    let expr = |e: &Expr| read(name, e);
    let block = |b: &Block| scan(name, b, None);
    let shadows = |names: &[String]| names.iter().any(|n| n == name);
    for stmt in body {
        let safe = match stmt {
            Stmt::Local(names, values) | Stmt::CloseLocal(names, values, _) => {
                // Initializers see the outer parameter. From this point
                // to the block end the new binding hides it, including
                // the condition at the end of a repeat loop.
                if shadows(names) {
                    return values.iter().all(expr);
                }
                values.iter().all(expr)
            }
            Stmt::LocalFunction(local, rhs) => {
                if local == name {
                    return true;
                }
                expr(rhs)
            }
            Stmt::Global(_, values) => name != "_ENV" && values.iter().all(expr),
            Stmt::Return(values) => values.iter().all(expr),
            Stmt::Assign(targets, values) => {
                targets.iter().all(|target| match target {
                    Expr::Var(v) => v != name,
                    Expr::Index(base, key) => expr(base) && expr(key),
                    _ => false,
                }) && values.iter().all(expr)
            }
            Stmt::Call(e) => expr(e),
            Stmt::Do(b) => block(b),
            Stmt::If(branches, other) => {
                branches.iter().all(|(e, b)| expr(e) && block(b)) && block(other)
            }
            Stmt::While(e, b) => expr(e) && block(b),
            Stmt::Repeat(b, e) => scan(name, b, Some(e)),
            Stmt::For(n, start, end, step, b) => {
                expr(start) && expr(end) && expr(step) && (n == name || block(b))
            }
            Stmt::ForIn(names, values, b) => {
                values.iter().all(expr) && (shadows(names) || block(b))
            }
            Stmt::Break | Stmt::Goto(_) | Stmt::Label(_) => true,
        };
        if !safe {
            return false;
        }
    }
    test.is_none_or(expr)
}

fn read(name: &str, expr: &Expr) -> bool {
    let valid = |x: &Expr| read(name, x);
    match expr {
        Expr::Var(n) => n != name,
        Expr::Index(base, key) => {
            (matches!(base.as_ref(), Expr::Var(n) if n == name) || valid(base)) && valid(key)
        }
        Expr::Paren(e) | Expr::Unary(_, e) => valid(e),
        Expr::Binary(_, a, b, _) => valid(a) && valid(b),
        Expr::Table(items) => items
            .iter()
            .all(|(k, v)| k.as_ref().is_none_or(valid) && valid(v)),
        Expr::Chain(first, steps) => valid(first) && steps.iter().all(|(_, e)| valid(e)),
        Expr::Concat(values) => values.iter().all(valid),
        // The parser propagates captures through intervening functions.
        Expr::Function(_, _, _, lines) => !lines.captures.iter().any(|n| n == name),
        Expr::Call(f, args, _) | Expr::Method(f, _, args, _) => valid(f) && args.iter().all(valid),
        Expr::Nil
        | Expr::Bool(_)
        | Expr::Int(_)
        | Expr::Float(_)
        | Expr::Bytes(_)
        | Expr::Vararg => true,
    }
}

#[test]
fn direct_reads_do_not_allocate_a_table() -> Result<(), String> {
    use crate::{Lua, Value, chunk, codegen, compiler};
    let src =
        b"local function f(x,...v) return v[1.0],v.n,v[x],v[0],v[false],... end return f(2,6,7)";
    let proto = codegen::generate(&compiler::compile(src)?)?;
    let data = chunk::dump(&proto, false)?;
    let mut vm = Lua::new();
    vm.set_allocation_budget(Some(0), None);
    let expected = [
        Value::Int(6),
        Value::Int(2),
        Value::Int(7),
        Value::Nil,
        Value::Nil,
        Value::Int(6),
        Value::Int(7),
    ];
    assert_eq!(vm.run(src)?, expected);
    assert_eq!(vm.run_bytecode(&data)?, expected);
    assert!(
        vm.run(b"local function f(...v) return v end return f(1)")
            .is_err()
    );
    Ok(())
}

#[test]
fn indexed_reads_follow_the_declaring_binding() -> Result<(), String> {
    let src = include_bytes!("../tests/lua/hidden-varargs.lua");
    crate::Lua::new().run(src)?;
    let proto = crate::codegen::compile_chunk(src, b"=hidden-varargs")?;
    for strip in [false, true] {
        crate::Lua::new().run_bytecode(&crate::chunk::dump(&proto, strip)?)?;
    }
    Ok(())
}

#[test]
fn limits_count_lexicals_and_argument_temporaries() -> Result<(), String> {
    // The fixture checks each generated function as source and both
    // with and without bytecode debug information.
    crate::Lua::new().run(include_bytes!("../tests/lua/vararg-limit.lua"))?;
    Ok(())
}
