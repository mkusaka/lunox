//! Only direct reads of a named vararg parameter can use the argument
//! slice. Escapes, capture, writes, and shadowing keep the real table.
use crate::compiler::{Block, Expr, Stmt};

pub(crate) fn indexed_only(name: &str, body: &Block) -> bool {
    if name.is_empty() || name == "_ENV" {
        return false;
    }
    let expr = |e: &Expr| read(name, e);
    let block = |b: &Block| indexed_only(name, b);
    let distinct = |names: &[String]| names.iter().all(|n| n != name);
    body.iter().all(|stmt| match stmt {
        Stmt::Local(names, values)
        | Stmt::CloseLocal(names, values, _)
        | Stmt::Global(names, values) => distinct(names) && values.iter().all(expr),
        Stmt::Assign(targets, values) => {
            targets
                .iter()
                .all(|e| matches!(e, Expr::Var(v) if v != name))
                && values.iter().all(expr)
        }
        Stmt::LocalFunction(..) => false,
        Stmt::Call(e) => expr(e),
        Stmt::Return(values) => values.iter().all(expr),
        Stmt::Do(b) => block(b),
        Stmt::If(branches, other) => {
            branches.iter().all(|(e, b)| expr(e) && block(b)) && block(other)
        }
        Stmt::While(e, b) | Stmt::Repeat(b, e) => expr(e) && block(b),
        Stmt::For(n, start, end, step, b) => {
            n != name && expr(start) && expr(end) && expr(step) && block(b)
        }
        Stmt::ForIn(names, values, b) => distinct(names) && values.iter().all(expr) && block(b),
        Stmt::Break | Stmt::Goto(_) | Stmt::Label(_) => true,
    })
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
        Expr::Function(..) => false,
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
