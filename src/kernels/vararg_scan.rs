//! The named rest parameter may stay positional if its table cannot escape.
#[cfg(verus_keep_ghost)]
use super::*;
#[cfg(not(verus_keep_ghost))]
use crate::{
    compiler::{Block, Expr, Stmt},
    kernels::closure_lowering::child_vararg_flags,
};

#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    requires forall |i:int| 0<=i<items.len() ==> #[trigger] check.requires((&items@[i],)),
    ensures result ==> forall |i:int| 0<=i<items.len() ==> #[trigger] check.ensures((&items@[i],),true),
))]
fn all<T>(items: &[T], check: &impl Fn(&T) -> bool) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i<=items.len(),
            forall |j:int| 0<=j<i ==> #[trigger] check.ensures((&items@[j],),true),
            forall |j:int| 0<=j<items.len() ==> #[trigger] check.requires((&items@[j],)),
        decreases items.len()-i,
    ))]
    while i < items.len() {
        if !check(&items[i]) {
            return false;
        }
        i += 1;
    }
    true
}

macro_rules! every {
    ($items:expr, $root:expr, |$item:ident : $ty:ty| $check:expr, [$($safe:tt)*]) => {{
        let items = $items;
        #[cfg(verus_keep_ghost)]
        let predicate = verus_exec_expr! {
            |$item: &$ty| -> (ok:bool)
                requires decreases_to!($root=>*$item),
                ensures ok ==> $($safe)*,
            { $check }
        };
        #[cfg(not(verus_keep_ghost))]
        let predicate = |$item: &$ty| $check;
        #[cfg(verus_keep_ghost)]
        proof! {
            assert forall |i:int| 0<=i<items.len() implies #[trigger] predicate.requires((&items@[i],)) by {
                assert(decreases_to!($root=>*items));
                assert(decreases_to!(*items=>items@));
                assert(decreases_to!(items@=>items@[i]));
            }
        }
        let accepted = all(items, &predicate);
        #[cfg(verus_keep_ghost)]
        proof! {
            assert forall |i:int| #![trigger items@[i]] 0<=i<items.len() && accepted implies
                { let $item = &items@[i]; $($safe)* } by {
                assert(predicate.ensures((&items@[i],),true));
            }
        }
        accepted
    }};
}

macro_rules! expressions {
    ($name:expr, $items:expr, $root:expr) => {
        every!($items, $root, |item: Expr| read($name, item), [confined_expr($name@,*item)])
    };
}

#[cfg_attr(verus_keep_ghost, verus_spec(found => ensures found==mentions(name@,names@)))]
fn mentions_name(name: &str, names: &[String]) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i<=names.len(), forall |j:int| 0<=j<i ==> (#[trigger] names@[j])@!=name@,
        decreases names.len()-i,
    ))]
    while i < names.len() {
        if names[i].as_str() == name {
            return true;
        }
        i += 1;
    }
    false
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok =>
    ensures ok ==> name@.len()>0 && confined_block(name@,*body,None),
))]
pub(crate) fn indexed_only(name: &str, body: &Block) -> bool {
    !name.is_empty() && scan(name, body, None)
}

#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    ensures child_vararg_choice(
        match variadic {Some(n)=>Some(n@),None=>None},
        match out.0 {Some(n)=>Some(n@),None=>None},out.1,*body),
))]
pub(crate) fn select_child_vararg<'a>(
    variadic: Option<&'a str>,
    body: &Block,
) -> (Option<&'a str>, u8) {
    let indexed = match variadic {
        Some(name) if indexed_only(name, body) => Some(name),
        _ => None,
    };
    (indexed, child_vararg_flags(variadic, indexed.is_some()))
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok =>
    ensures ok==shadows(name@,*stmt),
))]
fn shadows_here(name: &str, stmt: &Stmt) -> bool {
    match stmt {
        Stmt::Local(names, _) | Stmt::CloseLocal(names, _, _) => mentions_name(name, names),
        Stmt::LocalFunction(local, _) => local.as_str() == name,
        _ => false,
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok =>
    ensures ok ==> confined_block(name@,*body,if let Some(e)=test { Some(*e) } else { None }),
    decreases body,
))]
fn scan(name: &str, body: &Block, test: Option<&Expr>) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i<=body.len(),
            forall |j:int| 0<=j<i ==> !shadows(name@,#[trigger] body@[j]),
            forall |j:int| 0<=j<i ==> confined_stmt(name@,#[trigger] body@[j]),
        decreases body.len()-i,
    ))]
    while i < body.len() {
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(decreases_to!(*body=>body@));
            assert(decreases_to!(body@=>body@[i as int]));
        }
        let stmt = &body[i];
        if !check_stmt(name, stmt) {
            return false;
        }
        if shadows_here(name, stmt) {
            #[cfg(verus_keep_ghost)]
            proof! { hidden_after_shadow(name@,*body,i as int,if let Some(e)=test {Some(*e)} else {None}); }
            return true;
        }
        i += 1;
    }
    match test {
        Some(expr) => read(name, expr),
        None => true,
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok =>
    ensures ok ==> confined_stmt(name@,*stmt),
    decreases stmt,
))]
fn check_stmt(name: &str, stmt: &Stmt) -> bool {
    match stmt {
        Stmt::Local(_, values) | Stmt::CloseLocal(_, values, _) | Stmt::Return(values) => {
            expressions!(name, values, *stmt)
        }
        Stmt::LocalFunction(local, rhs) => local.as_str() == name || read(name, rhs),
        Stmt::Global(_, values) => name != "_ENV" && expressions!(name, values, *stmt),
        Stmt::Assign(targets, values) => {
            every!(targets,*stmt,|e:Expr| check_target(name,e),[confined_target(name@,*e)])
                && expressions!(name, values, *stmt)
        }
        Stmt::Call(e) => read(name, e),
        Stmt::Do(body) => scan(name, body, None),
        Stmt::If(branches, other) => {
            every!(branches,*stmt,|pair:(Expr,Block)| {
                read(name,&pair.0) && scan(name,&pair.1,None)
            },[confined_expr(name@,pair.0) && confined_block(name@,pair.1,None)])
                && scan(name, other, None)
        }
        Stmt::While(e, body) => read(name, e) && scan(name, body, None),
        Stmt::Repeat(body, e) => scan(name, body, Some(e)),
        Stmt::For(local, first, last, step, body) => {
            read(name, first)
                && read(name, last)
                && read(name, step)
                && (local.as_str() == name || scan(name, body, None))
        }
        Stmt::ForIn(names, values, body) => {
            expressions!(name, values, *stmt)
                && (mentions_name(name, names) || scan(name, body, None))
        }
        Stmt::Break | Stmt::Goto(_) | Stmt::Label(_) => true,
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok =>
    ensures ok ==> confined_target(name@,*expr),
    decreases expr,
))]
fn check_target(name: &str, expr: &Expr) -> bool {
    match expr {
        Expr::Var(local) => local.as_str() != name,
        Expr::Index(base, key) => read(name, base) && read(name, key),
        _ => false,
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures ok==named(name@,*expr)))]
fn binds_name(name: &str, expr: &Expr) -> bool {
    match expr {
        Expr::Var(local) => local.as_str() == name,
        _ => false,
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok =>
    ensures ok ==> confined_expr(name@,*expr),
    decreases expr,
))]
fn read(name: &str, expr: &Expr) -> bool {
    match expr {
        Expr::Var(local) => local.as_str() != name,
        Expr::Index(base, key) => (binds_name(name, base) || read(name, base)) && read(name, key),
        Expr::Paren(e) | Expr::Unary(_, e) => read(name, e),
        Expr::Binary(_, a, b, _) => read(name, a) && read(name, b),
        Expr::Table(items) => every!(items,*expr,|item:(Option<Expr>,Expr)| {
            (match &item.0 {Some(k)=>read(name,k),None=>true}) && read(name,&item.1)
        }, [optional_confined(name@,item.0) && confined_expr(name@,item.1)]),
        Expr::Chain(first, steps) => {
            read(name, first)
                && every!(steps,*expr,|step:(&'static str,Expr)| read(name,&step.1),[confined_expr(name@,step.1)])
        }
        Expr::Concat(values) => expressions!(name, values, *expr),
        // The parser propagates captures through intervening functions.
        Expr::Function(_, _, _, lines) => !mentions_name(name, &lines.captures),
        Expr::Call(f, args, _) | Expr::Method(f, _, args, _) => {
            read(name, f) && expressions!(name, args, *expr)
        }
        Expr::Nil
        | Expr::Bool(_)
        | Expr::Int(_)
        | Expr::Float(_)
        | Expr::Bytes(_)
        | Expr::Vararg => true,
    }
}
