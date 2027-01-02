//! Binding resolution and the runtime check for initialized globals.
#[cfg(verus_keep_ghost)]
use super::*;
#[cfg(not(verus_keep_ghost))]
use crate::{
    codegen::{Generator, Result},
    compiler::{Attribute, Binding, Expr, LocalKind, Stmt},
    opcode::Opcode as Op,
};

#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    ensures out == resolve_inner(bindings@,name@,bindings.len() as nat,None,false),
))]
pub(crate) fn resolve_binding(bindings: &[Binding], name: &str) -> Option<(bool, LocalKind)> {
    let mut wildcard = None;
    let mut strict = false;
    let mut n = bindings.len();
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant n<=bindings.len(),
            resolve_inner(bindings@,name@,n as nat,wildcard,strict)
                == resolve_inner(bindings@,name@,bindings.len() as nat,None,false),
        decreases n,
    ))]
    while n > 0 {
        #[cfg(verus_keep_ghost)]
        proof! { reveal_with_fuel(resolve_inner,2); }
        n -= 1;
        match &bindings[n] {
            Binding::Local(bound, kind) if bound.as_str() == name => {
                return Some((false, kind.clone()));
            }
            Binding::Global(bound, ro) if bound.as_str() == name => {
                return Some((true, global_kind(*ro)));
            }
            Binding::Global(..) => strict = true,
            Binding::Wildcard(ro) if wildcard.is_none() => wildcard = Some(*ro),
            _ => {}
        }
    }
    if name == "_ENV" {
        return Some((false, LocalKind::Mutable));
    }
    if strict && wildcard.is_none() {
        return None;
    }
    Some((true, global_kind(wildcard.unwrap_or(false))))
}

#[cfg_attr(verus_keep_ghost, verus_spec(out => ensures out == kind_for_global(read_only)))]
fn global_kind(read_only: bool) -> LocalKind {
    if read_only {
        LocalKind::ReadOnly
    } else {
        LocalKind::Mutable
    }
}

// Preserve the selected environment explicitly through AST scanning.
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    ensures out == (vararg_env || global && lexical_shadow(bindings@,name@)),
))]
pub(crate) fn explicit_environment(
    bindings: &[Binding],
    name: &str,
    global: bool,
    vararg_env: bool,
) -> bool {
    if vararg_env {
        return true;
    }
    if !global {
        return false;
    }
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant global, !vararg_env, i<=bindings.len(),
            forall |j:int| 0<=j<i ==> !shadows_binding(#[trigger] bindings@[j],name@),
        decreases bindings.len()-i,
    ))]
    while i < bindings.len() {
        if matches!(&bindings[i], Binding::Local(local, _) if local.as_str() == name) {
            #[cfg(verus_keep_ghost)]
            proof! {
                let at=i as int;
                assert(0<=at<bindings@.len());
                assert(shadows_binding(bindings@[at],name@));
                assert(lexical_shadow(bindings@,name@));
            }
            return true;
        }
        i += 1;
    }
    false
}

#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    ensures out is Index, (*out->Index_0) is Var, (*out->Index_0)->Var_0@=="_ENV"@, *out->Index_1==key,
))]
pub(crate) fn environment_index(key: Expr) -> Expr {
    #[cfg(verus_keep_ghost)]
    proof! { reveal_strlit("_ENV"); }
    Expr::Index(Box::new(Expr::Var("_ENV".to_string())), Box::new(key))
}

// The parser has consumed the scopes and attributes, but a plain
// declaration only installs bindings. Its lowered body is empty.
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    ensures final(bindings)@==old(bindings)@+prefix@+seq![last], out is Do,
        out->Do_0@==Seq::<Stmt>::empty(),
))]
pub(crate) fn plain_globals(
    bindings: &mut Vec<Binding>,
    mut prefix: Vec<Binding>,
    last: Binding,
) -> Stmt {
    bindings.append(&mut prefix);
    bindings.push(last);
    Stmt::Do(Vec::new())
}

#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    ensures out == attribute_kind(attr, equals),
))]
pub(crate) fn local_attribute_kind(attr: Attribute, equals: bool) -> LocalKind {
    match attr {
        Attribute::Mutable => LocalKind::Mutable,
        Attribute::Const if equals => LocalKind::Foldable,
        _ => LocalKind::ReadOnly,
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    ensures out == (assignment && direct && !(*kind is Mutable)),
))]
pub(crate) fn rejects_assignment(kind: &LocalKind, assignment: bool, direct: bool) -> bool {
    assignment && direct && !matches!(kind, LocalKind::Mutable)
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Generator<'_> {
    #[cfg_attr(verus_keep_ghost, verus_spec(out =>
        requires sane(old(self)@),
        ensures out.is_ok() ==> emits_global_check(old(self)@,final(self)@,dest as int,key as int),
    ))]
    pub(crate) fn emit_global_check(&mut self, dest: usize, key: usize) -> Result<()> {
        let name_index = if key < 131_071 { key + 1 } else { 0 };
        self.emit_bx(Op::Errnnil, dest, name_index)
    }
}
