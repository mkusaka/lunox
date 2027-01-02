//! Binding resolution and the runtime check for initialized globals.
#[cfg(verus_keep_ghost)]
use super::*;
#[cfg(not(verus_keep_ghost))]
use crate::{
    codegen::{Generator, Result},
    compiler::{Attribute, Binding, LocalKind, Stmt},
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
        requires sane(old(self)@), dest<old(self)@.stack,
        ensures out.is_ok() ==> emits_global_check(old(self)@,final(self)@,dest as int,key as int)
            && pool_consumers::leaves_pool(final(self)@,pool_consumers::PoolEmission::Diagnostic(old(self)@,dest as int,key as int)),
            out.is_ok() && key<131071 && key<old(self)@.constants.len() ==>
                pool_consumers::selected_at(final(self)@,old(self)@.code.len() as int,
                    pool_consumers::PoolUse::DiagnosticName,old(self)@.constants[key as int]),
    ))]
    pub(crate) fn emit_global_check(&mut self, dest: usize, key: usize) -> Result<()> {
        let name_index = if key < 131_071 { key + 1 } else { 0 };
        self.emit_bx(Op::Errnnil, dest, name_index)?;
        #[cfg(verus_keep_ghost)]
        proof! {
            let a=old(self)@;
            let input=pool_consumers::PoolEmission::Diagnostic(a,dest as int,key as int);
            reveal(prefix);
            pool_consumers::seal_emission(self@,input);
            if key<131071 && key<a.constants.len() {
                pool_consumers::emitted_selection(self@,input,pool_consumers::PoolUse::DiagnosticName,key as int);
            }
        }
        Ok(())
    }
}
