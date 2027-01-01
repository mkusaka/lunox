//! Reserve and patch one lexical label's gotos.
#[cfg(verus_keep_ghost)]
use super::*;
#[cfg(not(verus_keep_ghost))]
use crate::{
    codegen::{Generator, Result, failure},
    compiler::{Block, Stmt},
    kernels::emitter::jump,
    opcode::Opcode as Op,
};

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) struct Label {
    pub(crate) level: usize,
    pub(crate) pc: usize,
    pub(crate) jumps: Vec<usize>,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Label {
    #[cfg_attr(verus_keep_ghost, verus_spec(
        ensures final(self).pc==pc, final(self).level==old(self).level,
            final(self).jumps@==old(self).jumps@,
            *final(last_label_pc)==if pc>*old(last_label_pc) {pc} else {*old(last_label_pc)},
    ))]
    pub(crate) fn mark(&mut self, pc: usize, last_label_pc: &mut usize) {
        self.pc = pc;
        if pc > *last_label_pc {
            *last_label_pc = pc;
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(
        ensures final(self).pc==old(self).pc, final(self).level==old(self).level,
            final(self).jumps@==old(self).jumps@.push(pc),
    ))]
    pub(crate) fn record(&mut self, pc: usize) {
        self.jumps.push(pc);
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(out =>
        requires forall |i:int| 0<=i<self.jumps.len() ==> start<=#[trigger] self.jumps@[i]<old(code).len(),
        ensures out.is_ok() ==> patched_label(old(code)@,final(code)@,self.jumps@,self.pc as int),
    ))]
    pub(crate) fn patch(&self, code: &mut [u32], start: usize) -> Result<()> {
        patch_label(code, &self.jumps, start, self.pc)
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    ensures repeat ==> out==body.len(), !repeat ==> last_statement(body@,out as int),
))]
fn label_limit(body: &Block, repeat: bool) -> usize {
    if repeat {
        return body.len();
    }
    let mut i = body.len();
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant !repeat, i<=body.len(), forall |j:int| i<=j<body.len() ==> #[trigger] body@[j] is Label,
        decreases i,
    ))]
    while i != 0 {
        let at = i - 1;
        if !matches!(body[at], Stmt::Label(_)) {
            return at;
        }
        i = at;
    }
    0
}

#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    ensures out.is_ok() ==> label_plan(out.unwrap()@,body@,repeat,top as int),
))]
pub(crate) fn collect_labels(
    body: &Block,
    top: usize,
    repeat: bool,
) -> Result<std::collections::HashMap<String, Label>> {
    #[cfg(verus_keep_ghost)]
    proof! { broadcast use {group_hash_axioms, vstd::laws_eq::group_laws_eq}; }
    let mut labels = std::collections::HashMap::new();
    let mut level = top;
    let limit = label_limit(body, repeat);
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i<=body.len(), level==top+declared_slots(body@,i as nat),
            limits_labels(body@,repeat,limit as int), hash_map_inv(&labels),
            predeclared(labels@,body@,i as int,top as int,limit as int),
        decreases body.len()-i,
    ))]
    while i < body.len() {
        let n = match &body[i] {
            Stmt::Local(names, _) | Stmt::CloseLocal(names, _, _) => names.len(),
            Stmt::LocalFunction(_, _) => 1,
            Stmt::Label(name) => {
                let at = if i < limit { level } else { top };
                let label = Label {
                    level: at,
                    pc: 0,
                    jumps: Vec::new(),
                };
                if labels.insert(name.clone(), label).is_some() {
                    return failure("duplicate label");
                }
                0
            }
            _ => 0,
        };
        let Some(next) = level.checked_add(n) else {
            return failure("too many locals");
        };
        level = next;
        i += 1;
    }
    #[cfg(verus_keep_ghost)]
    proof! { planned(labels@,body@,repeat,top as int,limit as int); }
    Ok(labels)
}

#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    requires forall |i:int| 0<=i<scopes.len() ==> hash_map_inv(#[trigger] &scopes@[i]),
    ensures match out {
        Some(i) => i<scopes.len() && has_label(scopes@[i as int]@,name@)
            && forall |j:int| i<j<scopes.len() ==> !has_label(#[trigger] scopes@[j]@,name@),
        None => forall |j:int| 0<=j<scopes.len() ==> !has_label(#[trigger] scopes@[j]@,name@),
    },
))]
pub(crate) fn label_scope(
    scopes: &[std::collections::HashMap<String, Label>],
    name: &str,
) -> Option<usize> {
    let mut n = scopes.len();
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant n<=scopes.len(),
            forall |i:int| 0<=i<scopes.len() ==> hash_map_inv(#[trigger] &scopes@[i]),
            forall |i:int| n<=i<scopes.len() ==> !has_label(#[trigger] scopes@[i]@,name@),
        decreases n,
    ))]
    while n != 0 {
        let i = n - 1;
        if scopes[i].contains_key(name) {
            return Some(i);
        }
        n = i;
    }
    None
}

#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    requires forall |i:int| 0<=i<scopes.len() ==> hash_map_inv(#[trigger] &scopes@[i]),
    ensures resolved_level(scopes@,name@,out),
))]
pub(crate) fn goto_level(
    scopes: &[std::collections::HashMap<String, Label>],
    name: &str,
) -> Option<(usize, usize)> {
    #[cfg(verus_keep_ghost)]
    proof! { broadcast use {group_hash_axioms, vstd::laws_eq::group_laws_eq}; }
    let scope = label_scope(scopes, name)?;
    let label = scopes[scope].get(name)?;
    Some((scope, label.level))
}

#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    requires hash_map_inv(old(labels)),
    ensures out.is_ok()==has_label(old(labels)@,name@),
        out.is_ok() ==> recorded_name(old(labels)@,final(labels)@,name@,pc),
))]
pub(crate) fn record_named_goto(
    labels: &mut std::collections::HashMap<String, Label>,
    name: String,
    pc: usize,
) -> Result<()> {
    #[cfg(verus_keep_ghost)]
    proof! { broadcast use {group_hash_axioms, vstd::laws_eq::group_laws_eq}; }
    #[cfg(verus_keep_ghost)]
    proof_decl! { let ghost before=labels@; let ghost needle=name@; }
    match labels.entry(name) {
        std::collections::hash_map::Entry::Occupied(entry) => {
            #[cfg(verus_keep_ghost)]
            proof_decl! { let ghost key=entry.spec_key(); let ghost previous=entry.value(); let ghost mut new_value=previous; }
            {
                let label = entry.into_mut();
                label.record(pc);
                #[cfg(verus_keep_ghost)]
                proof! { new_value=*label; }
            }
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(key@==needle);
                assert(before.dom().contains(key));
                assert(previous==before[key]);
                assert(new_value.level==previous.level && new_value.pc==previous.pc && new_value.jumps@==previous.jumps@.push(pc));
                let after=labels@;
                assert(after==before.insert(key,new_value));
                assert(after.dom() =~= before.dom());
                assert forall |k:String| before.dom().contains(k) implies {
                    let updated=#[trigger] after[k];
                    if k@==needle { updated.level==before[k].level && updated.pc==before[k].pc
                        && updated.jumps@==before[k].jumps@.push(pc) }
                    else { updated==before[k] }
                } by {
                    if k@==needle && key!=k { assert(!k.eq_spec(&key)); }
                }
                assert(recorded_name(before,after,needle,pc));
            }
            Ok(())
        }
        std::collections::hash_map::Entry::Vacant(_) => failure("missing label"),
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    requires forall |i:int| 0<=i<jumps.len() ==> start<=#[trigger] jumps@[i]<old(code).len(),
    ensures out.is_ok() ==> patched_label(old(code)@,final(code)@,jumps@,target as int),
))]
pub(crate) fn patch_label(
    code: &mut [u32],
    jumps: &[usize],
    start: usize,
    target: usize,
) -> Result<()> {
    let mut i = 0;
    #[cfg(verus_keep_ghost)]
    proof! { assert(jumps@.take(0) =~= Seq::<usize>::empty()); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i<=jumps.len(),
            forall |j:int| 0<=j<jumps.len() ==> start<=#[trigger] jumps@[j]<old(code).len(),
            patched_label(old(code)@,code@,jumps@.take(i as int),target as int),
        decreases jumps.len()-i,
    ))]
    while i < jumps.len() {
        let pc = jumps[i];
        debug_assert!(pc >= start);
        let word = jump(pc, target)?;
        #[cfg(verus_keep_ghost)]
        proof_decl! { let ghost before=code@; }
        code[pc] = word;
        #[cfg(verus_keep_ghost)]
        proof! { patch_next(old(code)@,before,code@,jumps@,i as int,target as int); }
        i += 1;
    }
    #[cfg(verus_keep_ghost)]
    proof! { assert(jumps@.take(i as int) =~= jumps@); }
    Ok(())
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Generator<'_> {
    #[cfg_attr(verus_keep_ghost, verus_spec(out =>
        requires sane(old(self)@),
        ensures out.is_ok() ==> goto_words(old(self)@,final(self)@,level as int,out.unwrap() as int),
            level>old(self)@.top ==> out.is_err(),
    ))]
    pub(crate) fn reserve_goto(&mut self, level: usize) -> Result<usize> {
        if level > self.top {
            return failure("goto enters a local scope");
        }
        #[cfg(verus_keep_ghost)]
        proof! { same(self@); }
        if level < self.top {
            self.emit(Op::Close, level, 0, 0)?;
        }
        #[cfg(verus_keep_ghost)]
        proof_decl! { let ghost before=self@; }
        let pc = self.reserve_jump()?;
        #[cfg(verus_keep_ghost)]
        proof_decl! { let ghost branched=self@; }
        if level == self.top {
            self.emit(Op::Close, 0, 1, 0)?;
        }
        #[cfg(verus_keep_ghost)]
        proof! { emitted_goto(old(self)@,before,branched,self@,level as int,pc as int); }
        Ok(pc)
    }
}
