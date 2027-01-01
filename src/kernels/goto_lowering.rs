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
    #[cfg(verus_keep_ghost)]
    pub(crate) marked: Ghost<Option<usize>>,
    #[cfg(verus_keep_ghost)]
    pub(crate) origins: Ghost<Seq<SiteOrigin>>,
    #[cfg(verus_keep_ghost)]
    pub(crate) declaration: Ghost<Seq<char>>,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Label {
    #[inline]
    #[cfg_attr(verus_keep_ghost, verus_spec(
        requires names_position(position@,old(self).declaration@,code.len() as int),
        ensures final(self).marked@==Some(code.len()),
            final(self).pc as int==layout_map(position@.layout)[position@.path],
            final(self).declaration@==old(self).declaration@, final(self).level==old(self).level,
            final(self).jumps@==old(self).jumps@, final(self).origins@==old(self).origins@,
            *final(last_label_pc)==if code.len()>*old(last_label_pc) {code.len()} else {*old(last_label_pc)},
    ))]
    pub(crate) fn mark(
        &mut self,
        code: &[u32],
        last_label_pc: &mut usize,
        #[cfg(verus_keep_ghost)] position: Ghost<LabelPosition>,
    ) {
        self.mark_pc(code, last_label_pc);
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(
        ensures final(self).pc==code.len(), final(self).level==old(self).level,
            final(self).jumps@==old(self).jumps@, final(self).origins@==old(self).origins@,
            final(self).marked@==Some(code.len()), final(self).declaration@==old(self).declaration@,
            *final(last_label_pc)==if code.len()>*old(last_label_pc) {code.len()} else {*old(last_label_pc)},
    ))]
    pub(crate) fn mark_pc(&mut self, code: &[u32], last_label_pc: &mut usize) {
        let pc = code.len();
        self.pc = pc;
        #[cfg(verus_keep_ghost)]
        {
            self.marked = verus_exec_expr!(Ghost(Some(pc)));
        }
        if pc > *last_label_pc {
            *last_label_pc = pc;
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(
        requires origin@.pc==pc,
        ensures final(self).pc==old(self).pc, final(self).level==old(self).level,
            final(self).jumps@==old(self).jumps@.push(pc), final(self).marked@==old(self).marked@,
            final(self).origins@==old(self).origins@.push(origin@), final(self).declaration@==old(self).declaration@,
    ))]
    pub(crate) fn record(&mut self, pc: usize, #[cfg(verus_keep_ghost)] origin: Ghost<SiteOrigin>) {
        self.jumps.push(pc);
        #[cfg(verus_keep_ghost)]
        {
            self.origins = verus_exec_expr!(Ghost(self.origins@.push(origin@)));
        }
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
    ensures out.is_ok() ==> label_plan(out.unwrap()@,body@,repeat,top as int)
        && forall |owner:usize| #[trigger] pending_scope(out.unwrap()@,owner,0),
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
                    #[cfg(verus_keep_ghost)]
                    marked: verus_exec_expr!(Ghost(None)),
                    #[cfg(verus_keep_ghost)]
                    origins: verus_exec_expr!(Ghost(Seq::empty())),
                    #[cfg(verus_keep_ghost)]
                    declaration: verus_exec_expr!(Ghost(name@)),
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
    requires hash_map_inv(old(labels)), origin@.name==name@, origin@.pc==pc,
    ensures hash_map_inv(final(labels)), out.is_ok()==has_label(old(labels)@,name@),
        out.is_ok() ==> recorded_name(old(labels)@,final(labels)@,name@,pc)
            && recorded_origin(old(labels)@,final(labels)@,origin@),
))]
pub(crate) fn record_named_goto(
    labels: &mut std::collections::HashMap<String, Label>,
    name: String,
    pc: usize,
    #[cfg(verus_keep_ghost)] origin: Ghost<SiteOrigin>,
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
                label.record(
                    pc,
                    #[cfg(verus_keep_ghost)]
                    origin,
                );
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
                assert(recorded_origin(before,after,origin@)) by {
                    assert forall |k:String| before.dom().contains(k) && k@==needle implies
                        (#[trigger] after[k]).origins@==before[k].origins@.push(origin@)
                        && after[k].marked@==before[k].marked@
                        && after[k].declaration@==before[k].declaration@ by {
                        if k!=key { assert(!k.eq_spec(&key)); }
                    }
                }
            }
            Ok(())
        }
        std::collections::hash_map::Entry::Vacant(_) => failure("missing label"),
    }
}

#[inline]
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    requires scope<old(scopes).len(), hash_map_inv(&old(scopes)@[scope as int]),
        origin@.name==name@, origin@.pc==pc, origin@.scope==scope, origin@.depth==old(scopes).len(),
        origin@.level<=origin@.top, resolved_level(old(scopes)@,name@,Some((scope,origin@.level))),
        pending_scope(old(scopes)@[scope as int]@,scope,pc as int),
    ensures final(scopes)@.len()==old(scopes)@.len(),
        forall |i:int| 0<=i<old(scopes).len() && i!=scope ==> #[trigger] final(scopes)@[i]==old(scopes)@[i],
        out.is_ok() ==> recorded_origin(old(scopes)@[scope as int]@,final(scopes)@[scope as int]@,origin@)
            && recorded_name(old(scopes)@[scope as int]@,final(scopes)@[scope as int]@,name@,pc)
            && pending_scope(final(scopes)@[scope as int]@,scope,pc+1),
))]
pub(crate) fn record_scoped_goto(
    scopes: &mut [std::collections::HashMap<String, Label>],
    scope: usize,
    name: String,
    pc: usize,
    #[cfg(verus_keep_ghost)] origin: Ghost<SiteOrigin>,
) -> Result<()> {
    #[cfg(verus_keep_ghost)]
    proof_decl! { let ghost before=scopes@[scope as int]@; let ghost needle=name@; }
    #[cfg(verus_keep_ghost)]
    proof! {
        broadcast use {group_hash_axioms, vstd::laws_eq::group_laws_eq};
        reveal(resolved_level);
        let key=choose |k:String| #[trigger] before.contains_key(k) && k@==needle && before[k].level==origin@.level;
        assert forall |k:String| before.contains_key(k) && k@==needle implies (#[trigger] before[k]).level==origin@.level by {
            if k!=key { assert(!k.eq_spec(&key)); }
        }
        assert forall |p:String,q:String| before.contains_key(p) && before.contains_key(q) && p@==needle && q@==needle implies p==q by {
            if p!=q { assert(!p.eq_spec(&q)); }
        }
    }
    record_named_goto(
        &mut scopes[scope],
        name,
        pc,
        #[cfg(verus_keep_ghost)]
        origin,
    )?;
    #[cfg(verus_keep_ghost)]
    proof! { recorded_preserves_scope(before,scopes@[scope as int]@,origin@); }
    Ok(())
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

// The map's iteration order is irrelevant: each JMP belongs to one label.
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    requires hash_map_inv(&labels), pending_scope(labels@,owner@,old(code).len() as int),
        forall |key:String| labels@.dom().contains(key) ==> (#[trigger] labels@[key]).marked@.is_some(),
        forall |key:String,i:int| labels@.dom().contains(key) && 0<=i<labels@[key].jumps.len() ==>
            start<=#[trigger] labels@[key].jumps@[i],
    ensures out.is_ok() ==> patched_scope(old(code)@,final(code)@,labels@.kv_pairs()),
))]
#[cfg_attr(verus_keep_ghost, verifier::loop_isolation(false))]
pub(crate) fn patch_labels(
    labels: std::collections::HashMap<String, Label>,
    code: &mut [u32],
    start: usize,
    #[cfg(verus_keep_ghost)] owner: Ghost<usize>,
) -> Result<()> {
    #[cfg(verus_keep_ghost)]
    proof! {
        broadcast use group_hash_axioms;
        finished_scope(labels@,owner@,code@,start);
    }
    #[cfg(verus_keep_ghost)]
    proof_decl! { let ghost pairs = labels@.kv_pairs(); }
    let mut iter = labels.into_iter();
    #[cfg(verus_keep_ghost)]
    proof_decl! { let ghost order = iter.remaining(); let ghost mut n = 0nat; }
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(order.take(0).to_set() =~= Set::empty());
        assert(patched_scope(old(code)@,code@,order.take(0).to_set()));
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant n<=order.len(), order.no_duplicates(), order.to_set()==pairs,
            iter.remaining()==order.skip(n as int), scope_sites(pairs,old(code)@,start),
            patched_scope(old(code)@,code@,order.take(n as int).to_set()),
        decreases order.len()-n,
    ))]
    loop {
        #[cfg(verus_keep_ghost)]
        proof_decl! { let ghost before=code@; }
        let label = {
            let Some((_key, label)) = iter.next() else {
                #[cfg(verus_keep_ghost)]
                proof! {
                    assert(n==order.len());
                    assert(order.take(n as int) =~= order);
                    assert(patched_scope(old(code)@,code@,pairs));
                }
                return Ok(());
            };
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(n<order.len());
                assert((_key,label)==order[n as int]);
                assert(pairs.contains(order[n as int]));
            }
            label
        };
        label.patch(code, start)?;
        #[cfg(verus_keep_ghost)]
        proof! {
            patch_scope_next(old(code)@,before,code@,order,n,pairs,start);
            n = n + 1;
        }
    }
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
