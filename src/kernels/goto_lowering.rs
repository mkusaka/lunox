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
pub(crate) struct Labels {
    pub(crate) entries: Vec<(String, Label)>,
    pub(crate) next_mark: usize,
    pub(crate) frontier: usize,
    #[cfg(verus_keep_ghost)]
    pub(crate) opened: Ghost<usize>,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Label {
    #[inline]
    #[cfg_attr(verus_keep_ghost, verus_spec(
        ensures final(self).pc==code.len(), final(self).level==old(self).level,
            final(self).jumps@==old(self).jumps@, final(self).origins@==old(self).origins@,
            final(self).marked@==Some(code.len()), final(self).declaration@==old(self).declaration@,
            *final(last_label_pc)==if code.len()>*old(last_label_pc) {code.len()} else {*old(last_label_pc)},
    ))]
    pub(crate) fn mark(&mut self, code: &[u32], last_label_pc: &mut usize) {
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
    ensures out.is_ok() ==> label_plan(out.unwrap().entries@,body@,repeat,top as int)
        && out.unwrap().next_mark==0 && out.unwrap().opened@==opened@ && out.unwrap().frontier==top
        && forall |owner:usize| #[trigger] pending_scope(out.unwrap().entries@,owner,0),
))]
pub(crate) fn collect_labels(
    body: &Block,
    top: usize,
    repeat: bool,
    #[cfg(verus_keep_ghost)] opened: Ghost<usize>,
) -> Result<Labels> {
    let mut labels = Vec::new();
    let mut names = std::collections::HashSet::<String>::new();
    #[cfg(verus_keep_ghost)]
    proof! { broadcast use group_hash_axioms; }
    let mut level = top;
    let limit = label_limit(body, repeat);
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i<=body.len(), level==top+declared_slots(body@,i as nat),
            limits_labels(body@,repeat,limit as int),
            predeclared(labels@,body@,i as int,top as int,limit as int),
            hash_set_inv(&names),
            forall |j:int| 0<=j<labels.len() ==> names@.contains((#[trigger] labels@[j]).0),
        decreases body.len()-i,
    ))]
    while i < body.len() {
        #[cfg(verus_keep_ghost)]
        proof_decl! { let ghost before = labels@; let ghost known = names@; }
        let n = match &body[i] {
            Stmt::Local(names, _) | Stmt::CloseLocal(names, _, _) => names.len(),
            Stmt::LocalFunction(_, _) => 1,
            Stmt::Label(name) => {
                if !names.insert(name.clone()) {
                    return failure("duplicate label");
                }
                #[cfg(verus_keep_ghost)]
                proof! { fresh_name(before,known,*name); }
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
                labels.push((name.clone(), label));
                0
            }
            _ => 0,
        };
        #[cfg(verus_keep_ghost)]
        proof! {
            advance_plan(before,labels@,body@,i as int,top as int,limit as int);
            assert forall |j:int| 0<=j<labels.len() implies names@.contains((#[trigger] labels@[j]).0) by {
                if j<before.len() { assert(labels@[j]==before[j]); }
            }
        }
        let Some(next) = level.checked_add(n) else {
            return failure("too many locals");
        };
        level = next;
        i += 1;
    }
    #[cfg(verus_keep_ghost)]
    proof! { planned(labels@,body@,repeat,top as int,limit as int); }
    Ok(Labels {
        entries: labels,
        next_mark: 0,
        frontier: top,
        #[cfg(verus_keep_ghost)]
        opened,
    })
}

#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    ensures start<=labels.len() ==> out.is_some()==has_label(labels@.skip(start as int),name@),
        out.is_some() ==> start<=out.unwrap()<labels.len() && labels@[out.unwrap() as int].0@==name@,
))]
#[inline]
fn find_label(
    labels: &[(String, Label)],
    start: usize,
    name: &str,
    next_mark: Option<usize>,
) -> Option<usize> {
    // Common forward gotos target the next declaration in this block.
    match next_mark {
        Some(i) if start <= i && i < labels.len() && labels[i].0.as_str() == name => {
            #[cfg(verus_keep_ghost)]
            proof! { assert(labels@.skip(start as int)[(i-start) as int]==labels@[i as int]); }
            return Some(i);
        }
        _ => {}
    }
    let mut i = start;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant start<=i, i<=labels.len() || i==start,
            forall |j:int| start<=j<i ==> (#[trigger] labels@[j]).0@!=name@,
        decreases labels.len()-i,
    ))]
    while i < labels.len() {
        if labels[i].0.as_str() == name {
            #[cfg(verus_keep_ghost)]
            proof! { assert(labels@.skip(start as int)[(i-start) as int]==labels@[i as int]); }
            return Some(i);
        }
        i += 1;
    }
    #[cfg(verus_keep_ghost)]
    proof! { assert forall |j:int| 0<=j<labels.len()-start implies
        (#[trigger] labels@.skip(start as int)[j]).0@!=name@ by {
        assert(labels@.skip(start as int)[j]==labels@[j+start]);
    } }
    None
}

#[cfg_attr(verus_keep_ghost, verus_spec(out => ensures resolved_site(scopes@,name@,out)))]
pub(crate) fn goto_site(scopes: &[Labels], name: &str) -> Option<(usize, usize, usize)> {
    let mut n = scopes.len();
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant n<=scopes.len(), forall |j:int| n<=j<scopes.len() ==> !has_label(#[trigger] scopes@[j].entries@,name@),
        decreases n,
    ))]
    while n != 0 {
        let scope = n - 1;
        #[cfg(verus_keep_ghost)]
        proof! { assert(scopes@[scope as int].entries@.skip(0) =~= scopes@[scope as int].entries@); }
        let labels = &scopes[scope];
        if let Some(index) = find_label(&labels.entries, 0, name, Some(labels.next_mark)) {
            return Some((scope, index, labels.entries[index].1.level));
        }
        n = scope;
    }
    None
}

#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    ensures final(labels).entries.len()==old(labels).entries.len(),
        old(labels).next_mark<=old(labels).entries.len() ==>
            out.is_ok()==has_label(old(labels).entries@.skip(old(labels).next_mark as int),name@),
        final(labels).opened@==old(labels).opened@, final(labels).frontier==old(labels).frontier,
        out.is_ok() ==> old(labels).next_mark<final(labels).next_mark
            && marked_name(old(labels).entries@,final(labels).entries@,name@,code.len(),final(labels).next_mark as int-1),
        out.is_ok() ==> *final(last_label_pc)==if code.len()>*old(last_label_pc) {code.len()} else {*old(last_label_pc)},
))]
pub(crate) fn mark_named_label(
    labels: &mut Labels,
    name: &str,
    code: &[u32],
    last_label_pc: &mut usize,
) -> Result<()> {
    // Declarations and marks follow source order within each scope.
    let Some(index) = find_label(&labels.entries, labels.next_mark, name, None) else {
        return failure("missing label");
    };
    labels.entries[index].1.mark(code, last_label_pc);
    labels.next_mark = index + 1;
    Ok(())
}

#[inline]
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires origin@.scope<old(scopes).len(), index<old(scopes)@[origin@.scope as int].entries.len(),
        origin@.scope==scope, origin@.depth==old(scopes).len(), origin@.pc==pc,
        old(scopes)@[scope as int].entries@[index as int].0@==origin@.name,
        old(scopes)@[scope as int].entries@[index as int].1.level==origin@.level,
        origin@.level<=origin@.top, origin@.level<=old(scopes)@[scope as int].frontier,
    ensures final(scopes)@.len()==old(scopes)@.len(),
        forall |i:int| 0<=i<old(scopes).len() && i!=scope ==> #[trigger] final(scopes)@[i]==old(scopes)@[i],
        final(scopes)@[scope as int].next_mark==old(scopes)@[scope as int].next_mark,
        final(scopes)@[scope as int].opened@==old(scopes)@[scope as int].opened@,
        same_outer_frontiers(old(scopes)@,final(scopes)@),
        label_row(old(scopes)@[scope as int],scope,goto_entry(origin@)) ==>
            label_row(final(scopes)@[scope as int],scope,pc+1)
                && kept_label_row(old(scopes)@[scope as int],final(scopes)@[scope as int]),
        recorded_site(old(scopes)@[scope as int].entries@,final(scopes)@[scope as int].entries@,index as int,origin@),
        pending_scope(old(scopes)@[scope as int].entries@,scope,pc as int) ==>
            pending_scope(final(scopes)@[scope as int].entries@,scope,pc+1),
))]
pub(crate) fn record_scoped_goto(
    scopes: &mut [Labels],
    scope: usize,
    index: usize,
    pc: usize,
    #[cfg(verus_keep_ghost)] origin: Ghost<SiteOrigin>,
) {
    #[cfg(verus_keep_ghost)]
    proof_decl! { let ghost before=scopes@[scope as int].entries@; }
    scopes[scope].entries[index].1.record(
        pc,
        #[cfg(verus_keep_ghost)]
        origin,
    );
    #[cfg(verus_keep_ghost)]
    proof! {
        if pending_scope(before,scope,pc as int) {
            recorded_preserves_scope(before,scopes@[scope as int].entries@,index as int,origin@);
        }
        if label_row(old(scopes)@[scope as int],scope,goto_entry(origin@)) {
            record_keeps_row(old(scopes)@[scope as int],scopes@[scope as int],index as int,origin@);
        }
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

// Each JMP belongs to one label, so patching in declaration order is safe.
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    requires pending_scope(labels@,owner@,old(code).len() as int),
        forall |j:int| 0<=j<labels.len() ==> (#[trigger] labels@[j]).1.marked@.is_some(),
        forall |j:int,i:int| 0<=j<labels.len() && 0<=i<labels@[j].1.jumps.len() ==>
            start<=#[trigger] labels@[j].1.jumps@[i],
    ensures out.is_ok() ==> patched_scope(old(code)@,final(code)@,labels@.to_set()),
))]
pub(crate) fn patch_labels(
    labels: &[(String, Label)],
    code: &mut [u32],
    start: usize,
    #[cfg(verus_keep_ghost)] owner: Ghost<usize>,
) -> Result<()> {
    #[cfg(verus_keep_ghost)]
    proof! {
        finished_scope(labels@,owner@,code@,start);
        assert(labels@.take(0).to_set() =~= Set::empty());
        assert(patched_scope(old(code)@,code@,labels@.take(0).to_set()));
    }
    let mut n = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant n<=labels.len(), labels@.no_duplicates(), scope_sites(labels@.to_set(),old(code)@,start),
            forall |j:int,i:int| 0<=j<labels.len() && 0<=i<labels@[j].1.jumps.len() ==>
                start<=#[trigger] labels@[j].1.jumps@[i]<code.len(),
            patched_scope(old(code)@,code@,labels@.take(n as int).to_set()),
        decreases labels.len()-n,
    ))]
    while n < labels.len() {
        #[cfg(verus_keep_ghost)]
        proof_decl! { let ghost before=code@; }
        labels[n].1.patch(code, start)?;
        #[cfg(verus_keep_ghost)]
        proof! { patch_scope_next(old(code)@,before,code@,labels@,n as nat,labels@.to_set(),start); }
        n += 1;
    }
    #[cfg(verus_keep_ghost)]
    proof! { assert(labels@.take(n as int) =~= labels@); }
    Ok(())
}

#[cfg_attr(verus_keep_ghost, verus_spec(out => ensures out==super::super::statement::declares_label(body@)))]
fn contains_label(body: &Block) -> bool {
    #[cfg(verus_keep_ghost)]
    proof! { super::super::statement::label_declared_view(body@); }
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i<=body.len(), forall |j:int| 0<=j<i ==> !(#[trigger] body@[j] is Label),
        decreases body.len()-i,
    ))]
    while i < body.len() {
        if matches!(body[i], Stmt::Label(_)) {
            #[cfg(verus_keep_ghost)]
            proof! {
                super::super::statement::label_declared_view(body@);
                assert(exists |j:int| 0<=j<body.len() && #[trigger] body@[j] is Label);
            }
            return true;
        }
        i += 1;
    }
    false
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Generator<'_> {
    // Empty label scopes never shadow an outer target or allocate a stack.
    #[cfg_attr(verus_keep_ghost, verus_spec(out =>
        ensures out.is_ok() ==> out.unwrap()==super::super::statement::declares_label(body@),
            out==Ok(false) ==> final(stack)@==old(stack)@,
            out==Ok(true) ==> final(stack)@==old(stack)@.push(final(stack)@.last())
                && label_plan(final(stack)@.last().entries@,body@,repeat,self.top as int)
                && final(stack)@.last().next_mark==0 && final(stack)@.last().frontier==self.top
                && final(stack)@.last().opened@==self.proto.code.len()
                && pending_scope(final(stack)@.last().entries@,old(stack).len(),0),
            out.is_ok() && label_stack(old(stack)@,self.proto.code.len() as int) ==>
                label_stack(final(stack)@,self.proto.code.len() as int),
    ))]
    pub(crate) fn declare_labels(
        &self,
        stack: &mut Vec<Labels>,
        body: &Block,
        repeat: bool,
    ) -> Result<bool> {
        let declared = contains_label(body);
        if declared {
            let labels = collect_labels(
                body,
                self.top,
                repeat,
                #[cfg(verus_keep_ghost)]
                verus_exec_expr!(Ghost(self.proto.code.len())),
            )?;
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(pending_scope(labels.entries@,stack.len(),0));
                empty_frontier(labels,stack.len());
                pending_extends(labels.entries@,stack.len(),0,self.proto.code.len() as int);
                assert(label_row(labels,stack.len(),self.proto.code.len() as int));
                if label_stack(stack@,self.proto.code.len() as int) {
                    open_label_row(stack@,labels,self.proto.code.len() as int);
                }
            }
            stack.push(labels);
        }
        Ok(declared)
    }

    #[cold]
    #[cfg_attr(verus_keep_ghost, verus_spec(out =>
        ensures final(self)@==old(self)@, final(stack).len()==old(stack).len(),
            out.is_ok() ==> same_outer_frontiers(old(stack)@,final(stack)@),
            out.is_ok() ==> marked_active(old(stack)@,final(stack)@,name@,old(self).proto.code.len()),
            out.is_ok() ==> forall |j:usize| j<old(stack).len()
                && pending_scope(old(stack)@[j as int].entries@,j,old(self).proto.code.len() as int)
                ==> #[trigger] pending_scope(final(stack)@[j as int].entries@,j,final(self).proto.code.len() as int),
            out.is_ok() && label_stack(old(stack)@,old(self).proto.code.len() as int) ==>
                label_stack(final(stack)@,final(self).proto.code.len() as int) && kept_label_stack(old(stack)@,final(stack)@),
            out.is_ok() ==> final(self).last_label_pc==if old(self).proto.code.len()>old(self).last_label_pc
                {old(self).proto.code.len()} else {old(self).last_label_pc},
    ))]
    pub(crate) fn mark_label(&mut self, stack: &mut [Labels], name: &str) -> Result<()> {
        let len = stack.len();
        if len == 0 {
            return failure("missing label");
        }
        let out = mark_named_label(
            &mut stack[len - 1],
            name,
            &self.proto.code,
            &mut self.last_label_pc,
        );
        #[cfg(verus_keep_ghost)]
        proof! {
            if out.is_ok() {
                let scope=(len-1) as usize;
                let old_row=old(stack)@[scope as int];
                let row=stack@[scope as int];
                let end=self.proto.code.len();
                let before=old(stack)@;
                let after=stack@;
                assert(after==before.update(scope as int,row));
                assert forall |j:usize| j<len && pending_scope(before[j as int].entries@,j,end as int)
                    implies #[trigger] pending_scope(after[j as int].entries@,j,end as int) by {
                    if j==scope {
                        marked_preserves_scope(old_row.entries@,row.entries@,j,name@,end,row.next_mark as int-1);
                    } else { assert(after[j as int]==before[j as int]); }
                }
                if label_stack(before,end as int) {
                    mark_keeps_row(old_row,row,scope,name@,end,row.next_mark as int-1);
                    label_stack_update(before,after,scope,end as int,end as int);
                }
            }
        }
        out
    }

    #[cold]
    #[cfg_attr(verus_keep_ghost, verus_spec(out =>
        requires sane(old(self)@), old(stack).len()>0, label_stack(old(stack)@,old(self).proto.code.len() as int),
            start==old(stack)@.last().opened@,
            forall |j:int| 0<=j<old(stack)@.last().entries.len() ==>
                (#[trigger] old(stack)@.last().entries@[j]).1.marked@.is_some(),
        ensures out.is_ok() ==> sane(final(self)@) && final(stack)@==old(stack)@.drop_last()
            && final(self)@==(Gen {code:final(self)@.code,..old(self)@})
            && final(self)@.code.len()==old(self)@.code.len()
            && (forall |j:int| 0<=j<start && j<old(self)@.code.len() ==> #[trigger] final(self)@.code[j]==old(self)@.code[j])
            && patched_scope(old(self)@.code,final(self)@.code,old(stack)@.last().entries@.to_set())
            && scope_sites(old(stack)@.last().entries@.to_set(),old(self)@.code,start)
            && keeps_goto_closes(old(self)@.code,final(self)@.code,old(stack)@.last().entries@.to_set())
            && (forall |o:SiteOrigin| #[trigger] stack_holds(final(stack)@,o) ==>
                final(self)@.code[o.pc as int]==old(self)@.code[o.pc as int]
                && final(self)@.code[goto_entry(o)]==old(self)@.code[goto_entry(o)]),
    ))]
    pub(crate) fn close_labels(&mut self, stack: &mut Vec<Labels>, start: usize) -> Result<()> {
        let Some(labels) = stack.pop() else {
            return failure("missing label scope");
        };
        #[cfg(verus_keep_ghost)]
        proof! { finished_scope(labels.entries@,stack.len(),self.proto.code@,start); }
        patch_labels(
            &labels.entries,
            &mut self.proto.code,
            start,
            #[cfg(verus_keep_ghost)]
            verus_exec_expr!(Ghost(stack.len())),
        )?;
        #[cfg(verus_keep_ghost)]
        proof! {
            patch_prefix(labels.entries@,old(self).proto.code@,self.proto.code@,start);
            reveal(sane);
            patch_frame(old(self)@.code,self@.code,labels.entries@.to_set(),self@.stack);
            patch_keeps_goto_closes(labels.entries@,old(self).proto.code@,self.proto.code@,start);
            outer_words_unchanged(old(stack)@,old(self).proto.code@,self.proto.code@);
        }
        Ok(())
    }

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
        proof! { same(self@); reveal(sane); }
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

    #[cold]
    #[cfg_attr(verus_keep_ghost, verus_spec(out =>
        requires sane(old(self)@),
        ensures out.is_ok() ==> emitted_site(old(self)@,final(self)@,old(stack)@,final(stack)@,name@)
            && final(site)@.name==name@ && final(site)@.top==old(self).top
            && final(site)@.scope<final(site)@.depth && stack_holds(final(stack)@,final(site)@)
            && final(self)@.goto_sites==old(self)@.goto_sites.push(final(site)@)
            && same_outer_frontiers(old(stack)@,final(stack)@)
            && final(site)@.level<=old(stack)@[final(site)@.scope as int].frontier
            && jump_ownership(old(self)@,final(self)@)
            && goto_words(old(self)@,final(self)@,final(site)@.level as int,final(site)@.pc as int),
            out.is_ok() && label_stack(old(stack)@,old(self).proto.code.len() as int) ==>
                label_stack(final(stack)@,final(self).proto.code.len() as int) && kept_label_stack(old(stack)@,final(stack)@),
    ))]
    pub(crate) fn jump_to(
        &mut self,
        stack: &mut [Labels],
        name: &str,
        #[cfg(verus_keep_ghost)] site: &mut Ghost<SiteOrigin>,
    ) -> Result<()> {
        let Some((scope, index, level)) = goto_site(stack, name) else {
            return failure("unresolved goto");
        };
        // A child cannot use its own locals to enter a later local in the
        // declaring block. Its saved frontier is the lexical cut of the goto.
        if level > stack[scope].frontier {
            return failure("goto enters a local scope");
        }
        let pc = self.reserve_goto(level)?;
        #[cfg(verus_keep_ghost)]
        {
            *site = verus_exec_expr!(Ghost(SiteOrigin {
                pc,name:name@,scope,level,depth:old(stack).len(),top:old(self).top,
            }));
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            if label_stack(stack@,old(self).proto.code.len() as int) {
                goto_word_view(old(self)@,self@,level as int,pc as int);
                assert(goto_entry(site@)==old(self).proto.code.len());
            }
        }
        record_scoped_goto(
            stack,
            scope,
            index,
            pc,
            #[cfg(verus_keep_ghost)]
            verus_exec_expr!(Ghost(site@)),
        );
        #[cfg(verus_keep_ghost)]
        proof_decl! { let ghost reserved=self@; }
        #[cfg(verus_keep_ghost)]
        {
            self.goto_sites = verus_exec_expr!(Ghost(old(self)@.goto_sites.push(site@)));
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            attach_origin(old(self)@,reserved,self@,site@);
            one_name_owner(old(self)@,self@,site@);
            selected_site(old(self)@,self@,old(stack)@,stack@,name@,scope,index,level,pc);
            holds_recorded(old(stack)@,stack@,index,site@);
            if label_stack(old(stack)@,old(self).proto.code.len() as int) {
                assert(stack@ =~= old(stack)@.update(scope as int,stack@[scope as int]));
                goto_word_view(old(self)@,self@,level as int,pc as int);
                label_row_extends(stack@[scope as int],scope,pc+1,self.proto.code.len() as int);
                label_stack_update(old(stack)@,stack@,scope,old(self).proto.code.len() as int,self.proto.code.len() as int);
            }
        }
        Ok(())
    }
}
