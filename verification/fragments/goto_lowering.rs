//! One label's patched sites, and goto's scope-exit instruction order.
use super::*;
use super::statement::{Outcome, Step, label_fallthrough, label_frontier, label_index, leave_jump, stmt_run};
use vstd::std_specs::cmp::PartialEqSpec;
use vstd::std_specs::hash::{group_hash_axioms,hash_map_inv,OccupiedEntrySpecFns};

#[path = "../../src/kernels/goto_lowering.rs"]
mod kernels;

verus! {

pub(crate) open spec fn last_statement(ss:Seq<Stmt>,i:int) -> bool {
    &&& 0<=i<=ss.len()
    &&& i>0 ==> i<ss.len() && !(ss[i] is Label)
    &&& forall |j:int| i<j<ss.len() ==> #[trigger] ss[j] is Label
}

pub(crate) open spec fn limits_labels(ss:Seq<Stmt>,repeat:bool,limit:int) -> bool {
    if repeat { limit==ss.len() } else { last_statement(ss,limit) }
}

pub(crate) closed spec fn declared_slots(ss:Seq<Stmt>,n:nat) -> nat
    decreases n,
{
    if n==0 {0} else {
        declared_slots(ss,(n-1) as nat)+match ss[n-1] {
            Stmt::Local(names,_) | Stmt::CloseLocal(names,_,_) => names.len() as nat,
            Stmt::LocalFunction(..) => 1nat,
            _ => 0nat,
        }
    }
}

pub(super) proof fn no_declared_slots(ss:Seq<Stmt>)
    ensures declared_slots(ss,0)==0,
{
}

pub(crate) open spec fn predeclared(m:Map<String,kernels::Label>,ss:Seq<Stmt>,i:int,top:int,limit:int) -> bool {
    &&& forall |j:int| 0<=j<i && #[trigger] ss[j] is Label ==> ({
        let name=ss[j]->Label_0;
        m.dom().contains(name) && m[name].level==top+if j<limit {declared_slots(ss,j as nat) as int} else {0}
            && m[name].pc==0 && m[name].jumps@==Seq::<usize>::empty()
    })
    &&& forall |name:String| #[trigger] m.dom().contains(name) ==>
        exists |j:int| 0<=j<i && #[trigger] ss[j] is Label && ss[j]->Label_0==name
}

pub(crate) closed spec fn label_plan(m:Map<String,kernels::Label>,ss:Seq<Stmt>,repeat:bool,top:int) -> bool {
    exists |limit:int| limits_labels(ss,repeat,limit) && #[trigger] predeclared(m,ss,ss.len() as int,top,limit)
}

pub(super) proof fn planned(m:Map<String,kernels::Label>,ss:Seq<Stmt>,repeat:bool,top:int,limit:int)
    requires limits_labels(ss,repeat,limit), predeclared(m,ss,ss.len() as int,top,limit),
    ensures label_plan(m,ss,repeat,top),
{
    assert(exists |i:int| limits_labels(ss,repeat,i) && #[trigger] predeclared(m,ss,ss.len() as int,top,i));
}

pub(crate) open spec fn has_label(m:Map<String,kernels::Label>,name:Seq<char>) -> bool {
    exists |s:String| #[trigger] m.dom().contains(s) && s@==name
}

pub(super) proof fn planned_target(m:Map<String,kernels::Label>,ss:Seq<Stmt>,repeat:bool,top:int,name:Seq<char>)
    requires label_plan(m,ss,repeat,top),
    ensures has_label(m,name)==label_index(ss,name).is_some(),
        label_index(ss,name).is_some() ==> ({
            let i=label_index(ss,name).unwrap();
            let key=ss[i]->Label_0;
            &&& m.dom().contains(key)
            &&& m[key].level==top+declared_slots(ss,label_frontier(ss,i,repeat))
        }),
{
    let limit=choose |limit:int| limits_labels(ss,repeat,limit) && #[trigger] predeclared(m,ss,ss.len() as int,top,limit);
    super::statement::label_index_view(ss,name);
    if let Some(i)=label_index(ss,name) {
        let key=ss[i]->Label_0;
        assert(m.dom().contains(key));
        assert(has_label(m,name));
        if !repeat && i<limit {
            assert(!(ss[limit] is Label));
        }
        if !repeat && i>=limit {
            assert(forall |j:int| i<j<ss.len() ==> #[trigger] ss[j] is Label);
        }
    } else if has_label(m,name) {
        let key=choose |s:String| #[trigger] m.dom().contains(s) && s@==name;
        assert(exists |j:int| 0<=j<ss.len() && #[trigger] ss[j] is Label && ss[j]->Label_0==key);
        assert(false);
    }
}

pub(crate) closed spec fn resolved_level(scopes:Seq<std::collections::HashMap<String,kernels::Label>>,
    name:Seq<char>,out:Option<(usize,usize)>) -> bool {
    match out {
        None => forall |i:int| 0<=i<scopes.len() ==> !has_label(#[trigger] scopes[i]@,name),
        Some((scope,level)) => {
            &&& scope<scopes.len()
            &&& forall |i:int| scope<i<scopes.len() ==> !has_label(#[trigger] scopes[i]@,name)
            &&& exists |key:String| #[trigger] scopes[scope as int]@.contains_key(key)
                && key@==name && scopes[scope as int]@[key].level==level
        },
    }
}

pub(crate) closed spec fn recorded_name(a:Map<String,kernels::Label>,b:Map<String,kernels::Label>,name:Seq<char>,pc:usize) -> bool {
    &&& has_label(a,name) && a.dom()==b.dom()
    &&& forall |key:String| a.dom().contains(key) ==> {
        let next=#[trigger] b[key];
        if key@==name { next.level==a[key].level && next.pc==a[key].pc && next.jumps@==a[key].jumps@.push(pc) }
        else { next==a[key] }
    }
}

pub(crate) closed spec fn patched_label(a:Seq<u32>,b:Seq<u32>,jumps:Seq<usize>,target:int) -> bool {
    &&& a.len()==b.len()<=usize::MAX
    &&& forall |p:int| 0<=p<a.len() ==> {
        let w=#[trigger] b[p];
        if jumps.contains(p as usize) { tag(w)==56 && p+1+delta(w)==target }
        else { w==a[p] }
    }
}

pub(super) proof fn patch_next(a:Seq<u32>,mid:Seq<u32>,b:Seq<u32>,jumps:Seq<usize>,i:int,target:int)
    requires 0<=i<jumps.len(), jumps[i]<a.len()==b.len(), patched_label(a,mid,jumps.take(i),target),
        b==mid.update(jumps[i] as int,b[jumps[i] as int]),
        tag(b[jumps[i] as int])==56, jumps[i]+1+delta(b[jumps[i] as int])==target,
    ensures patched_label(a,b,jumps.take(i+1),target),
{
    assert(jumps.take(i+1) =~= jumps.take(i).push(jumps[i]));
    assert forall |p:int| 0<=p<a.len() implies {
        let w=#[trigger] b[p];
        if jumps.take(i+1).contains(p as usize) { tag(w)==56 && p+1+delta(w)==target }
        else { w==a[p] }
    } by {
        let before=jumps.take(i);
        let after=jumps.take(i+1);
        let site=p as usize;
        if after.contains(site) {
            let k=choose |k:int| 0<=k<after.len() && after[k]==site;
            if k<i { assert(before[k]==site); } else { assert(site==jumps[i]); }
        }
        if before.contains(site) {
            let k=choose |k:int| 0<=k<before.len() && before[k]==site;
            assert(after[k]==site);
        }
        if p==jumps[i] { assert(after[i]==site); }
        else { assert(b[p]==mid[p]); }
    }
}

pub(crate) closed spec fn goto_words(a:Gen,b:Gen,level:int,pc:int) -> bool {
    &&& grows(a,b) && 0<=level<=a.top
    &&& tag(b.code[pc])==56
    &&& if level<a.top {
        pc==a.code.len()+1 && b.code.len()==pc+1 && word(b.code[pc-1],54,level,0,0,false)
    } else {
        pc==a.code.len() && b.code.len()==pc+2 && word(b.code[pc+1],54,0,1,0,false)
    }
}

pub(super) proof fn emitted_goto(a:Gen,mid:Gen,j:Gen,b:Gen,level:int,pc:int)
    requires 0<=level<=a.top,
        if level<a.top { emitted(a,mid,54,level,0,0,false) } else { mid==a && grows(a,a) },
        pc==mid.code.len(), pushed(mid,j,j.code.last()), tag(j.code.last())==56,
        if level==a.top { emitted(j,b,54,0,1,0,false) } else { b==j },
    ensures goto_words(a,b,level,pc),
{
    grown(a,mid,j);
    if level==a.top { grown(a,j,b); }
    assert(b.code[pc]==j.code.last());
}

// A named edge retains its name until the declaring block handles it.
// This judgment handles one resolved edge, not label search or unwind.
closed spec fn named_exit(jump:Stmt,label:Stmt,level:int,target:int,s:Store) -> Option<(Store,int)> {
    match (jump,label) {
        (Stmt::Goto(from),Stmt::Label(to)) if from@==to@ && 0<=level<=s.locals.len() =>
            Some((Store { locals:s.locals.take(level),..s },target)),
        _ => None,
    }
}

// Entries to the suffix have no live capture or close callback modeled
// there. Under that projection, CLOSE only removes source-scope slots.
proof fn resolved_goto_reaches_label(a:Gen,b:Gen,jump:Stmt,label:Stmt,level:int,pc:int,target:int,
    sites:Seq<usize>,original:Seq<u32>,code:Seq<u32>,x:Ctx,c:Snapshot)
    requires goto_words(a,b,level,pc), patched_label(original,code,sites,target),
        prefix(b.code,original), sites.contains(pc as usize),
        forall |i:int| 0<=i<sites.len() ==> tag(#[trigger] original[sites[i] as int])==56,
        0<=target<code.len(), c.3==a.code.len(), a.top<=x.l.regs.len()<=c.0.len(),
        level<a.top ==> detached(&x.l,level) && super::super::super::capture::detached(&x.l,level)
            && !close_pending(c.1,level),
        named_exit(jump,label,level,target,store(a,x,c)).is_some(),
    ensures reaches(x.l,code,c,(c.0,c.1,c.2,target)),
        named_exit(jump,label,level,target,store(a,x,c))==Some((Store {
            locals:c.0.take(level),..store(a,x,c)
        },target)),
{
    let at=(c.0,c.1,c.2,pc);
    if level<a.top {
        assert(original[pc-1]==b.code[pc-1]);
        if sites.contains((pc-1) as usize) {
            let i=choose |i:int| 0<=i<sites.len() && sites[i]==(pc-1) as usize;
            assert(tag(original[sites[i] as int])==56);
        }
        assert(code[pc-1]==original[pc-1]);
        let regs=c.0.take(x.l.regs.len() as int);
        assert(regs+c.0.skip(x.l.regs.len() as int) =~= c.0);
        once(x.l,code,c);
        assert(transition(&x.l,c.0,c.1,c.2,c.3,code)==at);
    } else {
        assert(c==at);
        stay(x.l,code,c);
    }
    assert(0<=pc<code.len());
    assert(tag(code[pc])==56 && pc+1+delta(code[pc])==target);
    once(x.l,code,at);
    assert(c.0.take(x.l.regs.len() as int)+c.0.skip(x.l.regs.len() as int) =~= c.0);
    join(x.l,code,c,at,(c.0,c.1,c.2,target));
    assert(c.0.take(a.top).take(level) =~= c.0.take(level));
}

// A close is an external boundary. Once Closing supplies its outgoing
// state at the recorded site, the patched JMP must take that state to
// the marked PC without another write, whether the close had effects or not.
proof fn transfer_after_closing(a:Seq<u32>,b:Seq<u32>,sites:Seq<usize>,site:int,at:int,l:Layout,d:Snapshot)
    requires patched_label(a,b,sites,at), 0<=site<b.len(), 0<=at<b.len(), sites.contains(site as usize),
        d.3==site, l.regs.len()<=d.0.len(),
    ensures reaches(l,b,d,(d.0,d.1,d.2,at)),
{
    assert(tag(b[site])==56 && site+1+delta(b[site])==at);
    assert(d.0.take(l.regs.len() as int)+d.0.skip(l.regs.len() as int) =~= d.0);
    once(l,b,d);
}

// The declaring label supplies the scope frontier. The source's named
// jump keeps that name through a successful close, but an error aborts it.
closed spec fn goto_after_close(name:Seq<char>,level:usize,s:Store) -> Option<(Outcome,Store)> {
    match leave_jump(level as int,s) {
        Some((Outcome::Normal,t)) => Some((Outcome::Goto(name,t),t)),
        other => other,
    }
}

#[verifier::spinoff_prover]
proof fn reached_goto_close(a:Gen,b:Gen,name:Seq<char>,level:usize,pc:int,target:int,
    sites:Seq<usize>,original:Seq<u32>,code:Seq<u32>,x:Ctx,c:Snapshot) -> (d:Snapshot)
    requires goto_words(a,b,level as int,pc), patched_label(original,code,sites,target),
        prefix(b.code,original), sites.contains(pc as usize),
        forall |i:int| 0<=i<sites.len() ==> tag(#[trigger] original[sites[i] as int])==56,
        0<=target<code.len(), c.3==a.code.len(), a.top<=x.l.regs.len()<=c.0.len(),
        goto_after_close(name,level,store(a,x,c)).is_some(),
    ensures ({
        let (o,s)=goto_after_close(name,level,store(a,x,c)).unwrap();
        &&& reaches(x.l,code,c,d) && d.0.take(level as int)==s.locals && heap(x.l,d)==store_heap(s)
        &&& d.3==if o is Raised {-1int} else {target}
    }),
{
    let s=store(a,x,c);
    let (out,post)=goto_after_close(name,level,s).unwrap();
    super::statement::leave_jump_view(level,s);
    let at=if level<a.top {
        assert(original[pc-1]==b.code[pc-1]);
        if sites.contains((pc-1) as usize) {
            let i=choose |i:int| 0<=i<sites.len() && sites[i]==(pc-1) as usize;
            assert(tag(original[sites[i] as int])==56);
        }
        assert(code[pc-1]==original[pc-1]);
        let reply=drain_scope(level,s.locals,store_heap(s),None).unwrap();
        let regs=c.0.take(x.l.regs.len() as int);
        assert(regs.take(a.top) =~= s.locals);
        drain_prefix(level,regs,s.locals,store_heap(s),None,reply);
        drained_step(x.l,code,c,level as int,reply)
    } else {
        stay(x.l,code,c);
        c
    };
    assert(at.0.take(level as int) =~= post.locals);
    assert(heap(x.l,at)==store_heap(post));
    if out is Raised { at } else {
        assert(at.3==pc);
        transfer_after_closing(original,code,sites,pc,target,x.l,at);
        let d=(at.0,at.1,at.2,target);
        join(x.l,code,c,at,d);
        d
    }
}

// Recording the goto under its resolved name supplies the patch site;
// the label's own mark supplies the destination, not the CLOSE reply.
proof fn recorded_goto_reaches(a:Gen,b:Gen,name:String,pc:usize,
    before:Map<String,kernels::Label>,after:Map<String,kernels::Label>,label:kernels::Label,
    original:Seq<u32>,code:Seq<u32>,x:Ctx,c:Snapshot) -> (d:Snapshot)
    requires recorded_name(before,after,name@,pc), before.dom().contains(name),
        label.level==after[name].level, label.jumps@==after[name].jumps@,
        goto_words(a,b,label.level as int,pc as int), prefix(b.code,original),
        patched_label(original,code,label.jumps@,label.pc as int),
        forall |i:int| 0<=i<label.jumps.len() ==> tag(#[trigger] original[label.jumps@[i] as int])==56,
        label.pc<code.len(), c.3==a.code.len(), a.top<=x.l.regs.len()<=c.0.len(),
        goto_after_close(name@,label.level,store(a,x,c)).is_some(),
    ensures ({
        let (o,s)=goto_after_close(name@,label.level,store(a,x,c)).unwrap();
        &&& reaches(x.l,code,c,d) && d.0.take(label.level as int)==s.locals && heap(x.l,d)==store_heap(s)
        &&& d.3==if o is Raised {-1int} else {label.pc as int}
    }),
{
    reveal(recorded_name);
    assert(after[name].jumps@==before[name].jumps@.push(pc));
    assert(label.jumps@==before[name].jumps@.push(pc));
    assert(label.jumps@[label.jumps.len()-1]==pc);
    assert(label.jumps@.last()==pc && label.jumps@.contains(pc));
    reached_goto_close(a,b,name@,label.level,pc as int,label.pc as int,label.jumps@,original,code,x,c)
}

// Local simulation at a reached goto. The enclosing emitter still has to
// establish the binding from the source indices to these two bytecode PCs.
#[verifier::spinoff_prover]
proof fn source_goto_edge(a:Gen,b:Gen,ast:Block,base:int,entry:Scope,repeat:bool,at:int,to:int,fuel:nat,
    plan:Map<String,kernels::Label>,before:Map<String,kernels::Label>,after:Map<String,kernels::Label>,
    name:String,label:kernels::Label,pc:usize,raw:Seq<u32>,code:Seq<u32>,x:Ctx,c:Snapshot) -> (d:Snapshot)
    requires label_plan(plan,ast@,repeat,base), label_index(ast@,name@)==Some(to),
        0<=at<ast.len(), ast@[at] is Goto, ast@[at]->Goto_0@==name@, fuel>0,
        before.dom().contains(name), recorded_name(before,after,name@,pc),
        label.level==after[name].level==plan[ast@[to]->Label_0].level, label.jumps@==after[name].jumps@,
        goto_words(a,b,label.level as int,pc as int), prefix(b.code,raw),
        patched_label(raw,code,label.jumps@,label.pc as int), label.pc<code.len(),
        forall |i:int| 0<=i<label.jumps.len() ==> tag(#[trigger] raw[label.jumps@[i] as int])==56,
        c.3==a.code.len(), a.top<=x.l.regs.len()<=c.0.len(),
        leave_jump(label.level as int,store(a,x,c)).is_some(),
    ensures ({
        let (o,s)=leave_jump(label.level as int,store(a,x,c)).unwrap();
        let k=label_frontier(ast@,to,repeat);
        let h=super::statement::lexical_prefix(ast@,k,entry,base);
        &&& reaches(x.l,code,c,d) && d.0.take(label.level as int)==s.locals && heap(x.l,d)==store_heap(s)
        &&& d.3==if o is Raised {-1int} else {label.pc as int}
        &&& super::statement::label_walk(ast,entry,base,repeat,at,a.scope,x,store(a,x,c),fuel)==
            if o is Normal {super::statement::label_walk(ast,entry,base,repeat,to+1,h,x,s,(fuel-1) as nat)}
            else {Some((h,o,s))}
    }),
{
    planned_target(plan,ast@,repeat,base,name@);
    super::statement::source_goto(ast,entry,base,repeat,at,a.scope,x,store(a,x,c),fuel,name@,to);
    super::statement::leave_jump_view(label.level,store(a,x,c));
    recorded_goto_reaches(a,b,name,pc,before,after,label,raw,code,x,c)
}

closed spec fn resume_label(ss: Seq<Stmt>, at: int, g: Scope, x: Ctx, outcome: Outcome, s: Store) -> Step {
    if 0 <= at < ss.len() && outcome is Goto && ss[at] is Label && ss[at]->Label_0@ == outcome->Goto_0 {
        stmt_run(ss.skip(at), g, x, s)
    } else { None }
}

// The incoming block must actually have produced the named goto. Once a
// label site and its post-close state are related, the source suffix starts
// after that label and the bytecode starts at its marked PC.
#[verifier::spinoff_prover]
proof fn resume_patched_label(prefix: Seq<Stmt>, ss: Seq<Stmt>, index: int, from: Scope, label_scope: Scope,
    x: Ctx, s: Store, incoming: Store, name: Seq<char>,
    a: Seq<u32>, b: Seq<u32>, label: kernels::Label, d: Snapshot)
    requires
        stmt_run(prefix, from, x, s) == Some((from, Outcome::Goto(name,incoming), incoming)),
        0 <= index < ss.len(), ss[index] is Label, ss[index]->Label_0@ == name,
        patched_label(a, b, label.jumps@, label.pc as int), label.pc < b.len(), label.jumps@.contains(d.3 as usize),
        0 <= d.3 < b.len(), label.level <= x.l.regs.len() <= d.0.len(),
    ensures reaches(x.l, b, d, (d.0, d.1, d.2, label.pc as int)), ({
        let outgoing = Store { locals: d.0.take(label.level as int), outside: d.0.skip(x.l.regs.len() as int), log: d.1, id: d.2 };
        resume_label(ss, index, label_scope, x, Outcome::Goto(name,outgoing), outgoing)
            == stmt_run(ss.skip(index+1), label_scope, x, outgoing)
    }),
{
    transfer_after_closing(a, b, label.jumps@, d.3, label.pc as int, x.l, d);
    let tail = ss.skip(index);
    let rest = ss.skip(index+1);
    assert(tail =~= seq![ss[index]] + rest);
    let outgoing = Store { locals: d.0.take(label.level as int), outside: d.0.skip(x.l.regs.len() as int), log: d.1, id: d.2 };
    label_fallthrough(ss[index], rest, label_scope, x, outgoing);
}

fn mark_and_patch(label:&mut kernels::Label,code:&mut [u32],start:usize,at:usize) -> (out:Result<()>)
    requires
        at<old(code).len(),
        forall |i:int| 0<=i<old(label).jumps.len() ==> start<=#[trigger] old(label).jumps@[i]<old(code).len(),
    ensures out.is_ok() ==> ({
        &&& final(label).level==old(label).level && final(label).pc==at && final(label).jumps@==old(label).jumps@
        &&& forall |l:Layout,d:Snapshot| 0<=d.3<final(code).len() && l.regs.len()<=d.0.len()
            && old(label).jumps@.contains(d.3 as usize) ==>
                #[trigger] reaches(l,final(code)@,d,(d.0,d.1,d.2,at as int))
    }),
{
    let mut last_label_pc=0;
    label.mark(at,&mut last_label_pc);
    assert(last_label_pc==at);
    label.patch(code,start)?;
    proof {
        assert forall |l:Layout,d:Snapshot| 0<=d.3<code.len() && l.regs.len()<=d.0.len()
            && old(label).jumps@.contains(d.3 as usize) implies
                #[trigger] reaches(l,code@,d,(d.0,d.1,d.2,at as int)) by {
            transfer_after_closing(old(code)@,code@,label.jumps@,d.3,at as int,l,d);
        }
    }
    Ok(())
}

// At a patched site the scalar VM really transfers to the label, with
// a non-observable CLOSE placeholder after a same-level branch.
proof fn patched_jump_transfer(a:Seq<u32>,b:Seq<u32>,jumps:Seq<usize>,target:int,pc:int,
                               r:Seq<Value>,k:Seq<Value>)
    requires patched_label(a,b,jumps,target), 0<=pc<b.len(), 0<=target<b.len(), jumps.contains(pc as usize),
    ensures crate::trace(b,k,r,pc,1)==Some((r,target)),
{
    reveal_with_fuel(crate::trace,2);
}

} // verus!
