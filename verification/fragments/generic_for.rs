//! Generic for in the answered-call model, including its hidden closer.
use super::*;
use super::super::super::capture;

verus! {
closed spec fn iterable_in(body:Block,g:Scope,x:Ctx,resolve:bool) -> spec_fn(Store) -> Run
    decreases body,3int,0nat,
{
    |s:Store| run_block(body,g,x,s,resolve)
}

pub(super) closed spec fn iterable(body:Block,g:Scope,x:Ctx) -> spec_fn(Store) -> Run {
    iterable_in(body,g,x,false)
}

closed spec fn iterator_frame(s:Store,f:Value,state:Value,close:Value) -> Store {
    Store {locals:s.locals+seq![f,state,close],..s}
}

closed spec fn iteration_cut(v:Store,base:int) -> Store {
    // No active closer in the iteration window: only its upvalues detach.
    Store {log:detached_heap((base+3) as usize,store_heap(v)).log,..clip(v,base)}
}

#[verifier::opaque]
pub(super) closed spec fn advance(round: spec_fn(Store) -> Run, x: Ctx, s: Store, f: Value, state: Value,
                               close: Value, ctrl: Value, count: int, fuel: nat) -> Run
    decreases fuel,
{
    if fuel == 0 { None } else {
        let base=s.locals.len() as int;
        let frame=iterator_frame(s,f,state,close);
        match iterator_request(x.l, store_heap(frame), f, state, ctrl, count) {
            None => None,
            Some((values, heap)) => {
                let t = reply_store(frame,heap);
                let slots = padded(values, count);
                if slots[0] == Value::Nil { Some((Outcome::LoopDone(t.locals),clip(t,base))) }
                else {
                    let u = Store { locals: t.locals + slots, ..t };
                    match round(u) {
                        None => None,
                        Some((o, v)) => {
                            if o is Normal {
                                if close_pending(v.log,base+3) { None }
                                else { advance(round, x, iteration_cut(v,base), v.locals[base], v.locals[base+1],
                                    v.locals[base+2], v.locals[base+3], count, (fuel - 1) as nat) }
                            } else { Some((o, clip(v,base))) }
                        },
                    }
                }
            },
        }
    }
}

pub(super) closed spec fn enter_iterator(names: Seq<String>, vals: Seq<Expr>, g: Scope, x: Ctx, s: Store)
    -> Option<(Seq<Value>, Store)> {
    match given(vals, 4, g, x, s) {
        Some((vs, t)) => if names.len() > 0 { Some((padded(vs, 4), t)) } else { None },
        None => None,
    }
}

pub(super) type IteratorBody = spec_fn(Scope, Ctx) -> spec_fn(Store) -> Run;

pub(super) closed spec fn iterator_body_in(body:Block,resolve:bool) -> IteratorBody
    decreases body,4int,0nat,
{
    |g:Scope,x:Ctx| iterable_in(body,g,x,resolve)
}

pub(super) closed spec fn iterator_body(body:Block) -> IteratorBody { iterator_body_in(body,false) }

closed spec fn iterator_admission(it: Seq<Value>,t: Store) -> Option<(Option<Value>,Store)> {
    if !live(it[3]) { Some((None,t)) } else {
        let regs = t.locals + seq![it[0],it[1],it[3]];
        match admit_closer((t.locals.len()+2) as usize,regs,store_heap(t)) {
            Some((error,h)) => Some((error,reply_store(t,h))),
            None => None,
        }
    }
}

closed spec fn generic_at(names: Seq<String>, vals: Seq<Expr>, round: IteratorBody, g: Scope, n: nat, x: Ctx, s: Store) -> Run {
    match enter_iterator(names, vals, g, x, s) {
        None => None,
        Some((it,t)) => match iterator_admission(it,t) {
            Some((None,u)) => advance(round(bound(g,names,s.locals.len()+3int),x),x,u,
                it[0],it[1],it[3],it[2],names.len() as int,n),
            Some((Some(err),u)) => Some((Outcome::Raised(err),u)),
            None => None,
        },
    }
}

closed spec fn generic_for(names: Seq<String>, vals: Seq<Expr>, body: Block, g: Scope, n: nat) -> Blocks {
    |x: Ctx, s: Store| generic_at(names, vals, iterator_body(body), g, n, x, s)
}

#[verifier::opaque]
closed spec fn generic_fuel(names: Seq<String>, vals: Seq<Expr>, round: IteratorBody, g: Scope, x: Ctx, s: Store) -> Option<nat> {
    if exists |n: nat| #[trigger] generic_at(names, vals, round, g, n, x, s).is_some() {
        Some(choose |n: nat| #[trigger] generic_at(names, vals, round, g, n, x, s).is_some())
    } else { None }
}

pub(super) closed spec fn generic_done_in(names:Seq<String>,vals:Seq<Expr>,round:IteratorBody,g:Scope,x:Ctx,s:Store,resolve:bool) -> Run {
    match generic_fuel(names,vals,round,g,x,s) {
        Some(n) => for_exit_in(s,generic_at(names,vals,round,g,n,x,s),resolve),
        None => None,
    }
}

pub(super) proof fn generic_linear_cannot_goto(names:Seq<String>,vals:Seq<Expr>,round:IteratorBody,g:Scope,x:Ctx,s:Store)
    ensures generic_done_in(names,vals,round,g,x,s,false).is_some() ==>
        !(generic_done_in(names,vals,round,g,x,s,false).unwrap().0 is Goto),
{ reveal(for_exit_in); reveal(leave_store); }

pub(super) closed spec fn generic_done(names:Seq<String>,vals:Seq<Expr>,round:IteratorBody,g:Scope,x:Ctx,s:Store) -> Run {
    generic_done_in(names,vals,round,g,x,s,false)
}

pub(crate) closed spec fn generic_meaning(names: Seq<String>, vals: Seq<Expr>, body: Block, g: Scope) -> Blocks {
    |x: Ctx, s: Store| generic_done(names, vals, iterator_body(body), g, x, s)
}

proof fn picked_iteration(names: Seq<String>, vals: Seq<Expr>, body: Block, g: Scope, x: Ctx, s: Store) -> (n: nat)
    requires generic_meaning(names, vals, body, g)(x, s).is_some(),
    ensures left(generic_for(names, vals, body, g, n))(x, s) == generic_meaning(names, vals, body, g)(x, s),
{
    let n = generic_fuel(names, vals, iterator_body(body), g, x, s).unwrap();
    assert(generic_at(names, vals, iterator_body(body), g, n, x, s) == generic_for(names, vals, body, g, n)(x, s));
    n
}

proof fn iterator_round(round: spec_fn(Store) -> Run, x: Ctx, s: Store, f: Value, state: Value, close: Value,
                        ctrl: Value, count: int, n: nat) -> (reply: (Seq<Value>, Heap))
    requires advance(round, x, s, f, state, close, ctrl, count, n).is_some(),
    ensures n > 0, iterator_request(x.l, store_heap(iterator_frame(s,f,state,close)), f, state, ctrl, count) == Some(reply), ({
        let slots = padded(reply.0, count);
        let t = reply_store(iterator_frame(s,f,state,close),reply.1);
        let out = advance(round, x, s, f, state, close, ctrl, count, n);
        let base = s.locals.len() as int;
        if slots[0] == Value::Nil { out == Some((Outcome::LoopDone(t.locals),clip(t,base))) }
        else {
            let u = Store { locals: t.locals + slots, ..t };
            &&& round(u).is_some()
            &&& {
                let (o, v) = round(u).unwrap();
                let clipped = clip(v, base);
                if o is Normal {
                    !close_pending(v.log,base+3) && out == advance(round, x, iteration_cut(v,base), v.locals[base], v.locals[base+1], v.locals[base+2],
                        v.locals[base+3], count, (n-1) as nat)
                } else { out == Some((o, clipped)) }
            }
        }
    }),
{
    reveal_with_fuel(advance, 1);
    iterator_request(x.l, store_heap(iterator_frame(s,f,state,close)), f, state, ctrl, count).unwrap()
}

spec fn iterator_witness_entry() -> Store {
    Store {locals:seq![Value::Int(0)],outside:Seq::empty(),id:1,log:seq![Entry::OpenCells(Ghost(set![0int]))]}
}

spec fn iterator_witness_reply(s:Store) -> Heap {
    let h=store_heap(iterator_frame(s,Value::Closure(0,0),Value::Nil,Value::Nil));
    Heap {open:h.open.insert(0,Value::Int(1)),..h}
}

proof fn iterator_uses_reached_cells(x:Ctx,stop:bool)
    requires ({let s=iterator_witness_entry();
        let f=Value::Closure(0,0);
        let rs=if stop {seq![]} else {seq![Value::Int(7)]};
        world(Request::Call(1),seq![f,Value::Nil,Value::Nil],store_heap(iterator_frame(s,f,Value::Nil,Value::Nil)))
            ==Some((rs,iterator_witness_reply(s)))
    }),
    ensures ({let s=iterator_witness_entry();
        let round=|u:Store| if u.locals[0]==Value::Int(1) {Some((Outcome::Broke(u.locals),u))} else {None};
        let out=advance(round,x,s,Value::Closure(0,0),Value::Nil,Value::Nil,Value::Nil,1,1);
        &&& out.is_some() && out.unwrap().1.locals==seq![Value::Int(1)]
        &&& (if stop {out.unwrap().0 is LoopDone} else {out.unwrap().0 is Broke})
    }),
{
    let s=iterator_witness_entry();
    let f=Value::Closure(0,0);
    let frame=iterator_frame(s,f,Value::Nil,Value::Nil);
    let h=iterator_witness_reply(s);
    let entry=Entry::OpenCells(Ghost(set![0int]));
    assert(s.log==Seq::empty().push(entry));
    capture::open_after(Seq::empty(),entry);
    capture::published(set![0int],frame.locals);
    assert(h.open.dom() =~= store_heap(frame).open.dom());
    let rs=if stop {seq![]} else {seq![Value::Int(7)]};
    assert(iterator_request(x.l,store_heap(frame),f,Value::Nil,Value::Nil,1)==Some((rs,h)));
    capture::refreshed(frame.locals,h.open,0);
    assert(padded(rs,1)[0]==if stop {Value::Nil} else {Value::Int(7)}) by { reveal(padded); }
    let t=reply_store(frame,h);
    assert(t.locals.take(1) =~= seq![Value::Int(1)]);
    reveal_with_fuel(advance,1);
}

proof fn advance_locals(round: spec_fn(Store) -> Run, x: Ctx, s: Store, f: Value, state: Value, close: Value,
                        ctrl: Value, count: int, n: nat)
    requires advance(round, x, s, f, state, close, ctrl, count, n).is_some(),
    ensures advance(round, x, s, f, state, close, ctrl, count, n).unwrap().1.locals.len() <= s.locals.len(),
    decreases n,
{
    let (vs, h) = iterator_round(round, x, s, f, state, close, ctrl, count, n);
    if padded(vs, count)[0] != Value::Nil {
        let t=reply_store(iterator_frame(s,f,state,close),h);
        let u = Store { locals: t.locals + padded(vs, count), ..t };
        let (o, v) = round(u).unwrap();
        if o is Normal {
            let b = s.locals.len() as int;
            advance_locals(round, x, iteration_cut(v,b), v.locals[b], v.locals[b+1], v.locals[b+2], v.locals[b+3], count, (n - 1) as nat);
        }
    }
}

pub(super) proof fn generic_step(a: Gen, b: Gen, st: Stmt, names: Vec<String>, vals: Vec<Expr>, body: Block)
    requires sane(a), control_grows(a,b), st == Stmt::ForIn(names, vals, body),
        runs(a, b, generic_meaning(names@, vals@, body, a.scope)),
    ensures entered(a, b), steps(a, b, one(st, a.scope)),
{
    same_scope(a, b, st, generic_meaning(names@, vals@, body, a.scope));
}

// p starts the body, q ends it and w includes the footer but has not
// yet patched breaks or appended the final CLOSE.
pub(super) open spec fn iterator_words(a: Gen, p: Gen, q: Gen, w: Gen, names: Seq<String>, body: Block) -> bool {
    let base = a.top;
    let call = w.code.len() - 2int;
    &&& sane(p) && p.scope == bound(a.scope, names, base + 3) && p.top == base + 3 + names.len()
    &&& a.code.len() <= p.code.len() && p.exits == a.exits
    &&& widened(p, q) && runs(p, q, block_meaning(body, p.scope))
    &&& widened(a, w) && prefix(q.constants, w.constants) && prefix(q.captured, w.captured) && prefix(q.children,w.children)
    &&& prefix(a.goto_sites,p.goto_sites) && q.goto_sites==w.goto_sites
    &&& w.outer == q.outer && w.stack >= q.stack
    &&& q.top <= w.stack && base + 4 <= w.stack && w.exits == q.exits
    &&& forall |j: int| a.exits.len() <= j < w.exits.len() ==> p.code.len() <= #[trigger] w.exits[j] < q.code.len()
    &&& forall |k: int| p.code.len() <= k < q.code.len() ==> #[trigger] w.code[k] == q.code[k]
    &&& q.code.len() <= call <= q.code.len() + 1
    &&& call == q.code.len() ==> super::super::closure_lowering::marked_range(
        q.code,p.code.len() as int,q.code.len() as int,q.children,
        scope_owners(Seq::new((base+3) as nat,|_:int| true),q.top,false))
    &&& call > q.code.len() ==> tag(w.code[q.code.len() as int]) == 54 && a_of(w.code[q.code.len() as int]) == base + 3
    &&& word(w.code[call], 76, base, 0, names.len() as int, false)
    &&& tag(w.code[call + 1]) == 77 && a_of(w.code[call + 1]) == base && call + 2 - bx_of(w.code[call + 1]) == p.code.len()
}

pub(super) open spec fn generic_parts(a: Gen, m: Gen, p: Gen, q: Gen, w: Gen, names: Seq<String>, vals: Seq<Expr>, body: Block) -> bool {
    let header = m.code.len() as int;
    &&& iterator_words(a, p, q, w, names, body)
    &&& grows(a, m) && adjusted(a, m, vals, a.top, 4) && p.code.len() == header + 1
    &&& prefix(m.constants, w.constants) && prefix(m.captured, w.captured) && prefix(m.children,w.children) && w.stack >= m.stack
    &&& prefix(m.code, w.code)
    &&& tag(w.code[header]) == 75 && a_of(w.code[header]) == a.top && header + 1 + bx_of(w.code[header]) == w.code.len() - 2
}

proof fn generic_body(a: Gen, p: Gen, q: Gen, w: Gen, x: Ctx, code: Seq<u32>, c: Snapshot, d: Snapshot, to: int)
    requires halts(a, w, x, code, c, to), widened(p, q), p.exits == a.exits, q.exits == w.exits,
        prefix(q.constants, w.constants), prefix(q.captured, w.captured), prefix(q.children,w.children),
        q.outer == w.outer && q.stack <= w.stack, q.scope.flags == w.scope.flags,
        a.code.len() <= p.code.len() <= q.code.len() <= w.code.len(), q.top <= w.stack,
        super::super::super::capture::open_below(d.1,p.top),
        forall |k: int| p.code.len() <= k < q.code.len() ==> #[trigger] w.code[k] == q.code[k],
        d.0.len() == c.0.len() && d.3 == p.code.len(), reaches(x.l,code,c,d),
    ensures halts(p, q, x, code, d, to),
{
    let (aq, aw) = (aim(p, q, code), aim(a, w, code));
    reveal(halts);
    reveal(begins);
    reveal(starts);
    reveal(wired);
    allocation_schedule_reached(x,code,c,d);
    served(x, aq, aw);
    assert forall |k: int| p.code.len() <= k < q.code.len() implies #[trigger] code[k] == aq.code[k] by {
        assert(code[k] == aw.code[k]);
        assert(stopped(a, w, k) == stopped(p, q, k));
    }
}

// Only the reply window is overwritten by the iterator and its nil test.
proof fn iterator_footer(l: Layout, code: Seq<u32>, c: Snapshot, base: int, count: int, body: int,
                         reply: Seq<Value>, h: Heap) -> (d: Snapshot)
    requires 0 <= c.3 && c.3 + 2 < code.len(), 0 <= body < code.len(),
        super::super::super::capture::open_below(c.1,base+3),
        word(code[c.3], 76, base, 0, count, false), 0 < count,
        base + 3 + count <= l.regs.len() <= c.0.len(),
        tag(code[c.3+1]) == 77 && a_of(code[c.3+1]) == base && c.3 + 2 - bx_of(code[c.3+1]) == body,
        iterator_request(l, heap(l, c), c.0[base], c.0[base+1], c.0[base+3], count) == Some((reply, h)),
    ensures reaches(l, code, c, d), d.0.len() == c.0.len(), heap(l, d) == h,
        super::super::super::capture::open_slots(d.1)==super::super::super::capture::open_slots(c.1),
        d.3 == if padded(reply, count)[0] == Value::Nil { c.3 + 2 } else { body },
        d.0.take(base+3)==reply_regs(l,c,h).take(base+3),
        forall |j: int| 0 <= j < count ==> #[trigger] d.0[base+3+j] == padded(reply, count)[j],
{
    use super::super::super::capture;
    let hi = l.regs.len() as int;
    let regs=c.0.take(hi);
    let slots=capture::open_slots(c.1);
    capture::published(slots,c.0);
    assert(reply_shape(heap(l,c),h));
    capture::refresh_length(regs,h.open);
    let e = iterator_answer(l, c, code).unwrap();
    answer_iterator(l, c, code, e);
    let refreshed=reply_regs(l,c,h);
    assert(e.0.take(base+3) =~= refreshed.take(base+3));
    assert(capture::publish(slots,e.0) =~= h.open) by {
        capture::published(slots,e.0);
        assert forall |i:int| #[trigger] slots.contains(i) implies e.0[i]==h.open[i] by {
            assert(0<=i<base+3 && e.0[i]==refreshed[i]);
            capture::refreshed(regs,h.open,i);
        }
    }
    assert(e.0.skip(hi) =~= h.outside);
    assert(e.0[base+3] == padded(reply, count)[0]);
    let at = if e.0[base+3] == Value::Nil { c.3 + 2 } else { body };
    scalar_step(l, code, e, e.0.take(hi), at);
    assert(e.0.take(hi) + e.0.skip(hi) =~= e.0);
    let d = (e.0, e.1, e.2, at);
    join(l, code, c, e, d);
    d
}

#[verifier::spinoff_prover]
proof fn iterator_unmarked(p:Gen,q:Gen,x:Ctx,code:Seq<u32>,d:Snapshot,to:int,level:int,act:Blocks,v:Store)
    requires halts(p,q,x,code,d,to), runs(p,q,act), act(x,store(p,x,d))==Some((Outcome::Normal,v)),
        0<=level<=q.top, p.code.len()<=q.code.len(), capture::open_below(d.1,level),
        forall |j:int| p.exits.len()<=j<q.exits.len() ==> p.code.len()<=#[trigger] q.exits[j]<q.code.len(),
        super::super::closure_lowering::marked_range(q.code,p.code.len() as int,q.code.len() as int,q.children,
            scope_owners(Seq::new(level as nat,|_:int| true),q.top,false)),
    ensures capture::open_below(v.log,level),
{
    let lo=p.code.len() as int;
    let hi=q.code.len() as int;
    let owners=scope_owners(Seq::new(level as nat,|_:int| true),q.top,false);
    let probe=Seq::new(code.len(),|pc:int| if (pc<lo || hi<=pc) && tag(code[pc])==79 {127u32} else {code[pc]});
    world_threading::masked_allocations(x,code,probe,d);
    assert(halts(p,q,x,probe,d,to)) by {
        reveal(halts); reveal(begins); reveal(starts); reveal(wired);
        assert forall |i:int| lo<=i<hi implies #[trigger] probe[i]==aim(p,q,probe).code[i] by {
            assert(code[i]==aim(p,q,code).code[i]);
        }
        if x.l.hidden || q.scope.flags==2 { assert(probe[0]==code[0]); }
        assert forall |j:int| p.exits.len()<=j<q.exits.len() implies jumps_to(probe,#[trigger] q.exits[j] as int,to) by {
            let pc=q.exits[j] as int;
            assert(jumps_to(code,pc,to));
            assert(0<=pc<code.len() && tag(code[pc])==56);
            assert(probe[pc]==code[pc]);
        }
    }
    let e=choose |e:Snapshot| #[trigger] arrived(p,q,x,probe,d,e,Outcome::Normal,v,to);
    let n=choose |n:nat| #[trigger] world_trace(x.l,d,probe,n)==Some(e);
    assert forall |pc:int| 0<=pc<probe.len() && tag(#[trigger] probe[pc])==79 implies
        lo<=pc<hi && probe[pc]==q.code[pc] by {
        assert(tag(127u32)==127) by(bit_vector);
        if stopped(p,q,pc) {
            let j=choose |j:int| p.exits.len()<=j<q.exits.len() && #[trigger] q.exits[j]==pc;
            assert(jumps_to(code,pc,to));
        }
    }
    capture::owners_at_entry(d.1,owners,level);
    capture::published(capture::open_slots(d.1),d.0);
    super::super::closure_lowering::marked_probe(x,q.code,probe,lo,hi,d,e,n,q.children,owners);
    capture::owners_leave_unmarked(v.log,owners,level);
}

#[verifier::spinoff_prover]
proof fn close_iteration(a:Gen,q:Gen,x:Ctx,code:Seq<u32>,d:Snapshot,z:Snapshot,v:Store) -> (f:Snapshot)
    requires ended(q,x,code,d,z,v), 0<=a.top && a.top+3<=q.top,
        z.3<code.len(), tag(code[z.3])==54 && a_of(code[z.3])==a.top+3, !close_pending(v.log,a.top+3),
    ensures reaches(x.l,code,d,f), f.3==z.3+1, f.0.len()==d.0.len(),
        f.0.take(q.top)==v.locals, store(a,x,f)==iteration_cut(v,a.top), capture::open_below(f.1,a.top+3),
{
    let level=(a.top+3) as usize;
    let n=x.l.regs.len() as int;
    let regs=z.0.take(n);
    reflected_heap(q,x,z,v);
    let h=store_heap(v);
    let next=detached_heap(level,h);
    detached_heap_view(level,h);
    assert(drain_scope(level,regs,h,None)==Some((None,next))) by { reveal(drain_scope); }
    let f=drained_step(x.l,code,z,a.top+3,(None,next));
    join(x.l,code,d,z,f);
    capture::published(capture::open_slots(v.log),v.locals);
    assert forall |i:int| 0<=i<n implies #[trigger] f.0[i]==regs[i] by {
        capture::refreshed(regs,next.open,i);
        if next.open.dom().contains(i) { assert(next.open[i]==h.open[i] && h.open[i]==v.locals[i]); }
    }
    assert(f.0.take(q.top) =~= v.locals);
    assert(f.0.take(a.top) =~= v.locals.take(a.top));
    f
}

#[verifier::spinoff_prover]
proof fn iterator_normal_cut(a:Gen,p:Gen,q:Gen,w:Gen,names:Seq<String>,body:Block,x:Ctx,code:Seq<u32>,
    origin:Snapshot,d:Snapshot,z:Snapshot,to:int,v:Store) -> (next:Snapshot)
    requires iterator_words(a,p,q,w,names,body), halts(a,w,x,code,origin,to), halts(p,q,x,code,d,to),
        capture::open_below(d.1,a.top+3), ended(q,x,code,d,z,v),
        block_meaning(body,p.scope)(x,store(p,x,d))==Some((Outcome::Normal,v)), !close_pending(v.log,a.top+3),
    ensures reaches(x.l,code,d,next), next.0.len()==d.0.len(), next.3==w.code.len()-2,
        next.0.take(p.top)==v.locals, store(a,x,next)==iteration_cut(v,a.top), capture::open_below(next.1,a.top+3),
{
    let base=a.top;
    let call=w.code.len()-2;
    if z.3!=call {
        assert(!stopped(a,w,z.3)) by {
            assert forall |j:int| a.exits.len()<=j<w.exits.len() implies #[trigger] w.exits[j]<q.code.len() by {
                assert(w.exits[j]==q.exits[j]);
            }
        }
        assert(code[z.3]==aim(a,w,code).code[z.3]);
        close_iteration(a,q,x,code,d,z,v)
    } else {
        iterator_unmarked(p,q,x,code,d,to,base+3,block_meaning(body,p.scope),v);
        let live=capture::open_slots(v.log);
        assert(live.filter(|i:int| 0<=i<base+3) =~= live);
        assert(detached_heap((base+3) as usize,store_heap(v))==store_heap(v));
        assert(store(a,x,z).locals =~= clip(v,base).locals);
        z
    }
}

#[verifier::spinoff_prover]
proof fn iterator_outer_exit(a:Gen,p:Gen,q:Gen,w:Gen,x:Ctx,code:Seq<u32>,d:Snapshot,z:Snapshot,to:int,o:Outcome,v:Store)
    requires arrived(p,q,x,code,d,z,o,v,to), !(o is Normal),
        0<=a.top<=p.top<=x.l.regs.len()<=d.0.len(),
        a.code.len()<=p.code.len()<=q.code.len()<=w.code.len(), a.exits==p.exits, w.exits==q.exits,
        a.goto_sites.len()<=p.goto_sites.len(), q.goto_sites==w.goto_sites,
    ensures arrived(a,w,x,code,d,z,o,clip(v,a.top),to),
{
    reveal(arrived);
    reveal(reached_with_locals);
    let base=a.top;
    let t=clip(v,base);
    assert(clip(clip(v,p.top),base).locals =~= t.locals);
    assert(clip(t,base).locals =~= t.locals);
    if o is Goto { widen_pause(p,q,a,w,z,o); }
    if o is Broke || o is Raised || o is Goto { assert(store(a,x,z).locals =~= store(p,x,z).locals.take(base)); }
    else if o is Returned {
        let regs=o->Returned_1;
        let h=store_heap(Store {locals:regs,..v});
        assert(h==store_heap(Store {locals:regs,..t}));
        let bank=return_bank(x.l,code,z,h);
        capture::refresh_length(z.0.take(x.l.regs.len() as int),h.open);
        assert(bank.take(p.top).take(base) =~= bank.take(base));
        assert(bank.take(base) =~= t.locals);
    }
}

proof fn iterator_body_result(a: Gen, p: Gen, q: Gen, w: Gen, names: Seq<String>, body: Block,
                              x: Ctx, code: Seq<u32>, origin: Snapshot, d: Snapshot, to: int,
                              o: Outcome, v: Store) -> (end: Snapshot)
    requires iterator_words(a, p, q, w, names, body), halts(a, w, x, code, origin, to),
        d.0.len() == origin.0.len() && d.3 == p.code.len(), reaches(x.l,code,origin,d),
        capture::open_below(d.1,a.top+3),
        block_meaning(body, p.scope)(x, store(p, x, d)) == Some((o, v)),
        o is Normal ==> !close_pending(v.log,a.top+3),
    ensures if o is Normal {
        reaches(x.l, code, d, end) && end.0.len() == d.0.len() && end.3 == w.code.len()-2
            && end.0.take(p.top) == v.locals && store(a,x,end)==iteration_cut(v,a.top) && capture::open_below(end.1,a.top+3)
    } else { arrived(a, w, x, code, d, end, o, clip(v, a.top), to) },
        o is Goto ==> halts(p,q,x,code,d,to) && arrived(p,q,x,code,d,end,o,v,to),
{
    assert(super::super::super::capture::open_below(d.1,p.top));
    generic_body(a, p, q, w, x, code, origin, d, to);
    assert(ran(p, q, x, code, d, to, o, v));
    let z = choose |z: Snapshot| #[trigger] arrived(p, q, x, code, d, z, o, v, to);
    if o is Normal {
        iterator_normal_cut(a,p,q,w,names,body,x,code,origin,d,z,to,v)
    } else {
        assert(0<=a.top<=p.top<=x.l.regs.len()<=d.0.len()) by {
            reveal(halts); reveal(begins); reveal(starts); reveal(wired); reveal(serves);
        }
        iterator_outer_exit(a,p,q,w,x,code,d,z,to,o,v);
        z
    }
}

closed spec fn iterator_window(a:Gen,x:Ctx,c:Snapshot) -> Store {
    iterator_frame(store(a,x,c),c.0[a.top],c.0[a.top+1],c.0[a.top+2])
}

proof fn iterator_window_heap(a:Gen,x:Ctx,c:Snapshot)
    requires 0<=a.top && a.top+3<=x.l.regs.len()<=c.0.len(), capture::open_below(c.1,a.top+3),
    ensures iterator_window(a,x,c).locals==c.0.take(a.top+3), store_heap(iterator_window(a,x,c))==heap(x.l,c),
{
    assert(c.0.take(a.top)+seq![c.0[a.top],c.0[a.top+1],c.0[a.top+2]] =~= c.0.take(a.top+3));
    capture::publish_prefix(capture::open_slots(c.1),c.0,a.top+3);
}

proof fn iterator_fetch(a: Gen, p: Gen, q: Gen, w: Gen, names: Seq<String>, body: Block,
                        x: Ctx, code: Seq<u32>, origin: Snapshot, c: Snapshot, to: int,
                        reply: Seq<Value>, h: Heap) -> (d: Snapshot)
    requires iterator_words(a, p, q, w, names, body), halts(a, w, x, code, origin, to),
        c.3 == w.code.len()-2 && c.0.len() == origin.0.len() && names.len() > 0,
        capture::open_below(c.1,a.top+3),
        iterator_request(x.l, heap(x.l, c), c.0[a.top], c.0[a.top+1], c.0[a.top+3], names.len() as int)
            == Some((reply, h)),
    ensures reaches(x.l, code, c, d), heap(x.l, d) == h, d.0.len() == c.0.len(),
        d.3 == if padded(reply, names.len() as int)[0] == Value::Nil { w.code.len() as int } else { p.code.len() as int },
        ({let t=reply_store(iterator_window(a,x,c),h);
            &&& store(a,x,d)==clip(t,a.top)
            &&& d.0.take(a.top+3)==t.locals
            &&& d.0.take(p.top)==t.locals+padded(reply,names.len() as int)
        }), capture::open_below(d.1,a.top+3),
{
    let call = c.3;
    let aw = aim(a, w, code);
    assert(!stopped(a, w, call) && !stopped(a, w, call + 1)) by {
        assert forall |j: int| a.exits.len() <= j < w.exits.len() implies #[trigger] w.exits[j] < q.code.len() by {
            assert(w.exits[j] == q.exits[j]);
            assert(q.exits[j] < q.code.len());
        }
    }
    assert(code[call] == w.code[call] && code[call+1] == w.code[call+1]) by {
        assert(code[call] == aw.code[call] && code[call+1] == aw.code[call+1]);
    }
    let d = iterator_footer(x.l, code, c, a.top, names.len() as int, p.code.len() as int, reply, h);
    let base = a.top;
    let n=x.l.regs.len() as int;
    assert(0<=base && p.top<=n<=c.0.len()) by { reveal(halts); reveal(begins); reveal(starts); reveal(wired); reveal(serves); }
    iterator_window_heap(a,x,c);
    let t=reply_store(iterator_window(a,x,c),h);
    capture::refresh_prefix(c.0.take(n),h.open,base+3);
    assert(c.0.take(n).take(base+3) =~= c.0.take(base+3));
    assert(d.0.take(base+3)==t.locals);
    let count=names.len() as int;
    let slots=padded(reply,count);
    let joined=t.locals+slots;
    assert(d.0.take(p.top) =~= joined) by {
        assert forall |i:int| 0<=i<p.top implies #[trigger] joined[i]==d.0[i] by {
            if i<base+3 { assert(d.0.take(base+3)[i]==t.locals[i]); }
            else { assert(d.0[base+3+(i-base-3)]==slots[i-base-3]); }
        }
    }
    assert(d.0.take(base+3).take(base) =~= d.0.take(base));
    d
}

#[verifier::spinoff_prover]
proof fn iterator_exhausted(a: Gen,p: Gen,q: Gen,w: Gen,names: Seq<String>,body: Block,x: Ctx,
                            code: Seq<u32>,origin: Snapshot,c: Snapshot,to: int,reply: Seq<Value>,h: Heap)
    requires iterator_words(a,p,q,w,names,body), halts(a,w,x,code,origin,to),
        c.3 == w.code.len()-2 && c.0.len() == origin.0.len() && names.len() > 0,
        iterator_request(x.l,heap(x.l,c),c.0[a.top],c.0[a.top+1],c.0[a.top+3],names.len() as int) == Some((reply,h)),
        padded(reply,names.len() as int)[0] == Value::Nil, capture::open_below(c.1,a.top+3),
    ensures ({
        let t=reply_store(iterator_window(a,x,c),h);
        exists |d: Snapshot| #[trigger] pending_loop_arrived(a,w,x,code,c,d,Outcome::LoopDone(t.locals),clip(t,a.top),to)
    }),
{
    let d = iterator_fetch(a,p,q,w,names,body,x,code,origin,c,to,reply,h);
    let t=reply_store(iterator_window(a,x,c),h);
    let post=clip(t,a.top);
    assert(0<=a.top && a.top+4<=x.l.regs.len()<=c.0.len()) by {
        reveal(halts); reveal(begins); reveal(starts); reveal(wired); reveal(serves);
    }
    assert(clip(post,a.top)==post) by { assert(post.locals.take(a.top) =~= post.locals); }
    assert(reached_with_locals(a,x,code,c,d,post,t.locals));
    assert(pending_loop_arrived(a,w,x,code,c,d,Outcome::LoopDone(t.locals),post,to));
}

#[verifier::spinoff_prover]
proof fn iterator_body_edge(a: Gen,p: Gen,q: Gen,w: Gen,names: Seq<String>,body: Block,x: Ctx,
                            code: Seq<u32>,origin: Snapshot,c: Snapshot,to: int,reply: Seq<Value>,h: Heap,bo: Outcome,v: Store)
    -> (next: Snapshot)
    requires iterator_words(a,p,q,w,names,body), halts(a,w,x,code,origin,to),
        c.3 == w.code.len()-2 && c.0.len() == origin.0.len() && names.len() > 0,
        iterator_request(x.l,heap(x.l,c),c.0[a.top],c.0[a.top+1],c.0[a.top+3],names.len() as int) == Some((reply,h)),
        padded(reply,names.len() as int)[0] != Value::Nil, reaches(x.l,code,origin,c), capture::open_below(c.1,a.top+3),
        block_meaning(body,p.scope)(x,Store {
            locals:reply_store(iterator_window(a,x,c),h).locals+padded(reply,names.len() as int),
            ..reply_store(iterator_window(a,x,c),h) }) == Some((bo,v)),
        bo is Normal ==> !close_pending(v.log,a.top+3),
    ensures if bo is Normal {
        reaches(x.l,code,c,next) && next.3 == w.code.len()-2 && next.0.len() == c.0.len()
            && next.0.take(p.top) == v.locals && store(a,x,next)==iteration_cut(v,a.top) && capture::open_below(next.1,a.top+3)
    } else { pending_loop_arrived(a,w,x,code,c,next,bo,clip(v,a.top),to) },
        bo is Goto ==> loop_goto_entry(p,q,body,x,code,c,next,bo,v,to),
{
    let d = iterator_fetch(a,p,q,w,names,body,x,code,origin,c,to,reply,h);
    let t=reply_store(iterator_window(a,x,c),h);
    let u=Store { locals:t.locals+padded(reply,names.len() as int),..t };
    assert(store(p,x,d) == u);
    join(x.l,code,origin,c,d);
    let next = iterator_body_result(a,p,q,w,names,body,x,code,origin,d,to,bo,v);
    if bo is Normal { join(x.l,code,c,d,next); }
    else { prepend_pending(a,w,x,code,c,d,next,bo,clip(v,a.top),to); }
    if bo is Goto { assert(loop_goto_entry(p,q,body,x,code,c,next,bo,v,to)); }
    next
}

// The outer result drops the hidden slots; the body-entry witness retains them.
closed spec fn generic_goto_entry(a:Gen,p:Gen,q:Gen,body:Block,x:Ctx,code:Seq<u32>,
    c:Snapshot,d:Snapshot,o:Outcome,t:Store,to:int) -> bool
{
    exists |v:Store| #[trigger] loop_goto_entry(p,q,body,x,code,c,d,o,v,to) && clip(v,a.top)==t
}

proof fn generic_goto_body(a:Gen,p:Gen,q:Gen,body:Block,x:Ctx,code:Seq<u32>,
    c:Snapshot,d:Snapshot,o:Outcome,v:Store,to:int)
    requires loop_goto_entry(p,q,body,x,code,c,d,o,v,to),
    ensures generic_goto_entry(a,p,q,body,x,code,c,d,o,clip(v,a.top),to),
{}

proof fn prepend_generic_goto(a:Gen,p:Gen,q:Gen,body:Block,x:Ctx,code:Seq<u32>,
    start:Snapshot,c:Snapshot,d:Snapshot,o:Outcome,t:Store,to:int)
    requires reaches(x.l,code,start,c), generic_goto_entry(a,p,q,body,x,code,c,d,o,t,to),
    ensures generic_goto_entry(a,p,q,body,x,code,start,d,o,t,to),
{
    let v=choose |v:Store| #[trigger] loop_goto_entry(p,q,body,x,code,c,d,o,v,to) && clip(v,a.top)==t;
    prepend_loop_goto(p,q,body,x,code,start,c,d,o,v,to);
}

proof fn generic_turn_frame(a:Gen,p:Gen,q:Gen,w:Gen,names:Seq<String>,body:Block,x:Ctx,
    code:Seq<u32>,origin:Snapshot,c:Snapshot,to:int)
    requires iterator_words(a,p,q,w,names,body), halts(a,w,x,code,origin,to),
        c.0.len()==origin.0.len(), names.len()>0,
    ensures 0<=a.top, a.top+4<=c.0.len(), a.top+3<p.top<=c.0.len(),
{
    reveal(halts); reveal(aim); reveal(widened); reveal(entered);
    assert(0<=w.top) by { reveal(sane); }
    begins_frame(a.code.len() as int,aim(a,w,code),x,code,origin);
    reveal(starts); reveal(wired); reveal(serves);
}

#[verifier::spinoff_prover]
#[verifier::rlimit(25)]
proof fn generic_turn(a:Gen,p:Gen,q:Gen,w:Gen,names:Seq<String>,body:Block,x:Ctx,
                      code:Seq<u32>,origin:Snapshot,c:Snapshot,to:int,n:nat,f:Value,state:Value,close:Value,ctrl:Value)
    -> (edge:(Snapshot,bool))
    requires iterator_words(a,p,q,w,names,body), halts(a,w,x,code,origin,to),
        c.3==w.code.len()-2 && c.0.len()==origin.0.len() && names.len()>0, reaches(x.l,code,origin,c),
        capture::open_below(c.1,a.top+3), c.0[a.top]==f && c.0[a.top+1]==state && c.0[a.top+2]==close && c.0[a.top+3]==ctrl,
        advance(iterable(body,p.scope,x),x,store(a,x,c),f,state,close,ctrl,names.len() as int,n).is_some(),
    ensures n>0, ({
        let (d,retry)=edge;
        let run=advance(iterable(body,p.scope,x),x,store(a,x,c),f,state,close,ctrl,names.len() as int,n);
        if retry {
            &&& reaches(x.l,code,origin,d) && reaches(x.l,code,c,d)
            &&& d.3==c.3 && d.0.len()==c.0.len() && capture::open_below(d.1,a.top+3)
            &&& advance(iterable(body,p.scope,x),x,store(a,x,d),d.0[a.top],d.0[a.top+1],d.0[a.top+2],d.0[a.top+3],
                names.len() as int,(n-1) as nat)==run
        } else {
            &&& pending_loop_arrived(a,w,x,code,c,d,run.unwrap().0,run.unwrap().1,to)
            &&& run.unwrap().0 is Goto ==> generic_goto_entry(a,p,q,body,x,code,c,d,run.unwrap().0,run.unwrap().1,to)
        }
    }),
{
    hide(pending_loop_arrived);
    hide(generic_goto_entry);
    hide(loop_goto_entry);
    hide(sane);
    hide(iterator_words);
    hide(halts);
    hide(advance);
    hide(iterable);
    // The iterator round supplies the reply; this proof does not inspect dispatch.
    hide(response);
    hide(store);
    hide(block_meaning);
    let base = a.top;
    let count = names.len() as int;
    generic_turn_frame(a,p,q,w,names,body,x,code,origin,c,to);
    let round = iterable(body, p.scope, x);
    let s = store(a, x, c);
    assert(0<=base && s.locals==c.0.take(base) && s.locals.len()==base
        && base+3<p.top<=x.l.regs.len()<=c.0.len() && heap(x.l,c)==store_heap(s)) by {
        reveal(iterator_words); reveal(halts); reveal(begins); reveal(starts); reveal(wired); reveal(serves);
        reveal(aim); reveal(widened); reveal(sane); reveal(store); reveal(store_heap); reveal(heap);
    }
    let run = advance(round, x, s, f, state, close, ctrl, count, n);
    let (o, t) = run.unwrap();
    let (reply, h) = iterator_round(round, x, s, f, state, close, ctrl, count, n);
    let slots = padded(reply, count);
    assert(0<=base && base+4<=x.l.regs.len()<=c.0.len()) by {
        reveal(halts); reveal(begins); reveal(starts); reveal(wired); reveal(serves);
    }
    iterator_window_heap(a,x,c);
    assert(iterator_window(a,x,c)==iterator_frame(s,f,state,close));
    assert(heap(x.l, c) == store_heap(s));
    assert(iterator_request(x.l,heap(x.l,c),c.0[base],c.0[base+1],c.0[base+3],count)==Some((reply,h)));
    if slots[0] == Value::Nil {
        iterator_exhausted(a,p,q,w,names,body,x,code,origin,c,to,reply,h);
        assert(o==Outcome::LoopDone(c.0.take(base+3)));
        assert(t==Store {locals:s.locals,outside:h.outside,log:h.log,id:h.id});
        let d=choose |d:Snapshot| #[trigger] pending_loop_arrived(a,w,x,code,c,d,o,t,to);
        return (d,false);
    }
    let reply_state=reply_store(iterator_window(a,x,c),h);
    let u=Store {locals:reply_state.locals+slots,..reply_state};
    let (bo, v) = round(u).unwrap();
    assert(bo is Normal ==> !close_pending(v.log,base+3));
    assert(block_meaning(body,p.scope)(x,u)==Some((bo,v))) by {
        reveal(block_meaning); reveal(iterable); reveal(iterable_in); reveal(linear_block_run);
    }
    let next = iterator_body_edge(a,p,q,w,names,body,x,code,origin,c,to,reply,h,bo,v);
    if bo is Normal {
        join(x.l,code,origin,c,next);
        let nf = v.locals[base];
        let ns = v.locals[base+1];
        let nc = v.locals[base+2];
        let ni = v.locals[base+3];
        assert(base + 3 < p.top && next.0.take(p.top) == v.locals);
        assert(next.0[base] == nf && next.0[base+1] == ns && next.0[base+2] == nc && next.0[base+3] == ni);
        assert(store(a,x,next)==iteration_cut(v,base));
        assert(advance(round, x, store(a, x, next), nf, ns, nc, ni, count, (n-1) as nat) == run);
        (next,true)
    } else {
        assert(o == bo && t == clip(v,base));
        if o is Goto { generic_goto_body(a,p,q,body,x,code,c,next,o,v,to); }
        (next,false)
    }
}

#[verifier::spinoff_prover]
#[verifier::rlimit(70)]
proof fn generic_passes(a:Gen,p:Gen,q:Gen,w:Gen,names:Seq<String>,body:Block,x:Ctx,
                        code:Seq<u32>,origin:Snapshot,c:Snapshot,to:int,n:nat,f:Value,state:Value,close:Value,ctrl:Value)
    requires iterator_words(a,p,q,w,names,body), halts(a,w,x,code,origin,to),
        c.3==w.code.len()-2 && c.0.len()==origin.0.len() && names.len()>0, reaches(x.l,code,origin,c),
        capture::open_below(c.1,a.top+3), c.0[a.top]==f && c.0[a.top+1]==state && c.0[a.top+2]==close && c.0[a.top+3]==ctrl,
        advance(iterable(body,p.scope,x),x,store(a,x,c),f,state,close,ctrl,names.len() as int,n).is_some(),
    ensures ({
        let (o,t)=advance(iterable(body,p.scope,x),x,store(a,x,c),f,state,close,ctrl,names.len() as int,n).unwrap();
        exists |d:Snapshot| #[trigger] pending_loop_arrived(a,w,x,code,c,d,o,t,to)
            && (o is Goto ==> generic_goto_entry(a,p,q,body,x,code,c,d,o,t,to))
    }),
    decreases n,
{
    hide(pending_loop_arrived);
    hide(generic_goto_entry);
    let (o,t)=advance(iterable(body,p.scope,x),x,store(a,x,c),f,state,close,ctrl,names.len() as int,n).unwrap();
    let (d,retry)=generic_turn(a,p,q,w,names,body,x,code,origin,c,to,n,f,state,close,ctrl);
    if retry {
        let b=a.top;
        generic_passes(a,p,q,w,names,body,x,code,origin,d,to,(n-1) as nat,d.0[b],d.0[b+1],d.0[b+2],d.0[b+3]);
        let end=choose |end:Snapshot| #[trigger] pending_loop_arrived(a,w,x,code,d,end,o,t,to)
            && (o is Goto ==> generic_goto_entry(a,p,q,body,x,code,d,end,o,t,to));
        if o is Goto { prepend_generic_goto(a,p,q,body,x,code,c,d,end,o,t,to); }
        prepend_pending(a,w,x,code,c,d,end,o,t,to);
    }
}

#[verifier::spinoff_prover]
proof fn iterator_entered(a: Gen,x: Ctx,code: Seq<u32>,d: Snapshot,it: Seq<Value>,t: Store,to: int) -> (e: Snapshot)
    requires it.len() == 4, t.locals.len() == a.top,
        super::super::super::capture::open_below(t.log,a.top),
        0 <= d.3 < code.len(), tag(code[d.3]) == 75, a_of(code[d.3]) == a.top,
        to == d.3+1+bx_of(code[d.3]), 0 <= to < code.len(), tag(code[to]) == 76,
        a.top+4 <= x.l.regs.len() <= d.0.len(), d.0.take(a.top) == t.locals,
        d.0.subrange(a.top,a.top+4) == it, heap(x.l,d) == store_heap(t), iterator_admission(it,t).is_some(),
    ensures reaches(x.l,code,d,e), e.0.len() == d.0.len(),
        super::super::super::capture::open_below(e.1,a.top), ({
        let (error,u) = iterator_admission(it,t).unwrap();
        &&& store(a,x,e) == u
        &&& if error.is_none() { e.3 == to && e.0.subrange(a.top,a.top+4) == seq![it[0],it[1],it[3],it[2]] }
            else { e.3 == -1 && e.1.len() > 0 && e.1.last() == Entry::CloseError(error.unwrap()) }
    }),
{
    let base = a.top;
    let hi = x.l.regs.len() as int;
    let regs = iterator_swap(d.0.take(hi),base);
    let (error,u) = iterator_admission(it,t).unwrap();
    assert(d.0[base+2] == it[2] && d.0[base+3] == it[3]);
    if !live(it[3]) {
        assert(regs == d.0.take(hi).update(base+3,it[2]).update(base+2,it[3]));
        scalar_step(x.l,code,d,regs,to);
        let e = (regs+d.0.skip(hi),d.1,d.2,to);
        assert(e.0.subrange(base,base+4) =~= seq![it[0],it[1],it[3],it[2]]);
        assert(e.0.take(base) =~= t.locals && e.0.skip(hi) =~= t.outside);
        e
    } else {
        let locals = t.locals + seq![it[0],it[1],it[3]];
        assert(regs.take(base+3) =~= locals);
        let h0=store_heap(t);
        let (_,h)=admit_closer((base+2) as usize,locals,h0).unwrap();
        let slots=super::super::super::capture::open_slots(t.log);
        super::super::super::capture::published(slots,t.locals);
        admission_prefix((base+2) as usize,regs,locals,h0,(error,h));
        if error.is_none() {
            super::super::super::capture::refresh_published(slots,t.locals);
        } else {
            capture::refresh_empty(t.locals,h.open);
        }
        assert(u.locals==t.locals);
        let bank = if error.is_none() { regs } else { d.0.take(hi) };
        let expected = (bank+u.outside,u.log,u.id,if error.is_none() { to } else { -1int });
        assert(iterator_prep_answer(x.l,d,code) == Some(expected)) by { reveal(iterator_prep_answer); }
        let e = iterator_prep_step(x.l,code,d);
        assert(e.0.take(base) =~= t.locals && e.0.skip(hi) =~= u.outside);
        if error.is_none() { assert(e.0.subrange(base,base+4) =~= seq![it[0],it[1],it[3],it[2]]); }
        e
    }
}

#[verifier::spinoff_prover]
#[verifier::rlimit(70)]
proof fn generic_runs(a: Gen, m: Gen, p: Gen, q: Gen, w: Gen, names: Seq<String>, vals: Seq<Expr>, body: Block, n: nat)
    requires generic_parts(a, m, p, q, w, names, vals, body),
    ensures pending_loop_runs(a,w,generic_for(names,vals,body,a.scope,n)),
{
    let act = generic_for(names, vals, body, a.scope, n);
    assert forall |x: Ctx,code: Seq<u32>,c: Snapshot,to: int|
        #[trigger] halts(a,w,x,code,c,to) && (#[trigger] act(x,store(a,x,c))).is_some() implies ({
            let (o,u) = act(x,store(a,x,c)).unwrap();
            exists |z: Snapshot| #[trigger] pending_loop_arrived(a,w,x,code,c,z,o,u,to)
        }) by {
        let s = store(a, x, c);
        let base = a.top;
        let header = m.code.len() as int;
        let call = w.code.len() - 2int;
        let aw = aim(a, w, code);
        served(x, m, aw);
        assert forall |k: int| a.code.len() <= k <= header implies #[trigger] code[k] == w.code[k] by {
            assert(!stopped(a, w, k)) by {
                assert forall |j: int| a.exits.len() <= j < w.exits.len() implies #[trigger] w.exits[j] > k by {};
            }
            assert(code[k] == aw.code[k]);
        }
        assert(starts(a.code.len() as int, m, x, code, c)) by {
            assert forall |k: int| a.code.len() <= k < header implies #[trigger] code[k] == m.code[k] by {
                assert(code[k] == w.code[k]);
            }
        }
        let (it, t) = enter_iterator(names, vals, a.scope, x, s).unwrap();
        let d = choose |d: Snapshot| #[trigger] holds(x, code, c, d, it, base, header) && reflects(m,x,d, t);
        assert(code[header] == w.code[header]);
        assert(!stopped(a, w, call)) by {
            assert forall |j: int| a.exits.len() <= j < w.exits.len() implies #[trigger] w.exits[j] < call by {};
        }
        assert(code[call] == w.code[call]) by { assert(code[call] == aw.code[call]); }
        let (err,ready) = iterator_admission(it,t).unwrap();
        reflected_heap(m,x,d,t);
        assert(d.0.take(base)==t.locals);
        assert(d.0.subrange(base,base+4) =~= it) by {
            assert forall |i: int| 0 <= i < 4 implies #[trigger] d.0.subrange(base,base+4)[i] == it[i] by {
                assert(d.0[base+i] == it[i]);
            }
        }
        let e = iterator_entered(a,x,code,d,it,t,call);
        join(x.l,code,c,d,e);
        let (o,u) = act(x,s).unwrap();
        if let Some(error) = err {
            assert(o == Outcome::Raised(error) && u == ready);
            assert(clip(u,base).locals =~= u.locals);
            assert(pending_loop_arrived(a,w,x,code,c,e,o,u,to));
        } else {
            assert(s.locals.len() == base && p.scope == bound(a.scope,names,base+3));
            generic_passes(a,p,q,w,names,body,x,code,c,e,to,n,it[0],it[1],it[3],it[2]);
            let z = choose |z: Snapshot| #[trigger] pending_loop_arrived(a,w,x,code,e,z,o,u,to);
            prepend_pending(a,w,x,code,c,e,z,o,u,to);
        }
    }
}

pub(super) proof fn generic_exited(a: Gen, m: Gen, p: Gen, q: Gen, w: Gen, f: Gen, b: Gen,
                                    names: Seq<String>, vals: Seq<Expr>, body: Block)
    requires sane(a), generic_parts(a, m, p, q, w, names, vals, body),
        sane(f), f == (Gen { code: f.code, exits: a.exits, ..w }), f.code.len() == w.code.len(),
        closure_extension(a,b),
        forall |k: int| 0 <= k < w.code.len() && !stopped(a, w, k) ==> #[trigger] f.code[k] == w.code[k],
        forall |j: int| a.exits.len() <= j < w.exits.len() ==> jumps_to(f.code, #[trigger] w.exits[j] as int, w.code.len() as int),
        emitted(f, b, 54, a.top, 0, 0, false),
    ensures control_grows(a,b), runs(a, b, generic_meaning(names, vals, body, a.scope)),
{
    assert forall |n: nat| runs(a, b, #[trigger] left(generic_for(names, vals, body, a.scope, n))) by {
        let act = generic_for(names, vals, body, a.scope, n);
        generic_runs(a, m, p, q, w, names, vals, body, n);
        assert forall |x: Ctx, s: Store| (#[trigger] act(x, s)).is_some() implies act(x, s).unwrap().1.locals.len() <= s.locals.len() by {
            let (it, t) = enter_iterator(names, vals, a.scope, x, s).unwrap();
            let round = iterable(body, bound(a.scope, names, s.locals.len() + 3int), x);
            given_locals(vals, 4, a.scope, x, s);
            let (err,u) = iterator_admission(it,t).unwrap();
            if live(it[3]) {
                let regs=t.locals+seq![it[0],it[1],it[3]];
                let (_,reply)=admit_closer((t.locals.len()+2) as usize,regs,store_heap(t)).unwrap();
                capture::refresh_length(t.locals,reply.open);
            }
            assert(u.locals.len()==t.locals.len());
            if err.is_none() { advance_locals(round,x,u,it[0],it[1],it[3],it[2],names.len() as int,n); }
        }
        exited(a, w, f, b, act);
    }
    let act = generic_meaning(names, vals, body, a.scope);
    assert forall |x: Ctx, code: Seq<u32>, c: Snapshot, to: int| #[trigger] halts(a, b, x, code, c, to) && act(x, store(a, x, c)).is_some() implies
        ran(a, b, x, code, c, to, act(x, store(a, x, c)).unwrap().0, act(x, store(a, x, c)).unwrap().1) by {
        let s = store(a, x, c);
        let n = picked_iteration(names, vals, body, a.scope, x, s);
        let finite = left(generic_for(names, vals, body, a.scope, n));
        assert(runs(a, b, finite));
    }
    assert(sane(b) && b.scope == a.scope && b.top == a.top);
    assert(control_grows(a,b)) by {
        assert forall |k: int| 0 <= k < a.code.len() implies #[trigger] b.code[k] == a.code[k] by {
            assert(!stopped(a, w, k));
            assert(w.code[k] == a.code[k]);
        }
    }
}
}
