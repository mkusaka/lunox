//! Generic for in the answered-call model, including its hidden closer.
use super::*;

verus! {
closed spec fn iterable_in(body:Block,g:Scope,x:Ctx,resolve:bool) -> spec_fn(Store) -> Run
    decreases body,3int,0nat,
{
    |s:Store| run_block(body,g,x,s,resolve)
}

pub(super) closed spec fn iterable(body:Block,g:Scope,x:Ctx) -> spec_fn(Store) -> Run {
    iterable_in(body,g,x,false)
}

#[verifier::opaque]
pub(super) closed spec fn advance(round: spec_fn(Store) -> Run, x: Ctx, s: Store, f: Value, state: Value,
                               close: Value, ctrl: Value, count: int, fuel: nat) -> Run
    decreases fuel,
{
    if fuel == 0 { None } else {
        match iterator_request(x.l, store_heap(s), f, state, ctrl, count) {
            None => None,
            Some((values, heap)) => {
                let t = Store { outside: heap.outside, log: heap.log, id: heap.id, ..s };
                let slots = padded(values, count);
                if slots[0] == Value::Nil { Some((Outcome::LoopDone(t.locals + seq![f,state,close]),t)) }
                else {
                    let u = Store { locals: t.locals + seq![f, state, close] + slots, ..t };
                    match round(u) {
                        None => None,
                        Some((o, v)) => {
                            let inner = clip(v, s.locals.len() as int);
                            if o is Normal {
                                let b = s.locals.len() as int;
                                if close_pending(v.log,b+3) { None }
                                else { advance(round, x, inner, v.locals[b], v.locals[b+1], v.locals[b+2], v.locals[b+3], count, (fuel - 1) as nat) }
                            } else { Some((o, inner)) }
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
            Some((error,h)) => Some((error,Store{ outside:h.outside,log:h.log,id:h.id,..t })),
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
    ensures n > 0, iterator_request(x.l, store_heap(s), f, state, ctrl, count) == Some(reply), ({
        let slots = padded(reply.0, count);
        let h = reply.1;
        let t = Store { outside: h.outside, log: h.log, id: h.id, ..s };
        let out = advance(round, x, s, f, state, close, ctrl, count, n);
        if slots[0] == Value::Nil { out == Some((Outcome::LoopDone(t.locals+seq![f,state,close]),t)) }
        else {
            let u = Store { locals: s.locals + seq![f, state, close] + slots, ..t };
            let base = s.locals.len() as int;
            &&& round(u).is_some()
            &&& {
                let (o, v) = round(u).unwrap();
                let clipped = clip(v, base);
                if o is Normal {
                    !close_pending(v.log,base+3) && out == advance(round, x, clipped, v.locals[base], v.locals[base+1], v.locals[base+2],
                        v.locals[base+3], count, (n-1) as nat)
                } else { out == Some((o, clipped)) }
            }
        }
    }),
{
    reveal_with_fuel(advance, 1);
    iterator_request(x.l, store_heap(s), f, state, ctrl, count).unwrap()
}

proof fn advance_locals(round: spec_fn(Store) -> Run, x: Ctx, s: Store, f: Value, state: Value, close: Value,
                        ctrl: Value, count: int, n: nat)
    requires advance(round, x, s, f, state, close, ctrl, count, n).is_some(),
    ensures advance(round, x, s, f, state, close, ctrl, count, n).unwrap().1.locals.len() <= s.locals.len(),
    decreases n,
{
    let (vs, h) = iterator_round(round, x, s, f, state, close, ctrl, count, n);
    if padded(vs, count)[0] != Value::Nil {
        let u = Store { locals: s.locals + seq![f, state, close] + padded(vs, count), outside: h.outside, log: h.log, id: h.id };
        let (o, v) = round(u).unwrap();
        if o is Normal {
            let b = s.locals.len() as int;
            advance_locals(round, x, clip(v, b), v.locals[b], v.locals[b+1], v.locals[b+2], v.locals[b+3], count, (n - 1) as nat);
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
    &&& widened(a, w) && prefix(q.constants, w.constants) && prefix(q.captured, w.captured)
    &&& prefix(a.goto_sites,p.goto_sites) && q.goto_sites==w.goto_sites
    &&& w.outer == q.outer && w.stack >= q.stack
    &&& q.top <= w.stack && base + 4 <= w.stack && w.exits == q.exits
    &&& forall |j: int| a.exits.len() <= j < w.exits.len() ==> p.code.len() <= #[trigger] w.exits[j] < q.code.len()
    &&& forall |k: int| p.code.len() <= k < q.code.len() ==> #[trigger] w.code[k] == q.code[k]
    &&& q.code.len() <= call <= q.code.len() + 1
    &&& call > q.code.len() ==> tag(w.code[q.code.len() as int]) == 54 && a_of(w.code[q.code.len() as int]) == base + 3
    &&& word(w.code[call], 76, base, 0, names.len() as int, false)
    &&& tag(w.code[call + 1]) == 77 && a_of(w.code[call + 1]) == base && call + 2 - bx_of(w.code[call + 1]) == p.code.len()
}

pub(super) open spec fn generic_parts(a: Gen, m: Gen, p: Gen, q: Gen, w: Gen, names: Seq<String>, vals: Seq<Expr>, body: Block) -> bool {
    let header = m.code.len() as int;
    &&& iterator_words(a, p, q, w, names, body)
    &&& grows(a, m) && adjusted(a, m, vals, a.top, 4) && p.code.len() == header + 1
    &&& prefix(m.constants, w.constants) && prefix(m.captured, w.captured) && w.stack >= m.stack
    &&& prefix(m.code, w.code)
    &&& tag(w.code[header]) == 75 && a_of(w.code[header]) == a.top && header + 1 + bx_of(w.code[header]) == w.code.len() - 2
}

proof fn generic_body(a: Gen, p: Gen, q: Gen, w: Gen, x: Ctx, code: Seq<u32>, c: Snapshot, d: Snapshot, to: int)
    requires halts(a, w, x, code, c, to), widened(p, q), p.exits == a.exits, q.exits == w.exits,
        prefix(q.constants, w.constants), prefix(q.captured, w.captured), q.outer == w.outer && q.stack <= w.stack,
        q.scope.flags == w.scope.flags,
        a.code.len() <= p.code.len() <= q.code.len() <= w.code.len(), p.top <= w.stack,
        forall |k: int| p.code.len() <= k < q.code.len() ==> #[trigger] w.code[k] == q.code[k],
        d.0.len() == c.0.len() && d.3 == p.code.len(), reaches(x.l,code,c,d),
    ensures halts(p, q, x, code, d, to),
{
    let (aq, aw) = (aim(p, q, code), aim(a, w, code));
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
        word(code[c.3], 76, base, 0, count, false), 0 < count,
        base + 3 + count <= l.regs.len() <= c.0.len(),
        tag(code[c.3+1]) == 77 && a_of(code[c.3+1]) == base && c.3 + 2 - bx_of(code[c.3+1]) == body,
        iterator_request(l, heap(l, c), c.0[base], c.0[base+1], c.0[base+3], count) == Some((reply, h)),
    ensures reaches(l, code, c, d), d.0.len() == c.0.len(), heap(l, d) == h,
        d.3 == if padded(reply, count)[0] == Value::Nil { c.3 + 2 } else { body },
        forall |i: int| 0 <= i < base + 3 ==> #[trigger] d.0[i] == c.0[i],
        forall |j: int| 0 <= j < count ==> #[trigger] d.0[base+3+j] == padded(reply, count)[j],
{
    let hi = l.regs.len() as int;
    let e = iterator_answer(l, c, code).unwrap();
    answer_iterator(l, c, code, e);
    assert(e.0.skip(hi) =~= h.outside);
    assert(e.0[base+3] == padded(reply, count)[0]);
    let at = if e.0[base+3] == Value::Nil { c.3 + 2 } else { body };
    scalar_step(l, code, e, e.0.take(hi), at);
    assert(e.0.take(hi) + e.0.skip(hi) =~= e.0);
    let d = (e.0, e.1, e.2, at);
    join(l, code, c, e, d);
    d
}

proof fn iterator_body_result(a: Gen, p: Gen, q: Gen, w: Gen, names: Seq<String>, body: Block,
                              x: Ctx, code: Seq<u32>, origin: Snapshot, d: Snapshot, to: int,
                              o: Outcome, v: Store) -> (end: Snapshot)
    requires iterator_words(a, p, q, w, names, body), halts(a, w, x, code, origin, to),
        d.0.len() == origin.0.len() && d.3 == p.code.len(), reaches(x.l,code,origin,d),
        block_meaning(body, p.scope)(x, store(p, x, d)) == Some((o, v)),
        o is Normal ==> !close_pending(v.log,a.top+3),
    ensures if o is Normal {
        reaches(x.l, code, d, end) && end.0.len() == d.0.len() && end.3 == w.code.len()-2
            && end.0.take(p.top) == v.locals && store(a, x, end) == clip(v, a.top)
    } else { arrived(a, w, x, code, d, end, o, clip(v, a.top), to) },
        o is Goto ==> halts(p,q,x,code,d,to) && arrived(p,q,x,code,d,end,o,v,to),
{
    generic_body(a, p, q, w, x, code, origin, d, to);
    assert(ran(p, q, x, code, d, to, o, v));
    let z = choose |z: Snapshot| #[trigger] arrived(p, q, x, code, d, z, o, v, to);
    let base = a.top;
    let clipped = clip(v, base);
    if o is Normal {
        let call = w.code.len()-2int;
        let next: Snapshot = (z.0, z.1, z.2, call);
        if z.3 != call {
            assert(!stopped(a, w, z.3)) by {
                assert forall |j: int| a.exits.len() <= j < w.exits.len() implies #[trigger] w.exits[j] < q.code.len() by {
                    assert(w.exits[j] == q.exits[j]);
                    assert(q.exits[j] < q.code.len());
                }
            }
            assert(code[z.3] == aim(a, w, code).code[z.3]);
            close_step(x.l, code, z);
            join(x.l, code, d, z, next);
        }
        assert(store(a, x, next).locals =~= clipped.locals);
        next
    } else {
        assert(clip(clip(v, p.top), base).locals =~= clipped.locals);
        assert(clip(clipped, base).locals =~= clipped.locals);
        if o is Broke {
            assert(reached_with_locals(p,x,code,d,z,v,o->Broke_0));
            assert(store(a, x, z).locals =~= store(p, x, z).locals.take(base));
            assert(store(a, x, z) == clipped);
            assert(reached_with_locals(a,x,code,d,z,clipped,o->Broke_0));
        } else {
            assert(z.0.take(base) =~= clipped.locals);
        }
        if o is Goto { widen_pause(p,q,a,w,z,o); assert(store(a,x,z)==clipped); }
        assert(arrived(a, w, x, code, d, z, o, clipped, to));
        z
    }
}

proof fn iterator_fetch(a: Gen, p: Gen, q: Gen, w: Gen, names: Seq<String>, body: Block,
                        x: Ctx, code: Seq<u32>, origin: Snapshot, c: Snapshot, to: int,
                        reply: Seq<Value>, h: Heap) -> (d: Snapshot)
    requires iterator_words(a, p, q, w, names, body), halts(a, w, x, code, origin, to),
        c.3 == w.code.len()-2 && c.0.len() == origin.0.len() && names.len() > 0,
        iterator_request(x.l, heap(x.l, c), c.0[a.top], c.0[a.top+1], c.0[a.top+3], names.len() as int)
            == Some((reply, h)),
    ensures reaches(x.l, code, c, d), heap(x.l, d) == h, d.0.len() == c.0.len(),
        d.3 == if padded(reply, names.len() as int)[0] == Value::Nil { w.code.len() as int } else { p.code.len() as int },
        d.0.take(a.top) == c.0.take(a.top), d.0.take(p.top) == c.0.take(a.top+3) + padded(reply, names.len() as int),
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
    assert(d.0.take(a.top) =~= c.0.take(a.top));
    let base = a.top;
    let count = names.len() as int;
    let slots = padded(reply, count);
    let window = c.0.take(base+3) + slots;
    assert(base + 3 + count == p.top && slots.len() == count);
    assert(d.0.take(p.top) =~= window) by {
        assert forall |i: int| 0 <= i < p.top implies d.0.take(p.top)[i] == #[trigger] window[i] by {
            if i < base+3 {
                assert(d.0[i] == c.0[i]);
            } else {
                assert(d.0[base+3+(i-base-3)] == slots[i-base-3]);
            }
        }
    }
    d
}

#[verifier::spinoff_prover]
proof fn iterator_exhausted(a: Gen,p: Gen,q: Gen,w: Gen,names: Seq<String>,body: Block,x: Ctx,
                            code: Seq<u32>,origin: Snapshot,c: Snapshot,to: int,reply: Seq<Value>,h: Heap)
    requires iterator_words(a,p,q,w,names,body), halts(a,w,x,code,origin,to),
        c.3 == w.code.len()-2 && c.0.len() == origin.0.len() && names.len() > 0,
        iterator_request(x.l,heap(x.l,c),c.0[a.top],c.0[a.top+1],c.0[a.top+3],names.len() as int) == Some((reply,h)),
        padded(reply,names.len() as int)[0] == Value::Nil,
    ensures ({
        let t = Store{ locals:store(a,x,c).locals,outside:h.outside,log:h.log,id:h.id };
        let regs = c.0.take(a.top+3);
        exists |d: Snapshot| #[trigger] pending_loop_arrived(a,w,x,code,c,d,Outcome::LoopDone(regs),t,to)
    }),
{
    let d = iterator_fetch(a,p,q,w,names,body,x,code,origin,c,to,reply,h);
    let t = Store{ locals:store(a,x,c).locals,outside:h.outside,log:h.log,id:h.id };
    let regs = c.0.take(a.top+3);
    assert(clip(t,a.top).locals =~= t.locals);
    assert(d.0.take(a.top+3) =~= regs);
    assert(pending_loop_arrived(a,w,x,code,c,d,Outcome::LoopDone(regs),t,to));
}

#[verifier::spinoff_prover]
proof fn iterator_body_edge(a: Gen,p: Gen,q: Gen,w: Gen,names: Seq<String>,body: Block,x: Ctx,
                            code: Seq<u32>,origin: Snapshot,c: Snapshot,to: int,reply: Seq<Value>,h: Heap,bo: Outcome,v: Store)
    -> (next: Snapshot)
    requires iterator_words(a,p,q,w,names,body), halts(a,w,x,code,origin,to),
        c.3 == w.code.len()-2 && c.0.len() == origin.0.len() && names.len() > 0,
        iterator_request(x.l,heap(x.l,c),c.0[a.top],c.0[a.top+1],c.0[a.top+3],names.len() as int) == Some((reply,h)),
        padded(reply,names.len() as int)[0] != Value::Nil, reaches(x.l,code,origin,c),
        block_meaning(body,p.scope)(x,Store { locals:c.0.take(a.top+3)+padded(reply,names.len() as int),
            outside:h.outside,log:h.log,id:h.id }) == Some((bo,v)),
        bo is Normal ==> !close_pending(v.log,a.top+3),
    ensures if bo is Normal {
        reaches(x.l,code,c,next) && next.3 == w.code.len()-2 && next.0.len() == c.0.len()
            && next.0.take(p.top) == v.locals && store(a,x,next) == clip(v,a.top)
    } else { pending_loop_arrived(a,w,x,code,c,next,bo,clip(v,a.top),to) },
        bo is Goto ==> loop_goto_entry(p,q,body,x,code,c,next,bo,v,to),
{
    let d = iterator_fetch(a,p,q,w,names,body,x,code,origin,c,to,reply,h);
    let u = Store{ locals:c.0.take(a.top+3)+padded(reply,names.len() as int),outside:h.outside,log:h.log,id:h.id };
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
        c.0[a.top]==f && c.0[a.top+1]==state && c.0[a.top+2]==close && c.0[a.top+3]==ctrl,
        advance(iterable(body,p.scope,x),x,store(a,x,c),f,state,close,ctrl,names.len() as int,n).is_some(),
    ensures n>0, ({
        let (d,retry)=edge;
        let run=advance(iterable(body,p.scope,x),x,store(a,x,c),f,state,close,ctrl,names.len() as int,n);
        if retry {
            &&& reaches(x.l,code,origin,d) && reaches(x.l,code,c,d)
            &&& d.3==c.3 && d.0.len()==c.0.len()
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
    let base = a.top;
    let count = names.len() as int;
    generic_turn_frame(a,p,q,w,names,body,x,code,origin,c,to);
    let round = iterable(body, p.scope, x);
    let s = store(a, x, c);
    let run = advance(round, x, s, f, state, close, ctrl, count, n);
    let (o, t) = run.unwrap();
    let (reply, h) = iterator_round(round, x, s, f, state, close, ctrl, count, n);
    assert(n > 0 && s.locals.len() == base);
    let slots = padded(reply, count);
    assert(heap(x.l, c) == store_heap(s));
    assert(iterator_request(x.l,heap(x.l,c),c.0[base],c.0[base+1],c.0[base+3],count)==Some((reply,h)));
    assert(c.0.take(base+3) =~= s.locals + seq![f,state,close]) by {
        reveal(store);
        assert forall |i:int| 0<=i<base+3 implies c.0.take(base+3)[i]==(s.locals+seq![f,state,close])[i] by {
            if i<base { assert(s.locals[i]==c.0[i]); }
        }
    }
    if slots[0] == Value::Nil {
        iterator_exhausted(a,p,q,w,names,body,x,code,origin,c,to,reply,h);
        assert(o==Outcome::LoopDone(c.0.take(base+3)));
        assert(t==Store {locals:s.locals,outside:h.outside,log:h.log,id:h.id});
        let d=choose |d:Snapshot| #[trigger] pending_loop_arrived(a,w,x,code,c,d,o,t,to);
        return (d,false);
    }
    let u = Store { locals:c.0.take(base+3)+slots,outside:h.outside,log:h.log,id:h.id };
    assert(round(u).is_some());
    let (bo,v)=round(u).unwrap();
    assert(bo is Normal ==> !close_pending(v.log,base+3));
    assert(block_meaning(body,p.scope)(x,u)==Some((bo,v))) by { reveal(iterable); }
    let next = iterator_body_edge(a,p,q,w,names,body,x,code,origin,c,to,reply,h,bo,v);
    if bo is Normal {
        join(x.l,code,origin,c,next);
        let nf = v.locals[base];
        let ns = v.locals[base+1];
        let nc = v.locals[base+2];
        let ni = v.locals[base+3];
        assert(base + 3 < p.top && next.0.take(p.top) == v.locals);
        assert(next.0[base] == nf && next.0[base+1] == ns && next.0[base+2] == nc && next.0[base+3] == ni);
        assert(store(a, x, next) == clip(v, base));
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
        c.0[a.top]==f && c.0[a.top+1]==state && c.0[a.top+2]==close && c.0[a.top+3]==ctrl,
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
        0 <= d.3 < code.len(), tag(code[d.3]) == 75, a_of(code[d.3]) == a.top,
        to == d.3+1+bx_of(code[d.3]), 0 <= to < code.len(), tag(code[to]) == 76,
        a.top+4 <= x.l.regs.len() <= d.0.len(), d.0.take(a.top) == t.locals,
        d.0.subrange(a.top,a.top+4) == it, heap(x.l,d) == store_heap(t), iterator_admission(it,t).is_some(),
    ensures reaches(x.l,code,d,e), e.0.len() == d.0.len(), ({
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
        admission_prefix((base+2) as usize,regs,locals,store_heap(t),(error,store_heap(u)));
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
        let d = choose |d: Snapshot| #[trigger] holds(x, code, c, d, it, base, header) && reflects(m, x, c, d, t);
        assert(code[header] == w.code[header]);
        assert(!stopped(a, w, call)) by {
            assert forall |j: int| a.exits.len() <= j < w.exits.len() implies #[trigger] w.exits[j] < call by {};
        }
        assert(code[call] == w.code[call]) by { assert(code[call] == aw.code[call]); }
        let (err,ready) = iterator_admission(it,t).unwrap();
        assert(d.0.take(base) =~= t.locals) by {
            assert forall |i: int| 0 <= i < base implies #[trigger] d.0.take(base)[i] == t.locals[i] by {
                assert(d.0[i] == c.0[i]);
            }
        }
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
