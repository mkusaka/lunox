//! Statements over the expression semantics: conditions, stores, value
//! lists, assignments with their conflicts and local declarations.
use super::*;
use crate::loop_words::loop_words;
use crate::{advance_regs, countdown, prepare_regs, prepared};
use super::byte;
use crate::constants::can_emit_self;
use crate::places::{adjusted_arity, key, overwritten, rewrite_conflict, rewritten, table};

#[path = "generic_for.rs"]
mod generic;
use generic::*;

#[path = "local_function.rs"]
mod local_functions;
use local_functions::kernels::local_function;

#[path = "label_witnesses.rs"]
mod label_witnesses;

#[path = "reply_witnesses.rs"]
mod reply_witnesses;

#[path = "raised.rs"]
pub(crate) mod raised;

#[path = "assignment_places.rs"]
pub(super) mod assignment_places;

#[path = "linear_goto.rs"]
pub(super) mod linear_goto;

#[path = "source_layout.rs"]
pub(crate) mod source_layout;
use source_layout::*;
#[path = "statement_runs.rs"]
pub(super) mod statement_runs;
use statement_runs::*;
#[path = "flat_returns.rs"]
pub(super) mod flat_returns;
use super::goto_lowering::{active_mark,active_mark_name,marked_active,pending_scope,label_stack,label_stack_extends,
    label_stack_kept,label_stack_same,kept_label_stack,marks_match,marks_append,marks_complete};
use super::goto_lowering::kernels::Labels;
use super::closure_lowering::{appended_plain_closures,closure_extension,closure_extensions_join,extension_range,kept_closures,loop_closures,patched_closures,unchanged_closures};

#[path = "../../src/kernels/scan_closer.rs"]
mod close_scan;

verus! {
pub(crate) type Act = spec_fn(Ctx, Store) -> Option<Store>;

// The existing scalar exit lemmas do not consume live close replies.
#[verifier::opaque]
closed spec fn no_live_exit(before: Store, after: Store) -> bool {
    registrations(before) == registrations(after)
}

// Distinct captures of one function name distinct cells. Only
// debug.upvaluejoin breaks this.
pub(crate) closed spec fn begins(start: int, g: Gen, x: Ctx, code: Seq<u32>, c: Snapshot) -> bool {
    starts(start, g, x, code, c)
        && forall |i: int, j: int| 0 <= i < j < x.l.up.len() ==> #[trigger] x.l.up@[i] != #[trigger] x.l.up@[j]
}

pub(super) proof fn begins_frame(start:int,g:Gen,x:Ctx,code:Seq<u32>,c:Snapshot)
    requires begins(start,g,x,code,c),
    ensures starts(start,g,x,code,c),
{
}

pub(super) proof fn begins_recode(start:int,a:Gen,b:Gen,x:Ctx,c:Snapshot,old:Seq<u32>,new:Seq<u32>)
    requires begins(start,a,x,old,c), starts(start,b,x,new,c),
    ensures begins(start,b,x,new,c),
{ reveal(begins); }

pub(super) proof fn begins_pc(a:Gen,x:Ctx,code:Seq<u32>,c:Snapshot,d:Snapshot)
    requires begins(c.3,a,x,code,c), d.0==c.0, d.1==c.1, 0<=d.3<=a.code.len(), c.3<=d.3, reaches(x.l,code,c,d),
    ensures begins(d.3,a,x,code,d),
{ reveal(begins); reveal(starts); allocation_schedule_reached(x,code,c,d); }

pub(crate) closed spec fn ended(g: Gen, x: Ctx, code: Seq<u32>, c: Snapshot, d: Snapshot, t: Store) -> bool {
    reaches(x.l,code,c,d) && d.3==g.code.len() && d.0.len()==c.0.len() && reflects(g,x,d,t)
}

pub(super) proof fn ended_here(g:Gen,x:Ctx,code:Seq<u32>,c:Snapshot)
    requires c.3==g.code.len(), 0<=g.top<=x.l.regs.len()<=c.0.len(),
        super::super::super::capture::open_below(c.1,g.top as int),
    ensures ended(g,x,code,c,c,store(g,x,c)),
{
    stay(x.l,code,c);
    assert(reflects(g,x,c,store(g,x,c)));
}

pub(super) proof fn ended_at(g: Gen, x: Ctx, code: Seq<u32>, c: Snapshot, d: Snapshot, t: Store)
    requires ended(g,x,code,c,d,t),
    ensures reaches(x.l,code,c,d), d.3==g.code.len(), d.0.len()==c.0.len(), store(g,x,d)==t,
{
}

pub(super) proof fn ended_heap(g:Gen,x:Ctx,code:Seq<u32>,c:Snapshot,d:Snapshot,t:Store)
    requires ended(g,x,code,c,d,t),
    ensures heap(x.l,d)==store_heap(t),
{
    reflected_heap(g,x,d,t);
}

// The simulation theorem for a statement. Scratch registers above the
// locals are free afterwards.
pub(crate) closed spec fn performs(a: Gen, b: Gen, act: Act) -> bool {
    forall |x: Ctx, code: Seq<u32>, c: Snapshot| #[trigger] begins(a.code.len() as int, b, x, code, c)
        && super::super::super::capture::open_below(c.1,a.top as int) ==>
        match act(x, store(a, x, c)) {
            None => true,
            Some(t) => exists |d: Snapshot| #[trigger] ended(b, x, code, c, d, t),
        }
}

proof fn onward(start: int, a: Gen, b: Gen, x: Ctx, code: Seq<u32>, c: Snapshot, d: Snapshot, lo: int)
    requires
        0 <= start <= a.code.len(), later(start, a, b), starts(start, b, x, code, c),
        moved(x, code, c, d, a.code.len() as int, lo), a.top <= lo,
        super::super::super::capture::open_below(d.1,a.top as int),
    ensures starts(a.code.len() as int, b, x, code, d),
{
    allocation_schedule_reached(x,code,c,d);
    assert(wired(a.code.len() as int,b,x,code,d)) by { reveal(wired); }
}

proof fn moved_twice(x: Ctx, code: Seq<u32>, c: Snapshot, d: Snapshot, e: Snapshot, pc: int, end: int, lo: int, high: int)
    requires moved(x, code, c, d, pc, lo), moved(x, code, d, e, end, high), lo <= high,
    ensures moved(x, code, c, e, end, lo),
{
    join(x.l, code, c, d, e);
    compose_frame(x,c,d,e,lo,high,lo);
}

// A value that landed at or above lo is an ordinary move.
proof fn landed_moved(g: Gen, x: Ctx, code: Seq<u32>, c: Snapshot, out: (Value, Store), d: Snapshot, r: int, lo: int)
    requires lands(g, x, code, c, out, d, r, lo, false),
    ensures moved(x, code, c, d, g.code.len() as int, lo), d.0[r] == out.0, 0 <= r < x.l.regs.len(),
        out.1 == store(g, x, c) ==> heap(x.l, d) == heap(x.l, c),
{
    if out.1==store(g,x,c) {
        reflected_heap(g,x,d,out.1);
        assert(reflects(g,x,c,out.1));
        reflected_heap(g,x,c,out.1);
    }
}

// Conditions

// The reserved jump is still open. Any later patch may replace it.
pub(crate) closed spec fn open(g: Gen) -> Gen { Gen { code: g.code.drop_last(), ..g } }

pub(crate) closed spec fn jumps(g: Gen, code: Seq<u32>) -> bool {
    let n = g.code.len() as int;
    n < code.len() && tag(code[n - 1]) == 56 && 0 <= n + delta(code[n - 1]) < code.len()
}

pub(crate) closed spec fn forked(g: Gen, x: Ctx, code: Seq<u32>, c: Snapshot, v: Value, d: Snapshot, lo: int) -> bool {
    let n = g.code.len() as int;
    moved(x, code, c, d, if live(v) { n } else { n + delta(code[n - 1]) }, lo)
}

// A true condition continues after the reserved jump, a false one goes
// where that jump is finally patched to.
pub(crate) closed spec fn chooses(a: Gen, b: Gen, m: M) -> bool {
    tag(b.code.last()) == 56 && forall |x: Ctx, code: Seq<u32>, c: Snapshot|
        #[trigger] starts(a.code.len() as int, open(b), x, code, c) && jumps(b, code) ==>
        match m(x, store(b, x, c)) {
            None => true,
            Some(out) => exists |d: Snapshot| #[trigger] forked(b, x, code, c, out.0, d, a.top) && reflects(b,x,d, out.1),
        }
}

#[verifier::spinoff_prover]
proof fn compared_choice(a: Gen, t: Gen, b: Gen, e: Expr)
    requires
        grows(a, t), t.code.len() > a.code.len(), tests(a.code.len() as int, t, meaning(e, a.scope), a.top, false),
        pushed(t, b, b.code.last()), tag(b.code.last()) == 56,
    ensures grows(a, b), chooses(a, b, meaning(e, a.scope)), b.code.len() > a.code.len(),
{
    grown(a, t, b);
    let o = open(b);
    assert(o.code =~= t.code);
    let start = a.code.len() as int;
    let m = meaning(e, a.scope);
    assert forall |x: Ctx, code: Seq<u32>, c: Snapshot| #[trigger] starts(start, open(b), x, code, c) && jumps(b, code)
        && m(x, store(b, x, c)).is_some() implies
        exists |d: Snapshot| #[trigger] forked(b, x, code, c, m(x, store(b, x, c)).unwrap().0, d, a.top)
        && reflects(b,x,d, m(x, store(b, x, c)).unwrap().1) by {
        let s = store(b, x, c);
        earlier(start, t, o, x, code, c);

        let out = m(x, s).unwrap();
        let d = choose |d: Snapshot| #[trigger] decides(t, x, code, c, out, d, a.top, false);
        assert(code[d.3] == o.code[d.3]);
        let (on, h) = compare_vote(x.l, d, code[d.3]).unwrap();
        let f = compare_step(x, code, d, on, h);
        join(x.l, code, c, d, f);
        compose_frame(x,c,d,f,a.top,x.l.regs.len() as int,a.top);
        assert(f.0.take(b.top) =~= out.1.locals);
        assert(reflects(b,x,f,out.1));
        assert(forked(b, x, code, c, out.0, f, a.top));
    }
}

proof fn tested_choice(a: Gen, begin: Gen, read: Gen, t: Gen, b: Gen, e: Expr, r: int, next: int)
    requires
        grows(a, begin), a.code == begin.code, grows(begin, read), placed(begin, read, e, r, a.top, next),
        emitted(read, t, 66, r, 0, 0, false), pushed(t, b, b.code.last()), tag(b.code.last()) == 56,
    ensures grows(a, b), chooses(a, b, meaning(e, a.scope)), b.code.len() > a.code.len(),
{
    grown(a, begin, read);
    grown(read, t, b);
    grown(a, read, b);
    let o = open(b);
    assert(o.code =~= t.code);
    let start = a.code.len() as int;
    let m = meaning(e, a.scope);
    let lo = if next == a.top { 255 } else { a.top };
    assert((1u32 << 15) == 32768u32) by(bit_vector);
    assert forall |x: Ctx, code: Seq<u32>, c: Snapshot| #[trigger] starts(start, open(b), x, code, c) && jumps(b, code)
        && m(x, store(b, x, c)).is_some() implies
        exists |d: Snapshot| #[trigger] forked(b, x, code, c, m(x, store(b, x, c)).unwrap().0, d, a.top)
        && reflects(b,x,d, m(x, store(b, x, c)).unwrap().1) by {
        let s = store(b, x, c);
        earlier(start, read, o, x, code, c);

        let out = m(x, s).unwrap();
        let d = run(start, read, m, r, lo, false, x, code, c);
        assert(code[d.3] == o.code[d.3]);
        let n = x.l.regs.len() as int;
        let regs = d.0.take(n);
        let pc = if live(out.0) { d.3 + 2 } else { d.3 + 2 + delta(code[d.3 + 1]) };
        scalar_step(x.l, code, d, regs, pc);
        assert(regs + d.0.skip(n) =~= d.0);
        let f: Snapshot = (d.0, d.1, d.2, pc);
        join(x.l, code, c, d, f);
        assert(forked(b, x, code, c, out.0, f, a.top));
    }
}

// Stores

pub(crate) closed spec fn put(s: Store, r: Ref, v: Value) -> Store {
    match r {
        Ref::Slot(i) => Store { locals: s.locals.update(i, v), ..s },
        Ref::Outside(i) => Store { outside: s.outside.update(i, v), ..s },
        Ref::Field(at) => Store { log: s.log.push(Entry::Write { at, value: v }), ..s },
        Ref::Index(..) => s,
    }
}

pub(crate) closed spec fn put_ref(x: Ctx, s: Store, r: Ref, v: Value) -> Option<Store> {
    if is_index(r) {
        match write_index(x.l,r,v,store_heap(s)) {
            Some(h)=>Some(reply_store(s,h)), None=>None,
        }
    } else { Some(put(s,r,v)) }
}

pub(super) proof fn field_put_keeps_frame(x:Ctx,s:Store,r:Ref,v:Value,t:Store)
    requires is_index(r), put_ref(x,s,r,v)==Some(t),
    ensures expression_effect(s,t),
{
    let h=write_index(x.l,r,v,store_heap(s)).unwrap();
    write_keeps_registrations(x.l,r,v,store_heap(s),h);
    reply_keeps_locals(s,h);
}

pub(super) proof fn field_put_keeps_registrations(x:Ctx,s:Store,r:Ref,v:Value)
    requires is_index(r), put_ref(x,s,r,v).is_some(),
    ensures registrations(put_ref(x,s,r,v).unwrap())==registrations(s),
{
    let h=store_heap(s);
    write_keeps_registrations(x.l,r,v,h,write_index(x.l,r,v,h).unwrap());
}

pub(crate) closed spec fn written(x: Ctx, d: Snapshot, r: Ref, v: Value, pc: int) -> Snapshot {
    match r {
        Ref::Slot(i) => (d.0.update(i, v), d.1, d.2, pc),
        Ref::Outside(i) => (d.0.update(x.l.regs.len() + i, v), d.1, d.2, pc),
        Ref::Field(_) | Ref::Index(..) => match write_index(x.l,r,v,heap(x.l,d)) {
            Some(h)=>(reply_regs(x.l,d,h)+h.outside,h.log,h.id,pc),
            None=>(d.0,d.1,d.2,pc),
        },
    }
}

pub(crate) closed spec fn store_word(w: u32, p: Place, value: int, k: bool) -> bool {
    match p {
        Place::Local(r) => !k && word(w, 0, r as int, value, 0, false),
        Place::Upvalue(id) => !k && word(w, 10, value, id as int, 0, false),
        Place::Upfield(id, i) => word(w, 15, id as int, i as int, value, k),
        Place::Index(t, i) => word(w, 16, t as int, i as int, value, k),
        Place::Integer(t, i) => word(w, 17, t as int, i as int, value, k),
        Place::Field(t, i) => word(w, 18, t as int, i as int, value, k),
    }
}

pub(crate) closed spec fn stored(a: Gen, b: Gen, p: Place, value: int) -> bool {
    grows(a, b) && if p == Place::Local(value as usize) { b == a } else {
        pushed(a, b, b.code.last()) && store_word(b.code.last(), p, value, false)
    }
}

pub(super) proof fn emitted_store_word(a:Gen,b:Gen,p:Place,v:int)
    requires stored(a,b,p,v), !(p is Local),
    ensures grows(a,b), pushed(a,b,b.code.last()), store_word(b.code.last(),p,v,false),
{ reveal(stored); }

pub(crate) closed spec fn field_of(op: Op, t: usize, k: usize) -> Option<Place> {
    match op {
        Op::Settabup => Some(Place::Upfield(t, k)),
        Op::Settable => Some(Place::Index(t, k)),
        Op::Seti => Some(Place::Integer(t, k)),
        Op::Setfield => Some(Place::Field(t, k)),
        _ => None,
    }
}

proof fn raw_field_bank(x:Ctx,d:Snapshot,at:Address,v:Value,pc:int)
    requires x.l.regs.len()<=d.0.len(), !needs_field(Request::NewIndex,at,heap(x.l,d)),
        write_index(x.l,Ref::Field(at),v,heap(x.l,d)).is_some(),
    ensures written(x,d,Ref::Field(at),v,pc).0==d.0,
{
    use super::super::super::capture;
    let size=x.l.regs.len() as int;
    let h=heap(x.l,d);
    let k=write_index(x.l,Ref::Field(at),v,h).unwrap();
    let regs=d.0.take(size);
    assert(k.open==h.open && k.outside==h.outside);
    capture::published(capture::open_slots(d.1),d.0);
    capture::refresh_length(regs,k.open);
    assert(reply_regs(x.l,d,k) =~= regs) by {
        assert forall |i:int| 0<=i<size implies #[trigger] capture::refresh(regs,k.open)[i]==regs[i] by {
            capture::refreshed(regs,k.open,i);
        }
    }
    assert(regs+d.0.skip(size) =~= d.0);
}

#[verifier::spinoff_prover]
proof fn store_operands(g: Gen, x: Ctx, code: Seq<u32>, d: Snapshot, p: Place, r: Ref, value: int, k: bool)
    requires !(p is Local),
        serves(x, g), 0 <= d.3 < code.len(), x.l.regs.len() <= d.0.len(), denotes(x, d.0, p, r), store_word(code[d.3], p, value, k),
        forall |i: int| 0 <= i < x.l.up.len() ==> x.l.regs.len() <= #[trigger] x.l.up@[i] < d.0.len(),
        match p { Place::Local(reg) => reg < x.l.regs.len(), _ => true },
        if k { 0 <= value < x.l.constants.len() } else { 0 <= value < x.l.regs.len() },
        is_index(r) ==> write_index(x.l,r,if k { x.l.constants@[value] } else { d.0[value] },heap(x.l,d)).is_some(),
    ensures
        bind::decode_spec(code[d.3]) matches bind::Action::Store(base,key,src)
            ==> bind::readable(&x.l,d.0,base) && bind::readable(&x.l,d.0,key) && bind::readable(&x.l,d.0,src)
            && field(bind::read(&x.l,d.0,base),bind::read(&x.l,d.0,key))==Some(r)
            && bind::read(&x.l,d.0,src)==(if k { x.l.constants@[value] } else { d.0[value] }),
        !super::super::super::numeric::supported(code[d.3]),
{
    let w = code[d.3];
    assert(((w >> 7) & 255u32) as usize == a_of(w) && ((w >> 16) & 255u32) as usize == b_of(w)
        && ((w >> 24) & 255u32) as usize == c_of(w));
    assert(!super::super::super::numeric::supported(w)) by { reveal(super::super::super::numeric::supported); }
    if !k { assert(x.l.regs@[value] == value); }
    match p {
        Place::Index(t, i) => { assert(x.l.regs@[t as int] == t && x.l.regs@[i as int] == i); },
        Place::Integer(t, _) | Place::Field(t, _) => { assert(x.l.regs@[t as int] == t); },
        _ => {},
    }
    if let bind::Action::Store(base,key,src)=bind::decode_spec(w) {
        assert(field(bind::read(&x.l,d.0,base),bind::read(&x.l,d.0,key))==Some(r));
        if p is Upfield || p is Field {
            assert(pool_consumers::pool_index(code,d.3,pool_consumers::PoolUse::Key)==Some(b_of(w)));
            assert(x.l.constants@[b_of(w)]==ref_key(r));
        }
        if k {
            assert(pool_consumers::pool_index(code,d.3,pool_consumers::PoolUse::Stored)==Some(value));
            assert(x.l.constants@[value]==bind::read(&x.l,d.0,src));
        }
    }
}

#[verifier::spinoff_prover]
proof fn store_step(g: Gen, x: Ctx, code: Seq<u32>, d: Snapshot, p: Place, r: Ref, value: int, k: bool)
    requires
        serves(x, g), 0 <= d.3 < code.len(), x.l.regs.len() <= d.0.len(), denotes(x, d.0, p, r), store_word(code[d.3], p, value, k),
        forall |i: int| 0 <= i < x.l.up.len() ==> x.l.regs.len() <= #[trigger] x.l.up@[i] < d.0.len(),
        match p { Place::Local(reg) => reg < x.l.regs.len(), _ => true },
        if k { 0 <= value < x.l.constants.len() } else { 0 <= value < x.l.regs.len() },
        is_index(r) ==> write_index(x.l,r,if k { x.l.constants@[value] } else { d.0[value] },heap(x.l,d)).is_some(),
    ensures reaches(x.l, code, d, written(x, d, r, if k { x.l.constants@[value] } else { d.0[value] }, d.3 + 1)),
{
    let w = code[d.3];
    let v = if k { x.l.constants@[value] } else { d.0[value] };
    if let Place::Local(reg) = p {
        write_value(x, code, d, reg as int, v, d.3 + 1);
    } else {
        store_operands(g,x,code,d,p,r,value,k);
        let act = bind::decode_spec(w);
        let f = written(x, d, r, v, d.3 + 1);
        if needs_index_reply(x.l,d,w) {
            assert(indexed_answer(x.l,d,code)==Some(f));
            assert(world_trace(x.l,f,code,0)==Some(f));
            assert(world_trace(x.l,d,code,1)==Some(f));
            return;
        }
        if let Ref::Field(at)=r {
            assert(!needs_field(Request::NewIndex,at,heap(x.l,d)));
            raw_field_bank(x,d,at,v,d.3+1);
        }
        assert(bind::valid(&x.l,d.0,act));
        once(x.l,code,d);
        assert(transition(&x.l,d.0,d.1,d.2,d.3,code)==f);
    }
}

pub(crate) closed spec fn field_done(x: Ctx, code: Seq<u32>, c: Snapshot, d: Snapshot, r: Ref, v: Value, t: Store, pc: int,
                                     lo: int) -> bool {
    &&& reaches(x.l, code, c, d) && d.3 == pc && frame(x,c,d, lo, 0, false)
    &&& is_index(r) && write_index(x.l,r,v,store_heap(t))==Some(heap(x.l,d))
    &&& d.0.take(t.locals.len() as int)==reply_store(t,heap(x.l,d)).locals
}

proof fn field_committed(x: Ctx, code: Seq<u32>, c: Snapshot, d: Snapshot, f: Snapshot, r: Ref, v: Value, t: Store,
                         pc: int, lo: int)
    requires
        reaches(x.l, code, c, f), frame(x,c,d, lo, 0, false), x.l.regs.len() <= d.0.len(),
        is_index(r), heap(x.l,d)==store_heap(t), write_index(x.l,r,v,store_heap(t)).is_some(),
        t.locals.len()<=x.l.regs.len(), t.locals==d.0.take(t.locals.len() as int),
        super::super::super::capture::open_below(t.log,t.locals.len() as int),
        f==written(x,d,r,v,pc),
    ensures field_done(x, code, c, f, r, v, t, pc, lo),
{
    use super::super::super::capture;
    let n=x.l.regs.len() as int;
    let h=write_index(x.l,r,v,store_heap(t)).unwrap();
    write_keeps_registrations(x.l,r,v,store_heap(t),h);
    let open=capture::open_slots(h.log);
    capture::published(capture::open_slots(d.1),d.0);
    capture::refresh_length(d.0.take(n),h.open);
    assert(d.0.skip(n)==t.outside && d.1==t.log && d.2==t.id);
    reply_projection(x.l,d,t,h);
    assert(f.0.take(t.locals.len() as int) =~= reply_store(t,h).locals);
    assert(f.0.take(n) =~= reply_regs(x.l,d,h));
    capture::publish_refreshed(open,d.0.take(n),h.open);
    assert(h.outside.len()==t.outside.len());
    assert(f.0.skip(n) =~= h.outside);
    capture::publish_prefix(open,f.0,n);
    assert(heap(x.l,f)==h);
    assert forall |j:int| 0<=j<lo && j<n && !open.contains(j) implies #[trigger] f.0[j]==c.0[j] by {
        capture::refreshed(d.0.take(n),h.open,j);
        assert(d.0[j]==c.0[j]);
    }
    assert(frame(x,c,f,lo,0,false));
}

// Keep the source place across the RHS. Resolve its operands in the
// resulting store, just as the right-to-left store loop does.
pub(super) closed spec fn field_target_ref(g:Gen,x:Ctx,c:Snapshot,p:Place,t:Store) -> Option<Ref> {
    assignment_places::resolve(x,t,assignment_places::project_place(x,c.0,g.top,p))
}

pub(crate) closed spec fn field_stored(a:Gen,b:Gen,p:Place,e:Expr,lo:int) -> bool {
    forall |x:Ctx,code:Seq<u32>,c:Snapshot,v:Value,t:Store,r:Ref| #[trigger] starts(a.code.len() as int,b,x,code,c)
        && (table_lowering::table_expr(e) ==> table_lowering::fresh_path(x.l,code,c))
        && assignment_places::formed(x,p) && is_index(r)
        && #[trigger] field_target_ref(b,x,c,p,t)==Some(r)
        && eval(e,table_lowering::at_slot(e,a.scope,lo),x,store(b,x,c))==Some((v,t))
        && (#[trigger] put_ref(x,t,r,v)).is_some() ==>
        exists |d:Snapshot| #[trigger] field_done(x,code,c,d,r,v,t,b.code.len() as int,lo)
}

pub(super) proof fn run_field_store(a: Gen, b: Gen, x: Ctx, code: Seq<u32>, c: Snapshot, p: Place, r: Ref,
                                     e: Expr, lo: int, v: Value, s: Store) -> (d: Snapshot)
    requires field_stored(a,b,p,e,lo), starts(a.code.len() as int,b,x,code,c),
        assignment_places::formed(x,p), is_index(r), field_target_ref(b,x,c,p,s)==Some(r),
        eval(e,table_lowering::at_slot(e,a.scope,lo),x,store(b,x,c))==Some((v,s)),
        table_lowering::table_expr(e) ==> table_lowering::fresh_path(x.l,code,c), put_ref(x,s,r,v).is_some(), 0<=b.top<=lo,
    ensures reaches(x.l,code,c,d), d.3==b.code.len(), frame(x,c,d,lo,0,false),
        reflects(b,x,d,put_ref(x,s,r,v).unwrap()),
{
    let d=choose |d:Snapshot| #[trigger] field_done(x,code,c,d,r,v,s,b.code.len() as int,lo);
    eval_locals(e,table_lowering::at_slot(e,a.scope,lo),x,store(b,x,c));
    let out=put_ref(x,s,r,v).unwrap();
    field_put_keeps_frame(x,s,r,v,out);
    assert(s.locals.len()==b.top && d.0.take(b.top)==out.locals);
    d
}

proof fn constant_field(a: Gen, mid: Gen, b: Gen, op: Op, t: usize, i: usize, e: Expr, k: Constant, at: int, lo: int)
    requires
        sane(a), extended(a, mid), stands_constant(e, k), 0 <= at < mid.constants.len(), same_constant(mid.constants[at], k),
        !table_lowering::table_expr(e),
        emitted(mid, b, op.number(), t as int, i as int, at, true),
        pool_consumers::leaves_pool(b,pool_consumers::PoolEmission::Abc(mid,op.number(),t as int,i as int,at,true)),
    ensures grows(a, b), forall |p: Place| #[trigger] field_of(op, t, i) == Some(p) ==> field_stored(a, b, p, e, lo),
        field_of(op,t,i).is_some() ==> pool_consumers::selected_source_at(b,b.code.len()-1,pool_consumers::PoolUse::Stored,e),
{
    grown(a, mid, b);
    if let Some(p) = field_of(op, t, i) {
        reveal(field_of); reveal(emitted); reveal(pushed);
        assert(b.constants[at]==mid.constants[at]);
        pool_consumers::emitted_constant(b,pool_consumers::PoolEmission::Abc(mid,op.number(),t as int,i as int,at,true),
            pool_consumers::PoolUse::Stored,at,k);
        pool_consumers::certify_source(b,b.code.len()-1,pool_consumers::PoolUse::Stored,e,k);
        assert forall |x:Ctx,code:Seq<u32>,c:Snapshot,v:Value,u:Store,r:Ref| #[trigger] starts(a.code.len() as int,b,x,code,c)
            && assignment_places::formed(x,p) && is_index(r) && #[trigger] field_target_ref(b,x,c,p,u)==Some(r)
            && eval(e,table_lowering::at_slot(e,a.scope,lo),x,store(b,x,c))==Some((v,u))
            && (#[trigger] put_ref(x,u,r,v)).is_some() implies
            exists |d:Snapshot| #[trigger] field_done(x,code,c,d,r,v,u,b.code.len() as int,lo) by {
            assert(code[c.3]==b.code[c.3]);
            assert(b.constants[at]==mid.constants[at]);
            assert(v==constant_value(k,x.l) && u==store(b,x,c));
            pool_consumers::read_pool(b,x,code,c.3,pool_consumers::PoolUse::Stored,at,k);
            assignment_places::project_resolves(b,x,c,p,r);
            reflected_heap(b,x,c,u);
            store_step(b,x,code,c,p,r,at,true);
            let d=written(x,c,r,v,c.3+1);
            field_committed(x,code,c,c,d,r,v,u,b.code.len() as int,lo);
        }
    }
}

proof fn register_field(a: Gen, begin: Gen, read: Gen, b: Gen, op: Op, t: usize, i: usize, e: Expr, reg: int, lo: int, next: int)
    requires
        grows(a, begin), a.code == begin.code, grows(begin, read), placed(begin, read, e, reg, lo, next), a.top <= lo,
        emitted(read, b, op.number(), t as int, i as int, reg, false),
        table_lowering::table_expr(e) ==> table_lowering::placed_table(begin,read,e,lo) && reg==lo && next==lo+1,
    ensures
        grows(a, b),
        forall |p: Place| #[trigger] field_of(op, t, i) == Some(p) && settled(p, lo) ==> field_stored(a, b, p, e, lo),
{
    grown(a, begin, read);
    grown(a, read, b);
    let start = a.code.len() as int;
    let low = if next == lo { 255 } else { lo };
    if let Some(p) = field_of(op, t, i) {
        if settled(p, lo) {
            assert forall |x:Ctx,code:Seq<u32>,c:Snapshot,v:Value,u:Store,r:Ref| #[trigger] starts(start,b,x,code,c)
                && (table_lowering::table_expr(e) ==> table_lowering::fresh_path(x.l,code,c))
                && assignment_places::formed(x,p) && is_index(r) && #[trigger] field_target_ref(b,x,c,p,u)==Some(r)
                && eval(e,table_lowering::at_slot(e,a.scope,lo),x,store(b,x,c))==Some((v,u))
                && (#[trigger] put_ref(x,u,r,v)).is_some() implies
                exists |f:Snapshot| #[trigger] field_done(x,code,c,f,r,v,u,b.code.len() as int,lo) by {
                earlier(start,read,b,x,code,c);
                let d=table_lowering::run_at_slot(begin,read,e,x,code,c,reg,low,lo);
                assert(code[d.3]==b.code[d.3]);
                assignment_places::project_frame_kept(b,x,c,d,p,low);
                assert(field_target_ref(b,x,d,p,u)==Some(r));
                assignment_places::project_resolves(b,x,d,p,r);
                reflected_heap(b,x,d,u);
                store_step(b,x,code,d,p,r,reg,false);
                let f=written(x,d,r,v,d.3+1);
                join(x.l,code,c,d,f);
                field_committed(x,code,c,d,f,r,v,u,b.code.len() as int,lo);
            }
        }
    }
}

// Places

pub(crate) closed spec fn conflicts(earlier: Place, target: Place) -> bool {
    overwritten(table(earlier), target) || overwritten(key(earlier), target)
}

// No store to a later target changes what an earlier one denotes.
pub(crate) closed spec fn apart(places: Seq<Place>, top: int) -> bool {
    &&& forall |j: int| 0 <= j < places.len() ==> homed(#[trigger] places[j], top)
    &&& forall |j: int, i: int| 0 <= j < i < places.len() ==> !#[trigger] conflicts(places[j], places[i])
}

proof fn no_targets(a:Gen,b:Gen,targets:Seq<Expr>)
    requires grows(a,b), a.code==b.code,
    ensures apart(Seq::empty(),a.top), assignment_places::located_live(a,b,targets.take(0),Seq::empty(),a.top as int),
{
    assert(targets.take(0) =~= Seq::<Expr>::empty());
    assignment_places::no_live_targets(a,b);
}

pub(crate) closed spec fn protected(a: Gen, b: Gen, before: Seq<Place>, after: Seq<Place>, p: Place, temp: usize, next: usize) -> bool {
    &&& grows(a, b) && after.len() == before.len()
    &&& forall |j: int| 0 <= j < before.len() ==> rewritten(before[j], #[trigger] after[j], p, temp)
    &&& if next == temp {
        b == a && after == before
    } else {
        next == temp + 1 && temp < b.stack
        && (exists |j: int| 0 <= j < before.len() && conflicts(#[trigger] before[j], p)) && match p {
            Place::Local(r) => exists |m: Gen| extended(a, m) && #[trigger] emitted(m, b, 0, temp as int, r as int, 0, false),
            Place::Upvalue(id) => exists |m: Gen| extended(a, m) && #[trigger] emitted(m, b, 9, temp as int, id as int, 0, false),
            _ => false,
        }
    }
}

proof fn next_target(a: Gen, before: Gen, mid: Gen, b: Gen, targets: Seq<Expr>, i: int, old_places: Seq<Place>, places: Seq<Place>,
                     p: Place, low: int, temp: usize, next: usize)
    requires
        0<=i<targets.len(), old_places.len()==i, grows(a,before), grows(before,mid), apart(old_places,a.top),
        forall |j:int| 0<=j<i ==> settled(#[trigger] old_places[j],low),
        settled(p,temp as int), homed(p,a.top),
        assignment_places::located_live(a,before,targets.take(i),old_places,low),
        assignment_places::target_locates(before,mid,targets[i],p,low),
        a.top<=low<=temp<=next, temp<usize::MAX, protected(mid,b,old_places,places,p,temp,next),
    ensures grows(a,b), apart(places.push(p),a.top),
        assignment_places::located_live(a,b,targets.take(i+1),places.push(p),next as int),
        forall |j:int| 0<=j<places.push(p).len() ==> settled(#[trigger] places.push(p)[j],next as int),
{
    grown(a, before, mid);
    grown(a, mid, b);
    grown(before, mid, b);
    let all = places.push(p);
    let list = targets.take(i + 1);
    assert(list.drop_last() =~= targets.take(i));
    assert forall |j: int| 0 <= j < all.len() implies homed(#[trigger] all[j], a.top) && settled(all[j], next as int) by {
        if j < i {
            assert(rewritten(old_places[j], places[j], p, temp));
            assert(homed(old_places[j], a.top) && settled(old_places[j], low));
        }
    }
    assert forall |j: int, k: int| 0 <= j < k < all.len() implies !#[trigger] conflicts(all[j], all[k]) by {
        assert(rewritten(old_places[j], places[j], p, temp));
        if k < i {
            assert(rewritten(old_places[k], places[k], p, temp));
            assert(!conflicts(old_places[j], old_places[k]));
            assert(homed(old_places[k], a.top));
        }
    }
    assert(list =~= targets.take(i).push(targets[i]));
    assignment_places::next_live_target(a,before,mid,b,targets.take(i),targets[i],old_places,places,p,low,temp,next);
}

// Value lists

proof fn evals_len(es: Seq<Expr>, g: Scope, x: Ctx, s: Store)
    ensures evals(es, g, x, s).is_some() ==> evals(es, g, x, s).unwrap().0.len() == es.len(),
    decreases es.len(),
{
    if es.len() > 0 {
        evals_len(es.drop_last(), g, x, s);
    }
}

pub(super) proof fn evals_pure(es: Seq<Expr>, g: Scope, x: Ctx, s: Store)
    requires quiet_list(es, g, x),
    ensures evals(es, g, x, s).is_some() ==> evals(es, g, x, s).unwrap().1 == s && evals(es, g, x, s).unwrap().0.len() == es.len(),
    decreases es, 3int,
{
    if es.len() > 0 {
        assert forall |i: int| 0 <= i < es.drop_last().len() implies calls_free(#[trigger] es.drop_last()[i], g, x) by {
            assert(es.drop_last()[i] == es[i]);
        }
        assert(es.last() == es[es.len() - 1]);
        evals_pure(es.drop_last(), g, x, s);
        pure(es.last(), g, x, s);
    }
}

// As onward, after words that may have changed the heap: the machine there
// holds the store the source reached.
proof fn carried_on(start: int, a: Gen, b: Gen, x: Ctx, code: Seq<u32>, c: Snapshot, d: Snapshot, t: Store, lo: int)
    requires
        0 <= start <= a.code.len(), later(start, a, b), starts(start, b, x, code, c),
        moved(x, code, c, d, a.code.len() as int, lo), a.top <= lo, reflects(a,x,d, t),
        c.0.len() == d.0.len(),
    ensures starts(a.code.len() as int,b,x,code,d), store(b,x,d)==t, store(a,x,c)==store(b,x,c),
{
    onward(start,a,b,x,code,c,d,lo);
}

// A value list as the source means it. An open last item leaves as many
// values as the context asks, which is not stated here.
pub(crate) closed spec fn fixed_reply(x: Ctx, vs: Seq<Value>, s: Store, count: int) -> Option<(Seq<Value>, Heap)> {
    ask(Request::Call(count),vs,store_heap(s))
}

pub(crate) closed spec fn fixed_values(e: Expr, count: int, g: Scope, x: Ctx, s: Store) -> Option<(Seq<Value>, Store)> {
    if e is Vararg {
        match extra_values(g, x.l, s) { Some(vs) => Some((padded(vs, count), s)), None => None }
    } else {
        match window(e, g, x, s) {
            Some((vs, t)) => match fixed_reply(x, vs, t, count) {
                Some((out, h)) => Some((padded(out,count),reply_store(t,h))),
                None => None,
            },
            None => None,
        }
    }
}

pub(crate) open spec fn tail_count(total: int, prefix: int) -> int { if total > prefix { total - prefix } else { 0 } }

pub(crate) closed spec fn given(es: Seq<Expr>, count: int, g: Scope, x: Ctx, s: Store) -> Option<(Seq<Value>, Store)> {
    if tail_open(es) {
        match evals(es.drop_last(), g, x, s) {
            Some((head, t)) => match fixed_values(es.last(), tail_count(count, es.len()-1), g, x, t) {
                Some((tail, u)) => Some((head + tail, u)), None => None,
            },
            None => None,
        }
    } else { evals(es, g, x, s) }
}

proof fn fixed_values_effect(e:Expr,count:int,g:Scope,x:Ctx,s:Store)
    ensures fixed_values(e,count,g,x,s).is_some() ==> expression_effect(s,fixed_values(e,count,g,x,s).unwrap().1),
{
    if !(e is Vararg) {
        call_window_locals(e,g,x,s);
        if let Some((args,t))=window(e,g,x,s) {
            if let Some((_,h))=fixed_reply(x,args,t,count) {
                reply_keeps_locals(t,h);
                effect_trans(s,t,reply_store(t,h));
            }
        }
    }
}

pub(super) proof fn given_locals(es:Seq<Expr>,count:int,g:Scope,x:Ctx,s:Store)
    ensures given(es,count,g,x,s).is_some() ==> expression_effect(s,given(es,count,g,x,s).unwrap().1),
{
    if tail_open(es) {
        evals_locals(es.drop_last(),g,x,s);
        if let Some((head,t))=evals(es.drop_last(),g,x,s) {
            fixed_values_effect(es.last(),tail_count(count,es.len()-1),g,x,t);
        }
    } else { evals_locals(es,g,x,s); }
}

proof fn one_requested(e: Expr, g: Scope, x: Ctx, s: Store)
    requires opens(e),
    ensures fixed_values(e, 1, g, x, s) == match eval(e, g, x, s) { Some((v, t)) => Some((seq![v],t)), None => None },
{
    if e is Vararg {
        if let Some(vs) = extra_values(g, x.l, s) { assert(padded(vs, 1) =~= seq![first_result(vs)]); }
    } else if let Some((vs, t)) = window(e, g, x, s) {
        if let Some((out, _)) = fixed_reply(x, vs, t, 1) { assert(padded(out, 1) =~= seq![first_result(out)]); }
    }
}

proof fn equal_arity(es: Seq<Expr>, g: Scope, x: Ctx, s: Store)
    ensures given(es, es.len() as int, g, x, s) == evals(es, g, x, s),
{
    if tail_open(es) {
        assert(es.last() == es[es.len() - 1]);
        if let Some((head, t)) = evals(es.drop_last(), g, x, s) {
            one_requested(es.last(), g, x, t);
            if let Some((v, _)) = eval(es.last(), g, x, t) { assert(head + seq![v] =~= head.push(v)); }
        }
    }
}

pub(crate) closed spec fn padded(vs: Seq<Value>, n: int) -> Seq<Value> {
    Seq::new(n as nat, |i: int| if i < vs.len() { vs[i] } else { Value::Nil })
}

pub(super) proof fn padded_len(vs:Seq<Value>,n:int)
    requires n>=0,
    ensures padded(vs,n).len()==n,
{ reveal(padded); }

pub(crate) closed spec fn holds(x: Ctx, code: Seq<u32>, c: Snapshot, d: Snapshot, vs: Seq<Value>, base: int, pc: int) -> bool {
    &&& moved(x, code, c, d, pc, base)
    &&& vs.len() > 0 ==> base + vs.len() <= x.l.regs.len()
    &&& forall |i: int| 0 <= i < vs.len() ==> d.0[base + i] == #[trigger] vs[i]
}

pub(crate) closed spec fn computed(a: Gen, b: Gen, es: Seq<Expr>, base: int) -> bool {
    forall |x: Ctx, code: Seq<u32>, c: Snapshot| #[trigger] starts(a.code.len() as int, b, x, code, c) ==>
        match evals(es, a.scope, x, store(b, x, c)) {
            None => true,
            Some(out) => exists |d: Snapshot| #[trigger] holds(x, code, c, d, out.0, base, b.code.len() as int)
                && reflects(b,x,d, out.1),
        }
}

pub(crate) closed spec fn adjusted(a: Gen, b: Gen, es: Seq<Expr>, base: int, count: int) -> bool {
    forall |x: Ctx, code: Seq<u32>, c: Snapshot| #[trigger] starts(a.code.len() as int, b, x, code, c) ==>
        match given(es, count, a.scope, x, store(b, x, c)) {
            None => true,
            Some(out) => exists |d: Snapshot| #[trigger] holds(x, code, c, d, padded(out.0, count), base, b.code.len() as int)
                && reflects(b,x,d, out.1),
        }
}

pub(super) proof fn adjusted_result(a:Gen,b:Gen,es:Seq<Expr>,base:int,count:int,x:Ctx,code:Seq<u32>,c:Snapshot,
    vs:Seq<Value>,t:Store) -> (d:Snapshot)
    requires adjusted(a,b,es,base,count), starts(a.code.len() as int,b,x,code,c), count>=0,
        given(es,count,a.scope,x,store(b,x,c))==Some((vs,t)),
    ensures moved(x,code,c,d,b.code.len() as int,base),
        count>0 ==> base+count<=x.l.regs.len(),
        forall |i:int| 0<=i<count ==> d.0[base+i]==#[trigger] padded(vs,count)[i],
        reflects(b,x,d,t),
{
    reveal(adjusted);
    let d=choose |d:Snapshot| #[trigger] holds(x,code,c,d,padded(vs,count),base,b.code.len() as int)
        && reflects(b,x,d,t);
    reveal(holds);
    padded_len(vs,count);
    d
}

proof fn no_values(a: Gen, b: Gen, es: Seq<Expr>, base: int)
    requires grows(a, b), a.code == b.code,
    ensures computed(a, b, es.take(0), base),
{
    assert forall |x: Ctx, code: Seq<u32>, c: Snapshot| #[trigger] starts(a.code.len() as int, b, x, code, c) implies
        evals(es.take(0), a.scope, x, store(b, x, c)).is_some()
        && exists |d: Snapshot| #[trigger] holds(x, code, c, d, evals(es.take(0), a.scope, x, store(b, x, c)).unwrap().0, base,
            b.code.len() as int)
            && reflects(b,x,d, evals(es.take(0), a.scope, x, store(b, x, c)).unwrap().1) by {
        assert(evals(es.take(0), a.scope, x, store(b, x, c)).unwrap().0 == Seq::<Value>::empty());
        assert(evals(es.take(0), a.scope, x, store(b, x, c)) == Some((Seq::<Value>::empty(), store(b, x, c))));
        stayed(x, code, c, base);
        assert(holds(x, code, c, c, evals(es.take(0), a.scope, x, store(b, x, c)).unwrap().0, base, b.code.len() as int));
    }
}

proof fn next_value(a: Gen, before: Gen, begin: Gen, b: Gen, es: Seq<Expr>, i: int, base: int)
    requires
        0 <= i < es.len(), grows(a, before), grows(before, begin), before.code == begin.code, grows(begin, b), a.top <= base,
        computed(a, before, es.take(i), base), emits(begin, b, es[i], base + i, base + i, false),
    ensures computed(a, b, es.take(i + 1), base),
{
    grown(a, before, begin);
    grown(before, begin, b);
    let start = a.code.len() as int;
    let list = es.take(i + 1);
    assert(list.drop_last() =~= es.take(i));
    assert forall |x: Ctx, code: Seq<u32>, c: Snapshot| #[trigger] starts(start, b, x, code, c)
        && evals(list, a.scope, x, store(b, x, c)).is_some() implies
        exists |d: Snapshot| #[trigger] holds(x, code, c, d, evals(list, a.scope, x, store(b, x, c)).unwrap().0, base, b.code.len() as int)
        && reflects(b,x,d, evals(list, a.scope, x, store(b, x, c)).unwrap().1) by {
        let s = store(b, x, c);
        earlier(start, before, b, x, code, c);
        evals_len(es.take(i), a.scope, x, s);
        let (vs, t) = evals(es.take(i), a.scope, x, s).unwrap();
        let d = choose |d: Snapshot| #[trigger] holds(x, code, c, d, vs, base, before.code.len() as int)
            && reflects(before,x,d, t);
        carried_on(start, before, b, x, code, c, d, t, base);
        let out = eval(es[i], a.scope, x, t).unwrap();
        let e = run(begin.code.len() as int, b, meaning(es[i], a.scope), base + i, base + i, false, x, code, d);
        landed_moved(b, x, code, d, out, e, base + i, base + i);
        moved_twice(x, code, c, d, e, before.code.len() as int, b.code.len() as int, base, base + i);
        let all = vs.push(out.0);
        assert(evals(list, a.scope, x, s) == Some((all, out.1)));
        assert forall |j: int| 0 <= j < all.len() implies e.0[base + j] == #[trigger] all[j] by {
            if j < i { assert(d.0[base + j] == vs[j]); assert(e.0[base + j] == d.0[base + j]); }
        }
        assert(evals(list, a.scope, x, store(b, x, c)).unwrap().0 == all);
        assert(holds(x, code, c, e, all, base, b.code.len() as int));
        assert(reflects(b,x,e, out.1));
    }
}

#[verifier::spinoff_prover]
proof fn adjusted_tail(a: Gen, m: Gen, b: Gen, es: Seq<Expr>, base: int, count: int)
    requires grows(a, m), grows(m, b), a.top <= base, 0 <= count, tail_open(es),
        computed(a, m, es.drop_last(), base),
        closed_values(m.code.len() as int, b,
            |x: Ctx, s: Store| fixed_values(es.last(), tail_count(count, es.len()-1), a.scope, x, s), base + es.len()-1),
    ensures adjusted(a, b, es, base, count),
{
    let off = es.len()-1;
    let take = tail_count(count, off);
    let start = a.code.len() as int;
    grown(a, m, b);
    assert forall |x: Ctx, code: Seq<u32>, c: Snapshot| #[trigger] starts(start, b, x, code, c)
        && given(es, count, a.scope, x, store(b, x, c)).is_some() implies
        exists |e: Snapshot| #[trigger] holds(x, code, c, e, padded(given(es, count, a.scope, x, store(b, x, c)).unwrap().0, count),
            base, b.code.len() as int) && reflects(b,x,e, given(es, count, a.scope, x, store(b, x, c)).unwrap().1) by {
        earlier(start, m, b, x, code, c);
        let s = store(b, x, c);
        let (head, t) = evals(es.drop_last(), a.scope, x, s).unwrap();
        let (tail, u) = fixed_values(es.last(), take, a.scope, x, t).unwrap();
        evals_len(es.drop_last(), a.scope, x, s);
        let d = choose |d: Snapshot| #[trigger] holds(x, code, c, d, head, base, m.code.len() as int) && reflects(m,x,d, t);
        carried_on(start, m, b, x, code, c, d, t, base);
        let e = choose |e: Snapshot| #[trigger] holds(x, code, d, e, tail, base+off, b.code.len() as int) && reflects(b,x,e, u);
        moved_twice(x, code, c, d, e, m.code.len() as int, b.code.len() as int, base, base+off);
        assert(tail.len() == take);
        assert(holds(x, code, c, e, head + tail, base, b.code.len() as int)) by {
            assert forall |i: int| 0 <= i < (head+tail).len() implies e.0[base+i] == #[trigger] (head+tail)[i] by {
                if i < off { assert(e.0[base+i] == d.0[base+i]); }
                else { assert(e.0[base+i] == tail[i-off]); }
            }
        }
        fewer(x, code, c, e, head + tail, count, base, b.code.len() as int);
        let out = given(es, count, a.scope, x, s).unwrap();
        assert(out == (head + tail, u));
        assert(holds(x, code, c, e, padded(out.0, count), base, b.code.len() as int) && reflects(b,x,e, out.1));
    }
}

proof fn fewer(x: Ctx, code: Seq<u32>, c: Snapshot, d: Snapshot, vs: Seq<Value>, count: int, base: int, pc: int)
    requires holds(x, code, c, d, vs, base, pc), 0 <= count <= vs.len(), 0 <= base, x.l.regs.len() <= d.0.len(),
    ensures holds(x, code, c, d, padded(vs, count), base, pc),
{
    let some = padded(vs, count);
    assert forall |i: int| 0 <= i < some.len() implies d.0[base + i] == #[trigger] some[i] by { assert(some[i] == vs[i]); }
}

proof fn enough(a: Gen, b: Gen, es: Seq<Expr>, base: int, count: int)
    requires computed(a, b, es, base), !tail_open(es), 0 <= count <= es.len(), 0 <= base,
    ensures adjusted(a, b, es, base, count),
{
    assert forall |x: Ctx, code: Seq<u32>, c: Snapshot| #[trigger] starts(a.code.len() as int, b, x, code, c)
        && given(es, count, a.scope, x, store(b, x, c)).is_some() implies
        exists |d: Snapshot| #[trigger] holds(x, code, c, d, padded(given(es, count, a.scope, x, store(b, x, c)).unwrap().0, count), base,
            b.code.len() as int)
            && reflects(b,x,d, given(es, count, a.scope, x, store(b, x, c)).unwrap().1) by {
        let (vs, t) = given(es, count, a.scope, x, store(b, x, c)).unwrap();
        evals_len(es, a.scope, x, store(b, x, c));
        let d = choose |d: Snapshot| #[trigger] holds(x, code, c, d, vs, base, b.code.len() as int)
            && reflects(b,x,d, t);
        fewer(x, code, c, d, vs, count, base, b.code.len() as int);
    }
}

#[verifier::spinoff_prover]
proof fn filled(a: Gen, mid: Gen, b: Gen, es: Seq<Expr>, base: int, count: int)
    requires
        grows(a, mid), computed(a, mid, es, base), !tail_open(es), es.len() < count, base + count <= b.stack, a.top <= base,
        emitted(mid, b, 8, base + es.len(), count - es.len() - 1, 0, false),
    ensures grows(a, b), adjusted(a, b, es, base, count),
{
    grown(a, mid, b);
    let start = a.code.len() as int;
    assert forall |x: Ctx, code: Seq<u32>, c: Snapshot| #[trigger] starts(start, b, x, code, c)
        && given(es, count, a.scope, x, store(b, x, c)).is_some() implies
        exists |d: Snapshot| #[trigger] holds(x, code, c, d, padded(given(es, count, a.scope, x, store(b, x, c)).unwrap().0, count), base,
            b.code.len() as int)
            && reflects(b,x,d, given(es, count, a.scope, x, store(b, x, c)).unwrap().1) by {
        let (vs, t) = given(es, count, a.scope, x, store(b, x, c)).unwrap();
        earlier(start, mid, b, x, code, c);
        evals_len(es, a.scope, x, store(b, x, c));
        let d = choose |d: Snapshot| #[trigger] holds(x, code, c, d, vs, base, mid.code.len() as int)
            && reflects(mid,x,d, t);
        assert(code[d.3] == b.code[d.3]);
        let n = x.l.regs.len() as int;
        let from = base + es.len();
        let more = (count - es.len()) as nat;
        let regs = cleared(d.0.take(n), from, more);
        crate::cleared_cell(d.0.take(n), from, more, 0);
        scalar_step(x.l, code, d, regs, d.3 + 1);
        let f: Snapshot = (regs + d.0.skip(n), d.1, d.2, b.code.len() as int);
        join(x.l, code, c, d, f);
        assert(frame(x,d,f,base,0,false)) by {
            assert forall |i:int| 0<=i<base && i<n implies #[trigger] f.0[i]==d.0[i] by {
                crate::cleared_cell(d.0.take(n),from,more,i);
            }
        };
        compose_frame(x,c,d,f,base,base,base);
        assert forall |i: int| 0 <= i < count implies f.0[base + i] == #[trigger] padded(vs, count)[i] by {
            crate::cleared_cell(d.0.take(n), from, more, base + i);
            if i < vs.len() { assert(d.0[base + i] == vs[i]); }
        }
        assert(f.0.skip(n) =~= d.0.skip(n));
        assert(f.0.take(b.top) =~= t.locals) by {
            assert forall |i:int| 0<=i<b.top implies #[trigger] f.0[i]==t.locals[i] by {
                crate::cleared_cell(d.0.take(n),from,more,i);
            }
        };
        assert(reflects(b,x,f,t));
        assert(holds(x, code, c, f, padded(vs, count), base, b.code.len() as int));
    }
}

// Assignments

// Every target and value is computed before the first store, and the
// stores run from the right.
pub(crate) closed spec fn assignment(targets:Seq<Expr>,values:Seq<Expr>,g:Scope) -> Act {
    assignment_places::live_assignment(targets,values,g)
}

// The registers that the stores read their values from.
pub(crate) closed spec fn sources(next: int, count: int, direct: Option<usize>) -> Seq<int> {
    Seq::new(count as nat, |i: int| if direct.is_some() && i == count - 1 { direct.unwrap() as int } else { next + i })
}

pub(crate) closed spec fn carries(x: Ctx, code: Seq<u32>, c: Snapshot, d: Snapshot, vs: Seq<Value>, srcs: Seq<int>, lo: int,
                                  pc: int) -> bool {
    &&& moved(x, code, c, d, pc, lo) && vs.len() == srcs.len()
    &&& forall |i: int| 0 <= i < srcs.len() ==> 0 <= #[trigger] srcs[i] < x.l.regs.len() && d.0[srcs[i]] == vs[i]
}

pub(crate) closed spec fn valued(a: Gen, b: Gen, values: Seq<Expr>, srcs: Seq<int>, lo: int) -> bool {
    forall |x: Ctx, code: Seq<u32>, c: Snapshot| #[trigger] starts(a.code.len() as int, b, x, code, c) ==>
        match given(values, srcs.len() as int, a.scope, x, store(b, x, c)) {
            None => true,
            Some(out) => exists |d: Snapshot| #[trigger] carries(x, code, c, d, padded(out.0, srcs.len() as int), srcs, lo,
                b.code.len() as int)
                && reflects(b,x,d, out.1),
        }
}

proof fn listed(a: Gen, b: Gen, values: Seq<Expr>, next: int, count: int)
    requires adjusted(a, b, values, next, count), 0 <= next, 0 <= count,
    ensures valued(a, b, values, sources(next, count, None), next),
{
    let srcs = sources(next, count, None);
    assert forall |x: Ctx, code: Seq<u32>, c: Snapshot| #[trigger] starts(a.code.len() as int, b, x, code, c)
        && given(values, count, a.scope, x, store(b, x, c)).is_some() implies
        exists |d: Snapshot| #[trigger] carries(x, code, c, d, padded(given(values, count, a.scope, x, store(b, x, c)).unwrap().0, count), srcs,
            next, b.code.len() as int)
            && reflects(b,x,d, given(values, count, a.scope, x, store(b, x, c)).unwrap().1) by {
        let vs = padded(given(values, count, a.scope, x, store(b, x, c)).unwrap().0, count);
        let u = given(values, count, a.scope, x, store(b, x, c)).unwrap().1;
        let d = choose |d: Snapshot| #[trigger] holds(x, code, c, d, vs, next, b.code.len() as int)
            && reflects(b,x,d, u);
        assert forall |i: int| 0 <= i < srcs.len() implies 0 <= #[trigger] srcs[i] < x.l.regs.len() && d.0[srcs[i]] == vs[i] by {
            assert(d.0[next + i] == vs[i]);
        }
        assert(carries(x, code, c, d, vs, srcs, next, b.code.len() as int));
    }
}

proof fn last_local(a: Gen, b: Gen, values: Seq<Expr>, next: int, count: int, reg: usize)
    requires
        sane(a), grows(a, b), count == values.len(), count > 0, adjusted(a, b, values.take(count - 1), next, count - 1),
        values[count - 1] is Var, slot(values[count - 1]->Var_0@, a.scope) == Some(reg), a.top <= next,
    ensures valued(a, b, values, sources(next, count, Some(reg)), next),
{
    let srcs = sources(next, count, Some(reg));
    let last = values[count - 1];
    slot_below(a, last->Var_0@);
    assert(values.drop_last() =~= values.take(count - 1));
    assert forall |x: Ctx, code: Seq<u32>, c: Snapshot| #[trigger] starts(a.code.len() as int, b, x, code, c)
        && given(values, count, a.scope, x, store(b, x, c)).is_some() implies
        exists |d: Snapshot| #[trigger] carries(x, code, c, d, padded(given(values, count, a.scope, x, store(b, x, c)).unwrap().0, count), srcs,
            next, b.code.len() as int)
            && reflects(b,x,d, given(values, count, a.scope, x, store(b, x, c)).unwrap().1) by {
        let s = store(b, x, c);
        let front = values.take(count - 1);
        assert(values.last() == last && front =~= values.drop_last());
        evals_len(front, a.scope, x, s);
        equal_arity(front, a.scope, x, s);
        let (head, t) = evals(front, a.scope, x, s).unwrap();
        assert(given(front, count - 1, a.scope, x, s) == Some((head, t)));
        assert(place_of(last, a.scope, x, t) == Some((Ref::Slot(reg as int), t)));
        assert(eval(last, a.scope, x, t) == Some((t.locals[reg as int], t)));
        let vs = padded(given(values, count, a.scope, x, s).unwrap().0, count);
        let d = choose |d: Snapshot| #[trigger] holds(x, code, c, d, padded(head, count - 1), next, b.code.len() as int)
            && reflects(b,x,d, t);
        assert(store(b,x,d)==t);
        assert(d.0[reg as int]==t.locals[reg as int]);
        assert forall |i: int| 0 <= i < srcs.len() implies 0 <= #[trigger] srcs[i] < x.l.regs.len() && d.0[srcs[i]] == vs[i] by {
            if i < count - 1 { assert(d.0[next + i] == padded(head, count - 1)[i]); }
        }
        assert(carries(x, code, c, d, vs, srcs, next, b.code.len() as int));
    }
}

pub(crate) closed spec fn stores_down(a:Gen,b:Gen,places:Seq<Place>,srcs:Seq<int>,i:int) -> bool {
    assignment_places::live_stores(a,b,places,srcs,i)
}

proof fn no_stores(a:Gen,places:Seq<Place>,srcs:Seq<int>)
    ensures stores_down(a,a,places,srcs,places.len() as int),
{
    assignment_places::live_no_stores(a,places,srcs);
}

proof fn next_store(a: Gen, mid: Gen, b: Gen, places: Seq<Place>, srcs: Seq<int>, i: int)
    requires
        grows(a, mid), stores_down(a, mid, places, srcs, i + 1), stored(mid, b, places[i], srcs[i]), 0 <= i < places.len(),
        srcs.len() == places.len(), 0 <= srcs[i] <= usize::MAX, apart(places, a.top),
        forall |j: int| 0 <= j < srcs.len() - 1 ==> a.top <= #[trigger] srcs[j],
    ensures stores_down(a, b, places, srcs, i),
{
    assignment_places::live_next_store(a,mid,b,places,srcs,i);
}

proof fn first_store(a: Gen, b: Gen, places: Seq<Place>, srcs: Seq<int>)
    requires
        places.len() > 0, srcs.len() == places.len(), stored(a, b, places.last(), srcs.last()), 0 <= srcs.last() <= usize::MAX,
        apart(places, a.top), forall |j: int| 0 <= j < srcs.len() - 1 ==> a.top <= #[trigger] srcs[j], sane(a),
    ensures stores_down(a, b, places, srcs, places.len() - 1),
{
    same(a);
    no_stores(a, places, srcs);
    next_store(a, a, b, places, srcs, places.len() - 1);
}

// The values and stores of an assignment whose targets are resolved.
pub(crate) closed spec fn fills(a:Gen,b:Gen,places:Seq<Place>,values:Seq<Expr>) -> bool {
    assignment_places::fills_live(a,b,places,values)
}

proof fn stored_all(a: Gen, ready: Gen, b: Gen, places: Seq<Place>, values: Seq<Expr>, srcs: Seq<int>, next: int)
    requires
        grows(a, ready), grows(ready, b), valued(a, ready, values, srcs, next), stores_down(ready, b, places, srcs, 0),
        a.top <= next, apart(places, a.top), srcs.len() == places.len(),
        places.len()==1 && values.len()==1 && !(places[0] is Local || places[0] is Upvalue)
            ==> values[0] is Var && reads_local(values[0],a.scope),
        forall |j:int| 0<=j<places.len() ==> settled(#[trigger] places[j],next),
    ensures grows(a,b), fills(a,b,places,values),
{
    grown(a,ready,b);
    assignment_places::stored_live_all(a,ready,b,places,values,srcs,next);
}

proof fn one_field(a: Gen, b: Gen, places: Seq<Place>, values: Seq<Expr>, lo: int)
    requires places.len() == 1, values.len() == 1, grows(a, b), a.top <= lo, field_stored(a, b, places[0], values[0], lo),
        !(places[0] is Local || places[0] is Upvalue),
    ensures fills(a, b, places, values),
{
    assignment_places::one_field_live(a,b,places,values,lo);
}

proof fn all_assigned(a:Gen,mid:Gen,b:Gen,targets:Seq<Expr>,values:Seq<Expr>,places:Seq<Place>,next:int)
    requires grows(a,mid), grows(mid,b), fills(mid,b,places,values), a.top<=next,
        assignment_places::located_live(a,mid,targets,places,next),
    ensures performs(a,b,assignment(targets,values,a.scope)),
{
    assignment_places::all_live_assigned(a,mid,b,targets,values,places,next);
}

// A result that is computed straight into a local.

proof fn lowered(a: Gen, b: Gen, e: Expr, dest: int)
    requires emits(a, b, e, dest, 255, true), a.top <= 255,
    ensures emits(a, b, e, dest, a.top, true),
{
    let start = a.code.len() as int;
    let m = meaning(e, a.scope);
    assert forall |x: Ctx, code: Seq<u32>, c: Snapshot| #[trigger] starts(start, b, x, code, c)
        && m(x, store(b, x, c)).is_some() implies
        exists |d: Snapshot| #[trigger] lands(b, x, code, c, m(x, store(b, x, c)).unwrap(), d, dest, a.top, true) by {
        let d = run(start, b, m, dest, 255, true, x, code, c);
        assert(lands(b, x, code, c, m(x, store(b, x, c)).unwrap(), d, dest, a.top, true));
    }
}

proof fn folded_local_store(a:Gen,b:Gen,e:Expr,dest:int)
    requires grows(a,b), 0<=dest<a.top, emits(a,b,e,dest,255,true),
    ensures forall |x:Ctx,code:Seq<u32>,c:Snapshot|
        #[trigger] starts(a.code.len() as int,b,x,code,c) && eval(e,a.scope,x,store(a,x,c)).is_some() ==>
        exists |d:Snapshot| #[trigger] reaches(x.l,code,c,d) && d.3==b.code.len() && ({
            let (v,t)=eval(e,a.scope,x,store(a,x,c)).unwrap();
            store(b,x,d)==Store { locals:t.locals.update(dest,v),..t }
        }),
{
    let m=meaning(e,a.scope);
    assert forall |x:Ctx,code:Seq<u32>,c:Snapshot|
        #[trigger] starts(a.code.len() as int,b,x,code,c) && m(x,store(a,x,c)).is_some() implies
        exists |d:Snapshot| #[trigger] reaches(x.l,code,c,d) && d.3==b.code.len() && ({
            let (v,t)=m(x,store(a,x,c)).unwrap();
            store(b,x,d)==Store { locals:t.locals.update(dest,v),..t }
        }) by {
        let (v,t)=m(x,store(a,x,c)).unwrap();
        let d=run(a.code.len() as int,b,m,dest,255,true,x,code,c);
        assert(d.0.take(b.top) =~= t.locals.update(dest,v));
        assert(store(b,x,d)==Store {locals:t.locals.update(dest,v),..t});
    }
}

proof fn kept_local(a: Gen, b: Gen, e: Expr, dest: int)
    requires
        grows(a, b), 0 <= dest < a.top, e is Var || (e matches Expr::Index(table, _) && !hidden(*table, a.scope)),
        dest <= usize::MAX,
        locates(a.code.len() as int, b, target(e, a.scope), Place::Local(dest as usize), a.top),
    ensures emits(a, b, e, dest, a.top, true),
{
    let start = a.code.len() as int;
    let m = meaning(e, a.scope);
    assert forall |x: Ctx, code: Seq<u32>, c: Snapshot| #[trigger] starts(start, b, x, code, c)
        && m(x, store(b, x, c)).is_some() implies
        exists |d: Snapshot| #[trigger] lands(b, x, code, c, m(x, store(b, x, c)).unwrap(), d, dest, a.top, true) by {
        let s = store(b, x, c);
        let r = target(e, a.scope)(x, s).unwrap().0;
        let d = choose |d: Snapshot| #[trigger] moved(x, code, c, d, b.code.len() as int, a.top)
            && denotes(x, d.0, Place::Local(dest as usize), r) && reflects(b,x,d, s);
        let out=m(x,s).unwrap();
        assert(r==Ref::Slot(dest) && out== (s.locals[dest],s));
        assert(d.0[dest]==s.locals[dest]);
        assert(s.locals.update(dest,s.locals[dest]) =~= s.locals);
        assert(frame(x,c,d,a.top,dest,true));
        assert(lands(b,x,code,c,out,d,dest,a.top,true));
    }
}

#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
proof fn loaded_local(a: Gen, located: Gen, b: Gen, e: Expr, p: Place, dest: int)
    requires
        grows(a, located), 0 <= dest < a.top, a.top <= b.stack,
        e is Var || (e matches Expr::Index(table, _) && !hidden(*table, a.scope)),
        locates(a.code.len() as int, located, target(e, a.scope), p, a.top),
        pushed(located, b, b.code.last()), loads(b.code.last(), p, dest),
    ensures grows(a, b), emits(a, b, e, dest, a.top, true),
{
    grown(a, located, b);
    let start = a.code.len() as int;
    let m = meaning(e, a.scope);
    assert forall |x: Ctx, code: Seq<u32>, c: Snapshot| #[trigger] starts(start, b, x, code, c)
        && m(x, store(b, x, c)).is_some() implies
        exists |d: Snapshot| #[trigger] lands(b, x, code, c, m(x, store(b, x, c)).unwrap(), d, dest, a.top, true) by {
        earlier(start, located, b, x, code, c);
        let s = store(b, x, c);

        let (r, u) = target(e, a.scope)(x, s).unwrap();
        assert(eval(e, a.scope, x, s) == read_ref(x, r, u));
        let d = choose |d: Snapshot| #[trigger] moved(x, code, c, d, located.code.len() as int, a.top) && denotes(x, d.0, p, r)
            && reflects(located,x,d, u);
        assert(code[d.3] == b.code[d.3]);
        assert(reflects(b,x,d,u));
        let out = m(x, s).unwrap();
        load_place(b, x, code, d, p, r, dest, u, out);
        let f = after_value(x, d, out, dest, d.3 + 1);
        join(x.l, code, c, d, f);
        action_projection(b,x,d,u,out,dest,d.3+1);
        let open=super::super::super::capture::open_slots(f.1);
        assert forall |i:int| 0<=i<a.top && i!=dest && !open.contains(i)
            implies #[trigger] f.0[i]==c.0[i] by {
            assert(!super::super::super::capture::open_slots(d.1).contains(i));
            assert(f.0[i]==d.0[i]);
        }
        assert(lands(b,x,code,c,out,f,dest,a.top,true));
    }
}

proof fn local_assigned(a: Gen, b: Gen, targets: Seq<Expr>, values: Seq<Expr>, dest: int)
    requires
        sane(a), grows(a, b), targets.len() == 1, values.len() == 1, targets[0] is Var, 0 <= dest <= usize::MAX,
        slot(targets[0]->Var_0@, a.scope) == Some(dest as usize), emits(a, b, values[0], dest, a.top, true),
    ensures performs(a, b, assignment(targets, values, a.scope)),
{
    slot_below(a, targets[0]->Var_0@);
    let start = a.code.len() as int;
    let act = assignment(targets, values, a.scope);
    assert forall |x: Ctx, code: Seq<u32>, c: Snapshot| #[trigger] begins(start, b, x, code, c)
        && act(x, store(a, x, c)).is_some() implies
        exists |d: Snapshot| #[trigger] ended(b, x, code, c, d, act(x, store(a, x, c)).unwrap()) by {
        let s = store(b, x, c);
        assignment_places::assign_one_local(targets,values,a.scope,x,s,dest as usize);
        assert(values.drop_last() =~= Seq::<Expr>::empty());
        assert(evals(values.drop_last(),a.scope,x,s)==Some((Seq::<Value>::empty(),s)));
        let (vs,u)=given(values,1,a.scope,x,s).unwrap();
        let v=padded(vs,1)[0];
        assert(eval(values[0],a.scope,x,s)==Some((v,u)));
        let d=run(start,b,meaning(values[0],a.scope),dest,a.top,true,x,code,c);
        assert(reflects(b,x,d,put(u,Ref::Slot(dest),v)));
        assert(ended(b, x, code, c, d, act(x, s).unwrap()));
    }
}

// Declarations

pub(crate) closed spec fn declaration(names: Seq<String>, values: Seq<Expr>, g: Scope) -> Act {
    |x: Ctx, s: Store| match given(values, names.len() as int, g, x, s) {
        Some((vs, t)) => Some(Store { locals: t.locals + padded(vs, names.len() as int), ..t }),
        None => None,
    }
}

pub(crate) closed spec fn scoped(a: Gen, b: Gen, names: Seq<String>) -> bool {
    let n = a.scope.locals.len();
    &&& sane(b) && b.top == a.top + names.len() && b.outer == a.outer
    &&& b.scope.vararg == a.scope.vararg && b.scope.fixed == a.scope.fixed && b.scope.flags == a.scope.flags
    &&& b.scope.locals.len() == n + names.len() && prefix(a.scope.locals, b.scope.locals)
    &&& forall |i: int| 0 <= i < names.len() ==> b.scope.locals[n + i].0 == #[trigger] names[i]
        && b.scope.locals[n + i].1 == a.top + i
}

proof fn scoped_binding(a:Gen,b:Gen,names:Seq<String>)
    requires scoped(a,b,names),
    ensures b.scope==bound(a.scope,names,a.top), b.top==a.top+names.len(),
{
    reveal(scoped);
    reveal(bound);
    reveal(prefix);
    let h=bound(a.scope,names,a.top);
    assert(b.scope.locals =~= h.locals);
}

pub(crate) closed spec fn close_init(names: Seq<String>, values: Seq<Expr>, g: Scope, i: usize) -> Steps {
    |x: Ctx, s: Store| {
        let slot = s.locals.len() + i;
        match declaration(names, values, g)(x, s) {
            Some(t) if i < names.len() && slot < t.locals.len() => {
                match admit_closer(slot as usize,t.locals,store_heap(t)) {
                    Some((error,h)) => Some((bound(g,names,s.locals.len() as int),
                        if error.is_none() { Outcome::Normal } else { Outcome::Raised(error.unwrap()) },
                        reply_store(t,h))),
                    None => None,
                }
            },
            _ => None,
        }
    }
}

pub(crate) closed spec fn close_declaration(a:Gen,b:Gen,names:Seq<String>,values:Seq<Expr>,i:int) -> bool {
    &&& 0<=i<names.len()
    &&& exists |mid:Gen| #[trigger] scoped(a,mid,names)
            && performs(a,mid,declaration(names,values,a.scope)) && emitted(mid,b,55,a.top+i,0,0,false)
    &&& forall |x: Ctx, code: Seq<u32>, c: Snapshot, to: int| #[trigger] halts(a,b,x,code,c,to) ==>
            match close_init(names,values,a.scope,i as usize)(x,store(a,x,c)) {
                Some(out) => stepped(a,b,x,code,c,to,out), None => true,
            }
}

#[verifier::spinoff_prover]
proof fn declared_close(a:Gen,mid:Gen,b:Gen,names:Seq<String>,values:Seq<Expr>,i:usize)
    requires i<names.len(), scoped(a,mid,names), performs(a,mid,declaration(names,values,a.scope)),
        entered(a,mid), mid.exits==a.exits, emitted(mid,b,55,a.top+i,0,0,false),
    ensures close_declaration(a,b,names,values,i as int), entered(a,b), scoped(a,b,names),
        b.exits==mid.exits, steps(a,b,close_init(names,values,a.scope,i)),
{
    let start = a.code.len() as int;
    let init = declaration(names, values, a.scope);
    let act = close_init(names, values, a.scope, i);
    let slot = a.top+i;
    joined(a,mid,b);
    assert forall |x: Ctx, code: Seq<u32>, c: Snapshot, to: int| #[trigger] halts(a,b,x,code,c,to)
        && act(x,store(a,x,c)).is_some() implies stepped(a,b,x,code,c,to,act(x,store(a,x,c)).unwrap()) by {
        plain(a,b,x,code,c,to);
        earlier(start,mid,b,x,code,c);
        assert(begins(start,mid,x,code,c));
        let s = store(a,x,c);
        assert(init(x,s).is_some());
        let t = init(x,s).unwrap();
        let d = choose |d: Snapshot| #[trigger] ended(mid,x,code,c,d,t);
        assert(slot < mid.top <= x.l.regs.len() <= d.0.len());
        reflected_heap(mid,x,d,t);
        let regs=d.0.take(x.l.regs.len() as int);
        assert(regs.take(t.locals.len() as int) =~= t.locals);
        let reply=admit_closer(slot as usize,t.locals,store_heap(t)).unwrap();
        let slots=super::super::super::capture::open_slots(t.log);
        super::super::super::capture::published(slots,t.locals);
        admission_prefix(slot as usize,regs,t.locals,store_heap(t),reply);
        if reply.0.is_none() { super::super::super::capture::refresh_published(slots,t.locals); }
        else { super::super::super::capture::refresh_empty(t.locals,reply.1.open); }
        assert(reply_store(t,reply.1).locals==t.locals);
        assert(code[d.3] == b.code[d.3]);
        let z = registered_step(x.l,code,d,slot,reply);
        join(x.l,code,c,d,z);
        let out = act(x,s).unwrap();
        assert(out.0.locals =~= b.scope.locals);
        assert(out.2.locals =~= z.0.take(b.top));
        assert(clip(out.2,a.top).locals =~= z.0.take(a.top));
        assert(arrived(a,b,x,code,c,z,out.1,out.2,to));
    }
}

// The no-registration arm of TBC: nil and false leave the frame alone.
proof fn tbc_inactive(a:Gen,b:Gen,base:int,regs:Seq<Value>,pool:Seq<Value>)
    requires emitted(a,b,55,base,0,0,false), 0<=base<regs.len(), !live(regs[base]),
    ensures crate::trace(b.code,pool,regs,a.code.len() as int,1)==Some((regs,b.code.len() as int)),
{
    reveal_with_fuel(crate::trace,2);
}

pub(crate) closed spec fn declared(a: Gen, b: Gen, names: Seq<String>) -> bool {
    scoped(a, b, names) && b == (Gen { scope: b.scope, top: b.top, ..a })
}

proof fn next_name(a: Gen, mid: Gen, b: Gen, names: Seq<String>, i: int)
    requires
        0 <= i < names.len(), declared(a, mid, names.take(i)), b.scope.locals.len() == mid.scope.locals.len() + 1,
        b.scope.locals.last().0 == names[i], b.scope.locals.last().1 == mid.top, b.top<=mid.stack,
        b == (Gen { scope: Scope { locals: mid.scope.locals.push(b.scope.locals.last()), ..mid.scope }, top: mid.top + 1, ..mid }),
    ensures declared(a, b, names.take(i + 1)),
{
    let n = a.scope.locals.len() as int;
    let list = names.take(i + 1);
    assert forall |j: int| 0 <= j < list.len() implies b.scope.locals[n + j].0 == #[trigger] list[j]
        && b.scope.locals[n + j].1 == a.top + j by {
        if j < i { assert(names.take(i)[j] == names[j]); assert(mid.scope.locals[n + j].0 == names.take(i)[j]); }
    }
    assert forall |j: int| 0 <= j < n implies #[trigger] b.scope.locals[j] == a.scope.locals[j] by {
        assert(mid.scope.locals[j] == a.scope.locals[j]);
    }
    assert forall |j: int| 0 <= j < b.scope.locals.len() implies #[trigger] b.scope.locals[j].1 < b.top by {
        if j < mid.scope.locals.len() { assert(mid.scope.locals[j].1 < mid.top); }
    }
}

proof fn all_declared(a: Gen, ready: Gen, b: Gen, names: Seq<String>, values: Seq<Expr>)
    requires
        sane(a), grows(a, ready), adjusted(a, ready, values, a.top, names.len() as int), declared(ready, b, names),
    ensures scoped(a, b, names), entered(a,b), performs(a, b, declaration(names, values, a.scope)),
{
    let n=a.scope.locals.len() as int;
    assert forall |i:int| n<=i<b.scope.locals.len() implies a.top<=(#[trigger] b.scope.locals[i]).1 by {
        assert(b.scope.locals[n+(i-n)].0==names[i-n]);
    }
    let start = a.code.len() as int;
    let act = declaration(names, values, a.scope);
    assert forall |x: Ctx, code: Seq<u32>, c: Snapshot| #[trigger] begins(start, b, x, code, c)
        && super::super::super::capture::open_below(c.1,a.top as int)
        && act(x, store(a, x, c)).is_some() implies
        exists |d: Snapshot| #[trigger] ended(b, x, code, c, d, act(x, store(a, x, c)).unwrap()) by {
        assert(starts(start, ready, x, code, c));
        let s = store(a, x, c);
        let (given_values, t) = given(values, names.len() as int, a.scope, x, s).unwrap();
        let vs = padded(given_values, names.len() as int);
        let d = choose |d: Snapshot| #[trigger] holds(x, code, c, d, vs, a.top, ready.code.len() as int) && reflects(ready,x,d, t);
        assert(d.0.take(a.top)==t.locals);
        assert forall |i:int| 0<=i<b.top implies d.0.take(b.top)[i]==#[trigger] (t.locals+vs)[i] by {
            if i<a.top { assert(d.0[i]==t.locals[i]); } else { assert(d.0[a.top+(i-a.top)]==vs[i-a.top]); }
        }
        assert(d.0.take(b.top) =~= t.locals+vs);
        assert(ended(b, x, code, c, d, act(x, s).unwrap()));
    }
}
// Calls, concatenation and returns. The callee is not lowered here: these
// theorems stop before the CALL, CONCAT or RETURN word with the window it
// reads. What the callee does with the window is any effect at all.

// A call or `...` last in a list leaves all its values.
pub(crate) open spec fn opens(e: Expr) -> bool { e is Call || e is Method || e is Vararg }

pub(crate) closed spec fn tail_open(es: Seq<Expr>) -> bool { es.len() > 0 && opens(es.last()) }

// The words from a to m compute es into the registers from base, and the
// words from m to b follow them.
pub(crate) closed spec fn prefixed(a: Gen, m: Gen, b: Gen, es: Seq<Expr>, base: int) -> bool {
    grows(a, m) && grows(m, b) && computed(a, m, es, base)
}

// A value list from base, given the count list returns.
pub(crate) closed spec fn valued_list(a: Gen, b: Gen, es: Seq<Expr>, base: int, n: int) -> bool {
    if tail_open(es) {
        &&& n == 0 && (exists|m: Gen| #[trigger] prefixed(a, m, b, es.drop_last(), base))
        &&& open_yields(a.code.len() as int, b, |x: Ctx, s: Store| argument_values(es, a.scope, x, s), base)
    } else {
        n == es.len() + 1 && computed(a, b, es, base) && (es.len() > 0 ==> base + es.len() <= 255)
    }
}

// The method is looked up before the arguments, including an answered
// __index on the receiver. The original receiver follows the method.
pub(crate) closed spec fn method_values(obj: Expr, name: Seq<char>, args: Seq<Expr>, g: Scope, x: Ctx, s: Store)
    -> Option<(Seq<Value>, Store)>
{
    match eval(obj, g, x, s) {
        Some((t, u)) => match field(t, text(x.l, vstd::utf8::encode_utf8(name))) {
            Some(r) => match read_ref(x, r, u) {
                Some((f, h)) => match evals(args, g, x, h) {
                    Some((vs, w)) => Some((seq![f, t] + vs, w)),
                    None => None,
                },
                None => None,
            },
            None => None,
        },
        None => None,
    }
}

pub(crate) closed spec fn selected(a: Gen, b: Gen, obj: Expr, name: Seq<char>, args: Seq<Expr>, base: int) -> bool {
    forall |x: Ctx, code: Seq<u32>, c: Snapshot| #[trigger] starts(a.code.len() as int, b, x, code, c) ==>
        match method_values(obj, name, args, a.scope, x, store(b, x, c)) {
            None => true,
            Some(out) => exists |d: Snapshot| #[trigger] holds(x, code, c, d, out.0, base, b.code.len() as int)
                && reflects(b,x,d, out.1),
        }
}

// The method and the receiver are in base and base + 1.
pub(crate) closed spec fn looked_up(a: Gen, b: Gen, obj: Expr, name: Seq<char>, base: int) -> bool {
    selected(a, b, obj, name, Seq::empty(), base)
}

proof fn reselected(a: Gen, e: Gen, m: Gen, obj: Expr, name: Seq<char>, args: Seq<Expr>, base: int)
    requires selected(e, m, obj, name, args, base), e.code == a.code, e.scope == a.scope,
    ensures selected(a, m, obj, name, args, base),
{
    assert forall |x: Ctx, code: Seq<u32>, c: Snapshot| #[trigger] starts(a.code.len() as int, m, x, code, c)
        && method_values(obj, name, args, a.scope, x, store(m, x, c)).is_some() implies
        exists |d: Snapshot| #[trigger] holds(x, code, c, d,
            method_values(obj, name, args, a.scope, x, store(m, x, c)).unwrap().0, base, m.code.len() as int)
            && reflects(m,x,d, method_values(obj, name, args, a.scope, x, store(m, x, c)).unwrap().1) by {
        assert(starts(e.code.len() as int, m, x, code, c));
    }
}

#[verifier::spinoff_prover]
proof fn method_projection(g:Gen,x:Ctx,d:Snapshot,f:Snapshot,s:Store,out:(Value,Store),base:int,receiver:Value)
    requires reflects(g,x,d,s), expression_effect(s,out.1), g.top<=base, base+1<x.l.regs.len(),
        f.0.take(x.l.regs.len() as int)==reply_regs(x.l,d,store_heap(out.1)).update(base+1,receiver).update(base,out.0),
        f.0.len()==d.0.len(), f.0.skip(x.l.regs.len() as int)==out.1.outside, f.1==out.1.log, f.2==out.1.id,
    ensures reflects(g,x,f,out.1), frame(x,d,f,base,0,false), f.0[base]==out.0, f.0[base+1]==receiver,
{
    let n=x.l.regs.len() as int;
    let regs=d.0.take(n);
    let bank=store_heap(out.1).open;
    let open=super::super::super::capture::open_slots(out.1.log);
    let projected=reply_regs(x.l,d,store_heap(out.1));
    super::super::super::capture::published(open,out.1.locals);
    super::super::super::capture::refresh_length(regs,bank);
    assert(projected.len()==n && f.0.len()>=n && out.1.locals.len()==g.top);
    let result=projected.update(base+1,receiver).update(base,out.0);
    assert(f.0.take(n)==result && result.len()==n);
    assert(f.0[base]==result[base] && f.0[base+1]==result[base+1]);
    assert forall |i:int| 0<=i<base implies #[trigger] f.0[i]==if open.contains(i) {bank[i]} else {d.0[i]} by {
        assert(f.0[i]==result[i] && result[i]==projected[i]);
        super::super::super::capture::refreshed(regs,bank,i);
    }
    assert(f.0.take(g.top) =~= out.1.locals);
}

// SELF copies the receiver above the method it finds under the key.
proof fn self_word(g:Gen,x:Ctx,code:Seq<u32>,d:Snapshot,base:int,r:int,k:int,s:Store,out:(Value,Store))
    -> (f: Snapshot)
    requires
        0 <= d.3 < code.len(), word(code[d.3], 20, base, r, k, false), x.l.regs.len() <= d.0.len(),
        g.top<=base, base+1<x.l.regs.len(), 0<=r<x.l.regs.len(), 0<=k<x.l.constants.len(),
        x.l.regs@[base] == base, x.l.regs@[base + 1] == base + 1, x.l.regs@[r] == r,
        x.l.constants@[k] is Text, reflects(g,x,d,s),
        read_ref(x,field(d.0[r],x.l.constants@[k]).unwrap(),s)==Some(out),
    ensures reaches(x.l,code,d,f), f.3==d.3+1, reflects(g,x,f,out.1), frame(x,d,f,base,0,false),
        f.0[base]==out.0, f.0[base+1]==d.0[r],
{
    let w = code[d.3];
    assert(((w >> 7) & 255u32) as usize == base && ((w >> 16) & 255u32) as usize == r
        && ((w >> 24) & 255u32) as usize == k);
    reflected_heap(g,x,d,s);
    let f=read_binding(x,code,d,base as usize,d.0[r],x.l.constants@[k],true,s,out);
    method_projection(g,x,d,f,s,out,base,d.0[r]);
    f
}

// MOVE the receiver up, then GETTABLE the method from it.
proof fn split_words(g:Gen,x:Ctx,code:Seq<u32>,d:Snapshot,base:int,r:int,s:Store,out:(Value,Store))
    -> (f: Snapshot)
    requires
        0 <= d.3 && d.3 + 1 < code.len(), x.l.regs.len() <= d.0.len(),
        word(code[d.3], 0, base + 1, r, 0, false), word(code[d.3 + 1], 12, base, r, base + 2, false),
        g.top<=base, base+2<x.l.regs.len(), 0<=r<=base,
        x.l.regs@[base]==base, x.l.regs@[r]==r, x.l.regs@[base+2]==base+2,
        d.0[base+2] is Text, reflects(g,x,d,s),
        read_ref(x,field(d.0[r],d.0[base+2]).unwrap(),s)==Some(out),
    ensures reaches(x.l,code,d,f), f.3==d.3+2, reflects(g,x,f,out.1), frame(x,d,f,base,0,false),
        f.0[base]==out.0, f.0[base+1]==d.0[r],
{
    write_value(x, code, d, base + 1, d.0[r], d.3 + 1);
    let h: Snapshot = (d.0.update(base + 1, d.0[r]), d.1, d.2, d.3 + 1);
    let w = code[h.3];
    assert(((w >> 7) & 255u32) as usize == base && ((w >> 16) & 255u32) as usize == r
        && ((w >> 24) & 255u32) as usize == base + 2);
    let n=x.l.regs.len() as int;
    assert(h.0.take(g.top) =~= s.locals && h.0.skip(n) =~= s.outside);
    assert(reflects(g,x,h,s));
    reflected_heap(g,x,h,s);
    let f=read_binding(x,code,h,base as usize,d.0[r],d.0[base+2],false,s,out);
    let bank=store_heap(out.1).open;
    let open=super::super::super::capture::open_slots(s.log);
    super::super::super::capture::published(open,out.1.locals);
    assert(!bank.dom().contains(base+1));
    super::super::super::capture::refresh_length(d.0.take(n),bank);
    super::super::super::capture::refresh_length(h.0.take(n),bank);
    let saved=reply_regs(x.l,d,store_heap(out.1)).update(base+1,d.0[r]);
    assert forall |i:int| 0<=i<n implies #[trigger] reply_regs(x.l,h,store_heap(out.1))[i]==saved[i] by {
        super::super::super::capture::refreshed(h.0.take(n),bank,i);
        super::super::super::capture::refreshed(d.0.take(n),bank,i);
        if i!=base+1 { assert(h.0[i]==d.0[i]); }
    }
    assert(reply_regs(x.l,h,store_heap(out.1)) =~= saved);
    method_projection(g,x,d,f,s,out,base,d.0[r]);
    join(x.l,code,d,h,f);
    f
}

// SELF, or the key load, MOVE and GETTABLE that stand for it.
#[verifier::spinoff_prover]
proof fn method_key(a:Gen,b:Gen,name:Seq<char>,base:int,receiver:int,i:int)
    requires pool_consumers::leaves_pool(b,pool_consumers::PoolEmission::Abc(a,20,base,receiver,i,false)), 0<=i<a.constants.len(),
        a.constants[i] is Bytes, a.constants[i]->Bytes_0@==vstd::utf8::encode_utf8(name),
    ensures pool_consumers::selected_key_at(b,a.code.len() as int,vstd::utf8::encode_utf8(name)),
{
    reveal(constant_key);
    pool_consumers::emitted_selection(b,pool_consumers::PoolEmission::Abc(a,20,base,receiver,i,false),pool_consumers::PoolUse::Key,i);
    pool_consumers::certify_key_source(b,a.code.len() as int,vstd::utf8::encode_utf8(name),a.constants[i]);
}

#[verifier::rlimit(60)]
proof fn self_lookup(a: Gen, m1: Gen, m3: Gen, ready: Gen, obj: Expr, name: Seq<char>, r: int, base: int,
                     next: int, k: int, direct: bool, sized: Gen, loaded: Gen, copied: Gen)
    requires
        sane(a), a.top <= base, grows(a, m1), placed(a, m1, obj, r, base, next), extended(m1, m3),
        0 <= k < m3.constants.len(), m3.constants[k] is Bytes,
        m3.constants[k]->Bytes_0@ == vstd::utf8::encode_utf8(name),
        0 <= base, base + 1 < m3.stack,
        direct ==> emitted(m3, ready, 20, base, r, k, false),
        !direct ==> extended(m3, sized) && base + 2 < sized.stack && index_load(sized, loaded, base + 2, k)
            && emitted(loaded, copied, 0, base + 1, r, 0, false) && emitted(copied, ready, 12, base, r, base + 2, false),
    ensures grows(a,ready), looked_up(a, ready, obj, name, base), grows(m1,ready),
{
    if !direct {
        grown(loaded,copied,ready);
        grown(sized,loaded,ready);
        grown(m3,sized,ready);
    }
    grown(m1,m3,ready);
    grown(a,m1,ready);
    assert forall |x: Ctx, code: Seq<u32>, c: Snapshot| #[trigger] starts(a.code.len() as int, ready, x, code, c)
        && method_values(obj, name, Seq::empty(), a.scope, x, store(ready, x, c)).is_some() implies
        exists |d: Snapshot| #[trigger] holds(x, code, c, d,
            method_values(obj, name, Seq::empty(), a.scope, x, store(ready, x, c)).unwrap().0, base,
            ready.code.len() as int)
            && reflects(ready,x,d, method_values(obj, name, Seq::empty(), a.scope, x, store(ready, x, c)).unwrap().1) by {
        let so = store(ready, x, c);
        earlier(a.code.len() as int, m1, ready, x, code, c);
        let (t, u) = eval(obj, a.scope, x, so).unwrap();
        let key = text(x.l, vstd::utf8::encode_utf8(name));
        let out = read_ref(x, field(t, key).unwrap(), u).unwrap();
        assert(evals(Seq::<Expr>::empty(), a.scope, x, out.1) == Some((Seq::<Value>::empty(), out.1)));
        let lo = if next == base { 255int } else { base };
        let d=run(a.code.len() as int,m1,meaning(obj,a.scope),r,lo,false,x,code,c);
        assert(reflects(m1,x,d,u) && d.0[r]==t);
        assert(ready.constants[k] == m3.constants[k]);
        assert(x.l.constants@[k] == key);
        let v = out.0;
        assert(x.l.regs@[base] == base && x.l.regs@[base + 1] == base + 1 && x.l.regs@[r] == r);
        assert(moved(x, code, c, d, m1.code.len() as int, base));
        let n = x.l.regs.len() as int;
        let end = if direct {
            assert(code[d.3] == ready.code[d.3]);
            pool_consumers::read_pool(ready,x,code,d.3,pool_consumers::PoolUse::Key,k,m3.constants[k]);
            self_word(m1,x,code,d,base,r,k,u,out)
        } else {
            served(x, loaded, ready);
            assert forall |i: int| sized.code.len() <= i < loaded.code.len() implies #[trigger] code[i] == loaded.code[i] by {
                assert(ready.code[i] == copied.code[i] && copied.code[i] == loaded.code[i]);
            }
            allocation_schedule_reached(x,code,c,d);
            assert(starts(sized.code.len() as int, loaded, x, code, d));
            load_step(sized, loaded, x, code, d, base + 2, k);
            let f: Snapshot = (d.0.update(base + 2, key), d.1, d.2, loaded.code.len() as int);
            assert(code[f.3] == ready.code[f.3] && ready.code[f.3] == copied.code[f.3]);
            assert(code[f.3 + 1] == ready.code[f.3 + 1]);
            assert(x.l.regs@[base + 2] == base + 2);
            assert(f.0.take(m1.top) =~= u.locals && f.0.skip(n) =~= u.outside);
            assert(reflects(m1,x,f,u) && frame(x,d,f,base,0,false));
            let end=split_words(m1,x,code,f,base,r,u,out);
            join(x.l,code,d,f,end);
            compose_frame(x,d,f,end,base,base,base);
            end
        };
        join(x.l, code, c, d, end);
        compose_frame(x,c,d,end,base,base,base);
        let vs = seq![v, t] + Seq::<Value>::empty();
        assert(vs =~= method_values(obj, name, Seq::empty(), a.scope, x, so).unwrap().0);
        assert(reflects(ready,x,end, out.1));
        assert(frame(x,c,end, base, 0, false));
        assert(end.3 == ready.code.len());
        assert(moved(x, code, c, end, ready.code.len() as int, base));
        assert(base + vs.len() <= x.l.regs.len());
        assert forall |i:int| 0<=i<vs.len() implies end.0[base+i]==#[trigger] vs[i] by {
            assert(i==0 || i==1);
        }
        assert(holds(x, code, c, end, vs, base, ready.code.len() as int));
    }
}

proof fn method_window_parts(obj:Expr,name:Seq<char>,args:Seq<Expr>,g:Scope,x:Ctx,s:Store)
    requires method_values(obj,name,args,g,x,s).is_some(),
    ensures ({
        let head=method_values(obj,name,Seq::empty(),g,x,s);
        &&& head.is_some() && head.unwrap().0.len()==2
        &&& evals(args,g,x,head.unwrap().1).is_some()
        &&& method_values(obj,name,args,g,x,s)==Some((head.unwrap().0+evals(args,g,x,head.unwrap().1).unwrap().0,
            evals(args,g,x,head.unwrap().1).unwrap().1))
    }),
{
    let (t,u)=eval(obj,g,x,s).unwrap();
    let (_,h)=read_ref(x,field(t,text(x.l,vstd::utf8::encode_utf8(name))).unwrap(),u).unwrap();
    assert(evals(Seq::<Expr>::empty(),g,x,h)==Some((Seq::<Value>::empty(),h)));
}

proof fn method_window_join(x:Ctx,code:Seq<u32>,c:Snapshot,d:Snapshot,e:Snapshot,head:Seq<Value>,vs:Seq<Value>,base:int,
    cut:int,end:int)
    requires head.len()==2, 0<=base, x.l.regs.len()<=d.0.len(),
        super::super::super::capture::open_below(e.1,base),
        holds(x,code,c,d,head,base,cut), holds(x,code,d,e,vs,base+2,end),
    ensures holds(x,code,c,e,head+vs,base,end),
{
    moved_twice(x,code,c,d,e,cut,end,base,base+2);
    assert(e.0[base]==d.0[base] && e.0[base+1]==d.0[base+1]);
}

// The arguments follow the method and the receiver.
#[verifier::spinoff_prover]
proof fn method_window(a: Gen, ready: Gen, b: Gen, obj: Expr, name: Seq<char>, args: Seq<Expr>, base: int)
    requires
        sane(a), a.top <= base, looked_up(a, ready, obj, name, base), later(0, ready, b),
        later(a.code.len() as int, a, ready), ready.scope == a.scope, ready.top == a.top,
        computed(ready, b, args, base + 2),
    ensures selected(a, b, obj, name, args, base),
{
    hide(method_values);
    assert forall |x: Ctx, code: Seq<u32>, c: Snapshot| #[trigger] starts(a.code.len() as int, b, x, code, c)
        && method_values(obj, name, args, a.scope, x, store(b, x, c)).is_some() implies
        exists |d: Snapshot| #[trigger] holds(x, code, c, d,
            method_values(obj, name, args, a.scope, x, store(b, x, c)).unwrap().0, base, b.code.len() as int)
            && reflects(b,x,d, method_values(obj, name, args, a.scope, x, store(b, x, c)).unwrap().1) by {
        let s = store(b, x, c);
        method_window_parts(obj,name,args,a.scope,x,s);
        let (head,u)=method_values(obj,name,Seq::empty(),a.scope,x,s).unwrap();
        earlier(a.code.len() as int, ready, b, x, code, c);
        let d = choose|d: Snapshot| #[trigger] holds(x, code, c, d, head, base, ready.code.len() as int)
            && reflects(ready,x,d, u);
        carried_on(a.code.len() as int, ready, b, x, code, c, d, u, base);
        let (vs, w) = evals(args, a.scope, x, u).unwrap();
        let e = choose|e: Snapshot| #[trigger] holds(x, code, d, e, vs, base + 2, b.code.len() as int)
            && reflects(b,x,e, w);
        assert(head.len()==2);
        assert(super::super::super::capture::open_below(e.1,base));
        method_window_join(x,code,c,d,e,head,vs,base,ready.code.len() as int,b.code.len() as int);
        assert(head + vs =~= method_values(obj, name, args, a.scope, x, s).unwrap().0);
        assert(reflects(b,x,e, w));
    }
}

pub(crate) type ValuesMeaning = spec_fn(Ctx, Store) -> Option<(Seq<Value>, Store)>;

// The closed prefix runs normally. The following open CALLs leave an
// explicit top, with no closed trace state between them and their consumer.
pub(crate) closed spec fn open_lands(b: Gen, x: Ctx, code: Seq<u32>, c: Snapshot, first: Snapshot, d: Snapshot, n: nat,
                                   out: (Seq<Value>, Store), base: int) -> bool {
    &&& n > 0 && reaches(x.l, code, c, first)
    &&& open_run(x.l, first, code, None, n) == Some((d, Some(written_top(base,x.l.regs.len() as int,out.0))))
    &&& d.3 == b.code.len() && frame(x,c,d, base, 0, false)
    &&& 0 <= base < x.l.regs.len()
    &&& open_values(x.l,d,base,written_top(base,x.l.regs.len() as int,out.0))==out.0
    &&& reflects(b,x,d, out.1)
}

pub(crate) closed spec fn open_yields(start: int, b: Gen, m: ValuesMeaning, base: int) -> bool {
    forall |x: Ctx, code: Seq<u32>, c: Snapshot| #[trigger] starts(start, b, x, code, c) ==>
        match m(x, store(b, x, c)) {
            Some(out) => exists |first: Snapshot, d: Snapshot, n: nat| #[trigger] open_lands(b, x, code, c, first, d, n, out, base),
            None => true,
        }
}

pub(super) proof fn open_yields_at(start:int,b:Gen,m:ValuesMeaning,base:int,x:Ctx,code:Seq<u32>,c:Snapshot)
    -> (r:(Snapshot,Snapshot,nat))
    requires open_yields(start,b,m,base), starts(start,b,x,code,c), m(x,store(b,x,c)).is_some(),
    ensures ({
        let (first,d,n)=r;
        let (values,t)=m(x,store(b,x,c)).unwrap();
        &&& n>0 && reaches(x.l,code,c,first)
        &&& open_run(x.l,first,code,None,n)==Some((d,Some(written_top(base,x.l.regs.len() as int,values))))
        &&& d.3==b.code.len() && frame(x,c,d,base,0,false)
        &&& 0<=base<x.l.regs.len() && open_values(x.l,d,base,written_top(base,x.l.regs.len() as int,values))==values
        &&& reflects(b,x,d,t)
    }),
{
    let v=m(x,store(b,x,c)).unwrap();
    choose |first:Snapshot,d:Snapshot,n:nat| #[trigger] open_lands(b,x,code,c,first,d,n,v,base)
}

proof fn open_args_emitted(a: Gen, m: Gen, b: Gen, base: int)
    requires grows(a, m), a.code == m.code, a.top <= base < m.stack,
        emitted(m, b, 80, base, m.scope.fixed, 0, m.scope.flags == 2),
    ensures grows(a, b), open_yields(a.code.len() as int, b, |x: Ctx, s: Store| eval_all(Expr::Vararg, a.scope, x, s), base),
{
    grown(a, m, b);
    let start = a.code.len() as int;
    let meaning = |x: Ctx, s: Store| eval_all(Expr::Vararg, a.scope, x, s);
    assert forall |x: Ctx, code: Seq<u32>, c: Snapshot| #[trigger] starts(start, b, x, code, c)
        && meaning(x, store(b, x, c)).is_some() implies
        exists |p: Snapshot, d: Snapshot, n: nat| #[trigger] open_lands(b, x, code, c, p, d, n,
            meaning(x, store(b, x, c)).unwrap(), base) by {
        let w = code[c.3];
        let (vs, s) = meaning(x, store(b, x, c)).unwrap();
        assert(word(w, 80, base, m.scope.fixed, 0, m.scope.flags == 2));
        assert(x.l.hidden || b.scope.flags == 2);
        assert(c.3 > 0 && base < x.l.regs.len());
        prepared_args(b, x, c, w, vs);
        assert(open_step(x.l, c, code, None).is_some());
        let (d, top) = open_step(x.l, c, code, None).unwrap();
        open_run_extend(x.l, c, code, None, 0, c, None, d, top);
        stay(x.l, code, c);
        open_reconstruct(x.l,d,base,vs);
        assert(d.0.skip(x.l.regs.len() as int) =~= s.outside);
        assert(d.0.take(b.top) =~= c.0.take(b.top));
        assert(open_lands(b, x, code, c, c, d, 1, (vs, s), base));
    }
}

pub(crate) closed spec fn closed_values(start: int, b: Gen, m: ValuesMeaning, base: int) -> bool {
    forall |x: Ctx, code: Seq<u32>, c: Snapshot| #[trigger] starts(start, b, x, code, c) ==>
        match m(x, store(b, x, c)) {
            Some((vs, t)) => exists |d: Snapshot| #[trigger] holds(x, code, c, d, vs, base, b.code.len() as int)
                && reflects(b,x,d, t),
            None => true,
        }
}

proof fn fixed_varargs_emitted(a: Gen, m: Gen, b: Gen, base: int, count: int)
    requires grows(a, m), a.code == m.code, a.top <= base < m.stack, 0 <= count && base + count <= b.stack,
        emitted(m, b, 80, base, m.scope.fixed, count + 1, m.scope.flags == 2),
    ensures closed_values(a.code.len() as int, b, |x: Ctx, s: Store| fixed_values(Expr::Vararg, count, a.scope, x, s), base),
{
    grown(a, m, b);
    let start = a.code.len() as int;
    let meaning = |x: Ctx, s: Store| fixed_values(Expr::Vararg, count, a.scope, x, s);
    assert forall |x: Ctx, code: Seq<u32>, c: Snapshot| #[trigger] starts(start, b, x, code, c)
        && meaning(x, store(b, x, c)).is_some() implies exists |d: Snapshot| #[trigger] holds(x, code, c, d,
            meaning(x, store(b, x, c)).unwrap().0, base, b.code.len() as int)
            && reflects(b,x,d, meaning(x, store(b, x, c)).unwrap().1) by {
        let w = code[c.3];
        let s = store(b, x, c);
        let args = extra_values(a.scope, x.l, s).unwrap();
        assert(word(w, 80, base, m.scope.fixed, count + 1, m.scope.flags == 2));
        assert(x.l.hidden || b.scope.flags == 2);
        assert(c.3 > 0 && base + count <= x.l.regs.len());
        prepared_args(b, x, c, w, args);
        assert(valid(&x.l, c.0, c.1, c.2, c.3, code));
        once(x.l, code, c);
        let d = transition(&x.l, c.0, c.1, c.2, c.3, code);
        super::super::variadic::fixed_window(&x.l, c.0, c.1, w, args);
        assert(d.1==c.1 && d.2==c.2);
        assert(d.0.take(b.top) =~= s.locals);
        assert(d.0.skip(x.l.regs.len() as int) =~= s.outside);
        let out = meaning(x, s).unwrap();
        assert(out == (padded(args, count), s));
        assert(holds(x, code, c, d, out.0, base, b.code.len() as int));
        assert(reflects(b,x,d, out.1));
    }
}

pub(crate) closed spec fn with_open_tail(prefix: ValuesMeaning, tail: ValuesMeaning, size: int) -> ValuesMeaning {
    |x: Ctx, s: Store| match prefix(x, s) {
        Some((vs, t)) => if vs.len() == size {
            match tail(x, t) { Some((ws, u)) => Some((vs + ws, u)), None => None }
        } else { None },
        None => None,
    }
}

proof fn join_open(a: Gen, m: Gen, b: Gen, prefix: ValuesMeaning, tail: ValuesMeaning, size: int, base: int)
    requires
        grows(a, m), grows(m, b), a.top <= base, 0 <= size,
        closed_values(a.code.len() as int, m, prefix, base), open_yields(m.code.len() as int, b, tail, base + size),
    ensures open_yields(a.code.len() as int, b, with_open_tail(prefix, tail, size), base),
{
    let start = a.code.len() as int;
    let whole = with_open_tail(prefix, tail, size);
    grown(a, m, b);
    assert forall |x: Ctx, code: Seq<u32>, c: Snapshot| #[trigger] starts(start, b, x, code, c)
        && whole(x, store(b, x, c)).is_some() implies
        exists |first: Snapshot, f: Snapshot, n: nat| #[trigger] open_lands(b, x, code, c, first, f, n,
            whole(x, store(b, x, c)).unwrap(), base) by {
        earlier(start, m, b, x, code, c);
        let s = store(b, x, c);
        let (vs, t) = prefix(x, s).unwrap();
        let (ws, u) = tail(x, t).unwrap();
        let d = choose |d: Snapshot| #[trigger] holds(x, code, c, d, vs, base, m.code.len() as int) && reflects(m,x,d, t);
        carried_on(start, m, b, x, code, c, d, t, base);
        let (first, f, n) = choose |p: Snapshot, f: Snapshot, n: nat|
            #[trigger] open_lands(b, x, code, d, p, f, n, (ws, u), base + size);
        join(x.l, code, c, d, first);
        assert(f.0.subrange(base,base+size) =~= vs) by {
            assert forall |j:int| 0<=j<size implies #[trigger] f.0[base+j]==vs[j] by {
                assert(f.0[base+j]==d.0[base+j]);
            }
        }
        join_top(x.l,f,base,vs,ws);
        compose_frame(x,c,d,f,base,base+size,base);
        assert(open_lands(b, x, code, c, first, f, n, whole(x, s).unwrap(), base));
    }
}

proof fn open_list(a: Gen, mid: Gen, b: Gen, es: Seq<Expr>, base: int)
    requires
        grows(a, mid), grows(mid, b), a.top <= base, tail_open(es),
        computed(a, mid, es.drop_last(), base),
        open_yields(mid.code.len() as int, b, |x: Ctx, s: Store| eval_all(es.last(), a.scope, x, s), base + es.len() - 1),
    ensures open_yields(a.code.len() as int, b, |x: Ctx, s: Store| argument_values(es, a.scope, x, s), base),
{
    let front = |x: Ctx, s: Store| evals(es.drop_last(), a.scope, x, s);
    let tail = |x: Ctx, s: Store| eval_all(es.last(), a.scope, x, s);
    assert(closed_values(a.code.len() as int, mid, front, base));
    join_open(a, mid, b, front, tail, es.len() - 1, base);
    assert forall |x: Ctx, s: Store| (#[trigger] argument_values(es, a.scope, x, s)).is_some() implies
        argument_values(es, a.scope, x, s) == with_open_tail(front, tail, es.len() - 1)(x, s) by {
        evals_len(es.drop_last(), a.scope, x, s);
    }
}

pub(crate) closed spec fn call_head(e: Expr, g: Scope) -> ValuesMeaning {
    |x: Ctx, s: Store| match e {
        Expr::Call(func, _, _) => evals(seq![*func], g, x, s),
        Expr::Method(obj, name, _, _) => method_values(*obj, name@, Seq::empty(), g, x, s),
        _ => None,
    }
}

proof fn open_operands(a: Gen, m: Gen, b: Gen, expr: Expr, args: Seq<Expr>, base: int, offset: int)
    requires
        grows(a, m), grows(m, b), a.top <= base,
        match expr {
            Expr::Call(func, es, _) => offset == 1 && args == es@ && computed(a, m, seq![*func], base),
            Expr::Method(obj, key, es, _) => offset == 2 && args == es@ && looked_up(a, m, *obj, key@, base),
            _ => false,
        },
        valued_list(m, b, args, base + offset, 0),
    ensures open_yields(a.code.len() as int, b, |x: Ctx, s: Store| call_window(expr, a.scope, x, s), base),
{
    let start = a.code.len() as int;
    let head = call_head(expr, a.scope);
    let tail = |x: Ctx, s: Store| argument_values(args, a.scope, x, s);
    assert(closed_values(start, m, head, base));
    join_open(a, m, b, head, tail, offset, base);
    assert forall |x: Ctx, s: Store| (#[trigger] call_window(expr, a.scope, x, s)).is_some() implies
        call_window(expr, a.scope, x, s) == with_open_tail(head, tail, offset)(x, s) by {
        match expr {
            Expr::Call(func, _, _) => { evals_head(*func, Seq::empty(), a.scope, x, s); },
            Expr::Method(obj, key, _, _) => {
                let (v, t) = eval(*obj, a.scope, x, s).unwrap();
                let u = read_ref(x, field(v, text(x.l, vstd::utf8::encode_utf8(key@))).unwrap(), t).unwrap().1;
                assert(evals(Seq::<Expr>::empty(), a.scope, x, u) == Some((Seq::<Value>::empty(), u)));
            },
            _ => {},
        }
    }
}

// The window of a call: the callee, then the arguments left to right, given
// the B that call_operands returns.
pub(crate) closed spec fn operands(a: Gen, b: Gen, expr: Expr, base: int, argc: int) -> bool {
    match expr {
        Expr::Call(func, args, _) => if tail_open(args@) {
            &&& argc == 0 && (exists|m: Gen| #[trigger] prefixed(a, m, b, seq![*func] + args@.drop_last(), base))
            &&& open_yields(a.code.len() as int, b, |x: Ctx, s: Store| call_window(expr, a.scope, x, s), base)
        } else {
            argc == args@.len() + 1 && computed(a, b, seq![*func] + args@, base)
        },
        Expr::Method(obj, key, args, _) => if tail_open(args@) {
            argc == 0 && open_yields(a.code.len() as int, b, |x: Ctx, s: Store| call_window(expr, a.scope, x, s), base)
        } else {
            argc == args@.len() + 2
                && (exists|k: Gen| grows(a, k) && #[trigger] computed(k, b, args@, base + 2))
                && selected(a, b, *obj, key@, args@, base)
        },
        _ => false,
    }
}

// One more word with these fields.
pub(crate) closed spec fn appended_word(a: Gen, b: Gen, op: u32, x: int, y: int, z: int, k: bool) -> bool {
    emitted(a, b, op, x, y, z, k)
}

// A CALL or TAILCALL whose window the words before it have filled.
pub(crate) closed spec fn calls_with(a: Gen, b: Gen, expr: Expr, base: int, op: u32, count: int, k: bool) -> bool {
    exists|m: Gen, argc: int| #[trigger] operands(a, m, expr, base, argc) && grows(a, m)
        && appended_word(m, b, op, base, argc, count, k)
}

// The words of `return es`. The C of the RETURN depends on the flags of the
// prototype and is not stated.
pub(crate) closed spec fn returned(a: Gen, b: Gen, es: Seq<Expr>, closing: bool) -> bool {
    if es.len() == 1 && bare(es[0]) is Var && slot(bare(es[0])->Var_0@, a.scope).is_some() {
        // One bare local is returned from its own register.
        exists|adj: int| #[trigger] appended_word(a, b, 70, slot(bare(es[0])->Var_0@, a.scope).unwrap() as int, 2, adj, true)
    } else if !closing && es.len() == 1 && (es[0] is Call || es[0] is Method) {
        // A single call outside closing scopes is a tail call.
        exists|m: Gen, c1: int, c2: int| #[trigger] calls_with(a, m, es[0], a.top, 69, c1, true)
            && #[trigger] appended_word(m, b, 70, a.top, 0, c2, true)
    } else {
        exists|m: Gen, n: int, adj: int| #[trigger] valued_list(a, m, es, a.top, n) && grows(a, m)
            && #[trigger] appended_word(m, b, 70, a.top, n, adj, true)
    }
}

// A reached TAILCALL selects its callee and arguments from A/B, then the
// reply crosses the caller's boundary rather than falling through to RETURN.
closed spec fn tail_reply(l: Layout,code: Seq<u32>,c: Snapshot,d: Snapshot,args: Seq<Value>,vs: Seq<Value>,h: Heap) -> bool {
    &&& 0 <= d.3 < code.len() && tag(code[d.3]) == 69
    &&& d.0.len() == c.0.len()
    &&& exists |first: Snapshot,top: Option<OpenTop>,n: nat| #![trigger open_run(l,first,code,None,n), return_at(l,d,code,top)]
        reaches(l,code,c,first) && open_run(l,first,code,None,n) == Some((d,top))
        && call_args(l,d,code,top) == Some(args)
        && return_at(l,d,code,top) == Some((vs,h))
}

proof fn tail_reply_returns(l:Layout,code:Seq<u32>,c:Snapshot,d:Snapshot,args:Seq<Value>,vs:Seq<Value>,h:Heap)
    requires tail_reply(l,code,c,d,args,vs,h),
    ensures return_trace(l,code,c,d,vs,h),
{ reveal(return_trace); }

pub(crate) closed spec fn tail_returned(a: Gen,b: Gen,e: Expr) -> bool {
    forall |x: Ctx,code: Seq<u32>,c: Snapshot|
        #[trigger] starts(a.code.len() as int,b,x,code,c) && eval_all(e,a.scope,x,store(a,x,c)).is_some() ==>
        ({ let s = store(a,x,c);
            let (values,t) = eval_all(e,a.scope,x,s).unwrap();
            let args = window(e,a.scope,x,s).unwrap().0;
            exists |d: Snapshot| #[trigger] tail_reply(x.l,code,c,d,args,values,store_heap(t))
                && a.code.len() <= d.3 < b.code.len() && a_of(code[d.3]) == a.top
        })
}

pub(crate) closed spec fn tail_block_result(a: Gen,b: Gen,e: Expr) -> bool {
    forall |x: Ctx,code: Seq<u32>,c: Snapshot,body: Block|
        #[trigger] starts(a.code.len() as int,b,x,code,c) && body@.len() == 1
        && body@[0] is Return && body@[0]->Return_0@ == seq![e]
        && (#[trigger] block_run(body,a.scope,x,store(a,x,c))).is_some() ==> ({
            let s = store(a,x,c);
            let (o,t) = block_run(body,a.scope,x,s).unwrap();
            &&& o is Returned
            &&& exists |d: Snapshot| #[trigger] tail_reply(x.l,code,c,d,window(e,a.scope,x,s).unwrap().0,
                o->Returned_0,store_heap(t)) && a.code.len() <= d.3 < b.code.len()
        })
}

#[verifier::spinoff_prover]
proof fn singleton_return(body: Block,g: Scope,x: Ctx,s: Store,es: Seq<Expr>) -> (out: (Seq<Value>,Store))
    requires body@.len() == 1 && body@[0] is Return && body@[0]->Return_0@ == es, block_run(body,g,x,s).is_some(),
    ensures argument_values(es,g,x,s) == Some(out),
        block_run(body,g,x,s) == Some((Outcome::Returned(out.0,out.1.locals),out.1)),
{
    let st = body@[0];
    assert(body@ =~= seq![st]);
    assert(step_in(st,g,x,s,true) == match argument_values(es,g,x,s) {
        Some((vs,t)) => Some((g,Outcome::Returned(vs,t.locals),t)),
        None => None,
    });
    singleton_source(body,st,g,x,s);
    ordinary_has_steps(body,g,x,s);
    let (vs,t) = argument_values(es,g,x,s).unwrap();
    args_locals(es,g,x,s);
    assert(clip(t,s.locals.len() as int).locals =~= t.locals);
    ordinary_exit(body,g,x,s,g,Outcome::Returned(vs,t.locals),t);
    (vs,t)
}

proof fn bare_tail_inputs(e: Expr,g: Scope,x: Ctx,s: Store)
    requires e is Call || e is Method,
    ensures argument_values(seq![e],g,x,s) == eval_all(e,g,x,s),
{
    let es = seq![e];
    assert(es.drop_last() =~= Seq::<Expr>::empty() && es.last() == e);
}

proof fn selected_tail(a: Gen,b: Gen,e: Expr,x: Ctx,code: Seq<u32>,c: Snapshot,vs: Seq<Value>,t: Store) -> (d: Snapshot)
    requires tail_returned(a,b,e), starts(a.code.len() as int,b,x,code,c),
        eval_all(e,a.scope,x,store(a,x,c)) == Some((vs,t)),
    ensures a.code.len() <= d.3 < b.code.len() && a_of(code[d.3]) == a.top,
        tail_reply(x.l,code,c,d,window(e,a.scope,x,store(a,x,c)).unwrap().0,vs,store_heap(t)),
{
    let args = window(e,a.scope,x,store(a,x,c)).unwrap().0;
    choose |d: Snapshot| #[trigger] tail_reply(x.l,code,c,d,args,vs,store_heap(t))
        && a.code.len() <= d.3 < b.code.len() && a_of(code[d.3]) == a.top
}

#[verifier::spinoff_prover]
proof fn tail_block(a: Gen,b: Gen,e: Expr)
    requires grows(a,b), e is Call || e is Method, tail_returned(a,b,e),
    ensures tail_block_result(a,b,e),
{
    hide(tail_returned);
    hide(tail_reply);
    hide(block_run);
    hide(eval_all);
    assert forall |x: Ctx,code: Seq<u32>,c: Snapshot,body: Block|
        #[trigger] starts(a.code.len() as int,b,x,code,c) && body@.len() == 1
        && body@[0] is Return && body@[0]->Return_0@ == seq![e]
        && (#[trigger] block_run(body,a.scope,x,store(a,x,c))).is_some() implies ({
            let s = store(a,x,c);
            let (o,t) = block_run(body,a.scope,x,s).unwrap();
            &&& o is Returned
            &&& exists |d: Snapshot| #[trigger] tail_reply(x.l,code,c,d,window(e,a.scope,x,s).unwrap().0,
                o->Returned_0,store_heap(t)) && a.code.len() <= d.3 < b.code.len()
        }) by {
        let s = store(a,x,c);
        let (vs,t) = singleton_return(body,a.scope,x,s,seq![e]);
        bare_tail_inputs(e,a.scope,x,s);
        let d = selected_tail(a,b,e,x,code,c,vs,t);
        let (o,after) = block_run(body,a.scope,x,s).unwrap();
        assert(o is Returned && o->Returned_0 == vs && after == t);
        assert(tail_reply(x.l,code,c,d,window(e,a.scope,x,s).unwrap().0,o->Returned_0,store_heap(after)));
    }
}

// A tail reply has returned without another instruction in the original frame.
closed spec fn return_bank(l:Layout,code:Seq<u32>,d:Snapshot,h:Heap) -> Seq<Value> {
    if tag(code[d.3])==69 { reply_regs(l,d,h) } else { d.0 }
}

// The return site and its selected window, not a fallthrough PC.
pub(crate) closed spec fn returned_values(a: Gen, b: Gen, es: Seq<Expr>,closing:bool) -> bool {
    forall |x: Ctx, code: Seq<u32>, c: Snapshot| #[trigger] starts(a.code.len() as int, b, x, code, c) ==>
        match argument_values(es, a.scope, x, store(b, x, c)) {
            Some((vs, t)) => exists |d: Snapshot| #[trigger] return_trace(x.l, code, c, d, vs, store_heap(t))
                && a.code.len() <= d.3 < b.code.len() && d.0.len() == c.0.len()
                && return_bank(x.l,code,d,store_heap(t)).take(a.top)==t.locals
                && (closing ==> return_k(code[d.3])),
            None => true,
        }
}

// The function boundary completes the ordinary block's abrupt return.
// Lexical scopes passed it through without running an unreachable CLOSE.
closed spec fn finish_block_return(run: Run) -> Option<(Option<Value>,Option<Seq<Value>>,Heap)> {
    match run {
        Some((Outcome::Returned(vs,regs),t)) => match drain_scope(0,regs,store_heap(Store {locals:regs,..t}),None) {
            Some((error,h)) => Some((error,if error.is_none() { Some(vs) } else { None },h)),
            None => None,
        },
        _ => None,
    }
}

#[verifier::spinoff_prover]
proof fn complete_block_exit(a: Gen,b: Gen,x: Ctx,code: Seq<u32>,c: Snapshot,d: Snapshot,to: int,o: Outcome,t: Store)
    requires o is Returned, arrived(a,b,x,code,c,d,o,t,to), return_k(code[d.3]),
        0 <= d.3 < code.len(), x.l.regs.len() <= d.0.len(), finish_block_return(Some((o,t))).is_some(),
    ensures return_completion(x.l,code,c,d,finish_block_return(Some((o,t))).unwrap()),
{
    let (vs,regs) = (o->Returned_0,o->Returned_1);
    let h = store_heap(Store {locals:regs,..t});
    let reply = drain_scope(0,regs,h,None).unwrap();
    let (first,top,n) = choose |p: Snapshot,top: Option<OpenTop>,n: nat|
        #![trigger open_run(x.l,p,code,None,n), return_at(x.l,d,code,top)]
        reaches(x.l,code,c,p) && open_run(x.l,p,code,None,n) == Some((d,top))
            && return_at(x.l,d,code,top) == Some((vs,h));
    close_selected_return(x.l,d,code,top,vs,regs,h,reply);
    let answer = finish_block_return(Some((o,t))).unwrap();
    assert(close_return_at(x.l,d,code,top) == Some(answer));
    return_completed(x.l,code,c,first,d,top,n,answer);
}

pub(crate) closed spec fn closing_returned(a: Gen,b: Gen,es: Seq<Expr>) -> bool {
    forall |x: Ctx,code: Seq<u32>,c: Snapshot,body: Block|
        #[trigger] starts(a.code.len() as int,b,x,code,c) && body@.len() == 1
        && body@[0] is Return && body@[0]->Return_0@ == es
        && (#[trigger] finish_block_return(block_run(body,a.scope,x,store(a,x,c)))).is_some() ==>
        exists |d: Snapshot| #[trigger] return_completion(x.l,code,c,d,
            finish_block_return(block_run(body,a.scope,x,store(a,x,c))).unwrap())
            && a.code.len() <= d.3 < b.code.len()
}

#[verifier::spinoff_prover]
#[verifier::rlimit(30)]
proof fn closing_executes(a: Gen,b: Gen,es: Seq<Expr>)
    requires grows(a,b), returned_values(a,b,es,true),
    ensures closing_returned(a,b,es),
{
    assert forall |x: Ctx,code: Seq<u32>,c: Snapshot,body: Block|
        #[trigger] starts(a.code.len() as int,b,x,code,c) && body@.len() == 1
        && body@[0] is Return && body@[0]->Return_0@ == es
        && (#[trigger] finish_block_return(block_run(body,a.scope,x,store(a,x,c)))).is_some() implies
        exists |d: Snapshot| #[trigger] return_completion(x.l,code,c,d,
            finish_block_return(block_run(body,a.scope,x,store(a,x,c))).unwrap())
            && a.code.len() <= d.3 < b.code.len() by {
        let s = store(a,x,c);
        let (vs,t) = singleton_return(body,a.scope,x,s,es);
        let run = Some((Outcome::Returned(vs,t.locals),t));
        let h = store_heap(t);
        let d = choose |d: Snapshot| #[trigger] return_trace(x.l,code,c,d,vs,h)
            && a.code.len() <= d.3 < b.code.len() && d.0.len() == c.0.len()
            && return_bank(x.l,code,d,h).take(a.top)==t.locals && return_k(code[d.3]);
        let o = run.unwrap().0;
        assert(clip(t,a.top).locals =~= t.locals);
        assert(arrived(a,b,x,code,c,d,o,t,0));
        complete_block_exit(a,b,x,code,c,d,0,o,t);
    }
}

#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
proof fn return_executes(a: Gen, b: Gen, es: Seq<Expr>, closing: bool)
    requires sane(a), returned(a, b, es, closing),
    ensures grows(a,b), returned_values(a,b,es,closing), closing ==> closing_returned(a,b,es),
        !closing && es.len()==1 && (es[0] is Call || es[0] is Method) ==> tail_block_result(a,b,es[0]),
{
    let start = a.code.len() as int;
    if es.len() == 1 && bare(es[0]) is Var && slot(bare(es[0])->Var_0@, a.scope).is_some() {
        let var = bare(es[0]);
        let r = slot(var->Var_0@, a.scope).unwrap() as int;
        let adj = choose |adj: int| #[trigger] appended_word(a, b, 70, r, 2, adj, true);
        slot_below(a, var->Var_0@);
        bare_value(es[0]);
        assert(es.drop_last() =~= Seq::empty() && es.last() == es[0]);
        assert forall |x: Ctx, code: Seq<u32>, c: Snapshot| #[trigger] starts(start, b, x, code, c)
            && argument_values(es, a.scope, x, store(b, x, c)).is_some() implies
            exists |d: Snapshot| #[trigger] return_trace(x.l, code, c, d,
                argument_values(es, a.scope, x, store(b, x, c)).unwrap().0,
                store_heap(argument_values(es, a.scope, x, store(b, x, c)).unwrap().1))
                && start <= d.3 < b.code.len() && d.0.len() == c.0.len()
                && return_bank(x.l,code,d,store_heap(argument_values(es,a.scope,x,store(b,x,c)).unwrap().1)).take(a.top)
                    ==argument_values(es,a.scope,x,store(b,x,c)).unwrap().1.locals
                && (closing ==> return_k(code[d.3])) by {
            let s = store(b, x, c);
            assert(eval(es[0], a.scope, x, s) == eval(var, a.scope, x, s));
            assert(place_of(var, a.scope, x, s) == Some((Ref::Slot(r), s)));
            let vs = seq![c.0[r]];
            assert(argument_values(es, a.scope, x, s) == Some((vs, s)));
            assert(code[c.3] == b.code[c.3] && b.code[c.3] == b.code.last());
            assert(c.0.subrange(r, r + 1) =~= vs);
            reflected_heap(b,x,c,s);
            assert(return_at(x.l, c, code, None) == Some((vs, store_heap(s))));
            stay(x.l, code, c);
            assert(open_run(x.l, c, code, None, 0) == Some((c, None)));
            assert(return_trace(x.l, code, c, c, vs, store_heap(s)));
            assert(start <= c.3 < b.code.len() && c.0.take(a.top) == s.locals);
            let out = argument_values(es, a.scope, x, store(b, x, c)).unwrap();
            assert(return_trace(x.l,code,c,c,out.0,store_heap(out.1)));
            assert(return_bank(x.l,code,c,store_heap(out.1)).take(a.top)==out.1.locals);
        }
    } else if !closing && es.len() == 1 && (es[0] is Call || es[0] is Method) {
        let expr = es[0];
        let (end, c1, c2) = choose |end: Gen, c1: int, c2: int|
            #![trigger calls_with(a, end, expr, a.top, 69, c1, true), appended_word(end, b, 70, a.top, 0, c2, true)]
            calls_with(a, end, expr, a.top, 69, c1, true) && appended_word(end, b, 70, a.top, 0, c2, true);
        let (m, argc) = choose |m: Gen, argc: int| #[trigger] operands(a, m, expr, a.top, argc) && grows(a, m)
            && appended_word(m, end, 69, a.top, argc, c1, true);
        grown(a, m, end);
        grown(m, end, b);
        grown(a, end, b);
        assert forall |x: Ctx,code: Seq<u32>,c: Snapshot|
            #[trigger] starts(start,b,x,code,c) && eval_all(expr,a.scope,x,store(a,x,c)).is_some() implies
            ({ let s = store(a,x,c);
                let (vs,t) = eval_all(expr,a.scope,x,s).unwrap();
                let args = window(expr,a.scope,x,s).unwrap().0;
                exists |d: Snapshot| #[trigger] tail_reply(x.l,code,c,d,args,vs,store_heap(t))
                    && start <= d.3 < b.code.len() && a_of(code[d.3]) == a.top
                    && return_bank(x.l,code,d,store_heap(t)).take(a.top)==t.locals
            }) by {
            let s = store(a,x,c);
            let (vs,t) = eval_all(expr,a.scope,x,s).unwrap();
            let (args,u) = window(expr,a.scope,x,s).unwrap();
            earlier(start,m,b,x,code,c);
            let (first,d,top,n) = prepare_input(a,m,expr,a.top,argc,x,code,c);
            assert(code[d.3] == b.code[d.3] && b.code[d.3] == end.code.last());
            assert(d.0[a.top] == args[0]);
            assert(d.0.take(a.top)==u.locals);
            reflected_heap(m,x,d,u);
            assert(call_args(x.l,d,code,top) == Some(args));
            let (_,h)=ask(Request::CallAll,args,store_heap(u)).unwrap();
            assert(t==reply_store(u,h));
            republish_reply(u,h);
            assert(return_at(x.l,d,code,top) == Some((vs,store_heap(t))));
            super::super::super::capture::refresh_prefix(d.0.take(x.l.regs.len() as int),h.open,a.top);
            assert(d.0.take(x.l.regs.len() as int).take(a.top) =~= u.locals);
            assert(return_bank(x.l,code,d,h).take(a.top)==t.locals);
            assert(tail_reply(x.l,code,c,d,args,vs,store_heap(t)));
        }
        assert(tail_returned(a,b,expr));
        tail_block(a,b,expr);
        assert forall |x: Ctx, code: Seq<u32>, c: Snapshot| #[trigger] starts(start, b, x, code, c)
            && argument_values(es, a.scope, x, store(b, x, c)).is_some() implies
            exists |d: Snapshot| #[trigger] return_trace(x.l, code, c, d,
                argument_values(es, a.scope, x, store(b, x, c)).unwrap().0,
                store_heap(argument_values(es, a.scope, x, store(b, x, c)).unwrap().1))
                && start <= d.3 < b.code.len() && d.0.len() == c.0.len()
                && return_bank(x.l,code,d,store_heap(argument_values(es,a.scope,x,store(b,x,c)).unwrap().1)).take(a.top)
                    ==argument_values(es,a.scope,x,store(b,x,c)).unwrap().1.locals
                && (closing ==> return_k(code[d.3])) by {
            let s = store(b, x, c);
            assert(es.drop_last() =~= Seq::empty() && es.last() == expr);
            let (vs,t)=argument_values(es,a.scope,x,s).unwrap();
            assert(store(b,x,c)==store(a,x,c)) by { reveal(store); reveal(grows); reveal(later); }
            assert(eval_all(expr,a.scope,x,store(a,x,c))==Some((vs,t)));
            let args=window(expr,a.scope,x,s).unwrap().0;
            let h=store_heap(t);
            let d=choose |d:Snapshot| #[trigger] tail_reply(x.l,code,c,d,args,vs,h)
                && start<=d.3<b.code.len() && a_of(code[d.3])==a.top && return_bank(x.l,code,d,h).take(a.top)==t.locals;
            tail_reply_returns(x.l,code,c,d,args,vs,h);
        }
    } else {
        let (m, argc, adj) = choose |m: Gen, n: int, adj: int|
            #![trigger valued_list(a, m, es, a.top, n), appended_word(m, b, 70, a.top, n, adj, true)]
            valued_list(a, m, es, a.top, n) && grows(a, m) && appended_word(m, b, 70, a.top, n, adj, true);
        grown(a, m, b);
        assert forall |x: Ctx, code: Seq<u32>, c: Snapshot| #[trigger] starts(start, b, x, code, c)
            && argument_values(es, a.scope, x, store(b, x, c)).is_some() implies
            exists |d: Snapshot| #[trigger] return_trace(x.l, code, c, d,
                argument_values(es, a.scope, x, store(b, x, c)).unwrap().0,
                store_heap(argument_values(es, a.scope, x, store(b, x, c)).unwrap().1))
                && start <= d.3 < b.code.len() && d.0.len() == c.0.len()
                && return_bank(x.l,code,d,store_heap(argument_values(es,a.scope,x,store(b,x,c)).unwrap().1)).take(a.top)
                    ==argument_values(es,a.scope,x,store(b,x,c)).unwrap().1.locals
                && (closing ==> return_k(code[d.3])) by {
            let s = store(b, x, c);
            let (vs, t) = argument_values(es, a.scope, x, s).unwrap();
            earlier(start, m, b, x, code, c);
            let (first, d, top, n) = if argc == 0 {
                let (first, d, n) = choose |p: Snapshot, d: Snapshot, n: nat|
                    #[trigger] open_lands(m, x, code, c, p, d, n, (vs, t), a.top);
                (first, d, Some(written_top(a.top,x.l.regs.len() as int,vs)), n)
            } else {
                assert(!tail_open(es));
                evals_len(es, a.scope, x, s);
                let d = choose |d: Snapshot| #[trigger] holds(x, code, c, d, vs, a.top, m.code.len() as int)
                    && reflects(m,x,d, t);
                assert(d.0.subrange(a.top, a.top + vs.len()) =~= vs);
                (d, d, None, 0nat)
            };
            assert(code[d.3] == b.code[d.3] && b.code[d.3] == b.code.last());
            assert(d.0.skip(x.l.regs.len() as int) =~= t.outside);
            assert(return_bank(x.l,code,d,store_heap(t)).take(a.top)==t.locals);
            reflected_heap(m,x,d,t);
            assert(return_at(x.l, d, code, top) == Some((vs, store_heap(t))));
            assert(open_run(x.l, first, code, None, n) == Some((d, top)));
            assert(return_trace(x.l, code, c, d, vs, store_heap(t)));
        }
    }
    if closing { closing_executes(a,b,es); }
}

// Execute CONCAT after evaluating its parts into the window. Primitive
// string suffixes use the immutable pool; requests use the post-list heap.
proof fn concat_computed(a: Gen, m: Gen, b: Gen, parts: Seq<Expr>, dest: int)
    requires
        grows(a, m), computed(a, m, parts, dest), 2 <= parts.len(),
        appended_word(m, b, 53, dest, parts.len() as int, 0, false), a.top <= dest,
    ensures yields(a.code.len() as int, b, |x: Ctx, s: Store| concatenate(parts, a.scope, x, s), dest, dest, false),
{
    let start = a.code.len() as int;
    let f = |x: Ctx, s: Store| concatenate(parts, a.scope, x, s);
    assert forall |x: Ctx, code: Seq<u32>, c: Snapshot| #[trigger] starts(start, b, x, code, c)
        && f(x, store(b, x, c)).is_some() implies
        exists |e: Snapshot| #[trigger] lands(b, x, code, c, f(x, store(b, x, c)).unwrap(), e, dest, dest, false) by {
        let s = store(b, x, c);
        let (vs, t) = evals(parts, a.scope, x, s).unwrap();
        evals_len(parts, a.scope, x, s);
        earlier(start, m, b, x, code, c);
        let d = choose |d: Snapshot| #[trigger] holds(x, code, c, d, vs, dest, m.code.len() as int)
            && reflects(m,x,d, t);
        carried_on(start, m, b, x, code, c, d, t, dest);
        assert(code[d.3] == b.code[d.3]);
        let w = code[d.3];
        assert(dest == a_of(w) && dest + vs.len() <= x.l.regs.len() <= d.0.len());
        let out = f(x, s).unwrap();
        let e=execute_concat(m,x,code,d,vs,t,out,dest);
        join(x.l,code,c,d,e);
        compose_frame(x,c,d,e,dest,dest,dest);
        assert(lands(b, x, code, c, f(x, s).unwrap(), e, dest, dest, false));
    }
}

pub(super) proof fn concat_expression(a: Gen, begin: Gen, b: Gen, e: Expr, dest: int)
    requires
        grows(a, begin), a.code == begin.code, grows(begin, b), e is Concat,
        yields(begin.code.len() as int, b, |x: Ctx, s: Store| concatenate(e->Concat_0@, begin.scope, x, s), dest, dest, false),
    ensures grows(a, b), emits(a, b, e, dest, dest, false),
{
    grown(a, begin, b);
    let f = |x: Ctx, s: Store| concatenate(e->Concat_0@, a.scope, x, s);
    assert(refines(meaning(e, a.scope), f));
    weaken(a.code.len() as int, b, f, meaning(e, a.scope), dest, dest, false);
}

// A CALL with fixed arguments, run. The callee is the premise calls::valid on
// the machine state at the word: a Lua function of the fixed-call model
// whose body terminates. Its results are then placed as calls::writes says,
// and the log is unchanged.
proof fn call_executes(a: Gen, b: Gen, expr: Expr, base: int, count: int, x: Ctx, code: Seq<u32>, c: Snapshot)
    requires
        calls_with(a, b, expr, base, 68, count, false), expr is Call, !tail_open(expr->Call_1@),
        starts(a.code.len() as int, b, x, code, c),
        evals(seq![*expr->Call_0] + expr->Call_1@, a.scope, x, store(b, x, c)).is_some(),
    ensures
        exists|d: Snapshot| {
            &&& #[trigger] holds(x, code, c, d,
                    evals(seq![*expr->Call_0] + expr->Call_1@, a.scope, x, store(b, x, c)).unwrap().0,
                    base, b.code.len() - 1)
            &&& reflects(b,x,d, evals(seq![*expr->Call_0] + expr->Call_1@, a.scope, x, store(b, x, c)).unwrap().1)
            &&& quiet_list(seq![*expr->Call_0] + expr->Call_1@, a.scope, x) ==> heap(x.l, d) == heap(x.l, c)
            &&& asks(x.l,d,code) ==> reaches(x.l,code,c,answered(x.l,d,code))
            &&& !asks(x.l,d,code) && super::super::calls::valid(&x.l, d.0, code[d.3]) ==> reaches(x.l, code, c,
                    (super::super::calls::writes(&x.l, d.0, code[d.3]), d.1, d.2, b.code.len() as int))
        },
{
    let es = seq![*expr->Call_0] + expr->Call_1@;
    let (m, argc) = choose|m: Gen, argc: int| #[trigger] operands(a, m, expr, base, argc) && grows(a, m)
        && appended_word(m, b, 68, base, argc, count, false);
    assert(computed(a, m, es, base));
    earlier(a.code.len() as int, m, b, x, code, c);
    let s = store(m, x, c);
    let (vs, t) = evals(es, a.scope, x, s).unwrap();
    let d = choose|d: Snapshot| #[trigger] holds(x, code, c, d, vs, base, m.code.len() as int)
        && reflects(m,x,d, t);
    assert(reflects(b,x,d, t));
    if quiet_list(es, a.scope, x) {
        evals_pure(es, a.scope, x, s);
        reflected_heap(m,x,c,s);
        reflected_heap(m,x,d,t);
        assert(heap(x.l, d) == heap(x.l, c));
    }
    assert(code[d.3] == b.code[d.3]);
    if asks(x.l,d,code) {
        let f=answered(x.l,d,code);
        assert(world_trace(x.l,d,code,1)==Some(f)) by { reveal_with_fuel(world_trace,2); }
        join(x.l,code,c,d,f);
    } else if super::super::calls::valid(&x.l, d.0, code[d.3]) {
        let w = code[d.3];
        assert(tag(w) == 68);
        assert(!super::super::numeric::supported(w)) by { reveal(super::super::numeric::supported); }
        once(x.l, code, d);
        join(x.l, code, c, d, (super::super::calls::writes(&x.l, d.0, w), d.1, d.2, d.3 + 1));
    }
}

proof fn rebased(a: Gen, e: Gen, m: Gen, es: Seq<Expr>, base: int)
    requires computed(e, m, es, base), e.code == a.code, e.scope == a.scope,
    ensures computed(a, m, es, base),
{
    assert forall |x: Ctx, code: Seq<u32>, c: Snapshot| #[trigger] starts(a.code.len() as int, m, x, code, c)
        && evals(es, a.scope, x, store(m, x, c)).is_some() implies
        exists |d: Snapshot| #[trigger] holds(x, code, c, d, evals(es, a.scope, x, store(m, x, c)).unwrap().0, base, m.code.len() as int) by {
        assert(starts(e.code.len() as int, m, x, code, c));
    }
}

// Widening the frame before the window does not change what was lowered.
proof fn reframed(a: Gen, e: Gen, m: Gen, expr: Expr, es: Seq<Expr>, base: int, n: int)
    requires extended(a, e), a.top == e.top, e.scope == a.scope,
    ensures
        valued_list(e, m, es, base, n) && grows(e, m) ==> valued_list(a, m, es, base, n) && grows(a, m),
        operands(e, m, expr, base, n) && grows(e, m) ==> operands(a, m, expr, base, n) && grows(a, m),
{
    if grows(e, m) {
        grown(a, e, m);
        if valued_list(e, m, es, base, n) {
            if tail_open(es) {
                let k = choose|k: Gen| #[trigger] prefixed(e, k, m, es.drop_last(), base);
                rebased(a, e, k, es.drop_last(), base);
                grown(a, e, k);
                assert(prefixed(a, k, m, es.drop_last(), base));
            } else {
                rebased(a, e, m, es, base);
            }
        }
        if operands(e, m, expr, base, n) {
            match expr {
                Expr::Call(func, args, _) => if tail_open(args@) {
                    let k = choose|k: Gen| #[trigger] prefixed(e, k, m, seq![*func] + args@.drop_last(), base);
                    rebased(a, e, k, seq![*func] + args@.drop_last(), base);
                    grown(a, e, k);
                    assert(prefixed(a, k, m, seq![*func] + args@.drop_last(), base));
                } else {
                    rebased(a, e, m, seq![*func] + args@, base);
                },
                Expr::Method(obj, key, args, _) => if !tail_open(args@) {
                    let k = choose|k: Gen| grows(e, k) && #[trigger] computed(k, m, args@, base + 2);
                    grown(a, e, k);
                    reselected(a, e, m, *obj, key@, args@, base);
                },
                _ => {},
            }
        }
    }
}

proof fn evals_split(es1: Seq<Expr>, es2: Seq<Expr>, g: Scope, x: Ctx, s: Store)
    requires evals(es1 + es2, g, x, s).is_some(),
    ensures
        evals(es1, g, x, s).is_some(), evals(es2, g, x, evals(es1, g, x, s).unwrap().1).is_some(),
        evals(es1 + es2, g, x, s).unwrap() == ({
            let (v1, t) = evals(es1, g, x, s).unwrap();
            let (v2, u) = evals(es2, g, x, t).unwrap();
            (v1 + v2, u)
        }),
    decreases es2.len(),
{
    if es2.len() == 0 {
        assert(es1 + es2 =~= es1);
        let (v1, t) = evals(es1, g, x, s).unwrap();
        assert(evals(es2, g, x, t) == Some((Seq::<Value>::empty(), t)));
        assert(v1 + Seq::<Value>::empty() =~= v1);
    } else {
        let all = es1 + es2;
        assert(all.drop_last() =~= es1 + es2.drop_last());
        assert(all.last() == es2.last());
        assert(evals(all.drop_last(), g, x, s).is_some());
        evals_split(es1, es2.drop_last(), g, x, s);
        let (v1, t) = evals(es1, g, x, s).unwrap();
        let (v2, u) = evals(es2.drop_last(), g, x, t).unwrap();
        let (v, w) = eval(es2.last(), g, x, u).unwrap();
        assert((v1 + v2).push(v) =~= v1 + v2.push(v));
    }
}

// Two lists lowered one after the other are their concatenation.
proof fn appended(a: Gen, m: Gen, b: Gen, es1: Seq<Expr>, es2: Seq<Expr>, base: int)
    requires
        grows(a, m), grows(m, b), a.top <= base, 0 <= base,
        computed(a, m, es1, base), computed(m, b, es2, base + es1.len()),
    ensures computed(a, b, es1 + es2, base), grows(a, b),
{
    grown(a, m, b);
    let start = a.code.len() as int;
    let list = es1 + es2;
    assert forall |x: Ctx, code: Seq<u32>, c: Snapshot| #[trigger] starts(start, b, x, code, c)
        && evals(list, a.scope, x, store(b, x, c)).is_some() implies
        exists |d: Snapshot| #[trigger] holds(x, code, c, d, evals(list, a.scope, x, store(b, x, c)).unwrap().0, base, b.code.len() as int)
        && reflects(b,x,d, evals(list, a.scope, x, store(b, x, c)).unwrap().1) by {
        let s = store(b, x, c);
        evals_split(es1, es2, a.scope, x, s);
        evals_len(es1, a.scope, x, s);
        earlier(start, m, b, x, code, c);
        let (v1, t) = evals(es1, a.scope, x, s).unwrap();
        evals_len(es2, a.scope, x, t);
        let (v2, u) = evals(es2, a.scope, x, t).unwrap();
        let d = choose |d: Snapshot| #[trigger] holds(x, code, c, d, v1, base, m.code.len() as int) && reflects(m,x,d, t);
        carried_on(start, m, b, x, code, c, d, t, base);
        let e = choose |e: Snapshot| #[trigger] holds(x, code, d, e, v2, base + es1.len(), b.code.len() as int)
            && reflects(b,x,e, u);
        moved_twice(x, code, c, d, e, m.code.len() as int, b.code.len() as int, base, base + es1.len());
        let all = v1 + v2;
        assert forall |i: int| 0 <= i < all.len() implies e.0[base + i] == #[trigger] all[i] by {
            if i < v1.len() {
                assert(d.0[base + i] == v1[i]);
                assert(e.0[base + i] == d.0[base + i]);
            } else {
                assert(e.0[base + es1.len() + (i - v1.len())] == v2[i - v1.len()]);
            }
        }
        assert(holds(x, code, c, e, all, base, b.code.len() as int));
        assert(evals(list, a.scope, x, s) == Some((all, u)));
        assert(reflects(b,x,e, u));
        assert(holds(x, code, c, e, evals(list, a.scope, x, store(b, x, c)).unwrap().0, base, b.code.len() as int));
        assert(reflects(b,x,e, evals(list, a.scope, x, store(b, x, c)).unwrap().1));
    }
}

// Blocks, Do and If.

// The scope after a statement and the store it leaves, when it runs to its
// end.
// Abrupt exits carry the live source frame through intermediate scopes.
pub(crate) enum Outcome { Normal, Broke(Seq<Value>), LoopDone(Seq<Value>), Goto(Seq<char>, Store), Returned(Seq<Value>,Seq<Value>), Raised(Value) }

// An abrupt exit is propagated until a construct handles it.
pub(crate) type Run = Option<(Outcome, Store)>;
pub(crate) type Blocks = spec_fn(Ctx, Store) -> Run;
pub(crate) type Step = Option<(Scope, Outcome, Store)>;
pub(crate) type Steps = spec_fn(Ctx, Store) -> Step;

// The statements without a theorem. Their lowering is assumed to perform
// this, about which nothing is known.

// The linear statement judgment is enough when there is no local label.
pub(crate) closed spec fn declares_label(ss: Seq<Stmt>) -> bool {
    exists|i: int| 0 <= i < ss.len() && #[trigger] ss[i] is Label
}

pub(crate) proof fn label_declared_view(ss: Seq<Stmt>)
    ensures declares_label(ss) == (exists |i:int| 0<=i<ss.len() && #[trigger] ss[i] is Label),
{}

pub(crate) open spec fn declares_closer(ss: Seq<Stmt>, end: int) -> bool {
    exists|i: int| 0 <= i < end && #[trigger] ss[i] is CloseLocal
}

// The selected branch (or fallback) and the store after its tests.
pub(crate) closed spec fn first_true(bs: Seq<(Expr, Block)>, g: Scope, x: Ctx, s: Store) -> Option<(int, Store)>
    decreases bs.len(),
{
    if bs.len() == 0 { Some((0, s)) } else {
        match meaning(bs[0].0, g)(x, s) {
            None => None,
            Some(out) => if live(out.0) { Some((0, out.1)) } else {
                match first_true(bs.skip(1), g, x, out.1) { Some((i, t)) => Some((i + 1, t)), None => None }
            },
        }
    }
}

pub(crate) closed spec fn kept(g: Scope, r: Run) -> Step {
    match r { Some((o, t)) => Some((g, o, t)), None => None }
}

pub(crate) closed spec fn normal(r: Option<Store>) -> Run {
    match r { Some(t) => Some((Outcome::Normal, t)), None => None }
}

// The store with its first n locals.
pub(crate) closed spec fn clip(s: Store, n: int) -> Store {
    if n <= s.locals.len() { Store { locals: s.locals.take(n), ..s } } else { s }
}

// Each new name takes the next register.
pub(crate) closed spec fn bound(g: Scope, names: Seq<String>, base: int) -> Scope {
    Scope { locals: g.locals + Seq::new(names.len(), |i: int| (names[i], (base + i) as usize)), ..g }
}

pub(crate) closed spec fn whirl(test: Expr, g: Scope, round: spec_fn(Store) -> Run, n: nat,
                                x: Ctx, s: Store) -> Run
    decreases n,
{
    if n == 0 { None } else {
        match meaning(test, g)(x, s) {
            None => None,
            Some(out) => if !live(out.0) { Some((Outcome::Normal, out.1)) } else {
                match round(out.1) {
                    Some((o, t)) => if o is Normal { whirl(test, g, round, (n - 1) as nat, x, t) }
                        else { Some((o, t)) },
                    None => None,
                }
            },
        }
    }
}

pub(crate) closed spec fn settle(test: Expr, g: Scope, round: spec_fn(Store) -> Run, x: Ctx, s: Store) -> Run {
    if exists|n: nat| #[trigger] whirl(test, g, round, n, x, s).is_some() {
        while_leave(s,whirl(test,g,round,choose|n: nat| #[trigger] whirl(test,g,round,n,x,s).is_some(),x,s))
    } else { None }
}

closed spec fn rounds_in(body: Block, g: Scope, x: Ctx, resolve: bool) -> spec_fn(Store) -> Run
    decreases body, 3int, 0nat,
{
    |t: Store| run_block(body,g,x,t,resolve)
}

pub(crate) closed spec fn rounds(body: Block, g: Scope, x: Ctx) -> spec_fn(Store) -> Run {
    rounds_in(body,g,x,false)
}

// The values a call with fixed arguments puts in its window: the callee and
// the arguments, or the method, the receiver and the arguments.
pub(crate) closed spec fn window(e: Expr, g: Scope, x: Ctx, s: Store) -> Option<(Seq<Value>, Store)> {
    call_window(e, g, x, s)
}

// A call statement requests no results after evaluating its arguments.
pub(crate) closed spec fn called(e: Expr, g: Scope, x: Ctx, s: Store) -> Option<Store> {
    match window(e, g, x, s) {
        Some((vs, t)) => match fixed_reply(x,vs,t,0) {
            Some((_,h)) => Some(reply_store(t,h)),
            None => None,
        },
        None => None,
    }
}

closed spec fn step_direct(st:Stmt,g:Scope,x:Ctx,s:Store,resolve:bool) -> Step
    decreases st, 0int, 0nat,
{
    let result = match st {
        Stmt::Call(expr) => kept(g, normal(called(expr, g, x, s))),
        Stmt::Local(names, values) => match given(values@, names@.len() as int, g, x, s) {
            Some((vs, t)) => Some((bound(g, names@, s.locals.len() as int), Outcome::Normal,
                Store { locals: t.locals + padded(vs, names@.len() as int), ..t })),
            None => None,
        },
        Stmt::Assign(targets, values) => kept(g, normal(assignment(targets@, values@, g)(x, s))),
        Stmt::Global(names, values) => super::global_declaration::globals(names@, values@, g, x, s),
        Stmt::LocalFunction(name,rhs) => local_functions::local_definition(name,rhs,g,x,s),
        Stmt::CloseLocal(names, values, i) => close_init(names@,values@,g,i)(x,s),
        Stmt::Do(body) => kept(g, run_block(body,g,x,s,resolve)),
        Stmt::If(branches, fallback) => match first_true(branches@, g, x, s) {
            Some((i, t)) => if 0 <= i < branches@.len() { kept(g, run_block(branches@[i].1,g,x,t,resolve)) }
                else { kept(g, run_block(fallback,g,x,t,resolve)) },
            None => None,
        },
        Stmt::While(test, body) => kept(g, settle(test,g,rounds_in(body,g,x,resolve),x,s)),
        Stmt::Repeat(body, test) => kept(g, lasted_in(passes_in(body,test,g,x,resolve),s,resolve)),
        Stmt::For(name, first, last, step, body) => kept(g,
            for_exit_in(s,counted_run(name,first,last,*step,counted_body_in(body,resolve),g,x,s),resolve)),
        Stmt::ForIn(names, vals, body) => kept(g, generic_done_in(names@,vals@,iterator_body_in(body,resolve),g,x,s,resolve)),
        Stmt::Break => Some((g, Outcome::Broke(s.locals), s)),
        Stmt::Label(_) => Some((g, Outcome::Normal, s)),
        Stmt::Goto(name) => Some((g, Outcome::Goto(name@,s), s)),
        Stmt::Return(es) => match argument_values(es@, g, x, s) {
            Some((vs,t)) => Some((g,Outcome::Returned(vs,t.locals),t)), None => None,
        },
    };
    checked_step(st,s,result)
}

// Only a declaration in this block can leave a new registration on
// a normal edge. Nested scopes consume their own registrations.
closed spec fn checked_step(st:Stmt,s:Store,result:Step) -> Step {
    match result {
        Some((_, o, t)) if st is CloseLocal || !(o is Normal) || no_live_exit(s, t) => result,
        _ => None,
    }
}

pub(super) closed spec fn step_in(st:Stmt,g:Scope,x:Ctx,s:Store,resolve:bool) -> Step
    decreases st,1int,0nat,
{
    // Reuse a completed linear step. That path never enters a block
    // with labels; the current block's walker still resolves its Goto.
    if resolve && step_direct(st,g,x,s,false).is_some() { step_direct(st,g,x,s,false) }
    else { step_direct(st,g,x,s,resolve) }
}

// This emitter certificate only covers execution before label patching.
pub(crate) closed spec fn stmt_step(st:Stmt,g:Scope,x:Ctx,s:Store) -> Step
    decreases st,2int,0nat,
{
    step_in(st,g,x,s,false)
}

proof fn step_mode_view(st:Stmt,g:Scope,x:Ctx,s:Store)
    ensures stmt_step(st,g,x,s)==step_direct(st,g,x,s,false),
        step_in(st,g,x,s,true)==if step_direct(st,g,x,s,false).is_some() {
            step_direct(st,g,x,s,false)
        } else {step_direct(st,g,x,s,true)},
{
    reveal_with_fuel(step_in,2);
    reveal_with_fuel(stmt_step,2);
}

pub(crate) closed spec fn stmt_run(ss: Seq<Stmt>, g: Scope, x: Ctx, s: Store) -> Step
    decreases ss, 0int, 0nat,
{
    if ss.len() == 0 { Some((g, Outcome::Normal, s)) } else {
        match stmt_run(ss.drop_last(), g, x, s) {
            Some((h, o, t)) => if o is Normal { stmt_step(ss.last(), h, x, t) } else { Some((h, o, t)) },
            None => None,
        }
    }
}

pub(super) proof fn label_fallthrough(label: Stmt, tail: Seq<Stmt>, g: Scope, x: Ctx, s: Store)
    requires label is Label,
    ensures stmt_run(seq![label] + tail, g, x, s) == stmt_run(tail, g, x, s),
    decreases tail.len(),
{
    let all = seq![label] + tail;
    assert(all.len() == tail.len()+1);
    reveal_with_fuel(stmt_run, 2);
    assert(no_live_exit(s,s)) by { reveal(no_live_exit); }
    if tail.len() == 0 {
        assert(all.last() == label && all.drop_last() =~= Seq::<Stmt>::empty());
        assert(stmt_step(label, g, x, s) == Some((g, Outcome::Normal, s)));
    } else {
        assert(all.last() == tail.last());
        assert(all.drop_last() =~= seq![label] + tail.drop_last());
        label_fallthrough(label, tail.drop_last(), g, x, s);
    }
}

proof fn body_keeps_registrations(ss: Seq<Stmt>, g: Scope, x: Ctx, s: Store, h: Scope, t: Store)
    requires !declares_closer(ss, ss.len() as int), stmt_run(ss,g,x,s) == Some((h,Outcome::Normal,t)),
    ensures no_live_exit(s,t),
    decreases ss.len(),
{
    reveal(no_live_exit);
    reveal_with_fuel(stmt_run, 1);
    if ss.len() != 0 {
        let prev = stmt_run(ss.drop_last(),g,x,s).unwrap();
        assert(stmt_run(ss.drop_last(),g,x,s).is_some() && prev.1 is Normal);
        assert(stmt_step(ss.last(),prev.0,x,prev.2) == Some((h,Outcome::Normal,t)));
        assert(!(ss[ss.len()-1] is CloseLocal) && ss.last() == ss[ss.len()-1]);
        assert(!declares_closer(ss.drop_last(),ss.len()-1)) by {
            assert forall |i: int| 0 <= i < ss.len()-1 implies !(#[trigger] ss.drop_last()[i] is CloseLocal) by {
                assert(ss.drop_last()[i] == ss[i]);
            }
        }
        body_keeps_registrations(ss.drop_last(),g,x,s,prev.0,prev.2);
        assert(no_live_exit(prev.2,t));
    } else { assert(t == s); }
}

// The linear statement-list certificate used before label patching. The
// ordinary block semantics below also accepts blocks with local edges.
pub(crate) closed spec fn body_meaning(b: Block, g: Scope) -> Blocks {
    |x: Ctx, s: Store| if declares_label(b@) { None } else {
        match stmt_run(b@, g, x, s) {
            Some((_, o, t)) => Some((o, t)),
            None => None,
        }
    }
}

// A normal exit closes the live suffix before dropping its local slots.
pub(super) closed spec fn leave_store(level: usize, t: Store) -> Run {
    match drain_scope(level, t.locals, store_heap(t), None) {
        Some((error,h)) => Some((if error.is_none() {Outcome::Normal} else {Outcome::Raised(error.unwrap())},
            clip(reply_store(t,h),level as int))),
        None => None,
    }
}

#[verifier::spinoff_prover]
pub(super) proof fn leave_store_quiet_cut(t:Store,n:int)
    requires 0<=n<=t.locals.len()<=usize::MAX, !close_pending(t.log,n),
        super::super::super::capture::open_below(t.log,n),
    ensures leave_store(n as usize,t)==Some((Outcome::Normal,clip(t,n))),
        drain_scope(n as usize,t.locals,store_heap(t),None)==Some((None,store_heap(t))),
{
    use super::super::super::capture;
    let h=store_heap(t);
    let slots=capture::open_slots(t.log);
    assert(slots.filter(|i:int| 0<=i<n) =~= slots);
    assert(detached_heap(n as usize,h)==h);
    assert(drain_scope(n as usize,t.locals,h,None)==Some((None,h))) by { reveal(drain_scope); }
    capture::published(slots,t.locals);
    capture::refresh_length(t.locals,h.open);
    assert(reply_store(t,h).locals =~= t.locals) by {
        assert forall |i:int| 0<=i<t.locals.len() implies #[trigger] reply_store(t,h).locals[i]==t.locals[i] by {
            reply_local(t,h,i);
        }
    };
}

proof fn leave_store_idle(t:Store)
    requires t.locals.len()<=usize::MAX, !close_pending(t.log,t.locals.len() as int),
        super::super::super::capture::open_below(t.log,t.locals.len() as int),
    ensures leave_store(t.locals.len() as usize,t)==Some((Outcome::Normal,t)),
{
    let n=t.locals.len() as int;
    leave_store_quiet_cut(t,n);
    assert(clip(t,n).locals =~= t.locals);
}

pub(super) proof fn leave_store_heap(level:usize,t:Store,reply:(Option<Value>,Heap))
    requires level<=t.locals.len(), drain_scope(level,t.locals,store_heap(t),None)==Some(reply),
    ensures leave_store(level,t).is_some(), store_heap(leave_store(level,t).unwrap().1)==reply.1,
        leave_store(level,t).unwrap().0==if reply.0.is_none() {Outcome::Normal} else {Outcome::Raised(reply.0.unwrap())},
{
    use super::super::super::capture;
    let h=store_heap(t);
    capture::published(capture::open_slots(t.log),t.locals);
    assert(t.locals.take(t.locals.len() as int) =~= t.locals);
    drain_prefix(level,t.locals,t.locals,h,None,reply);
    let slots=capture::open_slots(reply.1.log);
    capture::publish_refreshed(slots,t.locals,reply.1.open);
    capture::refresh_length(t.locals,reply.1.open);
    capture::publish_prefix(slots,reply_store(t,reply.1).locals,level as int);
}

// Only labels directly declared by this block are visible to its jump
// resolver. A jump propagates outward until one of these searches succeeds.
pub(crate) closed spec fn label_index(ss:Seq<Stmt>,name:Seq<char>) -> Option<int>
    decreases ss.len(),
{
    if ss.len()==0 { None }
    else if ss.last() is Label && ss.last()->Label_0@==name { Some(ss.len()-1) }
    else { label_index(ss.drop_last(),name) }
}

pub(super) proof fn label_index_view(ss:Seq<Stmt>,name:Seq<char>)
    ensures match label_index(ss,name) {
        None => forall |i:int| 0<=i<ss.len() && #[trigger] ss[i] is Label ==> ss[i]->Label_0@!=name,
        Some(i) => 0<=i<ss.len() && ss[i] is Label && ss[i]->Label_0@==name,
    },
    decreases ss.len(),
{
    reveal(label_index);
    if ss.len()!=0 {
        let last=ss.len()-1;
        assert(ss.last()==ss[last]);
        if !(ss[last] is Label && ss[last]->Label_0@==name) {
            let pre=ss.drop_last();
            assert(label_index(ss,name)==label_index(pre,name));
            label_index_view(pre,name);
            if let Some(i)=label_index(pre,name) {
                assert(pre[i]==ss[i]);
            } else {
                assert forall |i:int| 0<=i<ss.len() && #[trigger] ss[i] is Label implies ss[i]->Label_0@!=name by {
                    if i<last { assert(pre[i]==ss[i]); }
                }
            }
        }
    }
}

pub(crate) closed spec fn lexical_prefix(ss:Seq<Stmt>,i:nat,g:Scope,base:int) -> Scope
    decreases i,
{
    if i==0 { g } else {
        let h=lexical_prefix(ss,(i-1) as nat,g,base);
        let slot=base+goto_lowering::declared_slots(ss,(i-1) as nat);
        match ss[i-1] {
            Stmt::Local(names,_) | Stmt::CloseLocal(names,_,_) => bound(h,names@,slot),
            Stmt::LocalFunction(name,_) => bound(h,seq![name],slot),
            _ => h,
        }
    }
}

pub(crate) open spec fn lexical_at(ss:Seq<Stmt>,i:nat,a:Gen,b:Gen) -> bool {
    b.scope==lexical_prefix(ss,i,a.scope,a.top) && b.top==a.top+goto_lowering::declared_slots(ss,i)
}

pub(crate) open spec fn lexical_step(st:Stmt,a:Gen,b:Gen) -> bool {
    match st {
        Stmt::Local(names,_) | Stmt::CloseLocal(names,_,_) =>
            b.scope==bound(a.scope,names@,a.top) && b.top==a.top+names.len(),
        Stmt::LocalFunction(name,_) => b.scope==bound(a.scope,seq![name],a.top) && b.top==a.top+1,
        _ => b.scope==a.scope && b.top==a.top,
    }
}

pub(super) proof fn lexical_start(ss:Seq<Stmt>,a:Gen)
    ensures lexical_at(ss,0,a,a),
{ reveal(lexical_prefix); goto_lowering::no_declared_slots(ss); }

pub(super) proof fn lexical_append(ss:Seq<Stmt>,i:nat,a:Gen,b:Gen,c:Gen)
    requires i<ss.len(), lexical_at(ss,i,a,b), lexical_step(ss[i as int],b,c),
    ensures lexical_at(ss,i+1,a,c),
{ reveal_with_fuel(lexical_prefix,1); goto_lowering::next_declared_slots(ss,i); }

// A trailing label is outside the local scope being left, except in a
// repeat body: its test still runs in the body's scope.
pub(super) open spec fn label_frontier(ss:Seq<Stmt>,i:int,repeat:bool) -> nat {
    if !repeat && (forall |j:int| i<j<ss.len() ==> #[trigger] ss[j] is Label) { 0 }
    else { i as nat }
}

pub(super) closed spec fn leave_jump(level:int,s:Store) -> Run {
    if !(0<=level<=s.locals.len() && level<=usize::MAX) { None }
    else if level==s.locals.len() { Some((Outcome::Normal,s)) }
    else { leave_store(level as usize,s) }
}

pub(super) proof fn leave_jump_view(level:usize,s:Store)
    ensures level<s.locals.len() ==> leave_jump(level as int,s)==leave_store(level,s),
        leave_jump(level as int,s)==if level>s.locals.len() { None }
        else if level==s.locals.len() { Some((Outcome::Normal,s)) }
        else { match drain_scope(level,s.locals,store_heap(s),None) {
            Some((error,h)) => Some((if error.is_none() {Outcome::Normal} else {Outcome::Raised(error.unwrap())},
                clip(reply_store(s,h),level as int))),
            None => None,
        } },
{
}

#[verifier::spinoff_prover]
pub(super) proof fn jump_keeps_owners(level:usize,s:Store,owners:Seq<bool>,out:(Outcome,Store))
    requires owners.len()==s.locals.len(), super::super::super::capture::cells_owned(s.log,owners),
        leave_jump(level as int,s)==Some(out),
    ensures super::super::super::capture::cells_owned(out.1.log,owners.take(level as int)),
{
    use super::super::super::capture;
    leave_jump_view(level,s);
    if level<s.locals.len() {
        let h=store_heap(s);
        let reply=drain_scope(level,s.locals,h,None).unwrap();
        assert(s.locals.take(s.locals.len() as int) =~= s.locals);
        drain_prefix(level,s.locals,s.locals,h,None,reply);
        capture::owners_project(s.log,out.1.log,owners,level as int);
    } else {
        assert(owners.take(level as int) =~= owners);
    }
}

#[verifier::opaque]
pub(crate) closed spec fn label_walk(b:Block,entry:Scope,base:int,repeat:bool,pc:int,g:Scope,x:Ctx,s:Store,fuel:nat) -> Step
    decreases b,0int,fuel,
{
    if pc==b.len() { Some((g,Outcome::Normal,s)) }
    else if !(0<=pc<b.len()) || fuel==0 { None }
    else {
        match step_in(b@[pc],g,x,s,true) {
            Some((h,Outcome::Normal,t)) => label_walk(b,entry,base,repeat,pc+1,h,x,t,(fuel-1) as nat),
            Some((h,Outcome::Goto(name,live),t)) => match label_index(b@,name) {
                Some(i) => {
                    let frontier=label_frontier(b@,i,repeat);
                    let level=base+goto_lowering::declared_slots(b@,frontier);
                    let resume=lexical_prefix(b@,frontier,entry,base);
                    match leave_jump(level,live) {
                        Some((Outcome::Normal,u)) => label_walk(b,entry,base,repeat,i+1,resume,x,u,(fuel-1) as nat),
                        Some((o,u)) => Some((resume,o,u)),
                        None => None,
                    }
                },
                None => Some((h,Outcome::Goto(name,live),t)),
            },
            other => other,
        }
    }
}

pub(super) proof fn walk_jump(b:Block,entry:Scope,base:int,repeat:bool,pc:int,g:Scope,x:Ctx,s:Store,fuel:nat,
    h:Scope,name:Seq<char>,live:Store,t:Store,i:int)
    requires 0<=pc<b.len(), fuel>0, step_in(b@[pc],g,x,s,true)==Some((h,Outcome::Goto(name,live),t)),
        label_index(b@,name)==Some(i),
    ensures ({
        let k=label_frontier(b@,i,repeat);
        let resume=lexical_prefix(b@,k,entry,base);
        label_walk(b,entry,base,repeat,pc,g,x,s,fuel)==match leave_jump(base+goto_lowering::declared_slots(b@,k),live) {
            Some((Outcome::Normal,t)) => label_walk(b,entry,base,repeat,i+1,resume,x,t,(fuel-1) as nat),
            Some((o,t)) => Some((resume,o,t)),
            None => None,
        }
    }),
{
    reveal(label_walk);
}

pub(super) proof fn direct_goto(st:Stmt,g:Scope,x:Ctx,s:Store)
    requires st is Goto,
    ensures step_in(st,g,x,s,true)==Some((g,Outcome::Goto(st->Goto_0@,s),s)),
        stmt_step(st,g,x,s)==Some((g,Outcome::Goto(st->Goto_0@,s),s)),
{
    reveal_with_fuel(step_in,2);
}

pub(super) proof fn source_goto(b:Block,entry:Scope,base:int,repeat:bool,pc:int,g:Scope,x:Ctx,s:Store,fuel:nat,name:Seq<char>,i:int)
    requires 0<=pc<b.len(), fuel>0, b@[pc] is Goto, b@[pc]->Goto_0@==name, label_index(b@,name)==Some(i),
    ensures ({
        let k=label_frontier(b@,i,repeat);
        let resume=lexical_prefix(b@,k,entry,base);
        label_walk(b,entry,base,repeat,pc,g,x,s,fuel)==match leave_jump(base+goto_lowering::declared_slots(b@,k),s) {
            Some((Outcome::Normal,t)) => label_walk(b,entry,base,repeat,i+1,resume,x,t,(fuel-1) as nat),
            Some((o,t)) => Some((resume,o,t)),
            None => None,
        }
    }),
{
    direct_goto(b@[pc],g,x,s);
    walk_jump(b,entry,base,repeat,pc,g,x,s,fuel,g,name,s,s,i);
}

proof fn label_step(st:Stmt,g:Scope,x:Ctx,s:Store)
    requires st is Label,
    ensures step_in(st,g,x,s,true)==Some((g,Outcome::Normal,s)),
{
    assert(no_live_exit(s,s)) by { reveal(no_live_exit); }
    reveal_with_fuel(step_in,2);
}

pub(super) proof fn source_label(b:Block,entry:Scope,base:int,repeat:bool,pc:int,g:Scope,x:Ctx,s:Store,fuel:nat)
    requires 0<=pc<b.len(), fuel>0, b@[pc] is Label,
    ensures label_walk(b,entry,base,repeat,pc,g,x,s,fuel)==
        label_walk(b,entry,base,repeat,pc+1,g,x,s,(fuel-1) as nat),
{
    label_step(b@[pc],g,x,s);
    walk_next(b,entry,base,repeat,pc,g,x,s,fuel,g,s);
}

// The choice of a sufficient fuel does not affect a completed run.
#[verifier::spinoff_prover]
proof fn walk_agrees(b:Block,entry:Scope,base:int,repeat:bool,pc:int,g:Scope,x:Ctx,s:Store,n:nat,m:nat)
    requires label_walk(b,entry,base,repeat,pc,g,x,s,n).is_some(),
        label_walk(b,entry,base,repeat,pc,g,x,s,m).is_some(),
    ensures label_walk(b,entry,base,repeat,pc,g,x,s,n)==label_walk(b,entry,base,repeat,pc,g,x,s,m),
    decreases n,
{
    reveal(label_walk);
    if pc!=b.len() {
        match step_in(b@[pc],g,x,s,true) {
            Some((h,Outcome::Normal,t)) => walk_agrees(b,entry,base,repeat,pc+1,h,x,t,(n-1) as nat,(m-1) as nat),
            Some((_,Outcome::Goto(name,live),_)) => {
                if let Some(i)=label_index(b@,name) {
                    let k=label_frontier(b@,i,repeat);
                    let level=base+goto_lowering::declared_slots(b@,k);
                    if let Some((Outcome::Normal,u))=leave_jump(level,live) {
                        walk_agrees(b,entry,base,repeat,i+1,lexical_prefix(b@,k,entry,base),x,u,(n-1) as nat,(m-1) as nat);
                    }
                }
            },
            _ => (),
        }
    }
}

// The index in an edge certificate is a source index, not a machine PC.
// Emission supplies the two PC projections; induction uses fuel so a target
// is allowed to precede its source index.
// Snapshots related to one source store may differ in dead registers.
type WalkEntry = spec_fn(int,Scope,Store,Snapshot) -> bool;
type WalkExit = spec_fn(Scope,Outcome,Store,Snapshot) -> bool;

closed spec fn walk_edges(b:Block,entry:Scope,base:int,repeat:bool,x:Ctx,code:Seq<u32>,at:WalkEntry,out:WalkExit) -> bool {
    forall |pc:int,g:Scope,s:Store,c:Snapshot| 0<=pc<b.len() && #[trigger] at(pc,g,s,c)
        && step_in(b@[pc],g,x,s,true).is_some() ==> ({
        let (h,o,t)=step_in(b@[pc],g,x,s,true).unwrap();
        match o {
            Outcome::Normal => exists |d:Snapshot| #[trigger] at(pc+1,h,t,d) && reaches(x.l,code,c,d),
            Outcome::Goto(name,live) => match label_index(b@,name) {
                None => exists |d:Snapshot| #[trigger] out(h,o,t,d) && reaches(x.l,code,c,d),
                Some(i) => {
                    let k=label_frontier(b@,i,repeat);
                    let target=lexical_prefix(b@,k,entry,base);
                    match leave_jump(base+goto_lowering::declared_slots(b@,k),live) {
                        Some((Outcome::Normal,u)) => exists |d:Snapshot| #[trigger] at(i+1,target,u,d) && reaches(x.l,code,c,d),
                        Some((exit,u)) => exists |d:Snapshot| #[trigger] out(target,exit,u,d) && reaches(x.l,code,c,d),
                        None => true,
                    }
                },
            },
            _ => exists |d:Snapshot| #[trigger] out(h,o,t,d) && reaches(x.l,code,c,d),
        }
    })
}

proof fn walk_first(b:Block,entry:Scope,base:int,repeat:bool,pc:int,g:Scope,x:Ctx,s:Store,n:nat)
    requires pc!=b.len(), label_walk(b,entry,base,repeat,pc,g,x,s,n).is_some(),
    ensures 0<=pc<b.len(), n>0, step_in(b@[pc],g,x,s,true).is_some(),
{
    reveal(label_walk);
}

proof fn walk_stops(b:Block,entry:Scope,base:int,repeat:bool,pc:int,g:Scope,x:Ctx,s:Store,n:nat,h:Scope,o:Outcome,t:Store)
    requires 0<=pc<b.len(), n>0, step_in(b@[pc],g,x,s,true)==Some((h,o,t)),
        !(o is Normal), o is Goto ==> label_index(b@,o->Goto_0).is_none(),
    ensures label_walk(b,entry,base,repeat,pc,g,x,s,n)==Some((h,o,t)),
{
    reveal(label_walk);
}

#[verifier::spinoff_prover]
proof fn walk_reaches(b:Block,entry:Scope,base:int,repeat:bool,pc:int,g:Scope,x:Ctx,s:Store,n:nat,
    code:Seq<u32>,at:WalkEntry,out:WalkExit,c:Snapshot) -> (d:Snapshot)
    requires walk_edges(b,entry,base,repeat,x,code,at,out), at(pc,g,s,c),
        forall |h:Scope,t:Store,f:Snapshot| #[trigger] at(b.len() as int,h,t,f) ==> out(h,Outcome::Normal,t,f),
        label_walk(b,entry,base,repeat,pc,g,x,s,n).is_some(),
    ensures ({ let (h,o,t)=label_walk(b,entry,base,repeat,pc,g,x,s,n).unwrap();
        reaches(x.l,code,c,d) && out(h,o,t,d) }),
    decreases n,
{
    hide(step_in);
    if pc==b.len() {
        walk_end(b,entry,base,repeat,g,x,s,n);
        stay(x.l,code,c);
        return c;
    }
    walk_first(b,entry,base,repeat,pc,g,x,s,n);
    let (h,o,t)=step_in(b@[pc],g,x,s,true).unwrap();
    if o is Normal {
        walk_next(b,entry,base,repeat,pc,g,x,s,n,h,t);
        let next=choose |d:Snapshot| #[trigger] at(pc+1,h,t,d) && reaches(x.l,code,c,d);
        let end=walk_reaches(b,entry,base,repeat,pc+1,h,x,t,(n-1) as nat,code,at,out,next);
        join(x.l,code,c,next,end);
        return end;
    }
    if let Outcome::Goto(name,live)=o {
        if let Some(i)=label_index(b@,name) {
            walk_jump(b,entry,base,repeat,pc,g,x,s,n,h,name,live,t,i);
            let k=label_frontier(b@,i,repeat);
            let target=lexical_prefix(b@,k,entry,base);
            let (exit,u)=leave_jump(base+goto_lowering::declared_slots(b@,k),live).unwrap();
            if exit is Normal {
                let next=choose |d:Snapshot| #[trigger] at(i+1,target,u,d) && reaches(x.l,code,c,d);
                let end=walk_reaches(b,entry,base,repeat,i+1,target,x,u,(n-1) as nat,code,at,out,next);
                join(x.l,code,c,next,end);
                return end;
            }
            return choose |d:Snapshot| #[trigger] out(target,exit,u,d) && reaches(x.l,code,c,d);
        }
    }
    walk_stops(b,entry,base,repeat,pc,g,x,s,n,h,o,t);
    choose |d:Snapshot| #[trigger] out(h,o,t,d) && reaches(x.l,code,c,d)
}

#[verifier::opaque]
pub(crate) closed spec fn block_steps(b:Block,g:Scope,x:Ctx,s:Store,repeat:bool) -> Step
    decreases b,1int,0nat,
{
    if exists |fuel:nat| #[trigger] label_walk(b,g,s.locals.len() as int,repeat,0,g,x,s,fuel).is_some() {
        let fuel=choose |fuel:nat| #[trigger] label_walk(b,g,s.locals.len() as int,repeat,0,g,x,s,fuel).is_some();
        label_walk(b,g,s.locals.len() as int,repeat,0,g,x,s,fuel)
    } else { None }
}

#[verifier::spinoff_prover]
pub(super) proof fn completed_walk(b:Block,g:Scope,x:Ctx,s:Store,repeat:bool,n:nat)
    requires label_walk(b,g,s.locals.len() as int,repeat,0,g,x,s,n).is_some(),
    ensures block_steps(b,g,x,s,repeat)==label_walk(b,g,s.locals.len() as int,repeat,0,g,x,s,n),
{
    reveal(block_steps);
    let base=s.locals.len() as int;
    assert(exists |m:nat| #[trigger] label_walk(b,g,base,repeat,0,g,x,s,m).is_some());
    let m=choose |m:nat| #[trigger] label_walk(b,g,base,repeat,0,g,x,s,m).is_some();
    assert(block_steps(b,g,x,s,repeat)==label_walk(b,g,base,repeat,0,g,x,s,m));
    walk_agrees(b,g,base,repeat,0,g,x,s,n,m);
}

#[verifier::spinoff_prover]
proof fn walk_escaping_name(b:Block,entry:Scope,base:int,repeat:bool,pc:int,g:Scope,x:Ctx,s:Store,n:nat,name:Seq<char>)
    -> (head:(int,Scope,Store))
    requires label_walk(b,entry,base,repeat,pc,g,x,s,n).is_some(),
        label_walk(b,entry,base,repeat,pc,g,x,s,n).unwrap().1 is Goto,
        label_walk(b,entry,base,repeat,pc,g,x,s,n).unwrap().1->Goto_0==name,
    ensures label_index(b@,name).is_none(), 0<=head.0<b.len(),
        step_in(b@[head.0],head.1,x,head.2,true)==label_walk(b,entry,base,repeat,pc,g,x,s,n),
    decreases n,
{
    hide(step_in);
    walk_end(b,entry,base,repeat,g,x,s,n);
    walk_first(b,entry,base,repeat,pc,g,x,s,n);
    let (h,o,t)=step_in(b@[pc],g,x,s,true).unwrap();
    if o is Normal {
        walk_next(b,entry,base,repeat,pc,g,x,s,n,h,t);
        walk_escaping_name(b,entry,base,repeat,pc+1,h,x,t,(n-1) as nat,name)
    } else if let Outcome::Goto(dest,live)=o {
        if let Some(i)=label_index(b@,dest) {
            walk_jump(b,entry,base,repeat,pc,g,x,s,n,h,dest,live,t,i);
            let k=label_frontier(b@,i,repeat);
            let level=base+goto_lowering::declared_slots(b@,k);
            let target=lexical_prefix(b@,k,entry,base);
            assert(0<=level<=usize::MAX) by { reveal(leave_jump); }
            leave_jump_view(level as usize,live);
            assert(leave_jump(level,live).unwrap().0 is Normal);
            walk_escaping_name(b,entry,base,repeat,i+1,target,x,leave_jump(level,live).unwrap().1,(n-1) as nat,name)
        } else {
            walk_stops(b,entry,base,repeat,pc,g,x,s,n,h,o,t);
            (pc,g,s)
        }
    } else {
        walk_stops(b,entry,base,repeat,pc,g,x,s,n,h,o,t);
        assert(false);
        (pc,g,s)
    }
}

#[verifier::spinoff_prover]
pub(super) proof fn escaping_head(b:Block,g:Scope,x:Ctx,s:Store,repeat:bool,h:Scope,name:Seq<char>,live:Store,t:Store)
    -> (head:(int,Scope,Store))
    requires block_steps(b,g,x,s,repeat)==Some((h,Outcome::Goto(name,live),t)),
    ensures label_index(b@,name).is_none(), 0<=head.0<b.len(),
        step_in(b@[head.0],head.1,x,head.2,true)==Some((h,Outcome::Goto(name,live),t)),
{
    hide(step_in);
    reveal(block_steps);
    let base=s.locals.len() as int;
    let n=choose |n:nat| #[trigger] label_walk(b,g,base,repeat,0,g,x,s,n).is_some();
    assert(label_walk(b,g,base,repeat,0,g,x,s,n)==block_steps(b,g,x,s,repeat));
    walk_escaping_name(b,g,base,repeat,0,g,x,s,n,name)
}

pub(super) proof fn escaping_name(b:Block,g:Scope,x:Ctx,s:Store,h:Scope,name:Seq<char>,live:Store,t:Store)
    requires block_steps(b,g,x,s,false)==Some((h,Outcome::Goto(name,live),t)),
    ensures label_index(b@,name).is_none(),
{
    escaping_head(b,g,x,s,false,h,name,live,t);
}

closed spec fn run_block(b:Block,g:Scope,x:Ctx,s:Store,resolve:bool) -> Run
    decreases b,2int,0nat,
{
    if b@.len() == 0 { Some((Outcome::Normal, s)) }
    else if (!resolve && declares_label(b@)) || close_pending(s.log, s.locals.len() as int) { None }
    else {
        let step=if resolve {block_steps(b,g,x,s,false)} else {stmt_run(b@,g,x,s)};
        match step {
            Some((_, o, t)) if o is Normal => leave_store(s.locals.len() as usize, t),
            // Break, goto and return bypass this lexical CLOSE. Their
            // eventual destination still owns the live registration list.
            Some((_, o, t)) => Some((o, clip(t, s.locals.len() as int))),
            None => None,
        }
    }
}

pub(crate) closed spec fn block_run(b:Block,g:Scope,x:Ctx,s:Store) -> Run {
    run_block(b,g,x,s,true)
}

pub(crate) closed spec fn linear_block_run(b:Block,g:Scope,x:Ctx,s:Store) -> Run {
    run_block(b,g,x,s,false)
}

#[verifier::spinoff_prover]
proof fn ordinary_exit(b:Block,g:Scope,x:Ctx,s:Store,h:Scope,o:Outcome,t:Store)
    requires b@.len()>0, !close_pending(s.log,s.locals.len() as int), block_steps(b,g,x,s,false)==Some((h,o,t)),
    ensures block_run(b,g,x,s)==if o is Normal {leave_store(s.locals.len() as usize,t)}
        else {Some((o,clip(t,s.locals.len() as int)))},
{
    reveal(block_run);
    reveal(run_block);
}

pub(super) proof fn escaping_scope_projection(b:Block,g:Scope,x:Ctx,s:Store,h:Scope,name:Seq<char>,live:Store,post:Store)
    requires b.len()>0, !close_pending(s.log,s.locals.len() as int),
        block_steps(b,g,x,s,false)==Some((h,Outcome::Goto(name,live),post)),
        clip(post,s.locals.len() as int)==clip(live,s.locals.len() as int),
    ensures block_run(b,g,x,s)==Some((Outcome::Goto(name,live),clip(live,s.locals.len() as int))),
{
    ordinary_exit(b,g,x,s,h,Outcome::Goto(name,live),post);
}

// An escaping goto bypasses the block's fallthrough CLOSE. Only the
// visible view is clipped here: the eventual jump-site CLOSE still sees
// the whole frame and the original registration list in Outcome::Goto.
pub(super) proof fn escaping_goto(b:Block,g:Scope,x:Ctx,s:Store,h:Scope,name:Seq<char>,live:Store,visible:int)
    requires b.len()>0, !close_pending(s.log,s.locals.len() as int),
        0<=s.locals.len()<=visible<=live.locals.len(),
        block_steps(b,g,x,s,false)==Some((h,Outcome::Goto(name,live),clip(live,visible))),
    ensures block_run(b,g,x,s)==Some((Outcome::Goto(name,live),clip(live,s.locals.len() as int))),
{
    ordinary_exit(b,g,x,s,h,Outcome::Goto(name,live),clip(live,visible));
    assert(clip(clip(live,visible),s.locals.len() as int).locals =~= live.locals.take(s.locals.len() as int));
}

#[verifier::spinoff_prover]
proof fn ordinary_has_steps(b:Block,g:Scope,x:Ctx,s:Store)
    requires b@.len()>0, block_run(b,g,x,s).is_some(),
    ensures !close_pending(s.log,s.locals.len() as int), block_steps(b,g,x,s,false).is_some(),
{
    reveal(block_run);
    assert(run_block(b,g,x,s,true).is_some());
    reveal(run_block);
    if close_pending(s.log,s.locals.len() as int) || block_steps(b,g,x,s,false).is_none() {
        assert(run_block(b,g,x,s,true).is_none());
    }
}

#[verifier::spinoff_prover]
proof fn escaped_block_result(b:Block,g:Scope,x:Ctx,s:Store,name:Seq<char>,live:Store,t:Store) -> (r:(Scope,Store))
    requires block_run(b,g,x,s)==Some((Outcome::Goto(name,live),t)),
    ensures b.len()>0 && !close_pending(s.log,s.locals.len() as int),
        block_steps(b,g,x,s,false)==Some((r.0,Outcome::Goto(name,live),r.1)), clip(r.1,s.locals.len() as int)==t,
{
    assert(b.len()>0) by { reveal(block_run); reveal(run_block); }
    ordinary_has_steps(b,g,x,s);
    let (last,o,visible)=block_steps(b,g,x,s,false).unwrap();
    ordinary_exit(b,g,x,s,last,o,visible);
    assert(!(o is Normal)) by { reveal(leave_store); }
    (last,visible)
}

pub(super) proof fn escaped_block_name(b:Block,g:Scope,x:Ctx,s:Store,name:Seq<char>,live:Store,t:Store)
    requires block_run(b,g,x,s)==Some((Outcome::Goto(name,live),t)),
    ensures label_index(b@,name).is_none(),
{
    let (h,post)=escaped_block_result(b,g,x,s,name,live,t);
    escaping_name(b,g,x,s,h,name,live,post);
}

proof fn do_linear_goto(st:Stmt,g:Scope,x:Ctx,s:Store,h:Scope,name:Seq<char>,live:Store,t:Store)
    requires st is Do, stmt_step(st,g,x,s)==Some((h,Outcome::Goto(name,live),t)),
    ensures linear_block_run(st->Do_0,g,x,s)==Some((Outcome::Goto(name,live),t)),
{
    reveal(linear_block_run);
}

#[verifier::spinoff_prover]
#[verifier::rlimit(25)]
pub(super) proof fn assignment_does_not_escape(st:Stmt,g:Scope,x:Ctx,s:Store)
    requires st is Assign, step_in(st,g,x,s,true).is_some(),
    ensures !(step_in(st,g,x,s,true).unwrap().1 is Goto),
{
    hide(assignment);
    hide(run_block);
    hide(no_live_exit);
    let v=assignment(st->Assign_0@,st->Assign_1@,g)(x,s);
    let r=kept(g,normal(v));
    assert(step_direct(st,g,x,s,false)==step_direct(st,g,x,s,true));
    assert(step_direct(st,g,x,s,true).is_some() ==> step_direct(st,g,x,s,true)==r);
    assert(r.is_some() ==> r.unwrap().1 is Normal);
}

#[verifier::spinoff_prover]
#[verifier::rlimit(30)]
proof fn do_once(st:Stmt,g:Scope,x:Ctx,s:Store,resolve:bool,name:Seq<char>,live:Store,t:Store)
    requires st is Do, resolve ==> stmt_step(st,g,x,s).is_none(),
    ensures (step_in(st,g,x,s,resolve)==Some((g,Outcome::Goto(name,live),t)))
        ==(run_block(st->Do_0,g,x,s,resolve)==Some((Outcome::Goto(name,live),t))),
        step_in(st,g,x,s,resolve).is_some() ==> run_block(st->Do_0,g,x,s,resolve).is_some(),
{
    hide(no_live_exit);
    hide(stmt_run);
    hide(block_steps);
    reveal_with_fuel(step_in,1);
    reveal_with_fuel(step_direct,2);
    if resolve { assert(step_direct(st,g,x,s,false).is_none()); }
    assert(step_in(st,g,x,s,resolve)==step_direct(st,g,x,s,resolve));
    let body=st->Do_0;
    assert(st==Stmt::Do(body));
    let r=kept(g,run_block(body,g,x,s,resolve));
    assert(step_direct(st,g,x,s,resolve)==checked_step(st,s,r));
}

#[verifier::spinoff_prover]
#[verifier::rlimit(30)]
proof fn do_goto_view(st:Stmt,g:Scope,x:Ctx,s:Store,name:Seq<char>,live:Store,t:Store)
    requires st is Do,
    ensures (step_in(st,g,x,s,true)==Some((g,Outcome::Goto(name,live),t)))
        ==(block_run(st->Do_0,g,x,s)==Some((Outcome::Goto(name,live),t))),
{
    hide(run_block);
    hide(stmt_run);
    hide(block_steps);
    reveal(linear_block_run);
    reveal(block_run);
    let body=st->Do_0;
    let exit=Some((Outcome::Goto(name,live),t));
    let step=Some((g,Outcome::Goto(name,live),t));
    let raw=stmt_step(st,g,x,s);
    assert(raw==step_in(st,g,x,s,false)) by { reveal_with_fuel(stmt_step,1); }
    if raw.is_some() {
        do_once(st,g,x,s,false,name,live,t);
        assert((raw==step)==(linear_block_run(body,g,x,s)==exit));
        assert(linear_block_run(body,g,x,s).is_some());
        linear_step_agrees(st,g,x,s);
        linear_agrees(body,g,x,s);
    } else {
        do_once(st,g,x,s,true,name,live,t);
        assert((step_in(st,g,x,s,true)==step)==(block_run(body,g,x,s)==exit));
    }
}

#[verifier::spinoff_prover]
pub(super) proof fn do_escaping_head(st:Stmt,g:Scope,x:Ctx,s:Store,name:Seq<char>,live:Store,t:Store)
    -> (w:(Scope,Store,int,Scope,Store))
    requires st is Do, step_in(st,g,x,s,true)==Some((g,Outcome::Goto(name,live),t)),
    ensures ({let b=st->Do_0; let (last,visible,i,entry,u)=w;
        &&& b.len()>0 && !close_pending(s.log,s.locals.len() as int)
        &&& block_steps(b,g,x,s,false)==Some((last,Outcome::Goto(name,live),visible))
        &&& clip(visible,s.locals.len() as int)==t
        &&& 0<=i<b.len() && step_in(b@[i],entry,x,u,true)==Some((last,Outcome::Goto(name,live),visible))
    }),
{
    hide(step_in);
    let b=st->Do_0;
    do_goto_view(st,g,x,s,name,live,t);
    let (last,visible)=escaped_block_result(b,g,x,s,name,live,t);
    let (i,entry,u)=escaping_head(b,g,x,s,false,last,name,live,visible);
    (last,visible,i,entry,u)
}

// Local certificates compose to ordinary block_run, including a backwards
// edge taken repeatedly. The epilogue certificate owns the final scope cut.
#[verifier::spinoff_prover]
proof fn walk_refines_block(b:Block,g:Scope,x:Ctx,s:Store,code:Seq<u32>,at:WalkEntry,out:WalkExit,
    c:Snapshot,finish:spec_fn(Outcome,Store,Snapshot)->bool) -> (end:Snapshot)
    requires b@.len()>0, block_run(b,g,x,s).is_some(), walk_edges(b,g,s.locals.len() as int,false,x,code,at,out),
        at(0,g,s,c),
        forall |h:Scope,t:Store,f:Snapshot| #[trigger] at(b.len() as int,h,t,f) ==> out(h,Outcome::Normal,t,f),
        forall |h:Scope,o:Outcome,t:Store,d:Snapshot| #[trigger] out(h,o,t,d) ==> ({
            let r=if o is Normal {leave_store(s.locals.len() as usize,t)} else {Some((o,clip(t,s.locals.len() as int)))};
            r.is_some() ==> exists |e:Snapshot| #[trigger] finish(r.unwrap().0,r.unwrap().1,e) && reaches(x.l,code,d,e)
        }),
    ensures reaches(x.l,code,c,end) && finish(block_run(b,g,x,s).unwrap().0,block_run(b,g,x,s).unwrap().1,end),
{
    hide(step_in);
    hide(walk_edges);
    ordinary_has_steps(b,g,x,s);
    let base=s.locals.len() as int;
    reveal(block_steps);
    let n=choose |n:nat| #[trigger] label_walk(b,g,base,false,0,g,x,s,n).is_some();
    assert(label_walk(b,g,base,false,0,g,x,s,n)==block_steps(b,g,x,s,false));
    let d=walk_reaches(b,g,base,false,0,g,x,s,n,code,at,out,c);
    let (h,o,t)=block_steps(b,g,x,s,false).unwrap();
    ordinary_exit(b,g,x,s,h,o,t);
    let (o,u)=block_run(b,g,x,s).unwrap();
    let end=choose |e:Snapshot| #[trigger] finish(o,u,e) && reaches(x.l,code,d,e);
    join(x.l,code,c,d,end);
    end
}

proof fn walk_end(b:Block,entry:Scope,base:int,repeat:bool,g:Scope,x:Ctx,s:Store,fuel:nat)
    ensures label_walk(b,entry,base,repeat,b.len() as int,g,x,s,fuel)==Some((g,Outcome::Normal,s)),
{
    reveal(label_walk);
}

proof fn walk_next(b:Block,entry:Scope,base:int,repeat:bool,pc:int,g:Scope,x:Ctx,s:Store,fuel:nat,h:Scope,t:Store)
    requires 0<=pc<b.len(), fuel>0, step_in(b@[pc],g,x,s,true)==Some((h,Outcome::Normal,t)),
    ensures label_walk(b,entry,base,repeat,pc,g,x,s,fuel)==
        label_walk(b,entry,base,repeat,pc+1,h,x,t,(fuel-1) as nat),
{
    reveal(label_walk);
}

proof fn walk_outer_jump(b:Block,entry:Scope,base:int,repeat:bool,pc:int,g:Scope,x:Ctx,s:Store,fuel:nat,
    h:Scope,name:Seq<char>,live:Store,t:Store)
    requires 0<=pc<b.len(), fuel>0, step_in(b@[pc],g,x,s,true)==Some((h,Outcome::Goto(name,live),t)),
        label_index(b@,name).is_none(),
    ensures label_walk(b,entry,base,repeat,pc,g,x,s,fuel)==Some((h,Outcome::Goto(name,live),t)),
{
    reveal(label_walk);
}

proof fn walk_outer_goto(b:Block,entry:Scope,base:int,repeat:bool,pc:int,g:Scope,x:Ctx,s:Store,fuel:nat,name:Seq<char>)
    requires 0<=pc<b.len(), fuel>0, b@[pc] is Goto, b@[pc]->Goto_0@==name,
        label_index(b@,name).is_none(),
    ensures label_walk(b,entry,base,repeat,pc,g,x,s,fuel)==Some((g,Outcome::Goto(name,s),s)),
{
    direct_goto(b@[pc],g,x,s);
    walk_outer_jump(b,entry,base,repeat,pc,g,x,s,fuel,g,name,s,s);
}

pub(super) proof fn single_do_goto(st:Stmt,g:Scope,x:Ctx,s:Store,name:Seq<char>)
    requires st is Do, st->Do_0.len()==1, st->Do_0@[0] is Goto, st->Do_0@[0]->Goto_0@==name,
        !close_pending(s.log,s.locals.len() as int),
    ensures block_steps(st->Do_0,g,x,s,false)==Some((g,Outcome::Goto(name,s),s)),
        clip(s,s.locals.len() as int)==s, step_in(st,g,x,s,true)==Some((g,Outcome::Goto(name,s),s)),
{
    hide(step_in);
    let b=st->Do_0;
    label_index_view(b@,name);
    walk_outer_goto(b,g,s.locals.len() as int,false,0,g,x,s,1,name);
    completed_walk(b,g,x,s,false,1);
    assert(s.locals.take(s.locals.len() as int) =~= s.locals);
    ordinary_exit(b,g,x,s,g,Outcome::Goto(name,s),s);
    do_goto_view(st,g,x,s,name,s,s);
}

proof fn singleton_run(st:Stmt,g:Scope,x:Ctx,s:Store)
    ensures stmt_run(seq![st],g,x,s)==stmt_step(st,g,x,s),
{
    reveal_with_fuel(stmt_run,2);
    assert(seq![st].drop_last()==Seq::<Stmt>::empty());
    assert(seq![st].last()==st);
}

proof fn global_step_view(names:Vec<String>,es:Vec<Expr>,g:Scope,x:Ctx,s:Store)
    requires stmt_step(Stmt::Global(names,es),g,x,s).is_some(),
    ensures ({ let out=stmt_step(Stmt::Global(names,es),g,x,s).unwrap();
        &&& super::global_declaration::globals(names@,es@,g,x,s)==Some(out)
        &&& out.1 is Normal ==> no_live_exit(s,out.2)
    }),
{ reveal(stmt_step); }

proof fn quiet_leave(s:Store,t:Store)
    requires s.locals.len()==t.locals.len()<=usize::MAX, no_live_exit(s,t), !close_pending(s.log,s.locals.len() as int),
        super::super::super::capture::open_below(t.log,t.locals.len() as int),
    ensures leave_store(s.locals.len() as usize,t)==Some((Outcome::Normal,t)),
{
    reveal(no_live_exit);
    leave_store_idle(t);
}

pub(super) open spec fn terminal_entry_goto(b:Block) -> bool {
    b.len()>1 && b@[0] is Goto && label_index(b@,b@[0]->Goto_0@)==Some((b.len()-1) as int)
}

#[verifier::spinoff_prover]
proof fn terminal_goto_result(b:Block,g:Scope,x:Ctx,s:Store,t:Store,name:Seq<char>)
    requires b.len()>1, label_index(b@,name)==Some((b.len()-1) as int),
        step_in(b@[0],g,x,s,true)==Some((g,Outcome::Goto(name,t),t)),
        s.locals.len()==t.locals.len()<=usize::MAX, !close_pending(s.log,s.locals.len() as int), no_live_exit(s,t),
        super::super::super::capture::open_below(t.log,t.locals.len() as int),
    ensures block_run(b,g,x,s)==Some((Outcome::Normal,t)),
{
    hide(step_in);
    let base=s.locals.len() as int;
    let to=(b.len()-1) as int;
    assert(label_frontier(b@,to,false)==0);
    goto_lowering::no_declared_slots(b@);
    leave_jump_view(base as usize,t);
    walk_end(b,g,base,false,g,x,t,0);
    walk_jump(b,g,base,false,0,g,x,s,1,g,name,t,t,to);
    assert(label_walk(b,g,base,false,0,g,x,s,1)==Some((g,Outcome::Normal,t)));
    completed_walk(b,g,x,s,false,1);
    ordinary_exit(b,g,x,s,g,Outcome::Normal,t);
    quiet_leave(s,t);
}

pub(super) proof fn terminal_goto_block(b:Block,g:Scope,x:Ctx,s:Store)
    requires terminal_entry_goto(b), s.locals.len()<=usize::MAX, !close_pending(s.log,s.locals.len() as int),
        super::super::super::capture::open_below(s.log,s.locals.len() as int),
    ensures block_run(b,g,x,s)==Some((Outcome::Normal,s)),
{
    direct_goto(b@[0],g,x,s);
    assert(no_live_exit(s,s)) by { reveal(no_live_exit); }
    terminal_goto_result(b,g,x,s,s,b@[0]->Goto_0@);
}

#[verifier::spinoff_prover]
proof fn singleton_source(body:Block,st:Stmt,g:Scope,x:Ctx,s:Store)
    requires body@==seq![st], step_in(st,g,x,s,true).is_some() ==> !(step_in(st,g,x,s,true).unwrap().1 is Goto),
    ensures block_steps(body,g,x,s,false)==step_in(st,g,x,s,true),
{
    let base=s.locals.len() as int;
    reveal_with_fuel(label_walk,2);
    match step_in(st,g,x,s,true) {
        Some(out) => {
            assert(label_walk(body,g,base,false,0,g,x,s,1)==Some(out));
            completed_walk(body,g,x,s,false,1);
        },
        None => {
            assert forall |n:nat| #[trigger] label_walk(body,g,base,false,0,g,x,s,n).is_none() by {};
            reveal(block_steps);
        },
    }
}

pub(super) proof fn global_block_view(body:Block,names:Vec<String>,es:Vec<Expr>,g:Scope,x:Ctx,s:Store)
    requires body@==seq![Stmt::Global(names,es)], s.locals.len()<=usize::MAX, block_run(body,g,x,s).is_some(),
        super::super::super::capture::open_below(s.log,s.locals.len() as int),
    ensures ({ let out=block_run(body,g,x,s).unwrap();
        super::global_declaration::globals(names@,es@,g,x,s)==Some((g,out.0,out.1)) }),
{
    reveal(block_run);
    let st=Stmt::Global(names,es);
    assert(step_in(st,g,x,s,true)==stmt_step(st,g,x,s));
    super::global_declaration::globals_keep_locals(names@,es@,g,x,s);
    singleton_source(body,st,g,x,s);
    global_step_view(names,es,g,x,s);
    let out=stmt_step(st,g,x,s).unwrap();
    if out.1 is Normal { quiet_leave(s,out.2); }
    else {
        assert(clip(out.2,s.locals.len() as int)==out.2) by {
            reveal(clip);
            assert(out.2.locals.take(s.locals.len() as int) =~= out.2.locals);
        }
    }
}

// Once a linear prefix fails or exits, its remaining statements cannot run.
proof fn linear_stopped(ss:Seq<Stmt>,g:Scope,x:Ctx,s:Store,pc:int)
    requires 0<=pc<=ss.len(),
        stmt_run(ss.take(pc),g,x,s).is_none() || !(stmt_run(ss.take(pc),g,x,s).unwrap().1 is Normal),
    ensures stmt_run(ss,g,x,s)==stmt_run(ss.take(pc),g,x,s),
    decreases ss.len()-pc,
{
    if pc==ss.len() { assert(ss.take(pc) =~= ss); }
    else {
        assert(ss.drop_last().take(pc) =~= ss.take(pc));
        linear_stopped(ss.drop_last(),g,x,s,pc);
        reveal_with_fuel(stmt_run,1);
    }
}

#[verifier::spinoff_prover]
proof fn linear_step_agrees(st:Stmt,g:Scope,x:Ctx,s:Store)
    requires stmt_step(st,g,x,s).is_some(),
    ensures step_in(st,g,x,s,true)==stmt_step(st,g,x,s),
{ reveal(stmt_step); reveal_with_fuel(step_in,2); }

#[verifier::spinoff_prover]
proof fn linear_walk(b:Block,entry:Scope,x:Ctx,initial:Store,repeat:bool,pc:int,g:Scope,s:Store)
    requires !declares_label(b@), 0<=pc<=b.len(), stmt_run(b@,entry,x,initial).is_some(),
        stmt_run(b@.take(pc),entry,x,initial)==Some((g,Outcome::Normal,s)),
    ensures label_walk(b,entry,initial.locals.len() as int,repeat,pc,g,x,s,(b.len()-pc) as nat)
        ==stmt_run(b@,entry,x,initial),
    decreases b.len()-pc,
{
    let base=initial.locals.len() as int;
    if pc==b.len() {
        assert(b@.take(pc) =~= b@);
        walk_end(b,entry,base,repeat,g,x,s,0);
        return;
    }
    let prefix=b@.take(pc+1);
    assert(prefix.drop_last() =~= b@.take(pc));
    assert(prefix.last()==b@[pc]);
    assert(stmt_run(prefix,entry,x,initial)==stmt_step(b@[pc],g,x,s)) by { reveal_with_fuel(stmt_run,1); }
    if stmt_step(b@[pc],g,x,s).is_none() {
        linear_stopped(b@,entry,x,initial,pc+1);
    }
    linear_step_agrees(b@[pc],g,x,s);
    let (h,o,t)=stmt_step(b@[pc],g,x,s).unwrap();
    if o is Normal {
        walk_next(b,entry,base,repeat,pc,g,x,s,(b.len()-pc) as nat,h,t);
        linear_walk(b,entry,x,initial,repeat,pc+1,h,t);
    } else {
        linear_stopped(b@,entry,x,initial,pc+1);
        if o is Goto {
            label_index_view(b@,o->Goto_0);
            assert(label_index(b@,o->Goto_0).is_none()) by { reveal(declares_label); }
        }
        walk_stops(b,entry,base,repeat,pc,g,x,s,(b.len()-pc) as nat,h,o,t);
    }
}

#[verifier::spinoff_prover]
proof fn linear_steps_at_entry(body:Block,g:Scope,x:Ctx,s:Store,repeat:bool)
    requires !declares_label(body@), stmt_run(body@,g,x,s).is_some(),
    ensures block_steps(body,g,x,s,repeat)==stmt_run(body@,g,x,s),
{
    hide(step_in);
    assert(stmt_run(body@.take(0),g,x,s)==Some((g,Outcome::Normal,s))) by { reveal_with_fuel(stmt_run,1); }
    linear_walk(body,g,x,s,repeat,0,g,s);
    completed_walk(body,g,x,s,repeat,body.len() as nat);
}

#[verifier::spinoff_prover]
proof fn linear_outcome(body:Block,g:Scope,x:Ctx,s:Store) -> (step: (Scope,Outcome,Store))
    requires body.len()>0, linear_block_run(body,g,x,s).is_some(),
    ensures !declares_label(body@), !close_pending(s.log,s.locals.len() as int),
        stmt_run(body@,g,x,s)==Some(step),
        linear_block_run(body,g,x,s)==if step.1 is Normal {leave_store(s.locals.len() as usize,step.2)}
            else {Some((step.1,clip(step.2,s.locals.len() as int)))},
{
    reveal(linear_block_run);
    reveal(run_block);
    stmt_run(body@,g,x,s).unwrap()
}

#[verifier::spinoff_prover]
pub(super) proof fn linear_agrees(body:Block,g:Scope,x:Ctx,s:Store)
    requires linear_block_run(body,g,x,s).is_some(),
    ensures block_run(body,g,x,s)==linear_block_run(body,g,x,s),
{
    if body.len()==0 {
        reveal(linear_block_run);
        reveal(run_block);
        reveal(block_run);
    } else {
        let (h,o,t)=linear_outcome(body,g,x,s);
        linear_steps_at_entry(body,g,x,s,false);
        ordinary_exit(body,g,x,s,h,o,t);
    }
}

#[verifier::spinoff_prover]
pub(super) proof fn function_block_view(body:Block,g:Scope,x:Ctx,s:Store)
    requires linear_block_run(body,g,x,s).is_some(), s.locals.len()<=usize::MAX,
        !close_pending(s.log,s.locals.len() as int), super::super::super::capture::open_below(s.log,s.locals.len() as int),
    ensures !declares_label(body@), stmt_run(body@,g,x,s).is_some(),
        ({ let (_,o,t)=stmt_run(body@,g,x,s).unwrap();
            block_run(body,g,x,s)==if o is Normal { leave_store(s.locals.len() as usize,t) }
                else { Some((o,clip(t,s.locals.len() as int))) }
        }),
{
    linear_agrees(body,g,x,s);
    if body@.len()==0 {
        reveal(linear_block_run);
        reveal(run_block);
        reveal(stmt_run);
        leave_store_idle(s);
    } else { linear_outcome(body,g,x,s); }
}

pub(crate) closed spec fn block_meaning(b:Block,g:Scope) -> Blocks { |x:Ctx,s:Store| linear_block_run(b,g,x,s) }

pub(super) proof fn block_means(b:Block,g:Scope,x:Ctx,s:Store)
    ensures block_meaning(b,g)(x,s)==linear_block_run(b,g,x,s),
{
}
pub(crate) open spec fn empty_block(b: Block) -> bool { b@.len() == 0 }

pub(super) proof fn empty_do(st:Stmt,g:Scope,x:Ctx,s:Store)
    requires st is Do, empty_block(st->Do_0),
    ensures block_run(st->Do_0,g,x,s)==Some((Outcome::Normal,s)),
        stmt_step(st,g,x,s)==Some((g,Outcome::Normal,s)),
{
    assert(st->Do_0@.len() == 0);
    assert(no_live_exit(s,s)) by { reveal(no_live_exit); }
}

// The words a break jumps from, between these two states.
pub(crate) closed spec fn stopped(a: Gen, b: Gen, i: int) -> bool {
    exists|j: int| a.exits.len() <= j < b.exits.len() && #[trigger] b.exits[j] == i
}

pub(super) proof fn no_break_in_span(a:Gen,b:Gen,lo:int,hi:int)
    requires lo<=hi, forall |i:int| a.exits.len()<=i<b.exits.len() ==> !(lo<=#[trigger] b.exits[i]<=hi),
    ensures !stopped(a,b,lo), !stopped(a,b,hi),
{}

#[verifier::spinoff_prover]
pub(super) proof fn finish_loop_parks(body:Block,l:LayoutBlock,a:Gen,raw:Gen,done:Gen)
    requires layout_block(body,l), pending_parks(l,raw.code), l.right<=raw.code.len()<=done.code.len(),
        a.exits==l.image.unwrap().entry.exits && raw.exits==layout_image(l,l.image.unwrap().entry).exits,
        forall |i:int| l.left<=i<l.right && !stopped(a,raw,i) ==> #[trigger] done.code[i]==raw.code[i],
    ensures pending_parks(l,done.code),
{
    let p=l.image.unwrap().entry;
    let q=layout_image(l,p);
    assert forall |i:int| l.left<=i<l.right && !stopped(p,q,i) implies #[trigger] done.code[i]==raw.code[i] by {
        assert(stopped(p,q,i)==stopped(a,raw,i));
    }
    pending_parks_after_breaks(body,l,raw.code,done.code);
}

// b with the pending jumps as `code` has them.
pub(crate) closed spec fn aim(a: Gen, b: Gen, code: Seq<u32>) -> Gen {
    if b.exits.len() <= a.exits.len() { b } else {
        Gen { code: Seq::new(b.code.len(), |i: int| if stopped(a, b, i) { code[i] } else { b.code[i] }), ..b }
    }
}

pub(crate) closed spec fn jumps_to(code: Seq<u32>, at: int, to: int) -> bool {
    tag(code[at]) == 56 && at + 1 + delta(code[at]) == to
}

// About to run the words from a to b, once every break in them jumps to `to`.
pub(crate) closed spec fn halts(a: Gen, b: Gen, x: Ctx, code: Seq<u32>, c: Snapshot, to: int) -> bool {
    &&& begins(a.code.len() as int, aim(a, b, code), x, code, c)
    &&& super::super::super::capture::open_below(c.1,a.top as int)
    &&& forall|j: int| a.exits.len() <= j < b.exits.len() ==> jumps_to(code, #[trigger] b.exits[j] as int, to)
    &&& a.exits.len() < b.exits.len() ==> b.code.len() <= to < code.len()
}

// The run ends at the end of the words, or where the breaks jump to. A
// break may leave more locals declared than the start had.
pub(crate) closed spec fn arrived(a: Gen, b: Gen, x: Ctx, code: Seq<u32>, c: Snapshot, d: Snapshot, o: Outcome,
                                  t: Store, to: int) -> bool {
    match o {
        Outcome::Normal => ended(b, x, code, c, d, t),
        Outcome::Broke(regs) => a.exits.len() < b.exits.len() && d.3 == to
            && reached_with_locals(a,x,code,c,d,t,regs),
        Outcome::LoopDone(_) => false,
        Outcome::Returned(vs,regs) => {
            let h=store_heap(Store {locals:regs,..t});
            let bank=return_bank(x.l,code,d,h);
            &&& return_trace(x.l,code,c,d,vs,h)
            &&& a.code.len()<=d.3<b.code.len() && d.0.len()==c.0.len()
            &&& bank.take(a.top)==clip(t,a.top).locals
            &&& a.top<=regs.len()<=x.l.regs.len() && bank.take(regs.len() as int)==regs
        },
        Outcome::Raised(err) => reaches(x.l, code, c, d) && d.3 == -1
            && d.1.len() > 0 && d.1.last() == Entry::CloseError(err)
            && d.0.len() == c.0.len() && store(a, x, d) == clip(t, a.top),
        Outcome::Goto(name,live) => a.code.len() <= d.3 < b.code.len()
            && (tag(code[d.3])==56 || (tag(code[d.3])==54 && d.3+1<b.code.len() && tag(code[d.3+1])==56))
            && named_pause(a,b,d.3,name,live.locals.len() as int)
            && reached_with_locals(a,x,code,c,d,t,live.locals) && heap(x.l,d)==store_heap(live),
    }
}

closed spec fn named_pause(a:Gen,b:Gen,pc:int,name:Seq<char>,top:int) -> bool {
    exists |i:int| a.goto_sites.len()<=i<b.goto_sites.len() && ({
        let o=#[trigger] b.goto_sites[i];
        o.name==name && o.top==top && goto_lowering::goto_entry(o)==pc
    })
}

proof fn paused_origin(a:Gen,b:Gen,x:Ctx,code:Seq<u32>,c:Snapshot,d:Snapshot,o:Outcome,t:Store,to:int)
    -> (site:goto_lowering::SiteOrigin)
    requires halts(a,b,x,code,c,to), arrived(a,b,x,code,c,d,o,t,to), o is Goto,
    ensures added_origin(a,b,site), site.name==o->Goto_0, site.top==o->Goto_1.locals.len(),
        a.code.len()<=d.3<b.code.len() && goto_lowering::goto_entry(site)==d.3 && reaches(x.l,code,c,d),
        a.top<=site.top<=x.l.regs.len()<=d.0.len() && d.0.len()==c.0.len(),
        d.0.take(site.top as int)==o->Goto_1.locals && heap(x.l,d)==store_heap(o->Goto_1),
        super::super::super::capture::open_below(d.1,site.top as int),
{
    let i=choose |i:int| a.goto_sites.len()<=i<b.goto_sites.len() && ({
        let o0=#[trigger] b.goto_sites[i];
        o0.name==o->Goto_0 && o0.top==o->Goto_1.locals.len() && goto_lowering::goto_entry(o0)==d.3
    });
    origin_added(a,b,i);
    b.goto_sites[i]
}

proof fn widen_pause(a:Gen,b:Gen,entry:Gen,exit:Gen,d:Snapshot,o:Outcome)
    requires o is Goto, entry.goto_sites.len()<=a.goto_sites.len(), prefix(b.goto_sites,exit.goto_sites),
        named_pause(a,b,d.3,o->Goto_0,o->Goto_1.locals.len() as int),
    ensures named_pause(entry,exit,d.3,o->Goto_0,o->Goto_1.locals.len() as int),
{
    let i=choose |i:int| a.goto_sites.len()<=i<b.goto_sites.len() && ({
        let site=#[trigger] b.goto_sites[i];
        site.name==o->Goto_0 && site.top==o->Goto_1.locals.len() && goto_lowering::goto_entry(site)==d.3
    });
    assert(exit.goto_sites[i]==b.goto_sites[i]);
}

closed spec fn reached_with_locals(a: Gen,x: Ctx,code: Seq<u32>,c: Snapshot,d: Snapshot,t: Store,regs: Seq<Value>) -> bool {
    &&& reaches(x.l,code,c,d) && d.0.len() == c.0.len() && store(a,x,d) == clip(t,a.top)
    &&& a.top <= regs.len() <= x.l.regs.len() && d.0.take(regs.len() as int) == regs
    &&& super::super::super::capture::open_below(d.1,regs.len() as int)
}

proof fn reached_live_heap(a:Gen,x:Ctx,code:Seq<u32>,c:Snapshot,d:Snapshot,t:Store,regs:Seq<Value>)
    requires reached_with_locals(a,x,code,c,d,t,regs), x.l.regs.len()<=d.0.len(),
    ensures heap(x.l,d)==store_heap(Store {locals:regs,..t}),
{
    use super::super::super::capture;
    capture::publish_prefix(capture::open_slots(d.1),d.0,regs.len() as int);
}

// Extend the already-consumed prefix of a run that has the same exit.
proof fn prepend_arrival(a: Gen, b: Gen, x: Ctx, code: Seq<u32>, c: Snapshot, p: Snapshot, d: Snapshot,
                         o: Outcome, t: Store, to: int)
    requires reaches(x.l, code, c, p), c.0.len() == p.0.len(), arrived(a, b, x, code, p, d, o, t, to),
    ensures arrived(a, b, x, code, c, d, o, t, to),
{
    if let Outcome::Returned(vs,regs) = o {
        return_prepend(x.l,code,c,p,d,vs,store_heap(Store {locals:regs,..t}));
    } else { join(x.l, code, c, p, d); }
}

// The run arrives, and a block that runs off its end is in the scope b has.
pub(crate) closed spec fn stepped(a: Gen, b: Gen, x: Ctx, code: Seq<u32>, c: Snapshot, to: int,
                                  out: (Scope, Outcome, Store)) -> bool {
    (out.1 is Normal ==> out.0 == b.scope) && ran(a, b, x, code, c, to, out.1, out.2)
}

pub(crate) closed spec fn ran(a: Gen, b: Gen, x: Ctx, code: Seq<u32>, c: Snapshot, to: int,
                              o: Outcome, t: Store) -> bool {
    exists |d: Snapshot| #[trigger] arrived(a, b, x, code, c, d, o, t, to)
}

proof fn witness(a: Gen, b: Gen, x: Ctx, code: Seq<u32>, c: Snapshot, d: Snapshot, o: Outcome, t: Store, to: int)
    requires arrived(a, b, x, code, c, d, o, t, to),
    ensures ran(a, b, x, code, c, to, o, t),
{
}

// Words for statements in sequence. Scratch registers are free between them.
pub(crate) closed spec fn steps(a: Gen, b: Gen, act: Steps) -> bool {
    forall |x: Ctx, code: Seq<u32>, c: Snapshot, to: int|
        #[trigger] halts(a, b, x, code, c, to) ==>
        match act(x, store(a, x, c)) {
            None => true,
            Some(out) => stepped(a, b, x, code, c, to, out),
        }
}

pub(super) proof fn function_statement_exit(a:Gen,b:Gen,body:Block,x:Ctx,code:Seq<u32>,c:Snapshot)
    -> (d:Snapshot)
    requires steps(a,b,upto(body@,a.scope,body@.len() as int)), a.exits==b.exits,
        begins(a.code.len() as int,b,x,code,c), super::super::super::capture::open_below(c.1,a.top),
        stmt_run(body@,a.scope,x,store(a,x,c)).is_some(),
        !(stmt_run(body@,a.scope,x,store(a,x,c)).unwrap().1 is Goto),
    ensures ({ let (_,o,t)=stmt_run(body@,a.scope,x,store(a,x,c)).unwrap();
        &&& arrived(a,b,x,code,c,d,o,t,b.code.len() as int)
        &&& !(o is Broke) && !(o is Goto)
        &&& o is Normal ==> ended(b,x,code,c,d,t)
        &&& o is Returned ==> return_trace(x.l,code,c,d,o->Returned_0,store_heap(Store {locals:o->Returned_1,..t}))
            && a.code.len()<=d.3<b.code.len() && d.0.len()==c.0.len()
        &&& o is Raised ==> reaches(x.l,code,c,d) && d.3 == -1
            && d.1.len()>0 && d.1.last()==Entry::CloseError(o->Raised_0) && store(a,x,d)==clip(t,a.top)
    }),
{
    reveal(halts);
    reveal(aim);
    reveal(upto);
    reveal(steps);
    reveal(stepped);
    let n=b.code.len() as int;
    assert(halts(a,b,x,code,c,n));
    assert(body@.take(body@.len() as int) =~= body@);
    let (_,o,t)=stmt_run(body@,a.scope,x,store(a,x,c)).unwrap();
    let d=choose |d:Snapshot| #[trigger] arrived(a,b,x,code,c,d,o,t,n);
    reveal(arrived);
    assert(!(o is Broke));
    assert(!(o is Goto));
    d
}

pub(crate) closed spec fn one(st: Stmt, g: Scope) -> Steps { |x: Ctx, s: Store| stmt_step(st, g, x, s) }

pub(crate) closed spec fn upto(ss: Seq<Stmt>, g: Scope, k: int) -> Steps {
    |x: Ctx, s: Store| stmt_run(ss.take(k), g, x, s)
}

pub(crate) closed spec fn chain(first: Steps, then: spec_fn(Scope) -> Steps) -> Steps {
    |x: Ctx, s: Store| match first(x, s) {
        Some((h, o, t)) => if o is Normal { then(h)(x, t) } else { Some((h, o, t)) },
        None => None,
    }
}

// The new names have registers inside the frame.
pub(crate) closed spec fn housed(a: Gen, b: Gen) -> bool { b.top == a.top || b.top <= b.stack }

pub(super) proof fn housed_top(a:Gen,b:Gen,n:int)
    requires housed(a,b), a.top<=n, b.stack<=n,
    ensures b.top<=n,
{ reveal(housed); }

#[verifier::spinoff_prover]
proof fn arrival_from_suffix(a:Gen,m:Gen,b:Gen,x:Ctx,code:Seq<u32>,c:Snapshot,e:Snapshot,o:Outcome,u:Store,to:int)
    requires arrived(m,b,x,code,c,e,o,u,to), 0<=a.top<=m.top<=x.l.regs.len()<=c.0.len(),
        a.code.len()<=m.code.len(), a.exits.len()<=m.exits.len(), a.goto_sites.len()<=m.goto_sites.len(),
    ensures arrived(a,b,x,code,c,e,o,u,to),
{
    if let Outcome::Returned(vs,regs)=o {
        let h=store_heap(Store {locals:regs,..u});
        let bank=return_bank(x.l,code,e,h);
        super::super::super::capture::refresh_length(e.0.take(x.l.regs.len() as int),h.open);
        assert(m.top<=bank.len());
        assert(bank.take(m.top).len()==m.top && clip(u,m.top).locals.len()==m.top);
        assert(m.top<=u.locals.len());
        assert(bank.take(m.top).take(a.top) =~= bank.take(a.top));
        assert(clip(u,m.top).locals.take(a.top) =~= clip(u,a.top).locals);
    } else if o is Raised || o is Broke || o is Goto {
        assert(e.0.len()==c.0.len() && store(m,x,e)==clip(u,m.top));
        assert(clip(store(m,x,e),a.top)==store(a,x,e)) by {
            assert(e.0.take(m.top).take(a.top) =~= e.0.take(a.top));
        }
        assert(clip(clip(u,m.top),a.top)==clip(u,a.top)) by {
            assert(u.locals.take(m.top).take(a.top) =~= u.locals.take(a.top));
        }
        if o is Goto { widen_pause(m,b,a,b,e,o); }
    }
}

#[verifier::spinoff_prover]
proof fn chained(a: Gen, m: Gen, b: Gen, first: Steps, then: spec_fn(Scope) -> Steps)
    requires
        sane(a), entered(a, m), entered(m, b), steps(a, m, first), steps(m, b, then(m.scope)),
    ensures entered(a, b), steps(a, b, chain(first, then)),
{
    joined(a, m, b);
    let act = chain(first, then);
    assert forall |x: Ctx, code: Seq<u32>, c: Snapshot, to: int|
        #[trigger] halts(a, b, x, code, c, to)
            && act(x, store(a, x, c)).is_some() implies
        stepped(a, b, x, code, c, to, act(x, store(a, x, c)).unwrap()) by {
        first_part(a, m, b, x, code, c, to);
        let s = store(a, x, c);
        let (h, o, t) = first(x, s).unwrap();
        let d = choose |d: Snapshot| #[trigger] arrived(a, m, x, code, c, d, o, t, to);
        if !(o is Normal) {
            if o is Goto { widen_pause(a,m,a,b,d,o); }
            assert(arrived(a, b, x, code, c, d, o, t, to));
        } else {
            assert(ended(m, x, code, c, d, t));
            rest_part(a, m, b, x, code, c, d, to);
            assert(then(m.scope)(x, store(m, x, d)).is_some());
            let (k, o2, u) = then(h)(x, t).unwrap();
            let e = choose |e: Snapshot| #[trigger] arrived(m, b, x, code, d, e, o2, u, to);
            ended_at(m,x,code,c,d,t);
            prepend_arrival(m,b,x,code,c,d,e,o2,u,to);
            assert(m.top<=x.l.regs.len()<=c.0.len());
            arrival_from_suffix(a,m,b,x,code,c,e,o2,u,to);
        }
    }
}

proof fn joined(a: Gen, m: Gen, b: Gen)
    requires entered(a, m), entered(m, b),
    ensures entered(a, b),
{
    assert forall |i: int| 0 <= i < a.code.len() implies #[trigger] b.code[i] == a.code[i] by {
        assert(m.code[i] == a.code[i]);
    }
    assert forall |i: int| 0 <= i < a.exits.len() implies #[trigger] b.exits[i] == a.exits[i] by {
        assert(m.exits[i] == a.exits[i]);
    }
    assert forall |i:int| a.scope.locals.len()<=i<b.scope.locals.len() implies a.top<=(#[trigger] b.scope.locals[i]).1 by {
        if i<m.scope.locals.len() { assert(b.scope.locals[i]==m.scope.locals[i]); }
    }
    assert forall |i:int| 0<=i<a.children.len() implies #[trigger] b.children[i]==a.children[i] by {
        assert(b.children[i]==m.children[i]);
    }
    assert forall |i:int| 0<=i<a.goto_sites.len() implies #[trigger] b.goto_sites[i]==a.goto_sites[i] by {
        assert(m.goto_sites[i]==a.goto_sites[i]);
    }
    assert forall |j: int| a.exits.len() <= j < b.exits.len() implies
        a.code.len() <= #[trigger] b.exits[j] < b.code.len() by {
        if j < m.exits.len() { assert(b.exits[j] == m.exits[j]); }
    }
}

proof fn no_statements(a: Gen, ss: Seq<Stmt>)
    requires sane(a),
    ensures entered(a, a), steps(a, a, upto(ss, a.scope, 0)),
{
    assert forall |x: Ctx, code: Seq<u32>, c: Snapshot, to: int|
        #[trigger] halts(a, a, x, code, c, to)
            && upto(ss, a.scope, 0)(x, store(a, x, c)).is_some() implies
        stepped(a, a, x, code, c, to, upto(ss, a.scope, 0)(x, store(a, x, c)).unwrap()) by {
        assert(ss.take(0) =~= Seq::<Stmt>::empty());
        let s = store(a, x, c);
        assert(stmt_run(ss.take(0), a.scope, x, s) == Some((a.scope, Outcome::Normal, s)));
        assert(upto(ss, a.scope, 0)(x, s) == Some((a.scope, Outcome::Normal, s)));
        stay(x.l, code, c);
        assert(arrived(a, a, x, code, c, c, Outcome::Normal, s, to));
        witness(a, a, x, code, c, c, Outcome::Normal, s, to);
        assert(stepped(a, a, x, code, c, to, (a.scope, Outcome::Normal, s)));
    }
}

proof fn marked_statement(a:Gen,st:Stmt)
    requires sane(a), st is Label,
    ensures entered(a,a), housed(a,a), steps(a,a,one(st,a.scope)),
{
    assert forall |x:Ctx,code:Seq<u32>,c:Snapshot,to:int| #[trigger] halts(a,a,x,code,c,to) implies
        stepped(a,a,x,code,c,to,one(st,a.scope)(x,store(a,x,c)).unwrap()) by {
        let s=store(a,x,c);
        assert(no_live_exit(s,s)) by { reveal(no_live_exit); }
        assert(one(st,a.scope)(x,s)==Some((a.scope,Outcome::Normal,s)));
        stay(x.l,code,c);
        assert(arrived(a,a,x,code,c,c,Outcome::Normal,s,to));
        witness(a,a,x,code,c,c,Outcome::Normal,s,to);
    }
}

// The linear certificate stops before the goto's CLOSE or JMP. The
// enclosing layout resolves the recorded site with its full jumping store.
#[verifier::spinoff_prover]
proof fn park_goto(a:Gen,b:Gen,site:goto_lowering::SiteOrigin,x:Ctx,code:Seq<u32>,c:Snapshot,to:int)
    requires halts(a,b,x,code,c,to), goto_lowering::goto_words(a,b,site.level as int,site.pc as int),
        site.top==a.top, b.goto_sites==a.goto_sites.push(site),
    ensures ran(a,b,x,code,c,to,Outcome::Goto(site.name,store(a,x,c)),store(a,x,c)),
{
    reveal(halts);
    reveal(aim);
    reveal(starts);
    reveal(wired);
    goto_lowering::goto_word_view(a,b,site.level as int,site.pc as int);
    assert(a.exits==b.exits) by { reveal(grows); reveal(later); }
    assert(a.top==b.top) by { reveal(grows); reveal(later); }
    let s=store(a,x,c);
    let o=Outcome::Goto(site.name,s);
    assert(code[site.pc as int]==b.code[site.pc as int]);
    if site.level<a.top { assert(code[c.3]==b.code[c.3] && tag(code[c.3])==54); }
    stay(x.l,code,c);
    assert(clip(s,a.top).locals =~= s.locals);
    assert(reached_with_locals(a,x,code,c,c,s,s.locals));
    reached_live_heap(a,x,code,c,c,s,s.locals);
    assert(b.goto_sites[a.goto_sites.len() as int]==site && goto_lowering::goto_entry(site)==c.3);
    witness(a,b,x,code,c,c,o,s,to);
}

#[verifier::spinoff_prover]
proof fn goto_statement(a:Gen,b:Gen,st:Stmt,site:goto_lowering::SiteOrigin)
    requires sane(a), st is Goto, st->Goto_0@==site.name,
        goto_lowering::goto_words(a,b,site.level as int,site.pc as int),
        site.top==a.top, b.goto_sites==a.goto_sites.push(site),
    ensures entered(a,b), housed(a,b), steps(a,b,one(st,a.scope)),
{
    goto_lowering::goto_word_view(a,b,site.level as int,site.pc as int);
    assert forall |x:Ctx,code:Seq<u32>,c:Snapshot,to:int| #[trigger] halts(a,b,x,code,c,to) implies
        stepped(a,b,x,code,c,to,one(st,a.scope)(x,store(a,x,c)).unwrap()) by {
        let s=store(a,x,c);
        let o=Outcome::Goto(site.name,s);
        assert(one(st,a.scope)(x,s)==Some((a.scope,o,s))) by {
            reveal(one); reveal(stmt_step); reveal_with_fuel(step_in,1);
        }
        park_goto(a,b,site,x,code,c,to);
    }
}

// One more statement after the first i.
proof fn one_more(a: Gen, m: Gen, b: Gen, ss: Seq<Stmt>, i: int)
    requires
        sane(a), 0 <= i < ss.len(), entered(a, m), entered(m, b), steps(a, m, upto(ss, a.scope, i)),
        steps(m, b, one(ss[i], m.scope)),
    ensures entered(a, b), steps(a, b, upto(ss, a.scope, i + 1)),
{
    let then = |h: Scope| one(ss[i], h);
    chained(a, m, b, upto(ss, a.scope, i), then);
    assert forall |x: Ctx, s: Store| #[trigger] upto(ss, a.scope, i + 1)(x, s)
        == chain(upto(ss, a.scope, i), then)(x, s) by {
        assert(ss.take(i + 1).drop_last() =~= ss.take(i));
        assert(ss.take(i + 1).last() == ss[i]);
    }
    assert(upto(ss, a.scope, i + 1) =~= chain(upto(ss, a.scope, i), then));
}

proof fn finished(a: Gen, b: Gen, body: Block)
    requires
        sane(a), entered(a, b), housed(a, b), steps(a, b, upto(body@, a.scope, body@.len() as int)),
    ensures runs(a,b,body_meaning(body,a.scope)),
{
    let act=body_meaning(body,a.scope);
    assert forall |x:Ctx,code:Seq<u32>,c:Snapshot,to:int| #[trigger] halts(a,b,x,code,c,to)
        && act(x,store(a,x,c)).is_some() implies
        ran(a,b,x,code,c,to,act(x,store(a,x,c)).unwrap().0,act(x,store(a,x,c)).unwrap().1) by {
        assert(body@.take(body@.len() as int) =~= body@);
        let s=store(a,x,c);
        let (_,o,t)=upto(body@,a.scope,body@.len() as int)(x,s).unwrap();
        assert(stepped(a,b,x,code,c,to,upto(body@,a.scope,body@.len() as int)(x,s).unwrap()));
        assert(act(x,s)==Some((o,t)));
    }
}

// A block with a label has no meaning.
proof fn unlabelled(a: Gen, b: Gen, body: Block)
    requires declares_label(body@),
    ensures runs(a, b, body_meaning(body, a.scope)),
{
}

// The statements that stay what one statement does.


proof fn declared_step(a: Gen, b: Gen, st: Stmt, names: Vec<String>, values: Vec<Expr>, close: Option<usize>)
    requires
        sane(a), st == if close.is_some() { Stmt::CloseLocal(names, values, close.unwrap()) } else { Stmt::Local(names, values) },
        entered(a, b), scoped(a, b, names@), a.exits == b.exits,
        if close.is_some() { steps(a,b,close_init(names@,values@,a.scope,close.unwrap())) }
        else { performs(a,b,declaration(names@,values@,a.scope)) },
    ensures steps(a, b, one(st, a.scope)),
{
    let act = one(st, a.scope);
    if close.is_some() {
        let init = close_init(names@,values@,a.scope,close.unwrap());
        assert(act =~= init);
        return;
    }
    assert forall |x: Ctx, code: Seq<u32>, c: Snapshot, to: int|
        #[trigger] halts(a, b, x, code, c, to)
            && act(x, store(a, x, c)).is_some() implies
        stepped(a, b, x, code, c, to, act(x, store(a, x, c)).unwrap()) by {
        plain(a, b, x, code, c, to);
        let s = store(a, x, c);
        assert(s.locals.len() == a.top);
        let n = a.scope.locals.len() as int;
        let locals = bound(a.scope, names@, a.top).locals;
        assert forall |i: int| 0 <= i < b.scope.locals.len() implies #[trigger] b.scope.locals[i] == locals[i] by {
            if i >= n {
                assert(b.scope.locals[n + (i - n)].0 == names@[i - n]);
            }
        }
        assert(b.scope.locals =~= locals);
        let init = declaration(names@, values@, a.scope);
        assert(init(x, s).is_some());
        let t = init(x, s).unwrap();
        assert(stmt_step(st, a.scope, x, s) == Some((bound(a.scope, names@, a.top), Outcome::Normal, t)));
        assert(act(x, s) == stmt_step(st, a.scope, x, s));
        let d = choose |d: Snapshot| #[trigger] ended(b, x, code, c, d, t);
        assert(arrived(a, b, x, code, c, d, Outcome::Normal, t, to));
    }
}

proof fn constructor_single_value(es:Seq<Expr>,g:Scope,x:Ctx,s:Store)
    requires es.len()==1, es[0] is Table, es[0]->Table_0@==seq![(None,Expr::Int(1))],
        s.id<usize::MAX, s.log.len()<usize::MAX,
    ensures ({
        let out=Some((seq![Value::Table(s.id)],Store {id:(s.id+1) as usize,
            log:s.log.push(Entry::Write {at:Address {table:s.id,key:Value::Int(1)},value:Value::Int(1)}),..s}));
        given(es,1,g,x,s)==out && argument_values(es,g,x,s)==out && evals(es,g,x,s)==out
    }),
{
    assert(es.last()==es[0] && es.drop_last() =~= Seq::<Expr>::empty());
    reveal(given);
    reveal(argument_values);
    reveal_with_fuel(evals,2);
    table_lowering::singleton_table_value(es[0]->Table_0@,g,x,s,1);
}

proof fn constructor_local_step(names:Vec<String>,es:Vec<Expr>,g:Scope,x:Ctx,s:Store,v:Value,t:Store)
    requires names@.len()==1, given(es@,1,g,x,s)==Some((seq![v],t)), t.locals==s.locals, no_live_exit(s,t),
    ensures stmt_step(Stmt::Local(names,es),g,x,s)==Some((bound(g,names@,s.locals.len() as int),
        Outcome::Normal,Store {locals:s.locals.push(v),..t})),
{
    assert(padded(seq![v],1) =~= seq![v]) by { reveal(padded); }
    let next=Store {locals:t.locals+padded(seq![v],1),..t};
    assert(next.locals =~= s.locals.push(v));
    assert(no_live_exit(s,next)) by { reveal(no_live_exit); }
    reveal(stmt_step);
    reveal(step_in);
}

#[verifier::spinoff_prover]
proof fn constructor_local_returned(body:Block,names:Vec<String>,es:Vec<Expr>,ret:Vec<Expr>,name:String,g:Scope,x:Ctx,s:Store)
    requires names@==seq![name], es@.len()==1, es@[0] is Table, es@[0]->Table_0@==seq![(None,Expr::Int(1))],
        ret@==seq![Expr::Var(name)], body@==seq![Stmt::Local(names,es),Stmt::Return(ret)],
        s.id<usize::MAX, s.log.len()<usize::MAX, s.locals.len()<usize::MAX, !close_pending(s.log,s.locals.len() as int),
    ensures ({
        let v=Value::Table(s.id);
        block_run(body,g,x,s)==Some((Outcome::Returned(seq![v],s.locals.push(v)),Store {
            id:(s.id+1) as usize,
            log:s.log.push(Entry::Write {at:Address {table:s.id,key:Value::Int(1)},value:Value::Int(1)}),..s
        }))
    }),
{
    let base=s.locals.len() as int;
    let (head,tail)=(Stmt::Local(names,es),Stmt::Return(ret));
    let v=Value::Table(s.id);
    let u=Store {id:(s.id+1) as usize,
        log:s.log.push(Entry::Write {at:Address {table:s.id,key:Value::Int(1)},value:Value::Int(1)}),..s};
    constructor_single_value(es@,g,x,s);
    assert(given(es@,1,g,x,s)==Some((seq![v],u)));
    let t=Store {locals:s.locals.push(v),..u};
    let h=bound(g,names@,base);
    assert(h.locals =~= g.locals.push((name,base as usize))) by { reveal(bound); }
    assert(lookup(h.locals,name@,h.locals.len())==Some(base as usize));
    bind::close_slots_after(s.log,u.log.last());
    assert(no_live_exit(s,u)) by { reveal(no_live_exit); }
    constructor_local_step(names,es,g,x,s,v,u);
    local_functions::return_bound(ret,name,h,x,t,base,v);
    singleton_run(head,g,x,s);
    assert(body@.drop_last() =~= seq![head]);
    reveal_with_fuel(stmt_run,1);
    reveal(linear_block_run);
    reveal(run_block);
    reveal(clip);
    assert(t.locals.take(base) =~= s.locals);
    assert(linear_block_run(body,g,x,s).is_some());
    linear_agrees(body,g,x,s);
}

#[verifier::spinoff_prover]
proof fn return_arrival(a:Gen,b:Gen,es:Seq<Expr>,closing:bool,x:Ctx,code:Seq<u32>,c:Snapshot,to:int,vs:Seq<Value>,t:Store)
    requires grows(a,b), halts(a,b,x,code,c,to), returned_values(a,b,es,closing),
        argument_values(es,a.scope,x,store(a,x,c))==Some((vs,t)),
    ensures ran(a,b,x,code,c,to,Outcome::Returned(vs,t.locals),t),
{
    plain(a,b,x,code,c,to);
    begins_frame(a.code.len() as int,b,x,code,c);
    let s=store(a,x,c);
    assert(s==store(b,x,c));
    args_locals(es,a.scope,x,s);
    let h=store_heap(t);
    let d=choose |d:Snapshot| #[trigger] return_trace(x.l,code,c,d,vs,h)
        && a.code.len()<=d.3<b.code.len() && d.0.len()==c.0.len()
        && return_bank(x.l,code,d,h).take(a.top)==t.locals;
    assert(t.locals.take(a.top) =~= t.locals);
    witness(a,b,x,code,c,d,Outcome::Returned(vs,t.locals),t,to);
}

#[verifier::spinoff_prover]
proof fn return_step(a: Gen, b: Gen, st: Stmt, es: Vec<Expr>,closing:bool)
    requires sane(a), st == Stmt::Return(es), grows(a, b), returned_values(a,b,es@,closing),
    ensures entered(a, b), steps(a, b, one(st, a.scope)),
{
    let act = one(st, a.scope);
    assert forall |x: Ctx, code: Seq<u32>, c: Snapshot, to: int|
        #[trigger] halts(a, b, x, code, c, to)
            && act(x, store(a, x, c)).is_some() implies
        stepped(a, b, x, code, c, to, act(x, store(a, x, c)).unwrap()) by {
        let s=store(a,x,c);
        assert(act(x,s)==stmt_step(st,a.scope,x,s));
        let (vs,t)=argument_values(es@,a.scope,x,s).unwrap();
        assert(act(x,s)==Some((a.scope,Outcome::Returned(vs,t.locals),t))) by {
            reveal(stmt_step); reveal_with_fuel(step_in,1);
        }
        return_arrival(a,b,es@,closing,x,code,c,to,vs,t);
    }
}

pub(super) open spec fn table_before_return(s:Store) -> Store {
    Store { id:(s.id+1) as usize,
        log:s.log.push(Entry::Write {at:Address {table:s.id,key:Value::Int(1)},value:Value::Int(1)}),..s }
}

pub(super) proof fn return_with_values(body:Block,es:Vec<Expr>,g:Scope,x:Ctx,s:Store,values:Seq<Value>,t:Store)
    requires body@==seq![Stmt::Return(es)], argument_values(es@,g,x,s)==Some((values,t)),
        s.locals.len()==t.locals.len(), !close_pending(s.log,s.locals.len() as int),
    ensures linear_block_run(body,g,x,s)==Some((Outcome::Returned(values,t.locals),t)),
        block_run(body,g,x,s)==Some((Outcome::Returned(values,t.locals),t)),
{
    let stmt=Stmt::Return(es);
    assert(stmt_step(stmt,g,x,s)==Some((g,Outcome::Returned(values,t.locals),t)));
    singleton_run(stmt,g,x,s);
    reveal(linear_block_run);
    reveal(run_block);
    reveal(clip);
    assert(t.locals.take(s.locals.len() as int) =~= t.locals);
    assert(linear_block_run(body,g,x,s).is_some());
    linear_agrees(body,g,x,s);
}

#[verifier::spinoff_prover]
pub(super) proof fn return_allocations(body:Block,es:Vec<Expr>,g:Scope,x:Ctx,s:Store)
    requires body@==seq![Stmt::Return(es)], es@.len()==2,
        es@[0] is Table, es@[0]->Table_0@==seq![(None,Expr::Int(1))], es@[1] is Function,
        s.id+1<usize::MAX, s.log.len()<usize::MAX, !close_pending(s.log,s.locals.len() as int),
        child_prototype::make_source_closure(x,table_before_return(s)).is_some(),
    ensures ({
        let (v,t)=child_prototype::make_source_closure(x,table_before_return(s)).unwrap();
        let out=Some((Outcome::Returned(seq![Value::Table(s.id),v],s.locals),t));
        linear_block_run(body,g,x,s)==out && block_run(body,g,x,s)==out
    }),
{
    let v=Value::Table(s.id);
    let (f,t)=child_prototype::make_source_closure(x,table_before_return(s)).unwrap();
    let vs=seq![v,f];
    table_lowering::singleton_table_value(es@[0]->Table_0@,g,x,s,1);
    assert(es@.drop_last() =~= seq![es@[0]] && es@.last()==es@[1]);
    assert(argument_values(es@,g,x,s)==Some((vs,t))) by {
        reveal(argument_values);
        reveal_with_fuel(evals,3);
    }
    return_with_values(body,es,g,x,s,vs,t);
}

proof fn assigned_step(a: Gen, b: Gen, st: Stmt, targets: Vec<Expr>, values: Vec<Expr>)
    requires
        sane(a), st == Stmt::Assign(targets, values), grows(a, b),
        performs(a, b, assignment(targets@, values@, a.scope)),
    ensures entered(a, b), steps(a, b, one(st, a.scope)),
{
    let act = one(st, a.scope);
    assert forall |x: Ctx, code: Seq<u32>, c: Snapshot, to: int|
        #[trigger] halts(a, b, x, code, c, to)
            && act(x, store(a, x, c)).is_some() implies
        stepped(a, b, x, code, c, to, act(x, store(a, x, c)).unwrap()) by {
        plain(a, b, x, code, c, to);
        let s = store(a, x, c);
        assert(stmt_step(st, a.scope, x, s) == kept(a.scope, normal(assignment(targets@, values@, a.scope)(x, s))));
        assert(act(x, s) == stmt_step(st, a.scope, x, s));
        assert(assignment(targets@, values@, a.scope)(x, s).is_some());
        let t = assignment(targets@, values@, a.scope)(x, s).unwrap();
        let d = choose |d: Snapshot| #[trigger] ended(b, x, code, c, d, t);
        assert(arrived(a, b, x, code, c, d, Outcome::Normal, t, to));
    }
}

#[verifier::spinoff_prover]
proof fn constructor_written(body:Block,targets:Vec<Expr>,es:Vec<Expr>,g:Scope,x:Ctx,s:Store,at:Address)
    requires body@==seq![Stmt::Assign(targets,es)], s.locals.len()<=usize::MAX,
        !close_pending(s.log,s.locals.len() as int), super::super::super::capture::open_below(s.log,s.locals.len() as int),
        assignment_places::target_places(targets@,g,x,s)==Some((seq![assignment_places::TargetPlace::Index(
            assignment_places::Operand::Saved(Value::Table(at.table)),assignment_places::Operand::Saved(at.key))],s)),
        targets@.len()==1,
        es@.len()==1, es@[0] is Table, es@[0]->Table_0@==seq![(None,Expr::Int(1))],
        s.id<usize::MAX, s.log.len()+1<usize::MAX, supported_key(at.key),
        !needs_field(Request::NewIndex,at,store_heap(Store {id:(s.id+1) as usize,
            log:s.log.push(Entry::Write {at:Address {table:s.id,key:Value::Int(1)},value:Value::Int(1)}),..s})),
    ensures block_run(body,g,x,s)==Some((Outcome::Normal,Store {
        id:(s.id+1) as usize,
        log:s.log.push(Entry::Write {at:Address {table:s.id,key:Value::Int(1)},value:Value::Int(1)})
            .push(Entry::Write {at,value:Value::Table(s.id)}),..s
    })),
{
    let v=Value::Table(s.id);
    let u=Store {id:(s.id+1) as usize,
        log:s.log.push(Entry::Write {at:Address {table:s.id,key:Value::Int(1)},value:Value::Int(1)}),..s};
    let r=Ref::Field(at);
    table_lowering::singleton_table_value(es@[0]->Table_0@,g,x,s,1);
    assert(eval(es@[0],g,x,s)==Some((v,u))) by { reveal_with_fuel(eval,1); }
    let q=assignment_places::TargetPlace::Index(assignment_places::Operand::Saved(Value::Table(at.table)),
        assignment_places::Operand::Saved(at.key));
    assignment_places::saved_index_resolves(x,u,at);
    assignment_places::assign_one_index(g,x,s,q,es@);
    let stamp=Entry::Write {at,value:v};
    let t=Store {log:u.log.push(stamp),..u};
    let h=write_index(x.l,Ref::Field(at),v,store_heap(u)).unwrap();
    let slots=super::super::super::capture::open_slots(u.log);
    super::super::super::capture::published(slots,u.locals);
    super::super::super::capture::refresh_published(slots,u.locals);
    assert(reply_store(u,h)==t);
    assert(put_ref(x,u,r,v)==Some(t));
    assignment_places::assignment_prepared(targets@,es@,g,x,s,seq![q],s);
    assert(assignment(targets@,es@,g)(x,s)==Some(t));
    bind::close_slots_after(s.log,u.log.last());
    bind::close_slots_after(u.log,stamp);
    assert(no_live_exit(s,t)) by { reveal(no_live_exit); }
    assert(stmt_step(Stmt::Assign(targets,es),g,x,s)==kept(g,normal(Some(t)))) by {
        reveal(stmt_step);
        reveal_with_fuel(step_in,1);
    }
    super::super::super::capture::open_after(s.log,u.log.last());
    super::super::super::capture::open_after(u.log,stamp);
    constructor_assignment_block(body,targets,es,g,x,s,t);
}

#[verifier::spinoff_prover]
proof fn constructor_assignment_block(body:Block,targets:Vec<Expr>,es:Vec<Expr>,g:Scope,x:Ctx,s:Store,t:Store)
    requires body@==seq![Stmt::Assign(targets,es)],
        stmt_step(Stmt::Assign(targets,es),g,x,s)==Some((g,Outcome::Normal,t)),
        s.locals.len()==t.locals.len()<=usize::MAX, !close_pending(s.log,s.locals.len() as int),
        super::super::super::capture::open_below(t.log,t.locals.len() as int),
    ensures block_run(body,g,x,s)==Some((Outcome::Normal,t)),
{
    let st=Stmt::Assign(targets,es);
    linear_step_agrees(st,g,x,s);
    singleton_source(body,st,g,x,s);
    ordinary_exit(body,g,x,s,g,Outcome::Normal,t);
    assert(no_live_exit(s,t)) by { reveal(step_in); reveal(stmt_step); }
    quiet_leave(s,t);
}

// A break is its pending jump. The CLOSE behind it is never reached.
// The words of a call's window compute what window states, and leave the
// machine with the store it states. The callee and arguments may be calls.
proof fn window_run(a: Gen, m: Gen, expr: Expr, base: int, argc: int, x: Ctx, code: Seq<u32>, c: Snapshot) -> (d: Snapshot)
    requires
        operands(a, m, expr, base, argc), 0 < argc, starts(a.code.len() as int, m, x, code, c),
        window(expr, a.scope, x, store(m, x, c)).is_some(),
    ensures
        ({
            let (vs, t) = window(expr, a.scope, x, store(m, x, c)).unwrap();
            argc == vs.len() && argc > 0 && holds(x, code, c, d, vs, base, m.code.len() as int) && reflects(m,x,d, t)
        }),
{
    let s = store(m, x, c);
    let (vs, t) = window(expr, a.scope, x, s).unwrap();
    match expr {
        Expr::Call(func, args, _) => {
            assert(!tail_open(args@));
            evals_head(*func, args@, a.scope, x, s);
            evals_len(seq![*func] + args@, a.scope, x, s);
            assert(computed(a, m, seq![*func] + args@, base));
        },
        Expr::Method(obj, key, args, _) => {
            let (receiver, before) = eval(*obj, a.scope, x, s).unwrap();
            let r = field(receiver, text(x.l, vstd::utf8::encode_utf8(key@))).unwrap();
            let (_, u) = read_ref(x, r, before).unwrap();
            evals_len(args@, a.scope, x, u);
            assert(selected(a, m, *obj, key@, args@, base));
        },
        _ => {},
    }
    choose|d: Snapshot| #[trigger] holds(x, code, c, d, vs, base, m.code.len() as int) && reflects(m,x,d, t)
}

proof fn prepare_input(a: Gen, m: Gen, expr: Expr, base: int, argc: int, x: Ctx, code: Seq<u32>, c: Snapshot)
    -> (o: (Snapshot, Snapshot, Option<OpenTop>, nat))
    requires
        operands(a, m, expr, base, argc), starts(a.code.len() as int, m, x, code, c), 0 <= base,
        window(expr, a.scope, x, store(m, x, c)).is_some(),
    ensures ({
        let (first, d, top, n) = o;
        let (vs, t) = window(expr, a.scope, x, store(m, x, c)).unwrap();
        &&& reaches(x.l, code, c, first) && open_run(x.l, first, code, None, n) == Some((d, top))
        &&& if argc==0 {
            n>0 && top==Some(written_top(base,x.l.regs.len() as int,vs)) && open_values(x.l,d,base,top.unwrap())==vs
        } else {
            n==0 && top.is_none() && argc==vs.len() && base+argc<=x.l.regs.len() && d.0.subrange(base,base+argc)==vs
        }
        &&& d.3 == m.code.len() && frame(x,c,d, base, 0, false)
        &&& 0<=base<x.l.regs.len() && vs.len()>0 && d.0[base]==vs[0]
        &&& reflects(m,x,d, t)
    }),
{
    let s = store(m, x, c);
    let (vs, t) = window(expr, a.scope, x, s).unwrap();
    assert(vs.len() > 0);
    if argc == 0 {
        let (first, d, n) = choose |p: Snapshot, q: Snapshot, n: nat| #[trigger] open_lands(m, x, code, c, p, q, n, (vs, t), base);
        let top=written_top(base,x.l.regs.len() as int,vs);
        assert(d.0.subrange(base,fixed_end(top,x.l.regs.len() as int))[0]==vs[0]);
        (first,d,Some(top),n)
    } else {
        let d = window_run(a, m, expr, base, argc, x, code, c);
        assert(d.0.subrange(base, base + argc) =~= vs);
        (d, d, None, 0)
    }
}

// The runtime's fixed result convention also consumes an open argument
// window. In that branch the entire adjacent unclosed run is one edge.
#[verifier::spinoff_prover]
#[verifier::rlimit(30)]
proof fn finish_call(a: Gen, m: Gen, b: Gen, expr: Expr, base: int, argc: int, count: int, x: Ctx, code: Seq<u32>, c: Snapshot,
                      results: Seq<Value>, h: Heap) -> (e: Snapshot)
    requires
        grows(a, m), operands(a, m, expr, base, argc), appended_word(m, b, 68, base, argc, count + 1, false), 0 <= count,
        starts(a.code.len() as int,b,x,code,c), a.top<=base, count>1 ==> base+count<=x.l.regs.len(),
        window(expr,a.scope,x,store(b,x,c)).is_some(),
        ({ let (vs,t)=window(expr,a.scope,x,store(b,x,c)).unwrap();
            ask(Request::Call(count),vs,store_heap(t))==Some((results,h)) }),
    ensures
        moved(x,code,c,e,b.code.len() as int,base), heap(x.l,e)==h, base+count<=x.l.regs.len()<=e.0.len(),
        reflects(b,x,e,reply_store(window(expr,a.scope,x,store(b,x,c)).unwrap().1,h)),
        forall |i: int| 0 <= i < count ==> #[trigger] e.0[base + i] == padded(results, count)[i],
{
    let s = store(b, x, c);
    earlier(a.code.len() as int, m, b, x, code, c);
    let (vs, t) = window(expr, a.scope, x, s).unwrap();
    let (first, d, top, n) = prepare_input(a, m, expr, base, argc, x, code, c);
    let end=b.code.len() as int;
    assert(code[d.3]==b.code[d.3]);
    assert(call_args(x.l,d,code,top)==Some(vs));
    reflected_heap(m,x,d,t);
    let e = if argc == 0 {
        let hi = top.unwrap();
        assert(close_open(x.l, d, code, hi).is_some());
        let e = close_open(x.l, d, code, hi).unwrap();
        answer_open(x.l, first, code, n, d, hi, e);
        e
    } else {
        assert(asks(x.l, d, code));
        answers(x.l, code, d);
        answered(x.l, d, code)
    };
    join(x.l,code,c,first,e);
    let dead=if let Some(hi)=top {hi.end} else {base+argc};
    assert(e==place_reply(x.l,d,base,count,dead,results,h));
    place_reply_current(m,x,d,t,base,count,dead,results,h);
    compose_frame(x,c,d,e,base,base,base);
    assert(moved(x,code,c,e,end,base));
    e
}

proof fn fixed_call_emitted(a: Gen, b: Gen, expr: Expr, base: int, count: int)
    requires a.top <= base, 0 <= count && base + count <= b.stack, expr is Call || expr is Method,
        calls_with(a, b, expr, base, 68, count + 1, false),
    ensures closed_values(a.code.len() as int, b, |x: Ctx, s: Store| fixed_values(expr, count, a.scope, x, s), base),
{
    let meaning = |x: Ctx, s: Store| fixed_values(expr, count, a.scope, x, s);
    let start = a.code.len() as int;
    let (m, argc) = choose|m: Gen, argc: int| #[trigger] operands(a, m, expr, base, argc) && grows(a, m)
        && appended_word(m, b, 68, base, argc, count + 1, false);
    assert forall |x: Ctx, code: Seq<u32>, c: Snapshot| #[trigger] starts(start, b, x, code, c)
        && meaning(x, store(b, x, c)).is_some() implies exists |e: Snapshot| #[trigger] holds(x, code, c, e,
            meaning(x, store(b, x, c)).unwrap().0, base, b.code.len() as int)
            && reflects(b,x,e, meaning(x, store(b, x, c)).unwrap().1) by {
        let s = store(b, x, c);
        let (in_args, t) = window(expr, a.scope, x, s).unwrap();
        let (vs, h) = fixed_reply(x, in_args, t, count).unwrap();
        let e = finish_call(a,m,b,expr,base,argc,count,x,code,c,vs,h);
        let out = meaning(x, s).unwrap();
        assert(holds(x, code, c, e, out.0, base, b.code.len() as int));
        assert(reflects(b,x,e, out.1));
    }
}

// Expose the prepared operands without asking for an all-results reply
// inside the fixed window. The enclosing open consumer chooses its model.
pub(super) proof fn open_call_input(a:Gen,b:Gen,e:Expr,base:int,x:Ctx,code:Seq<u32>,c:Snapshot)
    -> (r:(Snapshot,Snapshot,Option<OpenTop>,nat))
    requires a.top<=base, calls_with(a,b,e,base,68,0,false), starts(a.code.len() as int,b,x,code,c),
        call_window(e,a.scope,x,store(a,x,c)).is_some(),
    ensures ({
        let (first,d,top,n)=r;
        let (args,s)=call_window(e,a.scope,x,store(a,x,c)).unwrap();
        &&& reaches(x.l,code,c,first) && open_run(x.l,first,code,None,n)==Some((d,top))
        &&& d.3==b.code.len()-1 && a_of(code[d.3])==base && c_of(code[d.3])==0
        &&& call_args(x.l,d,code,top)==Some(args)
        &&& heap(x.l,d)==store_heap(s) && reflects(b,x,d,s)
        &&& frame(x,c,d,base,0,false)
    }),
{
    let start=a.code.len() as int;
    let (m,k)=choose |m:Gen,k:int| #[trigger] operands(a,m,e,base,k) && grows(a,m)
        && appended_word(m,b,68,base,k,0,false);
    grown(a,m,b);
    earlier(start,m,b,x,code,c);
    let (first,d,top,n)=prepare_input(a,m,e,base,k,x,code,c);
    assert(code[d.3]==b.code[d.3]);
    let (args,s)=call_window(e,a.scope,x,store(a,x,c)).unwrap();
    reflected_heap(m,x,d,s);
    assert(call_args(x.l,d,code,top)==Some(args));
    (first,d,top,n)
}

proof fn open_call_emitted(a: Gen, b: Gen, expr: Expr, base: int)
    requires a.top <= base < b.stack, expr is Call || expr is Method, calls_with(a, b, expr, base, 68, 0, false),
    ensures open_yields(a.code.len() as int, b, |x: Ctx, s: Store| eval_all(expr, a.scope, x, s), base),
{
    let start = a.code.len() as int;
    let (m, argc) = choose|m: Gen, argc: int| #[trigger] operands(a, m, expr, base, argc) && grows(a, m)
        && appended_word(m, b, 68, base, argc, 0, false);
    assert forall |x: Ctx, code: Seq<u32>, c: Snapshot| #[trigger] starts(start, b, x, code, c)
        && eval_all(expr, a.scope, x, store(b, x, c)).is_some() implies
        exists |first: Snapshot, f: Snapshot, n: nat| #[trigger] open_lands(b, x, code, c, first, f, n,
            eval_all(expr, a.scope, x, store(b, x, c)).unwrap(), base) by {
        let s = store(b, x, c);
        let out = eval_all(expr, a.scope, x, s).unwrap();
        let (vs, t) = window(expr, a.scope, x, s).unwrap();
        earlier(start, m, b, x, code, c);
        let (first, d, top, n) = prepare_input(a, m, expr, base, argc, x, code, c);
        assert(code[d.3] == b.code[d.3]);
        assert(call_args(x.l,d,code,top)==Some(vs));
        reflected_heap(m,x,d,t);
        let (_,h)=ask(Request::CallAll,vs,store_heap(t)).unwrap();
        let (f,hi)=open_step(x.l,d,code,top).unwrap();
        open_run_extend(x.l,first,code,None,n,d,top,f,hi);
        place_reply_current(m,x,d,t,base,out.0.len() as int,base,out.0,h);
        open_reconstruct(x.l,f,base,out.0);
        compose_frame(x,c,d,f,base,base,base);
        assert(open_lands(b, x, code, c, first, f, (n + 1) as nat, out, base));
    }
}

#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
proof fn call_step(a: Gen, b: Gen, st: Stmt, expr: Expr)
    requires
        sane(a), st == Stmt::Call(expr), grows(a, b), calls_with(a, b, expr, a.top as int, 68, 1, false),
    ensures entered(a, b), steps(a, b, one(st, a.scope)),
{
    let act = one(st, a.scope);
    assert forall |x: Ctx, code: Seq<u32>, c: Snapshot, to: int|
        #[trigger] halts(a, b, x, code, c, to)
            && act(x, store(a, x, c)).is_some() implies
        stepped(a, b, x, code, c, to, act(x, store(a, x, c)).unwrap()) by {
        plain(a, b, x, code, c, to);
        let s = store(a, x, c);
        assert(act(x, s) == stmt_step(st, a.scope, x, s));
        let base = a.top as int;
        let (m, argc) = choose|m: Gen, argc: int| #[trigger] operands(a, m, expr, base, argc) && grows(a, m)
            && appended_word(m, b, 68, base, argc, 1, false);
        earlier(a.code.len() as int, m, b, x, code, c);
        assert(store(m, x, c) == s);
        let (vs, u) = window(expr, a.scope, x, s).unwrap();
        let (results, h) = ask(Request::Call(0), vs, store_heap(u)).unwrap();
        let e = finish_call(a, m, b, expr, base, argc, 0, x, code, c, results, h);
        let t=called(expr,a.scope,x,s).unwrap();
        assert(reflects(b,x,e,t));
        assert(ended(b, x, code, c, e, t));
        assert(arrived(a, b, x, code, c, e, Outcome::Normal, t, to));
        witness(a, b, x, code, c, e, Outcome::Normal, t, to);
    }
}

// eval of a call is one request after its window.
proof fn window_value(e: Expr, g: Scope, x: Ctx, s: Store)
    requires e is Call || e is Method,
    ensures eval(e, g, x, s) == match window(e, g, x, s) {
        Some((vs, t)) => requested(vs, x, t),
        None => None,
    },
{
}

proof fn evals_head(head: Expr, rest: Seq<Expr>, g: Scope, x: Ctx, s: Store)
    ensures evals(seq![head] + rest, g, x, s) == match eval(head, g, x, s) {
        Some((f, t)) => match evals(rest, g, x, t) {
            Some((vs, u)) => Some((seq![f] + vs, u)),
            None => None,
        },
        None => None,
    },
    decreases rest.len(),
{
    let all = seq![head] + rest;
    if rest.len() == 0 {
        assert(all.drop_last() =~= Seq::<Expr>::empty());
        assert(all.last() == head);
        assert(evals(Seq::<Expr>::empty(), g, x, s) == Some((Seq::<Value>::empty(), s)));
        if let Some((f, t)) = eval(head, g, x, s) {
            assert(evals(rest, g, x, t) == Some((Seq::<Value>::empty(), t)));
            assert(Seq::<Value>::empty().push(f) =~= seq![f] + Seq::<Value>::empty());
        }
    } else {
        assert(all.drop_last() =~= seq![head] + rest.drop_last());
        assert(all.last() == rest.last());
        evals_head(head, rest.drop_last(), g, x, s);
        if let Some((f, t)) = eval(head, g, x, s) {
            if let Some((vs, u)) = evals(rest.drop_last(), g, x, t) {
                if let Some((v, w)) = eval(rest.last(), g, x, u) {
                    assert((seq![f] + vs).push(v) =~= seq![f] + vs.push(v));
                }
            }
        }
    }
}

// The words `call` emits with C=2 leave that value in the base register. The
// machine answers a CALL without touching registers below A, which is the real
// machine only while no closure holds a local.
proof fn call_value(a: Gen, b: Gen, expr: Expr, base: int)
    requires sane(a), grows(a, b), a.top <= base, calls_with(a, b, expr, base, 68, 2, false),
    ensures yields(a.code.len() as int, b, meaning(expr, a.scope), base, base, false),
{
    let start = a.code.len() as int;
    assert forall |x: Ctx, code: Seq<u32>, c: Snapshot| #[trigger] starts(start, b, x, code, c)
        && meaning(expr, a.scope)(x, store(b, x, c)).is_some() implies
        exists |d: Snapshot| #[trigger] lands(b, x, code, c, meaning(expr, a.scope)(x, store(b, x, c)).unwrap(),
            d, base, base, false) by {
        let s = store(b, x, c);
        let (m, argc) = choose|m: Gen, argc: int| #[trigger] operands(a, m, expr, base, argc) && grows(a, m)
            && appended_word(m, b, 68, base, argc, 2, false);
        earlier(start, m, b, x, code, c);
        let (vs, u) = window(expr, a.scope, x, s).unwrap();
        window_value(expr, a.scope, x, s);
        let (results, h) = ask(Request::Call(1), vs, store_heap(u)).unwrap();
        let e = finish_call(a, m, b, expr, base, argc, 1, x, code, c, results, h);
        let out = meaning(expr, a.scope)(x, s).unwrap();
        assert(padded(results, 1)[0] == out.0);
        assert(e.0[base + 0] == padded(results, 1)[0]);
        assert(e.0[base] == out.0);
        assert(reflects(b,x,e,out.1));
        assert(lands(b, x, code, c, out, e, base, base, false));
    }
}

// The call arm of `expression`.
pub(crate) proof fn called_value(a: Gen, begin: Gen, b: Gen, e: Expr, dest: int)
    requires
        grows(a, begin), a.code == begin.code, a.top <= dest, e is Call || e is Method,
        calls_with(begin, b, e, dest, 68, 2, false), grows(begin, b),
    ensures grows(a, b), emits(a, b, e, dest, dest, false),
{
    grown(a, begin, b);
    call_value(begin, b, e, dest);
}

// `f() + g()` up to the operator: the second call sees the heap the first
// one left, and the first result stays below its window.
proof fn two_values(a: Gen, m: Gen, b: Gen, first: Expr, second: Expr, base: int)
    requires
        sane(a), grows(a, m), grows(m, b), a.top <= base < 254,
        calls_with(a, m, first, base, 68, 2, false), calls_with(m, b, second, base + 1, 68, 2, false),
    ensures paired(a.code.len() as int, b, meaning(first, a.scope), meaning(second, a.scope), base, base + 1, base),
{
    call_value(a, m, first, base);
    call_value(m, b, second, base + 1);
    pair(a.code.len() as int, m, b, meaning(first, a.scope), meaning(second, a.scope), base, base + 1,
        base, base + 1, base);
}

// `1(2); 3(4)` computed: the second request sees the heap the first one left.
#[verifier::spinoff_prover]
proof fn two_requests(first: Stmt, second: Stmt, ss: Seq<Stmt>, g: Scope, x: Ctx, s: Store,
                      two: Vec<Expr>, four: Vec<Expr>, h: Heap, k: Heap)
    requires
        first == Stmt::Call(Expr::Call(Box::new(Expr::Int(1)), two, 1)), two@ == seq![Expr::Int(2)],
        second == Stmt::Call(Expr::Call(Box::new(Expr::Int(3)), four, 1)), four@ == seq![Expr::Int(4)],
        ss == seq![first, second],
        ask(Request::Call(0),seq![Value::Int(1),Value::Int(2)],store_heap(s))==Some((Seq::<Value>::empty(),h)),
        ask(Request::Call(0), seq![Value::Int(3), Value::Int(4)], h) == Some((Seq::<Value>::empty(), k)),
        super::super::capture::open_below(s.log,s.locals.len() as int),
    ensures stmt_run(ss, g, x, s)==Some((g,Outcome::Normal,reply_store(reply_store(s,h),k))),
{
    let t=reply_store(s,h);
    republish_reply(s,h);
    one_request(1, 2, two, g, x, s, h);
    one_request(3, 4, four, g, x, t, k);
    assert(no_live_exit(s,t)) by { reveal(no_live_exit); }
    assert(no_live_exit(t,reply_store(t,k))) by {
        reveal(no_live_exit);
    }
    assert(ss.drop_last() =~= seq![first]);
    assert(seq![first].drop_last() =~= Seq::<Stmt>::empty());
    assert(stmt_run(Seq::<Stmt>::empty(), g, x, s) == Some((g, Outcome::Normal, s)));
    assert(seq![first].last() == first);
    assert(stmt_step(first, g, x, s) == Some((g, Outcome::Normal, t)));
    assert(stmt_run(seq![first], g, x, s) == Some((g, Outcome::Normal, t)));
    assert(ss.last() == second);
    assert(stmt_step(second,g,x,t)==Some((g,Outcome::Normal,reply_store(t,k))));
}

proof fn one_request(f: i64, v: i64, args: Vec<Expr>, g: Scope, x: Ctx, s: Store, h: Heap)
    requires
        args@ == seq![Expr::Int(v)],
        ask(Request::Call(0),seq![Value::Int(f),Value::Int(v)],store_heap(s))==Some((Seq::<Value>::empty(),h)),
    ensures called(Expr::Call(Box::new(Expr::Int(f)),args,1),g,x,s)==Some(reply_store(s,h)),
{
    let es = seq![Expr::Int(f)] + args@;
    assert(es.drop_last() =~= seq![Expr::Int(f)]);
    assert(es.drop_last().drop_last() =~= Seq::<Expr>::empty());
    assert(eval(Expr::Int(f), g, x, s) == Some((Value::Int(f), s)));
    assert(eval(Expr::Int(v), g, x, s) == Some((Value::Int(v), s)));
    assert(evals(Seq::<Expr>::empty(), g, x, s) == Some((Seq::<Value>::empty(), s)));
    assert(es.drop_last().last() == Expr::Int(f));
    assert(evals(es.drop_last(), g, x, s) == Some((seq![Value::Int(f)], s)));
    assert(es.last() == Expr::Int(v));
    assert(args@[0] == Expr::Int(v));
    assert(args@.drop_last() =~= Seq::<Expr>::empty());
    assert(argument_values(args@, g, x, s) == Some((seq![Value::Int(v)], s)));
    assert(seq![Value::Int(f)] + seq![Value::Int(v)] =~= seq![Value::Int(f), Value::Int(v)]);
}

// `f()` with no arguments that the world answers with one value.
proof fn answered_call(f: i64, e: Expr, args: Vec<Expr>, g: Scope, x: Ctx, s: Store, h: Heap, v: Value)
    requires
        e == Expr::Call(Box::new(Expr::Int(f)), args, 1), args@ == Seq::<Expr>::empty(),
        ask(Request::Call(1),seq![Value::Int(f)],store_heap(s))==Some((seq![v],h)),
    ensures eval(e,g,x,s)==Some((v,reply_store(s,h))),
{
    assert(eval(Expr::Int(f), g, x, s) == Some((Value::Int(f), s)));
    assert(argument_values(args@, g, x, s) == Some((Seq::<Value>::empty(), s)));
    assert(seq![Value::Int(f)] + Seq::<Value>::empty() =~= seq![Value::Int(f)]);
    assert(call_window(e, g, x, s) == Some((seq![Value::Int(f)], s)));
    assert(eval(e, g, x, s) == requested(seq![Value::Int(f)], x, s));
}

// `x = f() <op> g()` with a local x: the second request sees the heap the first
// one left, and the store goes to x after both.
proof fn two_operands(op: &'static str, e: Expr, first: Expr, second: Expr, none: Vec<Expr>, no: Vec<Expr>,
                      targets: Seq<Expr>, values: Seq<Expr>, g: Scope, x: Ctx, s: Store, h: Heap, k: Heap,
                      v: Value, w: Value)
    requires
        first == Expr::Call(Box::new(Expr::Int(1)), none, 1), none@ == Seq::<Expr>::empty(),
        second == Expr::Call(Box::new(Expr::Int(2)), no, 1), no@ == Seq::<Expr>::empty(),
        e == Expr::Binary(op, Box::new(first), Box::new(second), None), !logical(op@), operate(op@, v, w).is_some(),
        targets.len() == 1, targets[0] is Var, slot(targets[0]->Var_0@, g) == Some(0usize), s.locals.len() > 0,
        values == seq![e],
        super::super::capture::open_below(s.log,s.locals.len() as int),
        ask(Request::Call(1),seq![Value::Int(1)],store_heap(s))==Some((seq![v],h)),
        ask(Request::Call(1),seq![Value::Int(2)],h)==Some((seq![w],k)),
    ensures assignment(targets,values,g)(x,s)==Some(put(reply_store(reply_store(s,h),k),Ref::Slot(0),operate(op@,v,w).unwrap())),
{
    let t=reply_store(s,h);
    let u=reply_store(t,k);
    republish_reply(s,h);
    let r = operate(op@, v, w).unwrap();
    answered_call(1, first, none, g, x, s, h, v);
    answered_call(2, second, no, g, x, t, k, w);
    folding::unfolded_atom(second);
    assert(folding::unfolded_number(second).is_none());
    call_operand_is_value(first,g);
    assert(op@!=".."@) by { words(); }
    assert(binary_effect(x,op@,v,w,u)==Some((r,u)));
    assert(eval(e,g,x,s)==combine_operand(op@,first,v,second,g,x,t));
    assert(eval(e,g,x,s)==Some((r,u)));
    assert(values.drop_last() =~= Seq::<Expr>::empty() && values.last()==e);
    assert(given(values,1,g,x,s)==Some((seq![r],u)));
    assert(padded(seq![r],1) =~= seq![r]);
    assignment_places::assign_one_local(targets,values,g,x,s,0);
}

#[verifier::spinoff_prover]
#[verifier::rlimit(30)]
fn non_table_nil_write(Ghost(x):Ghost<Ctx>,Ghost(h):Ghost<Heap>,Ghost(after):Ghost<Heap>)
    requires super::super::super::capture::open_slots(h.log)==Set::empty(), h.open==Map::empty(), h.log==after.log,
        ask(Request::NewIndex,seq![Value::Bool(false),Value::Nil,Value::Int(7)],h)
            ==Some((Seq::<Value>::empty(),after)),
{
    let name="t".to_string();
    let obj=Expr::Var("t".to_string());
    let ghost a=obj;
    let target=Expr::Index(Box::new(obj),Box::new(Expr::Nil));
    let vals=vec![Expr::Int(7)];
    let targets=vec![target];
    let ghost refs0=targets@;
    let ghost vs0=vals@;
    let st=Stmt::Assign(targets,vals);
    proof {
        reveal_strlit("t");
        let g=Scope { locals:seq![(name,0usize)],vararg:None,fixed:0,flags:0 };
        let s=Store { locals:seq![Value::Bool(false)],outside:h.outside,log:h.log,id:h.id };
        let out=reply_store(s,after);
        let r=Ref::Index(Value::Bool(false),Value::Nil);
        assert(variable("t"@,g.locals,x,s)==Some(Ref::Slot(0)));
        assert(place_of(a,g,x,s)==Some((Ref::Slot(0),s)));
        assert(eval(a,g,x,s)==Some((Value::Bool(false),s)));
        local_operand(a,g);
        literal_no_slot(Expr::Nil,g);
        assert(slot("t"@,g)==Some(0usize));
        assert(operand_read(a,g,s,Value::Bool(false))==Value::Bool(false));
        assert(operand_read(Expr::Nil,g,s,Value::Nil)==Value::Nil);
        assert(store_heap(s)==h) by {
            reveal(store_heap);
            super::super::super::capture::published(Set::empty(),s.locals);
            assert(store_heap(s).open =~= Map::empty());
        }
        assignment_places::index_assignment(refs0,vs0,g,x,s,a,Expr::Nil,
            Value::Bool(false),Value::Nil,Value::Int(7),s,s,s);
        assert(put_ref(x,s,r,Value::Int(7))==Some(out));
        assert(registrations(s)==registrations(out)) by { reveal(registrations); };
        assert(no_live_exit(s,out)) by { reveal(no_live_exit); };
        assert(stmt_step(st,g,x,s)==Some((g,Outcome::Normal,out))) by {
            assert(assignment(refs0,vs0,g)(x,s)==Some(out));
        };
    }
}

// `local y = t[f()]`: the table is found first and read in the heap f left.
proof fn keyed_by_call(e: Expr, key: Expr, table: Expr, none: Vec<Expr>, g: Scope, x: Ctx, s: Store, h: Heap,
                       id: usize, v: Value)
    requires
        key == Expr::Call(Box::new(Expr::Int(1)), none, 1), none@ == Seq::<Expr>::empty(),
        e == Expr::Index(Box::new(table), Box::new(key)), table is Var, slot(table->Var_0@, g) == Some(0usize),
        g.vararg is None, s.locals.len() > 0, s.locals[0] == Value::Table(id), v == Value::Int(5),
        reply_store(s,h).locals.len()>0, reply_store(s,h).locals[0]==Value::Table(id),
        ask(Request::Call(1),seq![Value::Int(1)],store_heap(s))==Some((seq![v],h)),
    ensures place_of(e,g,x,s)==Some((Ref::Field(Address {table:id,key:v}),reply_store(s,h))),
        eval(e,g,x,s)==read_ref(x,Ref::Field(Address {table:id,key:v}),reply_store(s,h)),
{
    let t=reply_store(s,h);
    answered_call(1, key, none, g, x, s, h, v);
    assert(place_of(table, g, x, s) == Some((Ref::Slot(0), s)));
    assert(eval(table, g, x, s) == Some((Value::Table(id), s)));
    local_operand(table,g);
    assert(!hidden(table, g));
    assert(!pending(table, key, g, x));
    assert(supported_key(v)) by { reveal(supported_key); }
    let at = Address { table: id, key: v };
    assert(place_of(e, g, x, s) == Some((Ref::Field(at), t)));
    assert(eval(e, g, x, s) == read_ref(x, Ref::Field(at), t));
}

// `t[f()] = g()`: both requests happen once, in that order. The field
// store uses the key from f and the first result and heap from g.
proof fn assigned_by_calls(targets: Seq<Expr>, values: Seq<Expr>, table: Expr, f: Expr, rhs: Expr,
                           no_f: Vec<Expr>, no_g: Vec<Expr>, g: Scope, x: Ctx, s: Store, h: Heap, k: Heap,
                           id: usize, v: Value)
    requires
        f == Expr::Call(Box::new(Expr::Int(1)), no_f, 1), no_f@ == Seq::<Expr>::empty(),
        rhs == Expr::Call(Box::new(Expr::Int(2)), no_g, 1), no_g@ == Seq::<Expr>::empty(),
        targets == seq![Expr::Index(Box::new(table), Box::new(f))], values == seq![rhs],
        table is Var, slot(table->Var_0@, g) == Some(0usize), g.vararg is None,
        s.locals.len() > 0, s.locals[0] == Value::Table(id),
        super::super::capture::open_below(s.log,s.locals.len() as int),
        ask(Request::Call(1),seq![Value::Int(1)],store_heap(s))==Some((seq![Value::Int(5)],h)),
        ask(Request::Call(1),seq![Value::Int(2)],h)==Some((seq![v],k)),
        reply_store(reply_store(s,h),k).locals[0]==Value::Table(id),
    ensures assignment(targets,values,g)(x,s)==put_ref(x,reply_store(reply_store(s,h),k),
        Ref::Field(Address {table:id,key:Value::Int(5)}),v),
{
    let t=reply_store(s,h);
    let u=reply_store(t,k);
    republish_reply(s,h);
    answered_call(1,f,no_f,g,x,s,h,Value::Int(5));
    answered_call(2,rhs,no_g,g,x,t,k,v);
    local_operand(table,g);
    assert(place_of(table,g,x,s)==Some((Ref::Slot(0),s)));
    assert(eval(table,g,x,s)==Some((Value::Table(id),s)));
    call_operand_is_value(f,g);
    assert(!hidden(table,g) && captured_receiver(table,g,x).is_none());
    assignment_places::index_assignment(targets,values,g,x,s,table,f,Value::Table(id),Value::Int(5),v,s,t,u);
}

proof fn break_step(a: Gen, b: Gen, st: Stmt)
    requires
        sane(a), st == Stmt::Break, sane(b), a.code.len() <= usize::MAX, b.code.len() == a.code.len() + 2,
        prefix(a.code, b.code), tag(b.code[a.code.len() as int]) == 56,
        prefix(a.constants, b.constants), prefix(a.captured, b.captured), b.children==a.children,
        a.outer == b.outer, a.scope == b.scope,
        a.top == b.top, a.stack <= b.stack, b.exits == a.exits.push(a.code.len() as usize),
        a.goto_sites==b.goto_sites,
    ensures entered(a, b), steps(a, b, one(st, a.scope)),
{
    let at = a.code.len() as int;
    let n = a.exits.len() as int;
    assert forall |i: int| 0 <= i < a.code.len() implies #[trigger] b.code[i] == a.code[i] by {}
    let act = one(st, a.scope);
    assert forall |x: Ctx, code: Seq<u32>, c: Snapshot, to: int|
        #[trigger] halts(a, b, x, code, c, to)
            && act(x, store(a, x, c)).is_some() implies
        stepped(a, b, x, code, c, to, act(x, store(a, x, c)).unwrap()) by {
        let s = store(a, x, c);
        assert(act(x, s) == Some((a.scope, Outcome::Broke(s.locals), s)));
        assert(b.exits[n] == at);
        assert(jumps_to(code, b.exits[n] as int, to));
        jump_step(x.l, code, c, to);
        let d: Snapshot = (c.0, c.1, c.2, to);
        assert(clip(s, a.top).locals =~= s.locals);
        assert(store(a, x, d) == s);
        assert(arrived(a, b, x, code, c, d, Outcome::Broke(s.locals), s, to));
    }
}

#[verifier::spinoff_prover]
proof fn emitted_break(a:Gen,p:Gen,q:Gen,b:Gen,st:Stmt)
    requires sane(a), st is Break, pushed(a,p,p.code.last()), tag(p.code.last())==56,
        emitted(p,q,54,0,1,0,false), q.children==p.children, p.children==a.children,
        b==(Gen {exits:a.exits.push(a.code.len() as usize),..q}), a.code.len()<=usize::MAX,
    ensures entered(a,b), housed(a,b), steps(a,b,one(st,a.scope)), closure_extension(a,b),
{
    grown(a,p,q);
    assert(q.code[a.code.len() as int]==p.code.last());
    break_step(a,b,st);
}

// A loop that ends does so the same way with more tests allowed.
proof fn same_loop(test: Expr, g: Scope, round: spec_fn(Store) -> Run, m: nat, n: nat, x: Ctx, s: Store)
    requires whirl(test, g, round, m, x, s).is_some(), whirl(test, g, round, n, x, s).is_some(),
    ensures whirl(test, g, round, m, x, s) == whirl(test, g, round, n, x, s),
    decreases m,
{
    let out = meaning(test, g)(x, s).unwrap();
    if live(out.0) && round(out.1).unwrap().0 is Normal {
        same_loop(test, g, round, (m - 1) as nat, (n - 1) as nat, x, round(out.1).unwrap().1);
    }
}

proof fn whirl_iterates(test: Expr, body: Block, g: Scope, n: nat, x: Ctx, s: Store)
    ensures whirl(test, g, rounds(body, g, x), n, x, s) == iterated(test,body,g,n,x,s),
    decreases n,
{
    let round = rounds(body, g, x);
    if n > 0 {
        if let Some((v, t)) = meaning(test, g)(x, s) {
            if live(v) {
                assert(round(t) == block_meaning(body, g)(x, t));
                if round(t).is_some() && round(t).unwrap().0 is Normal {
                    whirl_iterates(test, body, g, (n - 1) as nat, x, round(t).unwrap().1);
                }
            }
        }
    }
}

// Words that keep the frame and perform a store change make a statement.
proof fn same_scope(a: Gen, b: Gen, st: Stmt, whole: Blocks)
    requires
        sane(a), widened(a, b), runs(a, b, whole),
        forall |x: Ctx, s: Store| stmt_step(st, a.scope, x, s).is_some() ==>
            #[trigger] stmt_step(st, a.scope, x, s) == kept(a.scope, whole(x, s)),
    ensures steps(a, b, one(st, a.scope)),
{
    let act = one(st, a.scope);
    assert forall |x: Ctx, code: Seq<u32>, c: Snapshot, to: int|
        #[trigger] halts(a, b, x, code, c, to)
            && act(x, store(a, x, c)).is_some() implies
        stepped(a, b, x, code, c, to, act(x, store(a, x, c)).unwrap()) by {
        let s = store(a, x, c);
        assert(act(x, s) == stmt_step(st, a.scope, x, s));
        assert(stmt_step(st, a.scope, x, s) == kept(a.scope, whole(x, s)));
        assert(whole(x, s).is_some());
        let (o, t) = whole(x, s).unwrap();
        let d = choose |d: Snapshot| #[trigger] arrived(a, b, x, code, c, d, o, t, to);
        assert(arrived(a, b, x, code, c, d, o, t, to));
    }
}

proof fn do_step(a: Gen, b: Gen, st: Stmt, body: Block)
    requires sane(a), st == Stmt::Do(body), widened(a, b), runs(a, b, block_meaning(body, a.scope)),
    ensures steps(a, b, one(st, a.scope)),
{
    same_scope(a, b, st, block_meaning(body, a.scope));
}

proof fn chosen_first(bs: Seq<(Expr, Block)>, fallback: Block, g: Scope, x: Ctx, s: Store)
    ensures
        chosen(bs, fallback, g, x, s) == match first_true(bs, g, x, s) {
            Some((i,t)) => linear_block_run(if i<bs.len() {bs[i].1} else {fallback},g,x,t),
            None => None,
        },
        first_true(bs, g, x, s).is_some() ==> 0 <= first_true(bs, g, x, s).unwrap().0 <= bs.len(),
    decreases bs.len(),
{
    selected_branch(bs, fallback, g, x, s);
    if bs.len() > 0 {
        if let Some((v, t)) = meaning(bs[0].0, g)(x, s) {
            if !live(v) {
                assert(chosen(bs, fallback, g, x, s) == chosen(bs.skip(1), fallback, g, x, t));
                chosen_first(bs.skip(1), fallback, g, x, t);
            }
        }
    }
}

proof fn if_step(a: Gen, b: Gen, st: Stmt, branches: Vec<(Expr, Block)>, fallback: Block)
    requires
        sane(a), st == Stmt::If(branches, fallback), widened(a, b), runs(a, b, choice(branches@, fallback, a.scope)),
    ensures steps(a, b, one(st, a.scope)),
{
    assert forall |x: Ctx, s: Store| stmt_step(st, a.scope, x, s).is_some() implies
        #[trigger] stmt_step(st, a.scope, x, s) == kept(a.scope, choice(branches@, fallback, a.scope)(x, s)) by {
        chosen_first(branches@, fallback, a.scope, x, s);
    }
    same_scope(a, b, st, choice(branches@, fallback, a.scope));
}

proof fn while_step(a: Gen, b: Gen, st: Stmt, test: Expr, body: Block)
    requires
        sane(a), st == Stmt::While(test, body), control_grows(a, b),
        forall |n: nat| runs(a, b, #[trigger] left_loop(test, body, a.scope, n)),
    ensures entered(a, b), steps(a, b, one(st, a.scope)),
{
    let act = one(st, a.scope);
    assert forall |x: Ctx, code: Seq<u32>, c: Snapshot, to: int|
        #[trigger] halts(a, b, x, code, c, to)
            && act(x, store(a, x, c)).is_some() implies
        stepped(a, b, x, code, c, to, act(x, store(a, x, c)).unwrap()) by {
        let s = store(a, x, c);
        assert(act(x, s) == stmt_step(st, a.scope, x, s));
        let round = rounds(body, a.scope, x);
        assert(stmt_step(st, a.scope, x, s) == kept(a.scope, settle(test, a.scope, round, x, s)));
        let n = choose |n: nat| #[trigger] whirl(test, a.scope, round, n, x, s).is_some();
        let (o, t) = settle(test, a.scope, round, x, s).unwrap();
        whirl_iterates(test, body, a.scope, n, x, s);
        assert(left_loop(test, body, a.scope, n)(x,s) == while_leave(s,whirl(test,a.scope,round,n,x,s)));
        assert(runs(a, b, left_loop(test, body, a.scope, n)));
        assert(left_loop(test, body, a.scope, n)(x, s) == Some((o, t)));
        let d = choose |d: Snapshot| #[trigger] arrived(a, b, x, code, c, d, o, t, to);
        assert(arrived(a, b, x, code, c, d, o, t, to));
    }
}

proof fn step_splits(ss: Seq<Stmt>, g: Scope, i: int)
    requires 0 <= i < ss.len(),
    ensures upto(ss, g, i + 1) == chain(upto(ss, g, i), |h: Scope| one(ss[i], h)),
{
    let then = |h: Scope| one(ss[i], h);
    assert forall |x: Ctx, s: Store| #[trigger] upto(ss, g, i + 1)(x, s) == chain(upto(ss, g, i), then)(x, s) by {
        assert(ss.take(i + 1).drop_last() =~= ss.take(i));
        assert(ss.take(i + 1).last() == ss[i]);
    }
    assert(upto(ss, g, i + 1) =~= chain(upto(ss, g, i), then));
}

// The invariant of the statement loop across a fusion.
proof fn fused_step(a: Gen, m: Gen, g: Gen, h: Gen, f: Gen, before: Steps, last: spec_fn(Scope) -> Steps,
                    next: spec_fn(Scope) -> Steps, ss: Seq<Stmt>, i: int)
    requires
        0 <= i < ss.len(), sane(a), open_nil(a, m, g, before, last, upto(ss, a.scope, i)),
        next == (|s: Scope| one(ss[i], s)), entered(g, h), steps(g, h, next(g.scope)), housed(a, h), h.exits == g.exits,
        h.code == g.code.push(h.code.last()), tag(h.code.last()) == 8, touching(g.code.last(), h.code.last()),
        exists |w: u32| covers(w, g.code.last(), h.code.last()) && f == (Gen { code: #[trigger] h.code.take(g.code.len() - 1).push(w), ..h }),
    ensures
        entered(a, f), steps(a, f, upto(ss, a.scope, i + 1)),
        open_nil(a, m, f, before, |s: Scope| chain(last(s), next), upto(ss, a.scope, i + 1)),
{
    let w = choose |w: u32| covers(w, g.code.last(), h.code.last()) && f == (Gen { code: #[trigger] h.code.take(g.code.len() - 1).push(w), ..h });
    assert(h.code.take(g.code.len() - 1) =~= m.code);
    assert(f.code.last() == w);
    fused_nil(m, g, h, f, last(m.scope), next);
    let joined = |s: Scope| chain(last(s), next);
    chained(a, m, f, before, joined);
    step_splits(ss, a.scope, i);
    assert forall |x: Ctx, s: Store| #[trigger] chain(chain(before, last), next)(x, s) == chain(before, joined)(x, s) by {}
    assert(chain(chain(before, last), next) =~= chain(before, joined));
    assert(f.code =~= m.code.push(f.code.last()));
}

// Patching the gotos of a block leaves what came before it. A block that
// declares a label has no meaning.
proof fn relabelled(a: Gen, b: Gen, f: Gen, body: Block)
    requires
        entered(a,b), sane(f), declares_label(body@), f==(Gen {code:f.code,..b}), f.code.len()==b.code.len(),
        forall |i: int| 0 <= i < a.code.len() && i < b.code.len() ==> #[trigger] f.code[i] == b.code[i],
    ensures entered(a,f), runs(a,f,body_meaning(body,a.scope)),
{
    assert forall |i: int| 0 <= i < a.code.len() implies #[trigger] f.code[i] == a.code[i] by {
        assert(b.code[i] == a.code[i]);
    }
}

// Fused LOADNIL words.

pub(crate) closed spec fn nil_filled(regs: Seq<Value>, w: u32) -> Seq<Value> {
    Seq::new(regs.len(), |i: int| if a_of(w) <= i <= a_of(w) + b_of(w) { Value::Nil } else { regs[i] })
}

proof fn nil_step(l: Layout, code: Seq<u32>, a: Snapshot)
    requires 0 <= a.3 < code.len(), tag(code[a.3]) == 8, l.regs.len() <= a.0.len(),
    ensures
        valid(&l, a.0, a.1, a.2, a.3, code) == (a_of(code[a.3]) + b_of(code[a.3]) < l.regs.len()),
        a_of(code[a.3]) + b_of(code[a.3]) < l.regs.len() ==>
            transition(&l, a.0, a.1, a.2, a.3, code) == (nil_filled(a.0, code[a.3]), a.1, a.2, a.3 + 1),
{
    let w = code[a.3];
    assert(!super::super::numeric::supported(w)) by { reveal(super::super::numeric::supported); }
    let n = l.regs.len() as int;
    if a_of(w) + b_of(w) < n {
        let regs = a.0.take(n);
        let count = (b_of(w) + 1) as nat;
        assert(0 <= a_of(w) && 0 <= b_of(w));
        crate::cleared_cell(regs, a_of(w), count, 0);
        assert forall |i: int| 0 <= i < a.0.len() implies
            (crate::cleared(regs, a_of(w), count) + a.0.skip(n))[i] == #[trigger] nil_filled(a.0, w)[i] by {
            if i < n { crate::cleared_cell(regs, a_of(w), count, i); }
        }
        assert(crate::cleared(regs, a_of(w), count) + a.0.skip(n) =~= nil_filled(a.0, w));
    }
}

// A word that jumps to itself keeps a run where it arrived.
spec fn self_jump() -> u32 { 56u32 | (16777214u32 << 7) }

proof fn held(l: Layout, code: Seq<u32>, a: Snapshot, n: nat)
    requires 0 <= a.3 < code.len(), code[a.3] == self_jump(), l.regs.len() <= a.0.len(),
    ensures world_trace(l, a, code, n) == Some(a),
    decreases n,
{
    let w = self_jump();
    assert((56u32 | (16777214u32 << 7)) & 127u32 == 56u32) by (bit_vector);
    assert(((56u32 | (16777214u32 << 7)) >> 7) & 33554431u32 == 16777214u32) by (bit_vector);
    assert(tag(w) == 56 && delta(w) == -1);
    assert(!super::super::numeric::supported(w)) by { reveal(super::super::numeric::supported); }
    assert(a.0.take(l.regs.len() as int) + a.0.skip(l.regs.len() as int) =~= a.0);
    assert(valid(&l, a.0, a.1, a.2, a.3, code));
    assert(transition(&l, a.0, a.1, a.2, a.3, code) == a);
    if n > 0 {
        held(l, code, a, (n - 1) as nat);
    }
}

// The statement that emitted one LOADNIL does what that word does.
proof fn one_nil(m: Gen, b: Gen, act: Steps, x: Ctx, code: Seq<u32>, c: Snapshot)
    requires
        sane(b), b.code == m.code.push(b.code.last()), tag(b.code.last()) == 8, steps(m, b, act), b.exits == m.exits,
        serves(x, b), c.3 == m.code.len(), b.top <= x.l.regs.len() <= c.0.len(), m.top <= b.top,
        c.3 <= code.len(), x.l.hidden || b.scope.flags == 2 ==> 0 < c.3 && tag(code[0]) == 83,
        super::super::super::capture::open_below(c.1,m.top as int),
        forall |i: int| 0 <= i < x.l.up.len() ==> x.l.regs.len() <= #[trigger] x.l.up@[i] < c.0.len(),
        forall |i: int, j: int| 0 <= i < j < x.l.up.len() ==> #[trigger] x.l.up@[i] != #[trigger] x.l.up@[j],
        act(x, store(m, x, c)).is_some(),
    ensures ({
        let w = b.code.last();
        let out = act(x, store(m, x, c)).unwrap();
        &&& out.0 == b.scope && out.1 is Normal && a_of(w) + b_of(w) < x.l.regs.len()
        &&& store(b, x, (nil_filled(c.0, w), c.1, c.2, m.code.len() + 1int)) == out.2
    }),
{
    let w = b.code.last();
    let at = m.code.len() as int;
    let probe = code.take(at).push(w).push(self_jump());
    assert(probe[at] == w && probe[at + 1] == self_jump());
    nil_step(x.l,probe,c);
    let e: Snapshot = (nil_filled(c.0, w), c.1, c.2, at + 1);
    assert forall |d:Snapshot| #[trigger] reaches(x.l,probe,c,d) && x.l.regs.len()<=d.0.len()
        && 0<=d.3<probe.len() implies allocation_word(x,probe,d) by {
        let n=choose |n:nat| #[trigger] world_trace(x.l,c,probe,n)==Some(d);
        if n==0 { assert(d==c); }
        else {
            assert(world_step(x.l,c,probe)==e);
            held(x.l,probe,e,(n-1) as nat);
            assert(d==e);
        }
        assert(tag(self_jump())==56) by(bit_vector);
        reveal(allocation_word);
    }
    assert(allocation_schedule(x,probe,c)) by { reveal(allocation_schedule); }
    assert(begins(at, b, x, probe, c)) by {
        if x.l.hidden || b.scope.flags == 2 { assert(probe[0] == code[0]); }
        assert forall |i: int| at <= i < b.code.len() implies #[trigger] probe[i] == b.code[i] by {
            assert(i == at);
        }
    }
    plain(m, b, x, probe, c, 0);
    let out = act(x, store(m, x, c)).unwrap();
    let d = choose |d: Snapshot| #[trigger] arrived(m, b, x, probe, c, d, out.1, out.2, 0);
    assert(!(out.1 is Returned));
    assert(reaches(x.l,probe,c,d));
    let n = choose |n: nat| #[trigger] world_trace(x.l, c, probe, n) == Some(d);
    assert(d.3 == at + 1 || d.3 == -1);
    assert(n > 0);
    held(x.l, probe, e, (n - 1) as nat);
    assert(d == e);
    assert(ended(b,x,probe,c,d,out.2));
}

// The words of two adjacent LOADNIL statements against the one that
// replaces them.
proof fn fused_nil(m: Gen, g: Gen, h: Gen, f: Gen, first: Steps, second: spec_fn(Scope) -> Steps)
    requires
        sane(g), entered(m, g), entered(g, h), steps(m, g, first), steps(g, h, second(g.scope)),
        g.code == m.code.push(g.code.last()), h.code == g.code.push(h.code.last()),
        tag(g.code.last()) == 8, tag(h.code.last()) == 8, g.exits == m.exits, h.exits == g.exits,
        f == (Gen { code: m.code.push(f.code.last()), ..h }),
        covers(f.code.last(), g.code.last(), h.code.last()),
    ensures entered(m, f), steps(m, f, chain(first, second)),
{
    let at = m.code.len() as int;
    let (v, u, w) = (g.code.last(), h.code.last(), f.code.last());
    assert(entered(m, f)) by {
        joined(m, g, h);
        entered_sane(g,h);
        reveal(sane); reveal(entered); reveal(covers); reveal(written_by);
        words();
        let i=a_of(w)+b_of(w);
        assert(a_of(w)<=i && written_by(u,i)==(a_of(u)<=i<=a_of(u)+b_of(u)));
        assert(lowered_frame::fixed_end(w)<=h.stack);
        assert forall |j:int| 0<=j<f.code.len() implies lowered_frame::fixed_end(#[trigger] f.code[j])<=f.stack by {
            if j<m.code.len() { assert(f.code[j]==h.code[j]); }
        }
        assert forall |i: int| 0 <= i < m.code.len() implies #[trigger] f.code[i] == m.code[i] by {}
    }
    let act = chain(first, second);
    assert forall |x: Ctx, code: Seq<u32>, c: Snapshot, to: int|
        #[trigger] halts(m, f, x, code, c, to)
            && act(x, store(m, x, c)).is_some() implies
        stepped(m, f, x, code, c, to, act(x, store(m, x, c)).unwrap()) by {
        plain(m, f, x, code, c, to);
        served(x, g, f);
        served(x, h, f);
        let (scope, o, t) = first(x, store(m, x, c)).unwrap();
        assert(at > 0 || !x.l.hidden && f.scope.flags != 2) by { assert(code[at] == f.code[at]); }
        one_nil(m, g, first, x, code, c);
        let d: Snapshot = (nil_filled(c.0, v), c.1, c.2, at + 1);
        assert(second(g.scope)(x, store(g, x, d)).is_some());
        one_nil(g, h, second(g.scope), x, code, d);
        let out = second(scope)(x, t).unwrap();
        let e: Snapshot = (nil_filled(d.0, u), c.1, c.2, at + 2);
        assert(store(h, x, e) == out.2);
        let z: Snapshot = (nil_filled(c.0, w), c.1, c.2, at + 1);
        let n = x.l.regs.len() as int;
        assert(a_of(w) + b_of(w) < n) by {
            let top = a_of(w) + b_of(w);
            assert(a_of(w) <= top <= a_of(w) + b_of(w));
            assert(written_by(u, top) == (a_of(u) <= top <= a_of(u) + b_of(u)));
        }
        assert forall |i: int| 0 <= i < c.0.len() implies #[trigger] z.0[i] == e.0[i] by {
            assert(written_by(u, i) == (a_of(u) <= i <= a_of(u) + b_of(u)));
        }
        assert(z.0 =~= e.0);
        assert(code[at] == f.code[at]);
        nil_step(x.l, code, c);
        once(x.l, code, c);
        assert(store(f, x, z) == store(h, x, e));
        assert(arrived(m, f, x, code, c, z, Outcome::Normal, out.2, to));
    }
}

pub(crate) closed spec fn written_by(w: u32, i: int) -> bool { a_of(w) <= i <= a_of(w) + b_of(w) }

// What the statements before an open LOADNIL did, and what its own did.
pub(crate) closed spec fn open_nil(a: Gen, m: Gen, g: Gen, before: Steps, last: spec_fn(Scope) -> Steps,
                                   all: Steps) -> bool {
    &&& entered(a, m) && entered(m, g) && steps(a, m, before) && steps(m, g, last(m.scope))
    &&& g.code == m.code.push(g.code.last()) && tag(g.code.last()) == 8 && g.exits == m.exits
    &&& all == chain(before, last)
}

// Whether the registers of two words touch, and the word that writes both.
pub(crate) closed spec fn touching(v: u32, u: u32) -> bool {
    !(a_of(v) + b_of(v) + 1 < a_of(u) || a_of(u) + b_of(u) + 1 < a_of(v))
}

pub(crate) closed spec fn covers(w: u32, v: u32, u: u32) -> bool {
    tag(w) == 8 && forall |i: int| a_of(w) <= i <= a_of(w) + b_of(w) <==>
        a_of(v) <= i <= a_of(v) + b_of(v) || #[trigger] written_by(u, i)
}

// performs for words that may close the frame: no closure of this function
// captures a register from the frontier on.
// performs for words that may close the frame: no closure of this function
// captures a register from the frontier on.
pub(crate) closed spec fn runs(a: Gen, b: Gen, act: Blocks) -> bool {
    forall |x: Ctx, code: Seq<u32>, c: Snapshot, to: int|
        #[trigger] halts(a, b, x, code, c, to) ==>
        match act(x, store(a, x, c)) {
            None => true,
            Some(out) => ran(a, b, x, code, c, to, out.0, out.1),
        }
}

// Words with no pending break run off their end, as `performs` says.
pub(super) proof fn unbroken_runs(a: Gen, b: Gen, act: Blocks, x: Ctx, code: Seq<u32>, c: Snapshot)
    requires runs(a, b, act), a.exits == b.exits, begins(a.code.len() as int, b, x, code, c), a.top==b.top,
        act(x, store(a, x, c)).is_some(),
        !(act(x, store(a, x, c)).unwrap().0 is Returned || act(x, store(a, x, c)).unwrap().0 is Raised
          || act(x, store(a, x, c)).unwrap().0 is Goto),
    ensures ({
        let out = act(x, store(a, x, c)).unwrap();
        out.0 is Normal && exists |d: Snapshot| #[trigger] ended(b, x, code, c, d, out.1)
    }),
{
    begins_frame(a.code.len() as int,b,x,code,c);
    assert(super::super::super::capture::open_below(c.1,a.top)) by { reveal(starts); reveal(wired); }
    plain(a, b, x, code, c, 0);
}

proof fn unbroken_steps(a: Gen, b: Gen, act: Steps, x: Ctx, code: Seq<u32>, c: Snapshot)
    requires steps(a, b, act), a.exits == b.exits, begins(a.code.len() as int, b, x, code, c),
        super::super::super::capture::open_below(c.1,a.top), act(x, store(a, x, c)).is_some(),
        !(act(x, store(a, x, c)).unwrap().1 is Returned || act(x, store(a, x, c)).unwrap().1 is Raised
          || act(x, store(a, x, c)).unwrap().1 is Goto),
    ensures ({
        let out = act(x, store(a, x, c)).unwrap();
        out.1 is Normal && out.0 == b.scope && exists |d: Snapshot| #[trigger] ended(b, x, code, c, d, out.2)
    }),
{
    plain(a, b, x, code, c, 0);
}

proof fn plain(a: Gen, b: Gen, x: Ctx, code: Seq<u32>, c: Snapshot, to: int)
    requires a.exits == b.exits,
    ensures halts(a, b, x, code, c, to) == (begins(a.code.len() as int, b, x, code, c)
        && super::super::super::capture::open_below(c.1,a.top)),
{
}

// Breaks of earlier words stay below them.
proof fn stopped_split(a: Gen, m: Gen, b: Gen, i: int)
    requires entered(a, m), entered(m, b),
    ensures
        stopped(a, b, i) == (stopped(a, m, i) || stopped(m, b, i)),
        stopped(a, m, i) ==> a.code.len() <= i < m.code.len(),
        stopped(m, b, i) ==> m.code.len() <= i < b.code.len(),
{
    if stopped(a, m, i) {
        let j = choose|j: int| a.exits.len() <= j < m.exits.len() && #[trigger] m.exits[j] == i;
        assert(b.exits[j] == i);
    }
    if stopped(m, b, i) {
        let j = choose|j: int| m.exits.len() <= j < b.exits.len() && #[trigger] b.exits[j] == i;
        assert(a.exits.len() <= j);
    }
    if stopped(a, b, i) {
        let j = choose|j: int| a.exits.len() <= j < b.exits.len() && #[trigger] b.exits[j] == i;
        if j < m.exits.len() { assert(m.exits[j] == i); }
    }
}

// Words about to run from a to b are about to run from a to m.
proof fn first_part(a: Gen, m: Gen, b: Gen, x: Ctx, code: Seq<u32>, c: Snapshot, to: int)
    requires entered(a, m), entered(m, b), halts(a, b, x, code, c, to),
    ensures halts(a, m, x, code, c, to), store(aim(a, m, code), x, c) == c_store(m, x, c),
{
    let (am, ab) = (aim(a, m, code), aim(a, b, code));
    served(x, am, ab);
    assert(super::super::super::capture::open_below(c.1,m.top as int));
    assert forall|i: int| a.code.len() <= i < am.code.len() implies #[trigger] code[i] == am.code[i] by {
        stopped_split(a, m, b, i);
        assert(code[i] == ab.code[i]);
        assert(b.code[i] == m.code[i]);
    }
    assert forall|j: int| a.exits.len() <= j < m.exits.len() implies
        jumps_to(code, #[trigger] m.exits[j] as int, to) by { assert(b.exits[j] == m.exits[j]); }
}

pub(crate) closed spec fn c_store(g: Gen, x: Ctx, c: Snapshot) -> Store { store(g, x, c) }

// Once there, they are about to run from m to b.
proof fn rest_part(a: Gen, m: Gen, b: Gen, x: Ctx, code: Seq<u32>, c: Snapshot, d: Snapshot, to: int)
    requires entered(a, m), entered(m, b), halts(a, b, x, code, c, to), d.3 == m.code.len(), d.0.len() == c.0.len(),
        super::super::super::capture::open_below(d.1,m.top as int),
        reaches(x.l,code,c,d),
    ensures halts(m, b, x, code, d, to),
{
    allocation_schedule_reached(x,code,c,d);
    let (ab, mb) = (aim(a, b, code), aim(m, b, code));
    served(x, mb, ab);
    assert forall|i: int| m.code.len() <= i < mb.code.len() implies #[trigger] code[i] == mb.code[i] by {
        stopped_split(a, m, b, i);
        assert(code[i] == ab.code[i]);
    }
    assert forall|j: int| m.exits.len() <= j < b.exits.len() implies
        jumps_to(code, #[trigger] b.exits[j] as int, to) by { assert(a.exits.len() <= j); }
}

// Lowering a block appends code and may leave its locals declared.
// Lowering a block appends code and may leave its locals declared. Each
// break adds a pending jump inside that code.
pub(crate) closed spec fn entered(a: Gen, b: Gen) -> bool {
    &&& sane(b) && a.code.len() <= b.code.len() && a.top <= b.top && a.stack <= b.stack && a.outer == b.outer
    &&& forall |i: int| 0 <= i < a.code.len() ==> #[trigger] b.code[i] == a.code[i]
    &&& prefix(a.constants, b.constants) && prefix(a.captured, b.captured) && prefix(a.children,b.children)
    &&& super::closure_lowering::names_below(a,b)
    &&& a.scope.vararg == b.scope.vararg && a.scope.fixed == b.scope.fixed && a.scope.flags == b.scope.flags
    &&& prefix(a.exits, b.exits) && prefix(a.goto_sites,b.goto_sites)
    &&& forall |j: int| a.exits.len() <= j < b.exits.len() ==> a.code.len() <= #[trigger] b.exits[j] < b.code.len()
}

pub(super) proof fn entered_sane(a:Gen,b:Gen)
    requires entered(a,b),
    ensures sane(b), a.scope.fixed==b.scope.fixed, a.scope.flags==b.scope.flags, a.top<=b.top,
        prefix(a.code,b.code), prefix(a.exits,b.exits),
{ reveal(entered); reveal(prefix); }

// entered, with the scope and the frontier of the start.
pub(crate) closed spec fn widened(a: Gen, b: Gen) -> bool { entered(a, b) && a.scope == b.scope && a.top == b.top }

// Only the local bindings differ.
pub(crate) closed spec fn renamed(a: Gen, b: Gen, locals: Seq<(String, usize)>) -> bool {
    b == (Gen { scope: Scope { locals: locals, ..a.scope }, ..a })
}

pub(super) proof fn renamed_fields(a:Gen,b:Gen,locals:Seq<(String,usize)>)
    requires b==(Gen { scope:Scope {locals,..a.scope},..a }),
    ensures renamed(a,b,locals),
{
}

// Ending the locals from top on keeps the bindings the statement found.
proof fn same_prefix(outer: Seq<(String, usize)>, before: Seq<(String, usize)>, named: Seq<(String, usize)>, top: usize)
    requires
        prefix(outer, before), local_names_kept(before,named,top),
        forall |i: int| 0 <= i < outer.len() ==> #[trigger] outer[i].1 < top,
    ensures named.take(outer.len() as int) =~= outer,
{
    reveal(local_names_kept);
    assert forall |i: int| 0 <= i < outer.len() implies #[trigger] named[i] == outer[i] by {
        assert(before[i] == outer[i]);
        assert(outer[i].1 < top);
        assert(named[i].1 == before[i].1);
    }
}

pub(crate) open spec fn local_names_kept(before: Seq<(String,usize)>, after: Seq<(String,usize)>, top: usize) -> bool {
    &&& after.len() == before.len()
    &&& forall |i: int| 0 <= i < before.len() ==> {
        &&& #[trigger] after[i].1 == before[i].1
        &&& before[i].1 < top ==> after[i] == before[i]
    }
}

pub(crate) closed spec fn has_capture(child: Proto, reg: Option<usize>, end: int) -> bool {
    exists |i: int| 0 <= i < end && (#[trigger] child.upvalues@[i]).in_stack
        && (reg.is_none() || child.upvalues@[i].index == reg.unwrap())
}

pub(crate) closed spec fn children_capture(children: Seq<Proto>, first: int, end: int, reg: Option<usize>) -> bool {
    exists |i: int| first <= i < end && #[trigger] has_capture(children[i],reg,children[i].upvalues.len() as int)
}

pub(super) proof fn scan_mark_widens(before:Seq<Proto>,after:Seq<Proto>,first:int,from:int,r:usize)
    requires prefix(before,after), 0<=first<=from, children_capture(before,from,before.len() as int,Some(r)),
    ensures children_capture(after,first,after.len() as int,Some(r)),
{
    let p=choose |p:int| from<=p<before.len() && #[trigger] has_capture(before[p],Some(r),before[p].upvalues.len() as int);
    assert(after[p]==before[p]);
}

pub(super) proof fn scan_mark_child(children:Seq<Proto>,first:int,p:int,r:usize,i:int)
    requires 0<=first<=p<children.len(), 0<=i<children[p].upvalues.len(),
        children[p].upvalues@[i].in_stack, children[p].upvalues@[i].index==r,
    ensures children_capture(children,first,children.len() as int,Some(r)),
{
    assert(has_capture(children[p],Some(r),children[p].upvalues.len() as int));
}

pub(super) closed spec fn scope_owners(outer:Seq<bool>,top:int,close:bool) -> Seq<bool> {
    outer+Seq::new((top-outer.len()) as nat,|_:int| close)
}

#[verifier::spinoff_prover]
proof fn scope_capture_marks(children:Seq<Proto>,first:int,p:int,outer:Seq<bool>,top:int,forced:bool)
    requires 0<=first<=p<children.len(), outer.len()<=top,
        forall |i:int| 0<=i<children[p].upvalues.len() && (#[trigger] children[p].upvalues@[i]).in_stack ==> {
            let r=children[p].upvalues@[i].index as int;
            r<top && (r<outer.len() ==> outer[r])
        },
    ensures super::closure_lowering::marked_child(children[p],
        scope_owners(outer,top,forced || children_capture(children,first,children.len() as int,None))),
{
    let ds=children[p].upvalues@;
    let mark=forced || children_capture(children,first,children.len() as int,None);
    let owners=scope_owners(outer,top,mark);
    assert forall |i:int| 0<=i<ds.len() && (#[trigger] ds[i]).in_stack
        implies ds[i].index<owners.len() && owners[ds[i].index as int] by {
        if ds[i].index>=outer.len() {
            assert(has_capture(children[p],None,ds.len() as int));
            assert(children_capture(children,first,children.len() as int,None));
        }
    }
}

// At a child installation, capture uses the same descriptors as the scope's close scan.
pub(super) proof fn marked_child_step(a:Gen,b:Gen,dest:int,p:int,first:int,children:Seq<Proto>,l:Layout,
    code:Seq<u32>,d:Snapshot,outer:Seq<bool>,top:int,forced:bool)
    requires
        super::closure_lowering::installs_child(a,b,dest,p),
        d.3==a.code.len(), 0<=d.3<code.len(), code[d.3]==b.code.last(),
        world_enabled(l,d,code), 0<=first<=p<children.len(), p<l.descriptors.len(), outer.len()<=top<=l.regs.len(),
        super::super::super::capture::descriptor_cells(l.descriptors@[p]@,children[p].upvalues@),
        forall |r:int| 0<=r<l.regs.len() ==> #[trigger] l.regs@[r]==r,
        forall |i:int| 0<=i<l.up.len() ==> #[trigger] l.up@[i]>=l.regs.len(),
        forall |i:int| 0<=i<children[p].upvalues.len() ==> {
            let slot=#[trigger] children[p].upvalues@[i];
            if slot.in_stack { slot.index<top && (slot.index<outer.len() ==> outer[slot.index as int]) }
            else { slot.index<l.up.len() }
        },
        super::super::super::capture::cells_owned(d.1,
            scope_owners(outer,top,forced || children_capture(children,first,children.len() as int,None))),
    ensures super::super::super::capture::cells_owned(world_step(l,d,code).1,
        scope_owners(outer,top,forced || children_capture(children,first,children.len() as int,None))),
{
    let owners=scope_owners(outer,top,forced || children_capture(children,first,children.len() as int,None));
    scope_capture_marks(children,first,p,outer,top,forced);
    super::closure_lowering::single_closure_range(code,d.3,p);
    super::closure_lowering::mark_range_from_children(code,d.3,d.3+1,p,p+1,children,owners);
    super::super::super::capture::published(super::super::super::capture::open_slots(d.1),d.0);
    super::closure_lowering::marked_range_step(l,code,d.3,d.3+1,d,children,owners);
}

impl Generator<'_> {
    // Line records do not change the trace.
    // Debug records take the names of the ending bindings, so only the
    // bindings below top keep theirs.
    pub(crate) fn end_locals(&mut self, top: usize)
        ensures
            renamed(old(self)@, final(self)@, final(self).locals@),
            local_names_kept(old(self).locals@,final(self).locals@,top),
            final(self).proto.protos@ == old(self).proto.protos@,
    {
        self.end_locals_encoded(top, |_:String| Vec::<u8>::new());
    }

    // Assumed, not proved: the lowering of the other statements performs
    // other_step, whatever that is.
    pub(crate) fn other_statement(&mut self, stmt: &Stmt) -> (out: Result<()>)
        requires sane(old(self)@),
            !(*stmt is Local || *stmt is CloseLocal || *stmt is Assign || *stmt is Do || *stmt is If || *stmt is While || *stmt is Repeat
                || *stmt is For || *stmt is ForIn || *stmt is Break || *stmt is Call || *stmt is Return || *stmt is Label || *stmt is Goto),
        ensures out.is_ok() ==> entered(old(self)@, final(self)@) && housed(old(self)@, final(self)@)
            && final(self)@.exits == old(self)@.exits && closure_extension(old(self)@,final(self)@)
            && final(self)@.goto_sites==old(self)@.goto_sites
            && final(self)@.scope==old(self)@.scope && final(self)@.top==old(self)@.top
            && steps(old(self)@, final(self)@, one(*stmt, old(self)@.scope)),
    { failure("not modeled") }

}
proof fn close_step(l: Layout, code: Seq<u32>, a: Snapshot)
    requires
        0 <= a.3 < code.len(), tag(code[a.3]) == 54, a_of(code[a.3]) <= l.regs.len() <= a.0.len(),
        !close_pending(a.1,a_of(code[a.3])),
        super::super::super::capture::open_below(a.1,a_of(code[a.3])),
    ensures reaches(l,code,a,(a.0,a.1,a.2,a.3+1)),
{
    let level=a_of(code[a.3]);
    let n=l.regs.len() as int;
    let h=heap(l,a);
    let slots=super::super::super::capture::open_slots(a.1);
    assert(slots.filter(|i:int| 0<=i<level) =~= slots);
    assert(detached_heap(level as usize,h)==h);
    assert(drain_scope(level as usize,a.0.take(n),h,None)==Some((None,h))) by { reveal(drain_scope); }
    let b=drained_step(l,code,a,level,(None,h));
    super::super::super::capture::refresh_published(slots,a.0);
    super::super::super::capture::refresh_prefix(a.0,h.open,n);
    assert(h.outside==a.0.skip(n));
    assert(b.0.skip(n)==h.outside);
    assert(b.0.take(n)==a.0.take(n));
    assert(b.0 =~= b.0.take(n)+b.0.skip(n));
    assert(a.0 =~= a.0.take(n)+a.0.skip(n));
}

proof fn jump_step(l: Layout, code: Seq<u32>, a: Snapshot, to: int)
    requires
        0 <= a.3 < code.len(), l.regs.len() <= a.0.len(), tag(code[a.3]) == 56,
        a.3 + 1 + delta(code[a.3]) == to, 0 <= to < code.len(),
    ensures reaches(l, code, a, (a.0, a.1, a.2, to)),
{
    let n = l.regs.len() as int;
    assert(a.0.take(n) + a.0.skip(n) =~= a.0);
    scalar_step(l, code, a, a.0.take(n), to);
}

// A state that serves a later generator serves the earlier one.
proof fn served(x: Ctx, a: Gen, b: Gen)
    requires
        serves(x, b), prefix(a.constants, b.constants), prefix(a.captured, b.captured), prefix(a.children,b.children),
        a.outer == b.outer, a.stack <= b.stack,
    ensures serves(x, a),
{
    assert forall |i: int| 0 <= i < a.constants.len() implies
        x.l.constants@[i] == constant_value(#[trigger] a.constants[i], x.l) by {
        assert(b.constants[i] == a.constants[i]);
    }
    assert forall |i: int| 0 <= i < a.captured.len() implies #[trigger] x.cap[i] == a.captured[i] by {
        assert(b.captured[i] == a.captured[i]);
    }
    descriptor_prefix(x.l,a.children,b.children);
}

proof fn scope_word(a: Gen, inner: Gen, b: Gen, x: Ctx, code: Seq<u32>, c: Snapshot, d: Snapshot,
    t: Store, to: int) -> (f: Snapshot)
    requires reaches(x.l,code,c,d), d.3 == inner.code.len(), d.0.len() == c.0.len(),
        b.top == a.top <= t.locals.len() <= x.l.regs.len() <= c.0.len(),
        t.locals == d.0.take(t.locals.len() as int), store_heap(t) == heap(x.l,d),
        a.code.len() <= inner.code.len(), b.code.len() == inner.code.len()+1,
        0 <= d.3 < code.len(), word(code[d.3],54,a.top,0,0,false),
        leave_store(a.top as usize,t).is_some(),
    ensures ({
        let (o,post) = leave_store(a.top as usize,t).unwrap();
        arrived(a,b,x,code,c,f,o,post,to) && store(a,x,f)==post
            && super::super::super::capture::open_below(post.log,a.top as int)
    }),
{
    let base = a.top;
    let (exit,post) = leave_store(base as usize,t).unwrap();
    let f = lexical_close(a,x,code,c,d,t);
    assert(post.locals =~= f.0.take(base));
    assert(store(a,x,f) == post && store(b,x,f) == post);
    assert(clip(post,base).locals =~= post.locals);
    assert(arrived(a,b,x,code,c,f,exit,post,to));
    f
}

// The compiler enters at `a.top`, so only slots introduced since then
// may end here. An outer slot captured by a new child is not in that cut.
pub(crate) closed spec fn scope_boundary(a: Gen, inner: Gen, b: Gen, first: usize, children: Seq<Proto>) -> bool {
    &&& entered(a,inner) && b.top == a.top && b.scope == a.scope
    &&& prefix(inner.code,b.code)
    &&& (a.top < inner.top && children_capture(children,first as int,children.len() as int,None)
            ==> b.code.len() == inner.code.len()+1 && word(b.code.last(),54,a.top,0,0,false))
}

// `released` is the Closing premise for detachment, not a condition on
// which locals may be captured. `held` names the cells the closures hold,
// not the registers that used to name them.
pub(super) closed spec fn held_cells<R: crate::aliasing::Detach>(r: R, held: Seq<int>) -> Seq<(int,int)> {
    held.map_values(|id: int| (id,r.heap()[id]))
}

pub(super) proof fn scope_projection<R: crate::aliasing::Detach>(a: Gen, inner: Gen, b: Gen, x: Ctx, code: Seq<u32>,
    c: Snapshot, d: Snapshot, t: Store, to: int, before: R, detached: R, held: Seq<int>) -> (f: Snapshot)
    requires ended(inner,x,code,c,d,t), b.top==a.top<=inner.top<=x.l.regs.len()<=c.0.len(),
        super::super::super::capture::open_below(d.1,inner.top as int),
        a.code.len()<=inner.code.len(), b.code.len()==inner.code.len()+1,
        0 <= d.3 < code.len(), word(code[d.3],54,a.top,0,0,false),
        leave_store(a.top as usize,t).is_some(), before.ids().len() == x.l.regs.len(),
        crate::aliasing::released(before,detached,a.top,before.ids().len() as int),
        forall |j: int| 0 <= j < held.len() ==> before.heap().dom().contains(#[trigger] held[j]),
    ensures ({
        let (out,s) = leave_store(a.top as usize,t).unwrap();
        &&& arrived(a,b,x,code,c,f,out,s,to)
        &&& reaches(x.l,code,c,f) && f.0.len()==c.0.len()
        &&& f.3==if out is Raised {-1int} else {b.code.len() as int}
        &&& (f.0.take(a.top),heap(x.l,f),held_cells(detached,held))==(s.locals,store_heap(s),held_cells(before,held))
        &&& super::super::super::capture::open_below(s.log,a.top as int)
        &&& detached.ids().take(a.top) == before.ids().take(a.top)
        &&& forall |i: int| a.top <= i < detached.ids().len() ==> !before.heap().dom().contains(#[trigger] detached.ids()[i])
    }),
{
    assert(reflects(inner,x,d,t));
    reflected_heap(inner,x,d,t);
    let f=scope_word(a,inner,b,x,code,c,d,t,to);
    let (o,s)=leave_store(a.top as usize,t).unwrap();
    assert(f.0.len()==c.0.len());
    assert(reflects(a,x,f,s));
    reflected_heap(a,x,f,s);
    assert(f.0.take(a.top)==s.locals);
    assert(f.3==if o is Raised {-1int} else {b.code.len() as int});
    assert(detached.ids().take(a.top) =~= before.ids().take(a.top));
    assert(held_cells(detached,held) =~= held_cells(before,held)) by {
        assert forall |j: int| 0 <= j < held.len() implies #[trigger] held_cells(detached,held)[j] == held_cells(before,held)[j] by {
            let id = held[j];
            assert(before.heap().dom().contains(id));
            assert(detached.heap()[id] == before.heap()[id]);
        }
    }
    f
}

// At the next statement the dead suffix is arbitrary. The generated
// continuation must work for both banks with the same live observation.
proof fn scope_continuation(a: Gen, b: Gen, act: Steps, x: Ctx, code: Seq<u32>, c: Snapshot, d: Snapshot, to: int)
    requires steps(a,b,act), halts(a,b,x,code,c,to), halts(a,b,x,code,d,to),
        c.0.take(a.top) == d.0.take(a.top), heap(x.l,c) == heap(x.l,d),
        act(x,store(a,x,c)).is_some(),
    ensures stepped(a,b,x,code,c,to,act(x,store(a,x,c)).unwrap()),
        stepped(a,b,x,code,d,to,act(x,store(a,x,c)).unwrap()),
{
    assert(store(a,x,c) == store(a,x,d));
}

#[verifier::opaque]
closed spec fn scope_register_prefix(inner:Gen,outer:Gen,x:Ctx,d:Snapshot,t:Store) -> bool {
    0<=outer.top<=inner.top && reflects(inner,x,d,t) && clip(t,outer.top)==store(outer,x,d)
}

#[verifier::spinoff_prover]
proof fn scope_registers(inner:Gen,outer:Gen,x:Ctx,d:Snapshot,t:Store)
    requires 0<=outer.top<=inner.top, reflects(inner,x,d,t),
    ensures scope_register_prefix(inner,outer,x,d,t),
{
    reveal(scope_register_prefix);
    assert(d.0.take(inner.top).take(outer.top) =~= d.0.take(outer.top));
}

// The compiler may omit CLOSE when its child scan is negative. Each child
// in the emitted range then has no stack descriptor, regardless of the PC path.
#[verifier::spinoff_prover]
proof fn unmarked_scope_words(a:Gen,inner:Gen,first:int,children:Seq<Proto>,outer:Seq<bool>)
    requires super::closure_lowering::closure_range(inner.code,a.code.len() as int,inner.code.len() as int,
        first,children.len() as int), !children_capture(children,first,children.len() as int,None),
    ensures super::closure_lowering::marked_range(inner.code,a.code.len() as int,inner.code.len() as int,
        children,scope_owners(outer,inner.top,false)),
{
    let owners=scope_owners(outer,inner.top,false);
    assert forall |p:int| first<=p<children.len() implies super::closure_lowering::marked_child(#[trigger] children[p],owners) by {
        assert forall |i:int| 0<=i<children[p].upvalues.len() implies !(#[trigger] children[p].upvalues@[i]).in_stack by {
            if children[p].upvalues@[i].in_stack {
                assert(has_capture(children[p],None,children[p].upvalues.len() as int));
                assert(children_capture(children,first,children.len() as int,None));
            }
        }
    }
    super::closure_lowering::mark_range_from_children(inner.code,a.code.len() as int,inner.code.len() as int,
        first,children.len() as int,children,owners);
}

#[verifier::opaque]
closed spec fn scope_cells(log:Seq<Entry>,outer:Seq<bool>,top:int,marked:bool) -> bool {
    outer.len()<=top && super::super::super::capture::cells_owned(log,scope_owners(outer,top,marked))
}

#[verifier::spinoff_prover]
proof fn scope_unmarked_cells(log:Seq<Entry>,outer:Seq<bool>,top:int)
    requires scope_cells(log,outer,top,false),
    ensures super::super::super::capture::open_below(log,outer.len() as int),
        super::super::super::capture::cells_owned(log,outer),
{
    reveal(scope_cells);
    let owners=scope_owners(outer,top,false);
    super::super::super::capture::owners_leave_unmarked(log,owners,outer.len() as int);
    assert(owners.take(outer.len() as int) =~= outer);
}

#[verifier::spinoff_prover]
proof fn scope_without_close(a:Gen,inner:Gen,b:Gen,x:Ctx,code:Seq<u32>,c:Snapshot,d:Snapshot,t:Store,to:int)
    requires ended(inner,x,code,c,d,t), b.code==inner.code, b.top==a.top<=inner.top,
        scope_register_prefix(inner,b,x,d,t), serves(x,b),
        !close_pending(t.log,a.top), super::super::super::capture::open_below(t.log,a.top),
    ensures leave_store(a.top as usize,t)==Some((Outcome::Normal,store(b,x,d))),
        arrived(a,b,x,code,c,d,Outcome::Normal,store(b,x,d),to),
{
    reveal(scope_register_prefix);
    leave_store_quiet_cut(t,a.top);
    assert(reflects(b,x,d,store(b,x,d)));
}

#[verifier::spinoff_prover]
proof fn scope_body_entry(a:Gen,inner:Gen,b:Gen,x:Ctx,code:Seq<u32>,c:Snapshot,to:int)
    requires entered(a,inner), housed(a,inner), grown_scope_end(a,inner,b), halts(a,b,x,code,c,to),
    ensures halts(a,inner,x,code,c,to),
{
    let (am,ab)=(aim(a,inner,code),aim(a,b,code));
    served(x,am,ab);
    assert(inner.top<=x.l.regs.len());
    assert forall |i:int| a.code.len()<=i<am.code.len() implies #[trigger] code[i]==am.code[i] by {
        assert(stopped(a,b,i)==stopped(a,inner,i));
        assert(code[i]==ab.code[i]);
    }
}

closed spec fn grown_scope_end(a:Gen,inner:Gen,b:Gen) -> bool {
    prefix(inner.code,b.code) && prefix(inner.captured,b.captured) && prefix(inner.constants,b.constants)
        && prefix(inner.children,b.children) && b.exits==inner.exits && b.goto_sites==inner.goto_sites
        && inner.outer==b.outer && inner.stack<=b.stack
        && inner.scope.flags==b.scope.flags && b.top==a.top
}

#[verifier::spinoff_prover]
proof fn scope_after_body(a:Gen,inner:Gen,closed:Gen,b:Gen,x:Ctx,code:Seq<u32>,c:Snapshot,d:Snapshot,
    o:Outcome,t:Store,exit:Outcome,post:Store,to:int)
    requires
        sane(a), entered(a,inner), grown_scope_end(a,inner,b),
        halts(a,b,x,code,c,to), arrived(a,inner,x,code,c,d,o,t,to),
        closed==inner || emitted(inner,closed,54,a.top,0,0,false), closed.code==b.code,
        if o is Normal { leave_store(a.top as usize,t)==Some((exit,post)) } else { exit==o && post==clip(t,a.top) },
        o is Normal && closed==inner ==> !close_pending(t.log,a.top)
            && super::super::super::capture::open_below(t.log,a.top),
    ensures ran(a,b,x,code,c,to,exit,post),
{
    if !(o is Normal) {
        assert(clip(clip(t,a.top),a.top).locals =~= clip(t,a.top).locals);
        witness(a,b,x,code,c,d,exit,post,to);
    } else if closed==inner {
        scope_registers(inner,b,x,d,t);
        scope_without_close(a,inner,b,x,code,c,d,t,to);
        witness(a,b,x,code,c,d,exit,post,to);
    } else {
        let at=inner.code.len() as int;
        assert(!stopped(a,b,at));
        assert(code[at]==closed.code[at]);
        reflected_heap(inner,x,d,t);
        let e=scope_word(a,inner,b,x,code,c,d,t,to);
        witness(a,b,x,code,c,e,exit,post,to);
    }
}

closed spec fn scope_block_shape(a:Gen,inner:Gen,closed:Gen,b:Gen,body:Block) -> bool {
    &&& sane(a) && entered(a,inner) && housed(a,inner)
    &&& !declares_label(body@) ==> steps(a,inner,upto(body@,a.scope,body@.len() as int))
    &&& closed==inner || emitted(inner,closed,54,a.top,0,0,false)
    &&& closed==inner ==> !declares_closer(body@,body@.len() as int)
    &&& closed==inner && a.top<inner.top ==> super::closure_lowering::marked_range(
        inner.code,a.code.len() as int,inner.code.len() as int,inner.children,
        scope_owners(Seq::new(a.top as nat,|_:int| true),inner.top,false))
    &&& empty_block(body) ==> inner==a && closed==a
    &&& b.scope.locals==a.scope.locals
    &&& b==(Gen {scope:Scope {locals:b.scope.locals,..closed.scope},top:a.top,..closed})
}

#[verifier::spinoff_prover]
proof fn scope_register_shape(a:Gen,inner:Gen,closed:Gen,b:Gen,body:Block)
    requires scope_block_shape(a,inner,closed,b,body),
    ensures widened(a,b), grown_scope_end(a,inner,b),
{
    reveal(scope_block_shape);
    assert(b.scope==a.scope && sane(b));
    assert(prefix(inner.code,closed.code));
    assert forall |i:int| 0<=i<a.code.len() implies #[trigger] b.code[i]==a.code[i] by {
        assert(inner.code[i]==a.code[i]);
        assert(closed.code[i]==inner.code[i]);
    }
    assert(prefix(a.constants,b.constants));
    assert(prefix(a.captured,b.captured));
}

// Replaying the same bounded source run with unrelated CLOSUREs disabled
// isolates the capture certificate of its emitted range.
#[verifier::spinoff_prover]
proof fn scope_probe(a:Gen,inner:Gen,x:Ctx,code:Seq<u32>,c:Snapshot,to:int) -> (probe:Seq<u32>)
    requires entered(a,inner), halts(a,inner,x,code,c,to),
    ensures halts(a,inner,x,probe,c,to), allocation_schedule(x,probe,c),
        forall |pc:int| 0<=pc<probe.len() && tag(#[trigger] probe[pc])==79 ==>
            a.code.len()<=pc<inner.code.len() && probe[pc]==inner.code[pc],
{
    let (lo,hi)=(a.code.len() as int,inner.code.len() as int);
    let probe=Seq::new(code.len(),|pc:int| if (pc<lo || hi<=pc) && tag(code[pc])==79 {127u32} else {code[pc]});
    assert(starts(lo,aim(a,inner,code),x,code,c));
    world_threading::masked_allocations(x,code,probe,c);
    assert(halts(a,inner,x,probe,c,to)) by {
        assert forall |i:int| lo<=i<hi implies #[trigger] probe[i]==aim(a,inner,probe).code[i] by {
            assert(code[i]==aim(a,inner,code).code[i]);
        }
        if x.l.hidden || inner.scope.flags==2 { assert(probe[0]==code[0]); }
        assert forall |j:int| a.exits.len()<=j<inner.exits.len() implies
            jumps_to(probe,#[trigger] inner.exits[j] as int,to) by { assert(lo<=inner.exits[j]<hi); }
    }
    assert forall |pc:int| 0<=pc<probe.len() && tag(#[trigger] probe[pc])==79 implies
        lo<=pc<hi && probe[pc]==inner.code[pc] by {
        assert(tag(127u32)==127) by(bit_vector);
        if stopped(a,inner,pc) {
            let j=choose |j:int| a.exits.len()<=j<inner.exits.len() && #[trigger] inner.exits[j]==pc;
            assert(jumps_to(code,pc,to));
        }
    }
    probe
}

#[verifier::spinoff_prover]
proof fn scope_probe_owners(a:Gen,inner:Gen,x:Ctx,probe:Seq<u32>,c:Snapshot,e:Snapshot,to:int,owners:Seq<bool>)
    requires halts(a,inner,x,probe,c,to), reaches(x.l,probe,c,e),
        0<=a.code.len()<=inner.code.len(),
        super::closure_lowering::marked_range(inner.code,a.code.len() as int,inner.code.len() as int,inner.children,owners),
        forall |pc:int| 0<=pc<probe.len() && tag(#[trigger] probe[pc])==79 ==>
            a.code.len()<=pc<inner.code.len() && probe[pc]==inner.code[pc],
        super::super::super::capture::cells_owned(c.1,owners),
    ensures super::super::super::capture::cells_owned(e.1,owners),
{
    use super::super::super::capture;
    let n=choose |n:nat| #[trigger] world_trace(x.l,c,probe,n)==Some(e);
    capture::published(capture::open_slots(c.1),c.0);
    super::closure_lowering::marked_probe(x,inner.code,probe,a.code.len() as int,inner.code.len() as int,c,e,n,inner.children,owners);
}

#[verifier::spinoff_prover]
proof fn scope_exit_cells(a:Gen,inner:Gen,body:Block,x:Ctx,code:Seq<u32>,c:Snapshot,to:int,g:Scope,t:Store,d:Snapshot)
    requires entered(a,inner), halts(a,inner,x,code,c,to), reflects(inner,x,d,t),
        stmt_run(body@,a.scope,x,store(a,x,c))==Some((g,Outcome::Normal,t)),
        steps(a,inner,upto(body@,a.scope,body@.len() as int)),
        0<=a.top<=inner.top, !close_pending(c.1,a.top), !declares_closer(body@,body@.len() as int),
        a.top<inner.top ==> super::closure_lowering::marked_range(
            inner.code,a.code.len() as int,inner.code.len() as int,inner.children,
            scope_owners(Seq::new(a.top as nat,|_:int| true),inner.top,false)),
    ensures !close_pending(t.log,a.top), super::super::super::capture::open_below(t.log,a.top),
{
    use super::super::super::capture;
    let s=store(a,x,c);
    body_keeps_registrations(body@,a.scope,x,s,g,t);
    reveal(no_live_exit);
    if a.top<inner.top {
        let outer=Seq::new(a.top as nat,|_:int| true);
        let owners=scope_owners(outer,inner.top,false);
        let probe=scope_probe(a,inner,x,code,c,to);
        assert(body@.take(body@.len() as int) =~= body@);
        assert(stepped(a,inner,x,probe,c,to,(g,Outcome::Normal,t)));
        let e=choose |e:Snapshot| #[trigger] arrived(a,inner,x,probe,c,e,Outcome::Normal,t,to);
        capture::owners_at_entry(c.1,owners,a.top);
        scope_probe_owners(a,inner,x,probe,c,e,to,owners);
        assert(scope_cells(t.log,outer,inner.top,false)) by { reveal(scope_cells); }
        scope_unmarked_cells(t.log,outer,inner.top);
    }
}

#[verifier::spinoff_prover]
proof fn scope_block_point(a:Gen,inner:Gen,closed:Gen,b:Gen,body:Block,x:Ctx,code:Seq<u32>,c:Snapshot,to:int)
    requires scope_block_shape(a,inner,closed,b,body), grown_scope_end(a,inner,b), halts(a,b,x,code,c,to),
        block_meaning(body,a.scope)(x,store(a,x,c)).is_some(),
    ensures ({let out=block_meaning(body,a.scope)(x,store(a,x,c)).unwrap(); ran(a,b,x,code,c,to,out.0,out.1)}),
{
    reveal(scope_block_shape);
    let s=store(a,x,c);
    let (exit,post)=block_meaning(body,a.scope)(x,s).unwrap();
    if empty_block(body) {
        stay(x.l,code,c);
        witness(a,b,x,code,c,c,exit,post,to);
    } else {
        scope_body_entry(a,inner,b,x,code,c,to);
        assert(body@.take(body@.len() as int) =~= body@);
        let out=stmt_run(body@,a.scope,x,s).unwrap();
        let (g,o,t)=out;
        assert(stepped(a,inner,x,code,c,to,out));
        let d=choose |d:Snapshot| #[trigger] arrived(a,inner,x,code,c,d,o,t,to);
        if o is Normal && closed==inner {
            assert(!close_pending(s.log,a.top)) by {
                reveal(block_meaning); reveal(linear_block_run); reveal(run_block); reveal(block_steps);
            }
            scope_exit_cells(a,inner,body,x,code,c,to,g,t,d);
        }
        scope_after_body(a,inner,closed,b,x,code,c,d,o,t,exit,post,to);
    }
}

#[verifier::spinoff_prover]
proof fn scope_assembly(a:Gen,inner:Gen,closed:Gen,b:Gen,body:Block)
    requires scope_block_shape(a,inner,closed,b,body), grown_scope_end(a,inner,b),
    ensures runs(a,b,block_meaning(body,a.scope)),
{
    let act=block_meaning(body,a.scope);
    assert forall |x:Ctx,code:Seq<u32>,c:Snapshot,to:int| #[trigger] halts(a,b,x,code,c,to)
        && act(x,store(a,x,c)).is_some() implies
        ran(a,b,x,code,c,to,act(x,store(a,x,c)).unwrap().0,act(x,store(a,x,c)).unwrap().1) by {
        scope_block_point(a,inner,closed,b,body,x,code,c,to);
    }
}

proof fn left_block(a:Gen,inner:Gen,closed:Gen,b:Gen,body:Block)
    requires scope_block_shape(a,inner,closed,b,body),
    ensures widened(a,b), runs(a,b,block_meaning(body,a.scope)),
{
    scope_register_shape(a,inner,closed,b,body);
    scope_assembly(a,inner,closed,b,body);
}

pub(super) struct RegisterCells {
    pub ids: Seq<int>,
    pub values: Map<int,Value>,
}

pub(super) open spec fn register_cell_view(x:Ctx,d:Snapshot,v:RegisterCells) -> bool {
    &&& v.ids==x.l.regs@.map_values(|r:usize| r as int)
    &&& v.ids.len()==x.l.regs.len()<=d.0.len()
    &&& forall |i:int| 0<=i<v.ids.len() ==> v.values.dom().contains(#[trigger] v.ids[i]) && v.values[v.ids[i]]==d.0[i]
    &&& forall |i:int,j:int| 0<=i<j<v.ids.len() ==> (#[trigger] v.ids[i])!=(#[trigger] v.ids[j])
}

spec fn read_register_cells(x:Ctx,d:Snapshot) -> RegisterCells {
    RegisterCells { ids:x.l.regs@.map_values(|r:usize| r as int),
        values:Map::new(Seq::new(x.l.regs.len() as nat,|i:int| i).to_set(),|i:int| d.0[i]) }
}

proof fn observe_register_cells(x:Ctx,b:Gen,d:Snapshot) -> (v:RegisterCells)
    requires serves(x,b), x.l.regs.len()<=d.0.len(),
    ensures v==read_register_cells(x,d), register_cell_view(x,d,v),
{
    let v=read_register_cells(x,d);
    reveal(serves);
    assert forall |i:int| 0<=i<v.ids.len() implies #[trigger] v.ids[i]==i by { assert(x.l.regs@[i]==i); }
    let keys=Seq::new(x.l.regs.len() as nat,|i:int| i);
    assert forall |i:int| 0<=i<v.ids.len() implies
        v.values.dom().contains(#[trigger] v.ids[i]) && v.values[v.ids[i]]==d.0[i] by {
        assert(keys[i]==i && keys.contains(i));
        assert(keys.to_set().contains(i));
    }
    v
}

// Observe each entry's own values. The shared layout fixes the cell identities
// only until CLOSE; this does not assert that the values have stayed constant.
#[verifier::spinoff_prover]
proof fn scope_cell_prefixes(x:Ctx,b:Gen,d:Snapshot,frames:Seq<Snapshot>,limits:Seq<int>)
    -> (out:(RegisterCells,Seq<RegisterCells>))
    requires serves(x,b), x.l.regs.len()<=d.0.len(), limits.len()==frames.len(),
        forall |i:int| 0<=i<frames.len() ==> x.l.regs.len()<=(#[trigger] frames[i]).0.len(),
    ensures register_cell_view(x,d,out.0), out.1.len()==frames.len(),
        forall |i:int| 0<=i<frames.len() ==> ({let entry=#[trigger] out.1[i];
            &&& register_cell_view(x,frames[i],entry)
            &&& entry.ids.take(limits[i])==out.0.ids.take(limits[i])
        }),
{
    let parked=observe_register_cells(x,b,d);
    let entries=frames.map_values(|e:Snapshot| read_register_cells(x,e));
    assert forall |i:int| 0<=i<frames.len() implies ({let entry=#[trigger] entries[i];
        register_cell_view(x,frames[i],entry) && entry.ids.take(limits[i])==parked.ids.take(limits[i])
    }) by { observe_register_cells(x,b,frames[i]); }
    (parked,entries)
}

pub(crate) closed spec fn scope_raw_entry(a:Gen,raw:Gen,b:Gen) -> bool {
    forall |x:Ctx,code:Seq<u32>,c:Snapshot,to:int| #[trigger] halts(a,b,x,code,c,to)
        ==> halts(a,raw,x,code,c,to)
}

// Name patching and the enclosing break targets leave every other body word alone.
#[verifier::spinoff_prover]
proof fn scoped_patch_frame(body:Block,l:LayoutBlock,b:Gen,x:Ctx,code:Seq<u32>,c:Snapshot,to:int)
    requires layout_block(body,l), l.closed==Some(b),
        prefix(l.image.unwrap().patched,b.code), halts(l.image.unwrap().entry,b,x,code,c,to),
    ensures ({let a=l.image.unwrap().entry; let raw=layout_image(l,a);
        forall |i:int| l.left<=i<l.right && !goto_lowering::owns_site(l.labels,i as usize) && !stopped(a,b,i)
            ==> #[trigger] code[i]==raw.code[i]
    }),
{
    hide(layout_block);
    layout_emitted(body,l);
    let a=l.image.unwrap().entry;
    let raw=layout_image(l,a);
    let patched=l.image.unwrap().patched;
    let aimed=aim(a,b,code);
    assert forall |i:int| l.left<=i<l.right && !goto_lowering::owns_site(l.labels,i as usize) && !stopped(a,b,i)
        implies #[trigger] code[i]==raw.code[i] by {
        assert(l.right==patched.len() && patched.len()<=b.code.len()) by { reveal(prefix); }
        goto_lowering::unowned_patch_word(raw.code,patched,l.labels,i);
        assert(code[i]==aimed.code[i]) by { reveal(halts); reveal(begins); reveal(starts); reveal(wired); reveal(aim); }
        assert(aimed.code[i]==b.code[i]) by { reveal(aim); }
        assert(b.code[i]==patched[i]);
    }
}

// The owner patch supplies the JMP, and no break fixup can replace it
// or the adjacent CLOSE on the way to the executing image.
#[verifier::spinoff_prover]
pub(super) proof fn executing_park_words(body:Block,l:LayoutBlock,b:Gen,x:Ctx,code:Seq<u32>,c:Snapshot,to:int,
    i:int,o:goto_lowering::SiteOrigin,path:Seq<int>)
    requires layout_block(body,l), l.closed==Some(b), halts(l.image.unwrap().entry,b,x,code,c,to),
        prefix(l.image.unwrap().patched,b.code),
        0<=i<body.len(), site_goto(l.sites[i],o), layout_at(l,path).is_some(), layout_at(l,path).unwrap().jump==Some(o),
    ensures park_in(code,l.left,l.right,o), code[o.pc as int]==l.image.unwrap().patched[o.pc as int],
        code[goto_lowering::goto_entry(o)]==l.image.unwrap().patched[goto_lowering::goto_entry(o)],
{
    hide(layout_block);
    layout_emitted(body,l);
    let a=l.image.unwrap().entry;
    let patched=l.image.unwrap().patched;
    let aimed=aim(a,b,code);
    park_in_image(body,l,i,o);
    layout_named_not_break(body,l,path,o);
    let at=goto_lowering::goto_entry(o);
    assert(a.code.len()==l.left && l.left<=at<=o.pc<l.right);
    assert(l.right==patched.len()<=b.code.len()) by { reveal(prefix); }
    assert(aimed.code.len()==b.code.len() && b.code.len()<code.len()
        && code[at]==aimed.code[at] && code[o.pc as int]==aimed.code[o.pc as int]) by {
        reveal(halts); reveal(begins); reveal(starts); reveal(wired); reveal(aim);
    }
    assert(aimed.code[at]==b.code[at] && aimed.code[o.pc as int]==b.code[o.pc as int]) by { reveal(aim); }
    assert(b.code[at]==patched[at] && b.code[o.pc as int]==patched[o.pc as int]);
}

// The entry is either the first physical run group or an empty scope's end.
#[verifier::spinoff_prover]
proof fn scoped_walk_seed(body:Block,l:LayoutBlock,b:Gen,x:Ctx,code:Seq<u32>,c:Snapshot,to:int)
    requires layout_block(body,l), l.closed==Some(b), halts(l.image.unwrap().entry,b,x,code,c,to),
        body.len()==0 ==> b==l.image.unwrap().entry,
    ensures ({let a=l.image.unwrap().entry; let s=store(a,x,c);
        &&& reaches(x.l,code,c,c) && c.3==l.left && a.top<=x.l.regs.len()<=c.0.len()
        &&& if body.len()==0 {
            c.3==l.right==b.code.len() && s.locals.len()<=x.l.regs.len()<=c.0.len()
                && c.0.take(s.locals.len() as int)==s.locals && heap(x.l,c)==store_heap(s)
        } else {
            let r=l.runs[group_index(l.runs,0)];
            r.pre==a && c.3==l.sites[0].left==r.pre.code.len()
                && span(body@,r.from,0,r.pre.scope)(x,store(r.pre,x,c))==Some((a.scope,Outcome::Normal,s))
        }
    }),
{
    hide(layout_block);
    layout_emitted(body,l);
    let a=l.image.unwrap().entry;
    stay(x.l,code,c);
    assert(c.3==l.left && b.top<=x.l.regs.len()<=c.0.len()) by {
        reveal(halts); reveal(begins); reveal(starts); reveal(wired); reveal(aim);
    }
    if body.len()==0 {
        assert(l.left==l.right) by { reveal(layout_block); }
        let s=store(a,x,c);
        assert(reflects(a,x,c,s)) by { reveal(halts); }
        reflected_heap(a,x,c,s);
    } else {
        first_group_source(body,l,x,store(a,x,c));
    }
}

// Appending the fallthrough CLOSE and restoring the compiler's locals
// do not change how a raw, unpatched scope starts.
#[verifier::spinoff_prover]
proof fn left_block_raw_entry(a:Gen,raw:Gen,b:Gen)
    requires housed(a,raw), b.top==a.top<=raw.top, raw.stack<=b.stack, raw.scope.flags==b.scope.flags,
        prefix(raw.constants,b.constants), prefix(raw.captured,b.captured), prefix(raw.children,b.children), raw.outer==b.outer,
        raw.exits==b.exits, prefix(raw.code,b.code),
    ensures scope_raw_entry(a,raw,b),
{
    assert forall |x:Ctx,code:Seq<u32>,c:Snapshot,to:int| #[trigger] halts(a,b,x,code,c,to)
        implies halts(a,raw,x,code,c,to) by {
        let (ar,ab)=(aim(a,raw,code),aim(a,b,code));
        served(x,ar,ab);
        assert(raw.top<=x.l.regs.len()) by { housed_top(a,raw,x.l.regs.len() as int); }
        assert forall |i:int| a.code.len()<=i<ar.code.len() implies #[trigger] code[i]==ar.code[i] by {
            assert(stopped(a,b,i)==stopped(a,raw,i));
            assert(code[i]==ab.code[i] && raw.code[i]==b.code[i]);
        }
        assert(halts(a,raw,x,code,c,to)) by {
            use super::super::super::capture;
            reveal(halts); reveal(begins); reveal(starts); reveal(wired);
            assert forall |r:int| #[trigger] capture::open_slots(c.1).contains(r) implies 0<=r<raw.top by {}
        }
    }
}

pub(crate) closed spec fn scope_departures(a:Gen,b:Gen,body:Block) -> bool {
    forall |x:Ctx,code:Seq<u32>,c:Snapshot,to:int| #[trigger] halts(a,b,x,code,c,to) ==> ({
        if let Some((Outcome::Goto(name,live),t))=linear_block_run(body,a.scope,x,store(a,x,c)) {
            let e=goto_lowering::scope_entry(a,body,x,c);
            &&& goto_lowering::scope_entry_domain(e,x)
            &&& t==clip(live,e.store.locals.len() as int)
            &&& exists |d:Snapshot| #[trigger] arrived(a,b,x,code,c,d,Outcome::Goto(name,live),t,to)
        } else { true }
    })
}

// Read the scope entry from its own machine snapshot. Only the exit's
// live-domain projection comes from the parked goto snapshot.
#[verifier::spinoff_prover]
proof fn left_block_departures(a:Gen,b:Gen,body:Block)
    requires sane(a), widened(a,b), runs(a,b,block_meaning(body,a.scope)),
    ensures scope_departures(a,b,body),
{
    assert forall |x:Ctx,code:Seq<u32>,c:Snapshot,to:int| #[trigger] halts(a,b,x,code,c,to) implies ({
        if let Some((Outcome::Goto(name,live),t))=linear_block_run(body,a.scope,x,store(a,x,c)) {
            let e=goto_lowering::scope_entry(a,body,x,c);
            &&& goto_lowering::scope_entry_domain(e,x)
            &&& t==clip(live,e.store.locals.len() as int)
            &&& exists |d:Snapshot| #[trigger] arrived(a,b,x,code,c,d,Outcome::Goto(name,live),t,to)
        } else { true }
    }) by {
        let s=store(a,x,c);
        if let Some((Outcome::Goto(name,live),t))=linear_block_run(body,a.scope,x,s) {
            let act=block_meaning(body,a.scope);
            assert(act(x,s)==Some((Outcome::Goto(name,live),t)));
            let d=choose |d:Snapshot| #[trigger] arrived(a,b,x,code,c,d,Outcome::Goto(name,live),t,to);
            let e=goto_lowering::scope_entry(a,body,x,c);
            assert(e.store.locals.len()==a.top);
            assert(goto_lowering::scope_entry_domain(e,x));
            assert(t.locals.len()<=a.top) by { reveal(linear_block_run); reveal(run_block); }
            assert(d.0.take(live.locals.len() as int).take(a.top) =~= d.0.take(a.top));
            assert(clip(t,a.top)==t) by { assert(t.locals.take(t.locals.len() as int) =~= t.locals); }
            assert(store(a,x,d)==clip(live,a.top));
        }
    }
}

#[verifier::spinoff_prover]
pub(super) proof fn emitted_scope_departure(body:Block,l:LayoutBlock,x:Ctx,code:Seq<u32>,c:Snapshot,to:int,
    name:Seq<char>,live:Store,t:Store) -> (e:goto_lowering::ScopeEntry)
    requires layout_block(body,l), l.closed.is_some(),
        halts(l.image.unwrap().entry,l.closed.unwrap(),x,code,c,to),
        linear_block_run(body,l.image.unwrap().entry.scope,x,store(l.image.unwrap().entry,x,c))==Some((Outcome::Goto(name,live),t)),
    ensures e==goto_lowering::scope_entry(l.image.unwrap().entry,body,x,c), e.store.locals.len()==l.image.unwrap().entry.top,
        goto_lowering::scope_entry_domain(e,x), t==clip(live,e.store.locals.len() as int),
{
    hide(layout_block);
    layout_emitted(body,l);
    let a=l.image.unwrap().entry;
    let b=l.closed.unwrap();
    assert(halts(a,b,x,code,c,to));
    assert(b.top==a.top && a.top<=c.0.len());
    goto_lowering::scope_entry(a,body,x,c)
}

// A generator that has emitted nothing: these parameters, no literal, and
// captures its enclosing functions have.
pub(crate) closed spec fn made(g: Gen, locals: Seq<(String, usize)>, count: int) -> bool {
    &&& g.scope.locals == locals && g.top == count && locals.len() == count && count<=g.stack<=255 && g.hashed
    &&& lowered_frame::frame_covers(g.code,g.stack) && lowered_frame::children_fit(g.children,g.stack)
    &&& 0<=g.scope.fixed<=g.stack && (g.scope.flags==2 ==> g.scope.fixed<g.stack)
    &&& g.constants.len() == 0 && g.index is None
    &&& forall |i: int| 0 <= i < g.captured.len() ==> visible(g.outer, #[trigger] g.captured[i]@)
}

// What a while loop does when it ends within n tests.
pub(crate) closed spec fn iterated(test: Expr, body: Block, g: Scope, n: nat, x: Ctx, s: Store) -> Run
    decreases n,
{
    if n == 0 { None } else {
        match meaning(test, g)(x, s) {
            None => None,
            Some(out) => if !live(out.0) { Some((Outcome::Normal, out.1)) } else {
                match block_meaning(body, g)(x, out.1) {
                    Some(r) => if r.0 is Normal { iterated(test, body, g, (n - 1) as nat, x, r.1) } else { Some(r) },
                    None => None,
                }
            },
        }
    }
}

// A round keeps no more locals than it started with.
proof fn iterated_locals(test: Expr, body: Block, g: Scope, n: nat, x: Ctx, s: Store)
    requires iterated(test, body, g, n, x, s).is_some(),
    ensures iterated(test, body, g, n, x, s).unwrap().1.locals.len() <= s.locals.len(),
    decreases n,
{
    let out = meaning(test, g)(x, s).unwrap();
    eval_locals(test, g, x, s);
    if live(out.0) {
        let r = block_meaning(body, g)(x, out.1).unwrap();
        assert(r.1.locals.len() <= out.1.locals.len());
        if r.0 is Normal {
            iterated_locals(test, body, g, (n - 1) as nat, x, r.1);
        }
    }
}

pub(crate) closed spec fn looped(test: Expr, body: Block, g: Scope, n: nat) -> Blocks {
    |x: Ctx, s: Store| iterated(test, body, g, n, x, s)
}

// A break contributes the still-live operands, not just the surviving locals.
closed spec fn while_leave(s: Store, run: Run) -> Run {
    if close_pending(s.log,s.locals.len() as int) { None } else { match run {
        Some((Outcome::Broke(regs),t)) => leave_store(s.locals.len() as usize,Store{ locals:regs, ..t }),
        Some((Outcome::Normal,t)) => leave_store(s.locals.len() as usize,t),
        _ => run,
    } }
}

pub(crate) closed spec fn left_loop(test: Expr, body: Block, g: Scope, n: nat) -> Blocks {
    |x: Ctx,s: Store| while_leave(s,iterated(test,body,g,n,x,s))
}

// The parts of the finished loop: the test, unless literally true, the
// body and the jump back.
pub(crate) closed spec fn loop_parts(a: Gen, t: Gen, h: Gen, f: Gen, test: Expr, body: Block) -> bool {
    let n = h.code.len() as int;
    &&& grows(a, t) && widened(t, h) && runs(t, h, block_meaning(body, a.scope)) && widened(a, f)
    &&& f.constants == h.constants && f.captured == h.captured && f.children==h.children
        && f.outer == h.outer && f.stack == h.stack
    &&& f.exits == h.exits && f.goto_sites==h.goto_sites
    &&& f.code.len() == n + 1 && tag(f.code[n]) == 56 && n + 1 + delta(f.code[n]) == a.code.len()
    &&& forall |k: int| t.code.len() <= k < n ==> #[trigger] f.code[k] == h.code[k]
    &&& {
        ||| t == a && known_truth(test, true)
        ||| chooses(a, t, meaning(test, a.scope)) && a.code.len() < t.code.len()
            && (forall |k: int| a.code.len() <= k < t.code.len() - 1 ==> #[trigger] f.code[k] == t.code[k])
            && tag(f.code[t.code.len() - 1]) == 56 && t.code.len() + delta(f.code[t.code.len() - 1]) == n + 1
    }
}

// Replay with unrelated registrations disabled, preserving the allocation
// schedule even if the body reaches a word outside its own range.
#[verifier::spinoff_prover]
proof fn body_without_tbc(a: Gen,b: Gen,x: Ctx,code: Seq<u32>,c: Snapshot,to: int,act: Blocks,o: Outcome,t: Store)
    requires widened(a,b), halts(a,b,x,code,c,to), runs(a,b,act), act(x,store(a,x,c)) == Some((o,t)),
        o is Broke || o is Normal, !close_pending(c.1,a.top),
        forall |i: int| a.code.len() <= i < b.code.len() ==> tag(#[trigger] code[i]) != 55 && tag(code[i]) != 75,
    ensures !close_pending(t.log,a.top),
{
    let words = Seq::new(code.len(), |i: int| world_threading::without_registration(code[i]));
    assert forall |i: int| a.code.len() <= i < b.code.len() implies #[trigger] words[i] == code[i] by {};
    assert(starts(a.code.len() as int,aim(a,b,code),x,code,c));
    world_threading::masked_allocations(x,code,words,c);
    assert(words.len() == code.len());
    if x.l.hidden || b.scope.flags == 2 { assert(words[0]==code[0]); }
    assert(halts(a,b,x,words,c,to)) by {
        assert forall |j: int| a.exits.len() <= j < b.exits.len() implies
            jumps_to(words,#[trigger] b.exits[j] as int,to) by {
            assert(a.code.len() <= b.exits[j] < b.code.len());
        }
        assert(begins(a.code.len() as int,aim(a,b,words),x,words,c)) by {
            assert forall |i: int| a.code.len() <= i < b.code.len() implies #[trigger] words[i] == aim(a,b,words).code[i] by {
                assert(code[i] == aim(a,b,code).code[i]);
            }
        }
    }
    let d = choose |d: Snapshot| #[trigger] arrived(a,b,x,words,c,d,o,t,to);
    let n = choose |n: nat| #[trigger] world_trace(x.l,c,words,n) == Some(d);
    assert forall |i: int| 0 <= i < words.len() implies tag(#[trigger] words[i]) != 55 && tag(words[i]) != 75 by {
        assert(tag(127u32)==127) by (bit_vector);
    }
    trace_without_tbc(x.l,words,c,d,n,a.top);
}

#[verifier::spinoff_prover]
proof fn marked_body_exit(a:Gen,b:Gen,x:Ctx,code:Seq<u32>,c:Snapshot,to:int,act:Blocks,o:Outcome,t:Store,owners:Seq<bool>)
    requires entered(a,b), halts(a,b,x,code,c,to), runs(a,b,act), act(x,store(a,x,c))==Some((o,t)),
        o is Normal || o is Broke,
        super::closure_lowering::marked_range(b.code,a.code.len() as int,b.code.len() as int,b.children,owners),
        super::super::super::capture::cells_owned(c.1,owners),
    ensures super::super::super::capture::cells_owned(t.log,owners),
{
    let probe=scope_probe(a,b,x,code,c,to);
    let d=choose |d:Snapshot| #[trigger] arrived(a,b,x,probe,c,d,o,t,to);
    scope_probe_owners(a,b,x,probe,c,d,to,owners);
    if o is Normal { ended_at(b,x,probe,c,d,t); }
    assert(t.log==d.1);
}

pub(crate) closed spec fn no_tbc_words(a: Gen,b: Gen,start: int) -> bool {
    forall |i: int| start <= i < b.code.len() && !stopped(a,b,i) ==> tag(#[trigger] b.code[i]) != 55 && tag(b.code[i]) != 75
}

pub(crate) closed spec fn no_tbc_exit(a: Gen,b: Gen,start: int,act: Blocks) -> bool {
    forall |x: Ctx,code: Seq<u32>,c: Snapshot,to: int|
        #[trigger] halts(a,b,x,code,c,to) && !close_pending(c.1,a.top)
        && (#[trigger] act(x,store(a,x,c))).is_some()
        && (act(x,store(a,x,c)).unwrap().0 is Normal || (no_tbc_words(a,b,start) && act(x,store(a,x,c)).unwrap().0 is Broke))
        ==> !close_pending(act(x,store(a,x,c)).unwrap().1.log,a.top)
}

pub(crate) closed spec fn while_cells(a:Gen,b:Gen,act:Blocks) -> bool {
    forall |x:Ctx,code:Seq<u32>,c:Snapshot,to:int|
        #[trigger] halts(a,b,x,code,c,to) && (#[trigger] act(x,store(a,x,c))).is_some()
        && act(x,store(a,x,c)).unwrap().0 is Broke ==>
        super::super::super::capture::open_below(act(x,store(a,x,c)).unwrap().1.log,a.top)
}

// A normal iteration contributes no departure. Only the iteration
// that parks at the escaping goto contributes its actual entry.
closed spec fn loop_goto_entry(t:Gen,h:Gen,body:Block,x:Ctx,code:Seq<u32>,c:Snapshot,d:Snapshot,o:Outcome,out:Store,to:int) -> bool {
    exists |entry:Snapshot| #[trigger] arrived(t,h,x,code,entry,d,o,out,to)
        && reaches(x.l,code,c,entry) && halts(t,h,x,code,entry,to)
        && block_meaning(body,t.scope)(x,store(t,x,entry))==Some((o,out))
}

proof fn prepend_loop_goto(t:Gen,h:Gen,body:Block,x:Ctx,code:Seq<u32>,start:Snapshot,c:Snapshot,d:Snapshot,
    o:Outcome,out:Store,to:int)
    requires reaches(x.l,code,start,c), loop_goto_entry(t,h,body,x,code,c,d,o,out,to),
    ensures loop_goto_entry(t,h,body,x,code,start,d,o,out,to),
{
    let entry=choose |entry:Snapshot| #[trigger] arrived(t,h,x,code,entry,d,o,out,to)
        && reaches(x.l,code,c,entry) && halts(t,h,x,code,entry,to)
        && block_meaning(body,t.scope)(x,store(t,x,entry))==Some((o,out));
    join(x.l,code,start,c,entry);
}

#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
proof fn iterations(a: Gen, t: Gen, h: Gen, f: Gen, test: Expr, body: Block, n: nat, x: Ctx, code: Seq<u32>,
                    c: Snapshot, o: Outcome, out: Store, to: int, unmarked:bool)
    requires
        sane(a), loop_parts(a, t, h, f, test, body), halts(a, f, x, code, c, to),
        iterated(test, body, a.scope, n, x, store(a, x, c)) == Some((o, out)),
        unmarked ==> super::closure_lowering::marked_range(h.code,t.code.len() as int,h.code.len() as int,
            h.children,Seq::new(a.top as nat,|_:int| true)),
    ensures exists |d: Snapshot| #[trigger] arrived(a, f, x, code, c, d, o, out, to)
            && (o is Goto ==> loop_goto_entry(t,h,body,x,code,c,d,o,out,to)),
        unmarked && o is Broke ==> super::super::super::capture::open_below(out.log,a.top),
        !close_pending(c.1,a.top) && (o is Normal || (no_tbc_words(a,f,t.code.len() as int) && o is Broke))
            ==> !close_pending(out.log,a.top),
    decreases n,
{
    let silent = !close_pending(c.1,a.top) && (o is Normal || (no_tbc_words(a,f,t.code.len() as int) && o is Broke));
    let start = a.code.len() as int;
    let last = h.code.len() as int;
    let s = store(a, x, c);
    let m = meaning(test, a.scope);
    let got = m(x, s).unwrap();
    let af = aim(a, f, code);
    served(x, t, af);
    served(x, h, af);
    // Only the body breaks.
    assert forall |k: int| !(t.code.len() <= k < last) implies !stopped(a, f, k) by {
        assert forall |j: int| a.exits.len() <= j < f.exits.len() implies #[trigger] f.exits[j] != k by {
            assert(h.exits[j] == f.exits[j]);
        }
    }
    let d: Snapshot = if t == a && known_truth(test, true) {
        stay(x.l, code, c);
        assert(eval(test, a.scope, x, s).is_some());
        assert(live(got.0) && got.1 == s);
        c
    } else {
        served(x, open(t), af);
        assert forall |k: int| start <= k < open(t).code.len() implies #[trigger] code[k] == open(t).code[k] by {
            assert(code[k] == af.code[k]);
        }
        assert(code[t.code.len() - 1] == af.code[t.code.len() - 1]);
        assert(starts(start, open(t), x, code, c));
        assert(jumps(t, code));
        assert(store(t, x, c) == s);
        choose |d: Snapshot| #[trigger] forked(t, x, code, c, got.0, d, a.top)
            && reflects(t,x,d, got.1)
    };
    assert(store(a, x, d) == got.1);
    if silent {
        eval_locals(test,a.scope,x,s);
        assert(!close_pending(d.1,a.top));
    }
    if !live(got.0) {
        assert(arrived(a, f, x, code, c, d, o, out, to));
    } else {
        let r = block_meaning(body, a.scope)(x, got.1).unwrap();
        let th = aim(t, h, code);
        assert forall |k: int| t.code.len() <= k < last implies #[trigger] code[k] == th.code[k] by {
            assert(stopped(a, f, k) == stopped(t, h, k));
            assert(code[k] == af.code[k]);
        }
        assert forall |j: int| t.exits.len() <= j < h.exits.len() implies
            jumps_to(code, #[trigger] h.exits[j] as int, to) by { assert(f.exits[j] == h.exits[j]); }
        assert(d.3 == t.code.len());
        allocation_schedule_reached(x,code,c,d);
        assert(halts(t, h, x, code, d, to));
        assert(store(t, x, d) == got.1);
        if silent && r.0 is Normal && !empty_block(body) {
            let (_,_,before) = stmt_run(body@,a.scope,x,got.1).unwrap();
            let base = a.top as usize;
            let reply = drain_scope(base,before.locals,store_heap(before),None).unwrap();
            drain_keeps_lower_registrations(base,before.locals,store_heap(before),reply,a.top);
        }
        if silent && r.0 is Broke {
            assert forall |i: int| t.code.len() <= i < h.code.len() implies tag(#[trigger] code[i]) != 55 && tag(code[i]) != 75 by {
                if stopped(a,f,i) {
                    let j = choose |j: int| a.exits.len() <= j < f.exits.len() && #[trigger] f.exits[j] == i;
                    assert(jumps_to(code,f.exits[j] as int,to));
                } else {
                    assert(tag(f.code[i]) != 55);
                    assert(code[i] == f.code[i]);
                }
            }
            body_without_tbc(t,h,x,code,d,to,block_meaning(body,a.scope),r.0,r.1);
        }
        if unmarked && r.0 is Broke {
            use super::super::super::capture;
            let owners=Seq::new(a.top as nat,|_:int| true);
            capture::owners_at_entry(d.1,owners,a.top);
            marked_body_exit(t,h,x,code,d,to,block_meaning(body,a.scope),r.0,r.1,owners);
            capture::owned_below(r.1.log,owners);
        }
        let e = choose |e: Snapshot| #[trigger] arrived(t, h, x, code, d, e, r.0, r.1, to);
        prepend_arrival(t, h, x, code, c, d, e, r.0, r.1, to);
        if !(r.0 is Normal) {
            assert(o == r.0 && out == r.1);
            assert(store(a, x, e) == store(t, x, e));
            if o is Goto {
                widen_pause(t,h,a,f,e,o);
                assert(arrived(t,h,x,code,d,e,o,out,to));
                assert(loop_goto_entry(t,h,body,x,code,c,e,o,out,to));
            }
            assert(arrived(a, f, x, code, c, e, o, out, to));
        } else {
            let next = r.1;
            assert(code[last] == af.code[last]);
            jump_step(x.l, code, e, start);
            let again: Snapshot = (e.0, e.1, e.2, start);
            join(x.l, code, c, e, again);
            allocation_schedule_reached(x,code,c,again);
            assert(halts(a, f, x, code, again, to));
            assert(store(a, x, again) == next);
            iterations(a, t, h, f, test, body, (n - 1) as nat, x, code, again, o, out, to,unmarked);
            let z = choose |z: Snapshot| #[trigger] arrived(a, f, x, code, again, z, o, out, to)
                && (o is Goto ==> loop_goto_entry(t,h,body,x,code,again,z,o,out,to));
            if o is Goto { prepend_loop_goto(t,h,body,x,code,c,again,z,o,out,to); }
            prepend_arrival(a, f, x, code, c, again, z, o, out, to);
            assert(arrived(a, f, x, code, c, z, o, out, to));
        }
    }
}

#[verifier::spinoff_prover]
proof fn selected_while_entry(a:Gen,f:Gen,test:Expr,body:Block,l:LayoutBlock,n:nat,x:Ctx,code:Seq<u32>,
    c:Snapshot,to:int,name:Seq<char>,live:Store,out:Store) -> (w:(Snapshot,Snapshot,goto_lowering::ScopeEntry))
    requires sane(a), layout_block(body,l), l.closed.is_some(),
        loop_parts(a,l.image.unwrap().entry,l.closed.unwrap(),f,test,body), halts(a,f,x,code,c,to),
        iterated(test,body,a.scope,n,x,store(a,x,c))==Some((Outcome::Goto(name,live),out)),
    ensures ({let (entry,d,e)=w; let t=l.image.unwrap().entry; let h=l.closed.unwrap();
        &&& reaches(x.l,code,c,entry) && halts(t,h,x,code,entry,to)
        &&& linear_block_run(body,t.scope,x,store(t,x,entry))==Some((Outcome::Goto(name,live),out))
        &&& arrived(t,h,x,code,entry,d,Outcome::Goto(name,live),out,to)
        &&& arrived(a,f,x,code,c,d,Outcome::Goto(name,live),out,to)
        &&& e==goto_lowering::scope_entry(t,body,x,entry) && goto_lowering::scope_entry_domain(e,x)
    }),
{
    hide(layout_block);
    let t=l.image.unwrap().entry;
    let h=l.closed.unwrap();
    let o=Outcome::Goto(name,live);
    iterations(a,t,h,f,test,body,n,x,code,c,o,out,to,false);
    let d=choose |d:Snapshot| #[trigger] arrived(a,f,x,code,c,d,o,out,to) && loop_goto_entry(t,h,body,x,code,c,d,o,out,to);
    let entry=choose |entry:Snapshot| #[trigger] arrived(t,h,x,code,entry,d,o,out,to)
        && reaches(x.l,code,c,entry) && halts(t,h,x,code,entry,to)
        && block_meaning(body,t.scope)(x,store(t,x,entry))==Some((o,out));
    let e=emitted_scope_departure(body,l,x,code,entry,to,name,live,out);
    (entry,d,e)
}

#[verifier::spinoff_prover]
proof fn loop_runs(a: Gen, t: Gen, h: Gen, g3: Gen, f: Gen, test: Expr, body: Block, unmarked:bool)
    requires
        sane(a), grows(a, t),
        (t == a && truth(test) == Some(true))
            || (chooses(a, t, meaning(test, a.scope)) && t.code.len() > a.code.len()),
        widened(t, h), runs(t, h, block_meaning(body, t.scope)),
        g3 == (Gen { code: h.code.push(g3.code.last()), ..h }), tag(g3.code.last()) == 56,
        h.code.len() + 1 + delta(g3.code.last()) == a.code.len(),
        if t == a { f == g3 } else { patched(g3, f, t.code.len() - 1) },
        unmarked ==> super::closure_lowering::marked_range(h.code,t.code.len() as int,h.code.len() as int,
            h.children,Seq::new(a.top as nat,|_:int| true)),
    ensures loop_parts(a,t,h,f,test,body), widened(a, f), forall |n: nat| runs(a, f, #[trigger] looped(test, body, a.scope, n))
        && no_tbc_exit(a,f,t.code.len() as int,looped(test,body,a.scope,n))
        && (unmarked ==> while_cells(a,f,looped(test,body,a.scope,n))),
{
    truth_value(test);
    let start = a.code.len() as int;
    let last = h.code.len() as int;
    assert(sane(g3));
    assert(widened(a, f)) by {
        assert forall |k: int| 0 <= k < a.code.len() implies #[trigger] f.code[k] == a.code[k] by {
            assert(t.code[k] == a.code[k]);
            assert(h.code[k] == t.code[k]);
            assert(g3.code[k] == h.code[k]);
        }
        assert(prefix(a.constants, f.constants)) by {
            assert forall |k: int| 0 <= k < a.constants.len() implies #[trigger] f.constants[k] == a.constants[k] by {
                assert(t.constants[k] == a.constants[k]);
                assert(h.constants[k] == t.constants[k]);
            }
        }
        assert(prefix(a.captured, f.captured)) by {
            assert forall |k: int| 0 <= k < a.captured.len() implies #[trigger] f.captured[k] == a.captured[k] by {
                assert(t.captured[k] == a.captured[k]);
                assert(h.captured[k] == t.captured[k]);
            }
        }
        assert forall |j: int| a.exits.len() <= j < f.exits.len() implies
            a.code.len() <= #[trigger] f.exits[j] < f.code.len() by { assert(h.exits[j] == f.exits[j]); }
    }
    assert(f.code[last] == g3.code[last]);
    assert forall |k: int| t.code.len() <= k < last implies #[trigger] f.code[k] == h.code[k] by {
        assert(g3.code[k] == h.code[k]);
    }
    if t != a {
        assert forall |k: int| a.code.len() <= k < t.code.len() - 1 implies #[trigger] f.code[k] == t.code[k] by {
            assert(h.code[k] == t.code[k]);
            assert(g3.code[k] == h.code[k]);
        }
    }
    assert(loop_parts(a, t, h, f, test, body));
    assert forall |n: nat| runs(a, f, #[trigger] looped(test, body, a.scope, n))
        && no_tbc_exit(a,f,t.code.len() as int,looped(test,body,a.scope,n))
        && (unmarked ==> while_cells(a,f,looped(test,body,a.scope,n))) by {
        let act=looped(test,body,a.scope,n);
        assert forall |x:Ctx,code:Seq<u32>,c:Snapshot,to:int|
            #[trigger] halts(a,f,x,code,c,to) && (#[trigger] act(x,store(a,x,c))).is_some() implies ({
                let (o,out)=act(x,store(a,x,c)).unwrap();
                &&& ran(a,f,x,code,c,to,o,out)
                &&& (!close_pending(c.1,a.top) && (o is Normal || o is Broke && no_tbc_words(a,f,t.code.len() as int))
                    ==> !close_pending(out.log,a.top))
                &&& (unmarked && o is Broke ==> super::super::super::capture::open_below(out.log,a.top))
            }) by {
            let (o,out)=act(x,store(a,x,c)).unwrap();
            iterations(a,t,h,f,test,body,n,x,code,c,o,out,to,unmarked);
        }
    }
}

// The first branch whose test is true runs, else the fallback.
#[verifier::opaque]
pub(crate) closed spec fn chosen(bs: Seq<(Expr, Block)>, fallback: Block, g: Scope, x: Ctx, s: Store) -> Run
    decreases bs.len(),
{
    if bs.len() == 0 { block_meaning(fallback, g)(x, s) } else {
        match meaning(bs[0].0, g)(x, s) {
            None => None,
            Some(out) => if live(out.0) { block_meaning(bs[0].1, g)(x, out.1) }
                else { chosen(bs.skip(1), fallback, g, x, out.1) },
        }
    }
}

proof fn selected_branch(bs: Seq<(Expr, Block)>, fallback: Block, g: Scope, x: Ctx, s: Store)
    ensures chosen(bs, fallback, g, x, s) == if bs.len() == 0 { block_meaning(fallback, g)(x, s) }
        else { match meaning(bs[0].0, g)(x, s) {
            None => None,
            Some((v, t)) => if live(v) { block_meaning(bs[0].1, g)(x, t) }
                else { chosen(bs.skip(1), fallback, g, x, t) },
        } },
{
    reveal_with_fuel(chosen, 1);
}

pub(crate) closed spec fn choice(bs: Seq<(Expr, Block)>, fallback: Block, g: Scope) -> Blocks {
    |x: Ctx, s: Store| chosen(bs, fallback, g, x, s)
}

// The words of the first i branches, with the jumps in ends still open.
// Once those reach a common place, a run arrives there, or goes on at the
// end of the words with every test so far false and the store unchanged.
// A last branch with no else has no jump and ends in the second place.
pub(crate) closed spec fn branched(a: Gen, b: Gen, bs: Seq<(Expr, Block)>, fallback: Block, i: int,
                ends: Seq<usize>) -> bool {
    forall |x: Ctx, code: Seq<u32>, c: Snapshot, to: int, bt: int|
        #[trigger] pending_ends(a, b, ends, x, code, c, to, bt) ==>
        match chosen(bs, fallback, a.scope, x, store(a, x, c)) {
            None => true,
            Some(out) => exists |d: Snapshot| #[trigger] passed(a, b, bs, fallback, i, x, code, c, to, bt, d, out.0, out.1),
        }
}

pub(crate) closed spec fn pending_ends(a: Gen, b: Gen, ends: Seq<usize>, x: Ctx, code: Seq<u32>, c: Snapshot,
                to: int, bt: int) -> bool {
    &&& serves(x, b) && b.code.len() <= to < code.len()
    &&& allocation_schedule(x,code,c)
    &&& (x.l.hidden || b.scope.flags == 2 ==> tag(code[0]) == 83)
    &&& forall |i: int| a.code.len() <= i < b.code.len() && !opened(ends, i) && !stopped(a, b, i) ==>
        #[trigger] code[i] == b.code[i]
    &&& forall |j: int| 0 <= j < ends.len() ==> jumps_to(code, #[trigger] ends[j] as int, to)
    &&& forall |j: int| a.exits.len() <= j < b.exits.len() ==> jumps_to(code, #[trigger] b.exits[j] as int, bt)
    &&& a.exits.len() < b.exits.len() ==> b.code.len() <= bt < code.len()
    &&& c.3 == a.code.len() && a.top <= x.l.regs.len() <= c.0.len()
    &&& super::super::super::capture::open_below(c.1,a.top)
    &&& forall |i: int| 0 <= i < x.l.up.len() ==> x.l.regs.len() <= #[trigger] x.l.up@[i] < c.0.len()
    &&& forall |i: int, j: int| 0 <= i < j < x.l.up.len() ==> #[trigger] x.l.up@[i] != #[trigger] x.l.up@[j]
}

pub(crate) closed spec fn opened(ends: Seq<usize>, i: int) -> bool {
    exists |j: int| 0 <= j < ends.len() && #[trigger] ends[j] == i
}

closed spec fn arm_block(bs:Seq<(Expr,Block)>,fallback:Block,k:int) -> Block {
    if k<bs.len() {bs[k].1} else {fallback}
}

closed spec fn arm_goto_entry(bs:Seq<(Expr,Block)>,fallback:Block,i:int,x:Ctx,code:Seq<u32>,c:Snapshot,
    d:Snapshot,o:Outcome,t:Store,to:int) -> bool {
    exists |j:int,a:Gen,b:Gen,entry:Snapshot|
        #![trigger arm_block(bs,fallback,j), arrived(a,b,x,code,entry,d,o,t,to)]
        0<=j<i && j<=bs.len() && scope_departures(a,b,arm_block(bs,fallback,j))
        && reaches(x.l,code,c,entry) && halts(a,b,x,code,entry,to) && arrived(a,b,x,code,entry,d,o,t,to)
        && block_meaning(arm_block(bs,fallback,j),a.scope)(x,store(a,x,entry))==Some((o,t))
}

proof fn keep_arm_goto_entry(bs:Seq<(Expr,Block)>,fallback:Block,i:int,x:Ctx,code:Seq<u32>,c:Snapshot,
    d:Snapshot,o:Outcome,t:Store,to:int)
    requires arm_goto_entry(bs,fallback,i,x,code,c,d,o,t,to),
    ensures arm_goto_entry(bs,fallback,i+1,x,code,c,d,o,t,to),
{
    let (j,a,b,entry)=choose |j:int,a:Gen,b:Gen,entry:Snapshot|
        #![trigger arm_block(bs,fallback,j), arrived(a,b,x,code,entry,d,o,t,to)]
        0<=j<i && j<=bs.len() && scope_departures(a,b,arm_block(bs,fallback,j))
        && reaches(x.l,code,c,entry) && halts(a,b,x,code,entry,to) && arrived(a,b,x,code,entry,d,o,t,to)
        && block_meaning(arm_block(bs,fallback,j),a.scope)(x,store(a,x,entry))==Some((o,t));
    assert(0<=j<i+1);
}

pub(crate) closed spec fn passed(a: Gen, b: Gen, bs: Seq<(Expr, Block)>, fallback: Block, i: int, x: Ctx,
                code: Seq<u32>, c: Snapshot, to: int, bt: int, d: Snapshot, o: Outcome, t: Store) -> bool {
    let s = store(a, x, c);
    ||| (o is Returned || o is Raised || o is Goto) && arrived(a, b, x, code, c, d, o, t, bt)
        && (o is Goto ==> arm_goto_entry(bs,fallback,i,x,code,c,d,o,t,bt))
    ||| reaches(x.l, code, c, d) && d.0.len() == c.0.len() && {
        ||| o is Normal && d.3 == to && reflects(a,x,d,t)
        ||| o is Broke && a.exits.len() < b.exits.len() && d.3 == bt && reached_with_locals(a,x,code,c,d,t,o->Broke_0)
        ||| d.3 == b.code.len() && super::super::super::capture::open_below(d.1,a.top)
            && chosen(bs, fallback, a.scope, x, s) == chosen(bs.skip(i), fallback, a.scope, x, store(a, x, d))
        ||| o is Normal && d.3 == b.code.len() && reflects(a,x,d,t) && i == bs.len() && empty_block(fallback)
    }
}
proof fn no_branches(a: Gen, bs: Seq<(Expr, Block)>, fallback: Block)
    ensures branched(a, a, bs, fallback, 0, Seq::empty()),
{
    assert(bs.skip(0) =~= bs);
    assert forall |x: Ctx, code: Seq<u32>, c: Snapshot, to: int, bt: int|
        #[trigger] pending_ends(a, a, Seq::empty(), x, code, c, to, bt)
            && chosen(bs, fallback, a.scope, x, store(a, x, c)).is_some() implies
        exists |d: Snapshot| #[trigger] passed(a, a, bs, fallback, 0, x, code, c, to, bt, d,
            chosen(bs, fallback, a.scope, x, store(a, x, c)).unwrap().0,
            chosen(bs, fallback, a.scope, x, store(a, x, c)).unwrap().1) by {
        stay(x.l, code, c);
        let (o, t) = chosen(bs, fallback, a.scope, x, store(a, x, c)).unwrap();
        assert(passed(a, a, bs, fallback, 0, x, code, c, to, bt, c, o, t));
    }
}

// One more test and body. g3 is g2 with the jump past the rest, when there
// is one, and g4 sends the failed test there.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
proof fn next_branch(a: Gen, g0: Gen, g1: Gen, g2: Gen, g3: Gen, g4: Gen, bs: Seq<(Expr, Block)>,
                     fallback: Block, i: int, before: Seq<usize>, after: Seq<usize>)
    requires
        0 <= i < bs.len(), sane(a), widened(a, g0), branched(a, g0, bs, fallback, i, before),
        forall |j: int| 0 <= j < before.len() ==> a.code.len() <= #[trigger] before[j] < g0.code.len()
            && !stopped(a, g0, before[j] as int),
        grows(g0, g1),
        g1.code.len() > g0.code.len(),
        chooses(g0, g1, meaning(bs[i].0, g0.scope)),
        widened(g1, g2), runs(g1, g2, block_meaning(bs[i].1, g1.scope)),
        (g2.code.len() <= usize::MAX && after == before.push(g2.code.len() as usize)
            && pushed(g2, g3, g3.code.last()) && tag(g3.code.last()) == 56)
            || (after == before && g3 == g2 && i + 1 == bs.len() && empty_block(fallback)),
        patched(g3, g4, g1.code.len() - 1),
    ensures
        widened(a, g4), branched(a, g4, bs, fallback, i + 1, after),
        forall |j: int| 0 <= j < after.len() ==> a.code.len() <= #[trigger] after[j] < g4.code.len()
            && !stopped(a, g4, after[j] as int),
{
    let skip = g1.code.len() - 1;
    let jumping = after != before;
    assert(jumping ==> after.len() == before.len() + 1);
    assert(g3.code.len() == g2.code.len() + if jumping { 1int } else { 0int });
    assert(g4.exits == g2.exits && g1.exits == g0.exits && g1.top == a.top);
    assert(entered(g0, g4)) by {
        assert forall |k: int| 0 <= k < g0.code.len() implies #[trigger] g4.code[k] == g0.code[k] by {
            assert(g1.code[k] == g0.code[k]);
            assert(g2.code[k] == g1.code[k]);
            assert(g3.code[k] == g2.code[k]);
        }
        assert(prefix(g0.constants, g4.constants)) by {
            assert forall |k: int| 0 <= k < g0.constants.len() implies #[trigger] g4.constants[k] == g0.constants[k] by {
                assert(g1.constants[k] == g0.constants[k]);
                assert(g2.constants[k] == g1.constants[k]);
            }
        }
        assert(prefix(g0.captured, g4.captured)) by {
            assert forall |k: int| 0 <= k < g0.captured.len() implies #[trigger] g4.captured[k] == g0.captured[k] by {
                assert(g1.captured[k] == g0.captured[k]);
                assert(g2.captured[k] == g1.captured[k]);
            }
        }
        assert forall |j: int| g0.exits.len() <= j < g4.exits.len() implies
            g0.code.len() <= #[trigger] g4.exits[j] < g4.code.len() by { assert(g2.exits[j] == g4.exits[j]); }
    }
    joined(a, g0, g4);
    left_block_departures(g1,g2,bs[i].1);
    assert(bs.skip(i)[0] == bs[i]);
    assert(bs.skip(i).skip(1) =~= bs.skip(i + 1));
    // Neither the test nor the jump past the rest is a break.
    assert forall |k: int| stopped(g0, g4, k) implies g1.code.len() <= k < g2.code.len() by {
        let j = choose|j: int| g0.exits.len() <= j < g4.exits.len() && #[trigger] g4.exits[j] == k;
        assert(g2.exits[j] == k);
    }
    assert forall |j: int| 0 <= j < after.len() implies a.code.len() <= #[trigger] after[j] < g4.code.len()
        && !stopped(a, g4, after[j] as int) by {
        stopped_split(a, g0, g4, after[j] as int);
        if j < before.len() {
            assert(after[j] == before[j]);
        }
    }
    assert forall |x: Ctx, code: Seq<u32>, c: Snapshot, to: int, bt: int|
        #[trigger] pending_ends(a, g4, after, x, code, c, to, bt)
            && chosen(bs, fallback, a.scope, x, store(a, x, c)).is_some() implies
        exists |d: Snapshot| #[trigger] passed(a, g4, bs, fallback, i + 1, x, code, c, to, bt, d,
            chosen(bs, fallback, a.scope, x, store(a, x, c)).unwrap().0,
            chosen(bs, fallback, a.scope, x, store(a, x, c)).unwrap().1) by {
        let s = store(a, x, c);
        let (o, t) = chosen(bs, fallback, a.scope, x, s).unwrap();
        served(x, g0, g4);
        served(x, open(g1), g4);
        served(x, g2, g4);
        assert forall |k: int| a.code.len() <= k < g0.code.len() && !opened(before, k) && !stopped(a, g0, k) implies
            #[trigger] code[k] == g0.code[k] by {
            stopped_split(a, g0, g4, k);
            assert(!opened(after, k)) by {
                assert forall |j: int| 0 <= j < after.len() implies #[trigger] after[j] != k by {
                    if j < before.len() { assert(after[j] == before[j]); }
                }
            }
            assert(code[k] == g4.code[k]);
        }
        assert forall |j: int| 0 <= j < before.len() implies jumps_to(code, #[trigger] before[j] as int, to) by {
            assert(after[j] == before[j]);
        }
        assert forall |j: int| a.exits.len() <= j < g0.exits.len() implies
            jumps_to(code, #[trigger] g0.exits[j] as int, bt) by { assert(g4.exits[j] == g0.exits[j]); }
        assert(pending_ends(a, g0, before, x, code, c, to, bt));
        let d = choose |d: Snapshot| #[trigger] passed(a, g0, bs, fallback, i, x, code, c, to, bt, d, o, t);
        if (o is Normal && d.3 == to && reflects(a,x,d,t))
            || (o is Broke && a.exits.len() < g0.exits.len() && d.3 == bt && reached_with_locals(a,x,code,c,d,t,o->Broke_0))
            || ((o is Returned || o is Raised || o is Goto) && arrived(a, g0, x, code, c, d, o, t, bt)) {
            if o is Goto {
                keep_arm_goto_entry(bs,fallback,i,x,code,c,d,o,t,bt);
                widen_pause(a,g0,a,g4,d,o);
            }
            assert(passed(a, g4, bs, fallback, i + 1, x, code, c, to, bt, d, o, t));
        } else {
            assert(d.3 == g0.code.len());
            let prior = store(a, x, d);
            assert(chosen(bs, fallback, a.scope, x, s) == chosen(bs.skip(i), fallback, a.scope, x, prior));
            assert(!opened(after, skip)) by {
                assert forall |j: int| 0 <= j < after.len() implies #[trigger] after[j] != skip by {
                    if j < before.len() { assert(after[j] == before[j]); }
                }
            }
            stopped_split(a, g0, g4, skip);
            assert(code[skip] == g4.code[skip]);
            assert forall |k: int| g0.code.len() <= k < open(g1).code.len() implies
                #[trigger] code[k] == open(g1).code[k] by {
                assert(!opened(after, k)) by {
                    assert forall |j: int| 0 <= j < after.len() implies #[trigger] after[j] != k by {
                        if j < before.len() { assert(after[j] == before[j]); }
                    }
                }
                stopped_split(a, g0, g4, k);
                assert(code[k] == g4.code[k]);
                assert(g2.code[k] == g1.code[k]);
                assert(g3.code[k] == g1.code[k]);
            }
            allocation_schedule_reached(x,code,c,d);
            assert(starts(g0.code.len() as int, open(g1), x, code, d));
            assert(jumps(g1, code));
            assert(store(g1, x, d) == prior);
            selected_branch(bs.skip(i), fallback, g0.scope, x, prior);
            let out = meaning(bs[i].0, g0.scope)(x, prior).unwrap();
            let e = choose |e: Snapshot| #[trigger] forked(g1, x, code, d, out.0, e, g0.top)
                && reflects(g1,x,e, out.1);
            join(x.l, code, c, d, e);
            allocation_schedule_reached(x,code,c,e);
            assert(store(a, x, e) == out.1);
            if !live(out.0) {
                assert(chosen(bs, fallback, a.scope, x, s) == chosen(bs.skip(i + 1), fallback, a.scope, x, out.1));
                assert(passed(a, g4, bs, fallback, i + 1, x, code, c, to, bt, e, o, t));
            } else {
                let body = aim(g1, g2, code);
                assert forall |k: int| g1.code.len() <= k < body.code.len() implies #[trigger] code[k] == body.code[k] by {
                    assert(stopped(a, g4, k) == stopped(g1, g2, k)) by {
                        stopped_split(a, g0, g4, k);
                        assert(stopped(g0, g4, k) == stopped(g1, g2, k));
                    }
                    if !stopped(g1, g2, k) {
                        assert(!opened(after, k)) by {
                            assert forall |j: int| 0 <= j < after.len() implies #[trigger] after[j] != k by {
                                if j < before.len() { assert(after[j] == before[j]); }
                            }
                        }
                        assert(code[k] == g4.code[k]);
                        assert(g3.code[k] == g2.code[k]);
                    }
                }
                assert forall |j: int| g1.exits.len() <= j < g2.exits.len() implies
                    jumps_to(code, #[trigger] g2.exits[j] as int, bt) by { assert(g4.exits[j] == g2.exits[j]); }
                served(x, body, g4);
                assert(halts(g1, g2, x, code, e, bt));
                assert(store(g1, x, e) == out.1);
                let f = choose |f: Snapshot| #[trigger] arrived(g1, g2, x, code, e, f, o, t, bt);
                prepend_arrival(g1, g2, x, code, c, e, f, o, t, bt);
                if !(o is Normal) {
                    assert(store(a, x, f) == store(g1, x, f));
                    if o is Goto {
                        assert(arm_block(bs,fallback,i)==bs[i].1);
                        assert(arm_goto_entry(bs,fallback,i+1,x,code,c,f,o,t,bt));
                        widen_pause(g1,g2,a,g4,f,o);
                    }
                    assert(passed(a, g4, bs, fallback, i + 1, x, code, c, to, bt, f, o, t));
                } else if jumping {
                    let at = g2.code.len() as int;
                    assert(after[before.len() as int] == at);
                    assert(jumps_to(code, after[before.len() as int] as int, to));
                    jump_step(x.l, code, f, to);
                    let h: Snapshot = (f.0, f.1, f.2, to);
                    join(x.l, code, c, f, h);
                    assert(reflects(a,x,h,t));
                    assert(passed(a, g4, bs, fallback, i + 1, x, code, c, to, bt, h, o, t));
                } else {
                    assert(passed(a, g4, bs, fallback, i + 1, x, code, c, to, bt, f, o, t));
                }
            }
        }
    }
}

pub(crate) closed spec fn choice_departures(a:Gen,f:Gen,bs:Seq<(Expr,Block)>,fallback:Block) -> bool {
    forall |x:Ctx,code:Seq<u32>,c:Snapshot,to:int| #[trigger] halts(a,f,x,code,c,to) ==> ({
        if let Some((o,t))=choice(bs,fallback,a.scope)(x,store(a,x,c)) {
            exists |d:Snapshot| #[trigger] arrived(a,f,x,code,c,d,o,t,to)
                && (o is Goto ==> arm_goto_entry(bs,fallback,bs.len() as int+1,x,code,c,d,o,t,to))
        } else { true }
    })
}

// h is g with the fallback, f is h with every end jump closed.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
proof fn last_branch(a: Gen, g: Gen, h: Gen, f: Gen, bs: Seq<(Expr, Block)>, fallback: Block, ends: Seq<usize>)
    requires
        sane(a), widened(a, g), branched(a, g, bs, fallback, bs.len() as int, ends),
        forall |j: int| 0 <= j < ends.len() ==> a.code.len() <= #[trigger] ends[j] < g.code.len()
            && !stopped(a, g, ends[j] as int),
        widened(g, h), runs(g, h, block_meaning(fallback, g.scope)), empty_block(fallback) ==> h == g,
        sane(f), f == (Gen { code: f.code, ..h }), f.code.len() == h.code.len(),
        forall |k: int| 0 <= k < h.code.len() && !opened(ends, k) ==> #[trigger] f.code[k] == h.code[k],
        forall |j: int| 0 <= j < ends.len() ==>
            tag(f.code[#[trigger] ends[j] as int]) == 56 && ends[j] + 1 + delta(f.code[ends[j] as int]) == h.code.len(),
    ensures widened(a, f), runs(a, f, choice(bs, fallback, a.scope)), choice_departures(a,f,bs,fallback),
{
    joined(a, g, h);
    left_block_departures(g,h,fallback);
    assert(widened(a, f)) by {
        assert forall |k: int| 0 <= k < a.code.len() implies #[trigger] f.code[k] == a.code[k] by {
            assert(!opened(ends, k)) by {
                assert forall |j: int| 0 <= j < ends.len() implies #[trigger] ends[j] != k by {}
            }
            assert(h.code[k] == a.code[k]);
        }
    }
    assert(bs.skip(bs.len() as int) =~= Seq::<(Expr, Block)>::empty());
    let start = a.code.len() as int;
    let act = choice(bs, fallback, a.scope);
    assert forall |x: Ctx, code: Seq<u32>, c: Snapshot, bt: int|
        #[trigger] halts(a, f, x, code, c, bt)
            && act(x, store(a, x, c)).is_some() implies ({
                let (o,t)=act(x,store(a,x,c)).unwrap();
                exists |d:Snapshot| #[trigger] arrived(a,f,x,code,c,d,o,t,bt)
                    && (o is Goto ==> arm_goto_entry(bs,fallback,bs.len() as int+1,x,code,c,d,o,t,bt))
            }) by {
        let s = store(a, x, c);
        let (o, t) = act(x, s).unwrap();
        let to = f.code.len() as int;
        let af = aim(a, f, code);
        served(x, g, af);
        served(x, h, af);
        assert forall |k: int| a.code.len() <= k < g.code.len() && !opened(ends, k) && !stopped(a, g, k) implies
            #[trigger] code[k] == g.code[k] by {
            stopped_split(a, g, h, k);
            assert(code[k] == af.code[k]);
            assert(h.code[k] == g.code[k]);
        }
        assert forall |j: int| 0 <= j < ends.len() implies jumps_to(code, #[trigger] ends[j] as int, to) by {
            stopped_split(a, g, h, ends[j] as int);
            assert(code[ends[j] as int] == af.code[ends[j] as int]);
        }
        assert forall |j: int| a.exits.len() <= j < g.exits.len() implies
            jumps_to(code, #[trigger] g.exits[j] as int, bt) by { assert(f.exits[j] == g.exits[j]); }
        assert(pending_ends(a, g, ends, x, code, c, to, bt));
        let d = choose |d: Snapshot| #[trigger] passed(a, g, bs, fallback, bs.len() as int, x, code, c, to, bt, d, o, t);
        if o is Normal && d.3 == to && reflects(a,x,d,t) {
            assert(arrived(a, f, x, code, c, d, o, t, bt));
        } else if (o is Broke && a.exits.len() < g.exits.len() && d.3 == bt && reached_with_locals(a,x,code,c,d,t,o->Broke_0))
            || ((o is Returned || o is Raised || o is Goto) && arrived(a, g, x, code, c, d, o, t, bt)) {
            if o is Goto {
                keep_arm_goto_entry(bs,fallback,bs.len() as int,x,code,c,d,o,t,bt);
                widen_pause(a,g,a,f,d,o);
            }
            assert(arrived(a, f, x, code, c, d, o, t, bt));
        } else if d.3 == g.code.len()
            && chosen(bs, fallback, a.scope, x, s)
                == chosen(bs.skip(bs.len() as int), fallback, a.scope, x, store(a, x, d)) {
            selected_branch(bs.skip(bs.len() as int), fallback, a.scope, x, store(a, x, d));
            let rest = aim(g, h, code);
            assert forall |k: int| g.code.len() <= k < rest.code.len() implies #[trigger] code[k] == rest.code[k] by {
                stopped_split(a, g, h, k);
                assert(stopped(g, f, k) == stopped(g, h, k));
                assert(!opened(ends, k)) by {
                    assert forall |j: int| 0 <= j < ends.len() implies #[trigger] ends[j] != k by {}
                }
                assert(code[k] == af.code[k]);
            }
            assert forall |j: int| g.exits.len() <= j < h.exits.len() implies
                jumps_to(code, #[trigger] h.exits[j] as int, bt) by { assert(f.exits[j] == h.exits[j]); }
            served(x, rest, af);
            allocation_schedule_reached(x,code,c,d);
            assert(halts(g, h, x, code, d, bt));
            assert(store(g, x, d) == store(a, x, d));
            let e = choose |e: Snapshot| #[trigger] arrived(g, h, x, code, d, e, o, t, bt);
            prepend_arrival(g, h, x, code, c, d, e, o, t, bt);
            if !(o is Normal) {
                assert(store(a, x, e) == store(g, x, e));
                if o is Goto {
                    assert(arm_block(bs,fallback,bs.len() as int)==fallback);
                    assert(arm_goto_entry(bs,fallback,bs.len() as int+1,x,code,c,e,o,t,bt));
                    widen_pause(g,h,a,f,e,o);
                }
            }
            assert(arrived(a, f, x, code, c, e, o, t, bt));
        } else {
            assert(o is Normal && d.3 == g.code.len() && reflects(a,x,d,t) && empty_block(fallback));
            assert(arrived(a, f, x, code, c, d, o, t, bt));
        }
    }
}

// G10: a scope ends with zero or one CLOSE. The empty epilogue needs
// neither registered closers nor open cells above the cut.
pub(crate) open spec fn scope_ending(a:Gen,end:int,b:Gen) -> bool {
    b.code.len()==end || (b.code.len()==end+1 && word(b.code[end],54,a.top,0,0,false) && !stopped(a,b,end))
}

#[verifier::spinoff_prover]
proof fn scope_fallthrough(a:Gen,b:Gen,at:int,x:Ctx,code:Seq<u32>,c:Snapshot,d:Snapshot,t:Store,to:int) -> (e:Snapshot)
    requires halts(a,b,x,code,c,to), scope_ending(a,at,b), a.code.len()<=d.3==at,
        0<=a.top<=t.locals.len()<=x.l.regs.len()<=d.0.len(),
        d.0.take(t.locals.len() as int)==t.locals, heap(x.l,d)==store_heap(t),
        leave_store(a.top as usize,t).is_some(), b.code.len()==at ==> !close_pending(t.log,a.top)
            && super::super::super::capture::open_below(t.log,a.top),
    ensures ({let (o,u)=leave_store(a.top as usize,t).unwrap();
        &&& reaches(x.l,code,d,e) && e.0.len()==d.0.len() && reflects(a,x,e,u)
        &&& o is Normal || o is Raised
        &&& e.3==if o is Normal {b.code.len() as int} else {-1int}
        &&& o is Raised ==> e.1.len()>0 && e.1.last()==Entry::CloseError(o->Raised_0)
    }),
{
    stay(x.l,code,d);
    if b.code.len()==at {
        leave_store_quiet_cut(t,a.top);
        assert(t.locals.take(a.top) =~= d.0.take(a.top));
        d
    } else {
        assert(0<=at<code.len() && code[at]==b.code[at]) by {
            reveal(halts); reveal(begins); reveal(starts); reveal(wired); reveal(aim);
        }
        lexical_close(a,x,code,d,d,t)
    }
}

// Both a failed test and a break go through the same scope epilogue.
#[verifier::spinoff_prover]
proof fn while_escape(a:Gen,w:Gen,b:Gen,x:Ctx,code:Seq<u32>,c:Snapshot,d:Snapshot,o:Outcome,t:Store,to:int)
    requires halts(a,b,x,code,c,to), widened(a,w), b.top==a.top,
        arrived(a,w,x,code,c,d,o,t,w.code.len() as int), o is Normal || o is Broke,
        scope_ending(a,w.code.len() as int,b),
        b.code.len()==w.code.len() ==> !close_pending(t.log,a.top) && super::super::super::capture::open_below(t.log,a.top),
        while_leave(store(a,x,c),Some((o,t))).is_some(),
    ensures ({let out=while_leave(store(a,x,c),Some((o,t))).unwrap(); ran(a,b,x,code,c,to,out.0,out.1)}),
{
    let live=if o is Broke {o->Broke_0} else {t.locals};
    let input=Store {locals:live,..t};
    if o is Broke { reached_live_heap(a,x,code,c,d,t,live); }
    else { reflected_heap(w,x,d,t); }
    let e=scope_fallthrough(a,b,w.code.len() as int,x,code,c,d,input,to);
    let (out,u)=while_leave(store(a,x,c),Some((o,t))).unwrap();
    join(x.l,code,c,d,e);
    if out is Normal {
        assert(ended(b,x,code,c,e,u));
    } else {
        assert(clip(u,a.top).locals =~= u.locals);
    }
    witness(a,b,x,code,c,e,out,u,to);
}

#[verifier::spinoff_prover]
proof fn looped_out(a: Gen, w: Gen, f: Gen, b: Gen, start: int, test: Expr, body: Block)
    requires
        sane(a), widened(a,w), forall |n: nat| runs(a,w,#[trigger] looped(test,body,a.scope,n))
            && no_tbc_exit(a,w,start,looped(test,body,a.scope,n)),
        closure_extension(a,b), sane(f), f == (Gen { code: f.code, exits: a.exits, ..w }), f.code.len() == w.code.len(),
        forall |k: int| 0 <= k < w.code.len() && !stopped(a,w,k) ==> #[trigger] f.code[k] == w.code[k],
        forall |j: int| a.exits.len() <= j < w.exits.len() ==>
            jumps_to(f.code,#[trigger] w.exits[j] as int,w.code.len() as int),
        b == f || emitted(f,b,54,a.top,0,0,false),
        b == f && a.exits.len() < w.exits.len() ==> no_tbc_words(a,w,start)
            && forall |n:nat| while_cells(a,w,#[trigger] looped(test,body,a.scope,n)),
    ensures control_grows(a,b), forall |n: nat| runs(a,b,#[trigger] left_loop(test,body,a.scope,n)),
{
    assert(control_grows(a,b)) by {
        assert(later(0,a,Gen {goto_sites:a.goto_sites,..b})) by {
            assert forall |i: int| 0 <= i < a.code.len() implies #[trigger] b.code[i] == a.code[i] by {
                assert(!stopped(a,w,i));
                assert(f.code[i] == w.code[i]);
            }
            assert(prefix(a.constants,b.constants) && prefix(a.captured,b.captured));
        }
    }
    assert forall |n: nat| runs(a,b,#[trigger] left_loop(test,body,a.scope,n)) by {
        let act = looped(test,body,a.scope,n);
        let after = left_loop(test,body,a.scope,n);
        assert forall |x: Ctx,code: Seq<u32>,c: Snapshot,to: int|
            #[trigger] halts(a,b,x,code,c,to) && after(x,store(a,x,c)).is_some() implies
            ran(a,b,x,code,c,to,after(x,store(a,x,c)).unwrap().0,after(x,store(a,x,c)).unwrap().1) by {
            plain(a,b,x,code,c,to);
            let s = store(a,x,c);
            let (o,t) = act(x,s).unwrap();
            let end = w.code.len() as int;
            let aw = aim(a,w,code);
            served(x,aw,b);
            assert forall |i: int| a.code.len() <= i < aw.code.len() implies #[trigger] code[i] == aw.code[i] by {
                assert(code[i] == b.code[i] && b.code[i] == f.code[i]);
            }
            assert forall |j: int| a.exits.len() <= j < w.exits.len() implies
                jumps_to(code,#[trigger] w.exits[j] as int,end) by {
                let i = w.exits[j] as int;
                assert(jumps_to(f.code,i,end) && code[i] == b.code[i] && b.code[i] == f.code[i]);
            }
            assert(halts(a,w,x,code,c,end));
            let d = choose |d: Snapshot| #[trigger] arrived(a,w,x,code,c,d,o,t,end);
            if o is Returned || o is Raised || o is Goto {
                if o is Goto { widen_pause(a,w,a,b,d,o); }
                assert(arrived(a,b,x,code,c,d,o,t,to));
            } else {
                if b==f {
                    assert(no_tbc_exit(a,w,start,act));
                    if o is Broke { assert(while_cells(a,w,act)); }
                }
                assert(scope_ending(a,end,b));
                while_escape(a,w,b,x,code,c,d,o,t,to);
            }
        }
    }
}

// A break closes the locals it bypassed; a goto leaves them to its label.
closed spec fn for_exit_in(s:Store,run:Run,resolve:bool) -> Run {
    match run {
        Some((Outcome::Broke(regs),t)) | Some((Outcome::LoopDone(regs),t)) =>
            leave_store(s.locals.len() as usize,Store{ locals:regs, ..t }),
        Some((Outcome::Normal,t)) if !close_pending(t.log,s.locals.len() as int) => run,
        Some((o,_)) if o is Returned || o is Raised || (resolve && o is Goto) => run,
        _ => None,
    }
}

pub(super) closed spec fn for_exit(s:Store,run:Run) -> Run { for_exit_in(s,run,false) }

pub(crate) closed spec fn left(act: Blocks) -> Blocks {
    |x: Ctx, s: Store| for_exit(s,act(x,s))
}

#[verifier::spinoff_prover]
proof fn exited(a: Gen, w: Gen, f: Gen, b: Gen, act: Blocks)
    requires
        sane(a), widened(a, w), pending_loop_runs(a,w,act),
        forall |x: Ctx, s: Store| (#[trigger] act(x, s)).is_some() ==> act(x, s).unwrap().1.locals.len() <= s.locals.len(),
        sane(f), f == (Gen { code: f.code, exits: a.exits, ..w }), f.code.len() == w.code.len(),
        forall |k: int| 0 <= k < w.code.len() && !stopped(a, w, k) ==> #[trigger] f.code[k] == w.code[k],
        forall |j: int| a.exits.len() <= j < w.exits.len() ==>
            jumps_to(f.code, #[trigger] w.exits[j] as int, w.code.len() as int),
        b == f || emitted(f, b, 54, a.top, 0, 0, false),
        b == f ==> w.exits == a.exits && runs(a,w,act), closure_extension(a,b),
    ensures control_grows(a, b), runs(a, b, left(act)),
{
    assert(later(0,a,Gen {goto_sites:a.goto_sites,..b})) by {
        assert forall |k: int| 0 <= k < a.code.len() implies #[trigger] b.code[k] == a.code[k] by {
            stopped_split(a, a, w, k);
            assert(f.code[k] == w.code[k]);
            assert(w.code[k] == a.code[k]);
        }
        assert(prefix(a.constants, b.constants));
        assert(prefix(a.captured, b.captured));
    }
    let after = left(act);
    assert forall |x: Ctx, code: Seq<u32>, c: Snapshot, to: int|
            #[trigger] halts(a, b, x, code, c, to)
                && after(x, store(a, x, c)).is_some() implies
            ran(a, b, x, code, c, to, after(x, store(a, x, c)).unwrap().0, after(x, store(a, x, c)).unwrap().1) by {
            plain(a, b, x, code, c, to);
            let s = store(a, x, c);
            let (o, t) = act(x, s).unwrap();
            assert(o is Broke || o is LoopDone || o is Returned || o is Raised || (o is Normal && !close_pending(t.log,a.top)));
            let end = w.code.len() as int;
            let aw = aim(a, w, code);
            served(x, aw, b);
            assert forall |k: int| a.code.len() <= k < aw.code.len() implies #[trigger] code[k] == aw.code[k] by {
                assert(code[k] == b.code[k]);
                assert(b.code[k] == f.code[k]);
            }
            assert forall |j: int| a.exits.len() <= j < w.exits.len() implies
                jumps_to(code, #[trigger] w.exits[j] as int, end) by {
                let k = w.exits[j] as int;
                assert(jumps_to(f.code, k, end));
                assert(code[k] == b.code[k]);
                assert(b.code[k] == f.code[k]);
            }
            assert(halts(a, w, x, code, c, end));
            let d = choose |d: Snapshot| #[trigger] pending_loop_arrived(a,w,x,code,c,d,o,t,end);
            if o is Returned || o is Raised {
                assert(arrived(a, b, x, code, c, d, o, t, to));
            } else if o is Broke || o is LoopDone {
                if b == f { assert(ran(a,w,x,code,c,end,o,t)); }
                assert(b != f && code[end] == b.code[end]);
                let regs = if o is Broke { o->Broke_0 } else { o->LoopDone_0 };
                let input = Store{ locals:regs, ..t };
                reached_live_heap(a,x,code,c,d,t,regs);
                scope_word(a,f,b,x,code,c,d,input,to);
            } else {
                assert(ended(f, x, code, c, d, t));
                if b == f {
                    assert(arrived(a, b, x, code, c, d, Outcome::Normal, t, to));
                } else {
                    assert(code[end] == b.code[end]);
                    close_step(x.l, code, d);
                    let e: Snapshot = (d.0, d.1, d.2, d.3 + 1);
                    join(x.l, code, c, d, e);
                    assert(arrived(a, b, x, code, c, e, Outcome::Normal, t, to));
                }
            }
    }
}

// One pass of a repeat loop: the body, then the condition among its
// locals. The outcome is None when another pass follows.
pub(crate) type Pass = spec_fn(Store) -> Option<(Option<Outcome>, Store)>;

closed spec fn pass_result(test:Expr,x:Ctx,s:Store,step:Step) -> Option<(Option<Outcome>,Store)> {
    match step {
        Some((h,o,t)) if o is Normal => match meaning(test,h)(x,t) {
            Some((v,u)) if live(v) => Some((Some(Outcome::LoopDone(u.locals)),clip(u,s.locals.len() as int))),
            Some((_,u)) => match leave_store(s.locals.len() as usize,u) {
                Some((o,post)) => Some((if o is Normal { None } else { Some(o) },post)),
                None => None,
            },
            _ => None,
        },
        Some((_,o,t)) => Some((Some(o),clip(t,s.locals.len() as int))),
        None => None,
    }
}

closed spec fn pass_in(body:Block,test:Expr,g:Scope,x:Ctx,s:Store,resolve:bool)
    -> Option<(Option<Outcome>,Store)>
    decreases body,2int,0nat,
{
    if (!resolve && declares_label(body@)) || close_pending(s.log,s.locals.len() as int) { None } else {
        pass_result(test,x,s,if resolve {block_steps(body,g,x,s,true)} else {stmt_run(body@,g,x,s)})
    }
}

pub(crate) closed spec fn pass(body:Block,test:Expr,g:Scope,x:Ctx,s:Store) -> Option<(Option<Outcome>,Store)> {
    pass_in(body,test,g,x,s,false)
}

closed spec fn passes_in(body:Block,test:Expr,g:Scope,x:Ctx,resolve:bool) -> Pass
    decreases body,3int,0nat,
{
    |t:Store| pass_in(body,test,g,x,t,resolve)
}

pub(crate) closed spec fn passes(body:Block,test:Expr,g:Scope,x:Ctx) -> Pass {
    passes_in(body,test,g,x,false)
}

// The loop when it ends within n passes, by a break or by its condition.
pub(crate) closed spec fn turns(round: Pass, n: nat, s: Store) -> Option<(Outcome, Store)>
    decreases n,
{
    if n == 0 { None } else {
        match round(s) {
            None => None,
            Some((end, t)) => match end {
                Some(o) => Some((o, t)),
                None => turns(round, (n - 1) as nat, t),
            },
        }
    }
}

proof fn turns_not_normal(body: Block,test: Expr,g: Scope,x: Ctx,n: nat,s: Store)
    requires turns(passes(body,test,g,x),n,s).is_some(),
    ensures !(turns(passes(body,test,g,x),n,s).unwrap().0 is Normal),
    decreases n,
{
    let round = passes(body,test,g,x);
    let (end,t) = round(s).unwrap();
    assert(round(s) == pass(body,test,g,x,s));
    if end.is_none() { turns_not_normal(body,test,g,x,(n-1) as nat,t); }
}

proof fn repeat_goto_stops(round:Pass,s:Store,name:Seq<char>,live:Store,t:Store)
    requires round(s).is_none() || round(s)==Some((Some(Outcome::Goto(name,live)),t)),
    ensures round(s).is_some() ==> lasted_in(round,s,true)==Some((Outcome::Goto(name,live),t)),
        lasted_in(round,s,false).is_none(),
{
    if round(s).is_none() {
        assert forall |n:nat| #[trigger] turns(round,n,s).is_none() by { reveal_with_fuel(turns,1); }
    } else {
        assert forall |n:nat| n>0 implies #[trigger] turns(round,n,s)==Some((Outcome::Goto(name,live),t)) by {};
        assert(turns(round,1,s).is_some());
    }
}

#[verifier::spinoff_prover]
proof fn repeat_goto_pass_view(body:Block,test:Expr,g:Scope,x:Ctx,s:Store,resolve:bool)
    ensures pass_in(body,test,g,x,s,resolve)==
        if (!resolve && declares_label(body@)) || close_pending(s.log,s.locals.len() as int) {None}
        else {pass_result(test,x,s,if resolve {block_steps(body,g,x,s,true)} else {stmt_run(body@,g,x,s)})},
{
    hide(pass_result);
    reveal_with_fuel(pass_in,2);
}

#[verifier::spinoff_prover]
proof fn repeat_goto_pass(body:Block,test:Expr,g:Scope,x:Ctx,s:Store,h:Scope,name:Seq<char>,live:Store,u:Store,resolve:bool)
    requires !close_pending(s.log,s.locals.len() as int),
        block_steps(body,g,x,s,true)==Some((h,Outcome::Goto(name,live),u)),
    ensures lasted_in(passes_in(body,test,g,x,resolve),s,resolve)==
        if resolve {Some((Outcome::Goto(name,live),clip(u,s.locals.len() as int)))} else {None},
{
    hide(block_steps);
    hide(stmt_run);
    hide(lasted_in);
    hide(pass_in);
    hide(meaning);
    hide(leave_store);
    let post=clip(u,s.locals.len() as int);
    let goal=Some((Some(Outcome::Goto(name,live)),post));
    repeat_goto_pass_view(body,test,g,x,s,resolve);
    if resolve {
        assert(pass_in(body,test,g,x,s,true)==goal);
    } else if !declares_label(body@) && stmt_run(body@,g,x,s).is_some() {
        linear_steps_at_entry(body,g,x,s,true);
        assert(stmt_run(body@,g,x,s)==Some((h,Outcome::Goto(name,live),u)));
        assert(pass_in(body,test,g,x,s,false)==goal);
    } else {
        assert(pass_in(body,test,g,x,s,false).is_none());
    }
    let round=passes_in(body,test,g,x,resolve);
    assert(round(s)==pass_in(body,test,g,x,s,resolve)) by {
        reveal_with_fuel(passes_in,2);
        reveal_with_fuel(pass_in,1);
    }
    repeat_goto_stops(round,s,name,live,post);
}

#[verifier::spinoff_prover]
proof fn repeat_goto_view(st:Stmt,g:Scope,x:Ctx,s:Store,h:Scope,name:Seq<char>,live:Store,u:Store)
    requires st is Repeat, !close_pending(s.log,s.locals.len() as int),
        block_steps(st->Repeat_0,g,x,s,true)==Some((h,Outcome::Goto(name,live),u)),
    ensures step_in(st,g,x,s,true)==Some((g,Outcome::Goto(name,live),clip(u,s.locals.len() as int))),
{
    hide(block_steps);
    hide(run_block);
    hide(stmt_run);
    hide(lasted_in);
    hide(no_live_exit);
    hide(pass_in);
    repeat_goto_pass(st->Repeat_0,st->Repeat_1,g,x,s,h,name,live,u,false);
    repeat_goto_pass(st->Repeat_0,st->Repeat_1,g,x,s,h,name,live,u,true);
    reveal_with_fuel(step_direct,1);
    assert(step_direct(st,g,x,s,false).is_none());
}

closed spec fn lasted_in(round:Pass,s:Store,resolve:bool) -> Run {
    if exists|n:nat| #[trigger] turns(round,n,s).is_some() {
        for_exit_in(s,turns(round,choose|n:nat| #[trigger] turns(round,n,s).is_some(),s),resolve)
    } else { None }
}

pub(crate) closed spec fn lasted(round:Pass,s:Store) -> Run { lasted_in(round,s,false) }

pub(crate) closed spec fn turned(body: Block, test: Expr, g: Scope, n: nat) -> Blocks {
    |x: Ctx, s: Store| turns(passes(body, test, g, x), n, s)
}

pub(crate) closed spec fn repeat_finished(body: Block,test: Expr,g: Scope,n: nat) -> Blocks {
    left(turned(body,test,g,n))
}

// The words of a repeat loop around the body, before its breaks are
// patched: the condition and the test of it, the jump out, the CLOSE of a
// retried pass and the jump back. A literally true condition has none.
pub(crate) closed spec fn retried(a: Gen, h: Gen, r: Gen, w: Gen, test: Expr) -> bool {
    let done: int = r.code.len() as int + 1;
    let end = w.code.len() as int;
    ||| w == h && known_truth(test, true)
    ||| {
        &&& grows(h, r) && emits(h, r, test, h.top, h.top, false) && grows(h, w)
        &&& grows(r, w)
        &&& r.code.len() + 3 <= end <= r.code.len() + 4
        &&& forall |k: int| 0 <= k < r.code.len() ==> #[trigger] w.code[k] == r.code[k]
        &&& word(w.code[r.code.len() as int], 66, h.top, 0, 0, true)
        &&& jumps_to(w.code, done, end)
        &&& end == done + 3 ==> tag(w.code[done + 1]) == 54 && a_of(w.code[done + 1]) == a.top
        &&& jumps_to(w.code, end - 1, a.code.len() as int)
    }
}

// What every pass needs: the body and the words after it.
pub(crate) closed spec fn retry_has_close(r: Gen,w: Gen) -> bool {
    w.code.len() == r.code.len()+4
}

closed spec fn repeat_capture_cut(a:Gen,r:Gen) -> bool {
    super::closure_lowering::marked_range(r.code,a.code.len() as int,r.code.len() as int,r.children,
        scope_owners(Seq::new(a.top as nat,|_:int| true),r.top,false))
}

pub(crate) closed spec fn repeat_parts(a: Gen, h: Gen, r: Gen, w: Gen, test: Expr, body: Block) -> bool {
    &&& entered(a, h) && housed(a, h) && retried(a, h, r, w, test)
    &&& h==w ==> r==h
    &&& h != w && !retry_has_close(r,w) ==> repeat_capture_cut(a,r)
    &&& declares_closer(body@,body@.len() as int) && h != w ==> retry_has_close(r,w)
    &&& !declares_label(body@) ==> steps(a, h, upto(body@, a.scope, body@.len() as int))
}

// Drain at the reached CLOSE; an error has no successor instruction.
#[verifier::spinoff_prover]
pub(super) proof fn lexical_close(a: Gen,x: Ctx,code: Seq<u32>,c: Snapshot,d: Snapshot,t: Store) -> (f: Snapshot)
    requires reaches(x.l,code,c,d), d.0.len() == c.0.len(),
        0 <= d.3 < code.len(), tag(code[d.3]) == 54, a_of(code[d.3]) == a.top,
        a.top <= t.locals.len() <= x.l.regs.len() <= c.0.len(),
        d.0.take(t.locals.len() as int) == t.locals, heap(x.l,d) == store_heap(t),
        leave_store(a.top as usize,t).is_some(),
    ensures ({
        let (o,u) = leave_store(a.top as usize,t).unwrap();
        &&& reaches(x.l,code,c,f) && f.0.len()==c.0.len() && store(a,x,f)==u
        &&& super::super::super::capture::open_below(u.log,a.top as int)
        &&& f.3==if o is Normal {d.3+1} else {-1int}
        &&& o is Raised ==> f.1.len() > 0 && f.1.last() == Entry::CloseError(o->Raised_0)
    }),
{
    let base = a.top as usize;
    let (o,u) = leave_store(base,t).unwrap();
    let reply = drain_scope(base,t.locals,store_heap(t),None).unwrap();
    let regs = d.0.take(x.l.regs.len() as int);
    assert(regs.take(t.locals.len() as int) =~= t.locals);
    drain_prefix(base,regs,t.locals,store_heap(t),None,reply);
    let f=drained_step(x.l,code,d,a.top,reply);
    join(x.l,code,c,d,f);
    super::super::super::capture::refresh_prefix(regs,reply.1.open,t.locals.len() as int);
    assert(reply_store(t,reply.1).locals==f.0.take(t.locals.len() as int));
    assert(u.locals =~= f.0.take(a.top));
    f
}

// The loop seen from its own frame.
pub(crate) closed spec fn outside(a: Gen, w: Gen) -> Gen { Gen { top: a.top, scope: a.scope, ..w } }

// From the end of the body through the condition: out of the loop, or back
// to its start.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
proof fn repeat_tested(a: Gen, h: Gen, r: Gen, w: Gen, test: Expr, x: Ctx, code: Seq<u32>,
                       c: Snapshot, d: Snapshot, t: Store, to: int) -> (e: Snapshot)
    requires
        sane(a), entered(a, h), housed(a, h), retried(a, h, r, w, test), widened(a, outside(a, w)),
        halts(a, outside(a, w), x, code, c, to), ended(h, x, code, c, d, t), meaning(test, h.scope)(x, t).is_some(),
        !live(meaning(test,h.scope)(x,t).unwrap().0) ==> leave_store(a.top as usize,meaning(test,h.scope)(x,t).unwrap().1).is_some()
            && (retry_has_close(r,w) || (!close_pending(meaning(test,h.scope)(x,t).unwrap().1.log,a.top)
                && super::super::super::capture::open_below(meaning(test,h.scope)(x,t).unwrap().1.log,a.top))),
    ensures
        reaches(x.l, code, c, e), e.0.len() == c.0.len(),
        ({ let (v,u) = meaning(test,h.scope)(x,t).unwrap();
            if live(v) { reached_with_locals(a,x,code,c,e,clip(u,a.top),u.locals) && e.3 == w.code.len() }
            else {
                let (o,s) = leave_store(a.top as usize,u).unwrap();
                &&& store(a,x,e) == s
                &&& (o is Normal ==> e.3==a.code.len() && super::super::super::capture::open_below(e.1,a.top))
                &&& (o is Raised ==> e.3 == -1 && e.1.len() > 0 && e.1.last() == Entry::CloseError(o->Raised_0))
            }
        }),
{
    let v = outside(a, w);
    assert(grows(h, w));
    assert(a.code.len() <= h.code.len() <= w.code.len());
    let av = aim(a, v, code);
    served(x, av, av);
    assert(h.top <= x.l.regs.len());
    let value = meaning(test, h.scope)(x, t).unwrap();
    let next = clip(value.1, a.top);
    if w == h && known_truth(test, true) {
        assert(eval(test, h.scope, x, t).is_some());
        assert(value.1 == t);
        assert(next.locals =~= d.0.take(a.top));
        assert(live(value.0));
        assert(store(v, x, d) == next);
        assert(store(a, x, d) == next);
        assert(clip(next,a.top).locals =~= next.locals);
        assert(reached_with_locals(a,x,code,c,d,next,value.1.locals));
        return d;
    }
    let end = w.code.len() as int;
    let test_at = r.code.len() as int;
    assert(h.code.len() <= r.code.len());
    assert forall |k: int| h.code.len() <= k < end implies #[trigger] code[k] == w.code[k] by {
        assert(!stopped(a, v, k)) by {
            assert forall |j: int| a.exits.len() <= j < v.exits.len() implies #[trigger] v.exits[j] != k by {
                assert(h.exits[j] == v.exits[j]);
            }
        }
        assert(code[k] == av.code[k]);
    }
    served(x,r,av);
    allocation_schedule_reached(x,code,c,d);
    assert(starts(h.code.len() as int, r, x, code, d)) by {
        assert forall |k: int| h.code.len() <= k < r.code.len() implies #[trigger] code[k] == r.code[k] by {
            assert(w.code[k] == r.code[k]);
        }
    }
    assert(store(r, x, d) == t);
    let d2 = run(h.code.len() as int, r, meaning(test, h.scope), h.top, h.top, false, x, code, d);
    assert(lands(r,x,code,d,value,d2,h.top,h.top,false));
    reflected_heap(r,x,d2,value.1);
    assert(value.1.locals =~= d2.0.take(h.top));
    join(x.l, code, c, d, d2);
    assert(code[test_at] == w.code[test_at]);
    assert(code[test_at + 1] == w.code[test_at + 1]);
    assert((1u32 << 15) == 32768u32) by(bit_vector);
    let k = x.l.regs.len() as int;
    let regs = d2.0.take(k);
    let pc = if live(value.0) { d2.3 + 2 + delta(code[d2.3 + 1]) } else { d2.3 + 2 };
    scalar_step(x.l, code, d2, regs, pc);
    assert(regs + d2.0.skip(k) =~= d2.0);
    let e: Snapshot = (d2.0, d2.1, d2.2, pc);
    join(x.l, code, c, d2, e);
    assert(e.0.take(h.top).take(a.top) =~= e.0.take(a.top));
    assert(next.locals =~= e.0.take(a.top));
    assert(store(a, x, e) == next);
    assert(store(v, x, e) == next);
    if live(value.0) {
        assert(pc == end);
        assert(clip(next,a.top).locals =~= next.locals);
        assert(reached_with_locals(a,x,code,c,e,next,value.1.locals));
        return e;
    }
    let back = end - 1;
    assert(code[back] == w.code[back]);
    let (exit,post) = leave_store(a.top as usize,value.1).unwrap();
    let at = if end == test_at + 4 {
        assert(code[test_at+2] == w.code[test_at+2]);
        assert(a_of(code[e.3]) == a.top);
        let f = lexical_close(a,x,code,c,e,value.1);
        if exit is Raised { return f; }
        f
    } else {
        leave_store_quiet_cut(value.1,a.top);
        assert(e.3 == back && post == next);
        e
    };
    jump_step(x.l, code, at, a.code.len() as int);
    let again: Snapshot = (at.0, at.1, at.2, a.code.len() as int);
    join(x.l, code, c, at, again);
    assert(store(a, x, again) == post);
    again
}

closed spec fn pending_loop_arrived(a: Gen,b: Gen,x: Ctx,code: Seq<u32>,c: Snapshot,d: Snapshot,o: Outcome,t: Store,to: int) -> bool {
    if let Outcome::LoopDone(regs) = o {
        d.3 == b.code.len() && reached_with_locals(a,x,code,c,d,t,regs)
    } else { arrived(a,b,x,code,c,d,o,t,to) }
}

closed spec fn pending_loop_runs(a: Gen,b: Gen,act: Blocks) -> bool {
    forall |x: Ctx,code: Seq<u32>,c: Snapshot,to: int|
        #[trigger] halts(a,b,x,code,c,to) && (#[trigger] act(x,store(a,x,c))).is_some() ==>
        ({ let (o,t) = act(x,store(a,x,c)).unwrap();
            exists |d: Snapshot| #[trigger] pending_loop_arrived(a,b,x,code,c,d,o,t,to)
        })
}

proof fn pending_from_runs(a: Gen,b: Gen,act: Blocks)
    requires runs(a,b,act),
    ensures pending_loop_runs(a,b,act),
{
    assert forall |x: Ctx,code: Seq<u32>,c: Snapshot,to: int|
        #[trigger] halts(a,b,x,code,c,to) && (#[trigger] act(x,store(a,x,c))).is_some() implies
        ({ let (o,t) = act(x,store(a,x,c)).unwrap();
            exists |d: Snapshot| #[trigger] pending_loop_arrived(a,b,x,code,c,d,o,t,to)
        }) by {
        let (o,t) = act(x,store(a,x,c)).unwrap();
        let d = choose |d: Snapshot| #[trigger] arrived(a,b,x,code,c,d,o,t,to);
        assert(pending_loop_arrived(a,b,x,code,c,d,o,t,to));
    }
}

proof fn prepend_pending(a: Gen,b: Gen,x: Ctx,code: Seq<u32>,c: Snapshot,p: Snapshot,d: Snapshot,o: Outcome,t: Store,to: int)
    requires reaches(x.l,code,c,p), c.0.len() == p.0.len(), pending_loop_arrived(a,b,x,code,p,d,o,t,to),
    ensures pending_loop_arrived(a,b,x,code,c,d,o,t,to),
{
    if o is LoopDone { join(x.l,code,c,p,d); }
    else { prepend_arrival(a,b,x,code,c,p,d,o,t,to); }
}

#[verifier::spinoff_prover]
proof fn repeat_body_run(a: Gen,h: Gen,r: Gen,w: Gen,test: Expr,body: Block,x: Ctx, code: Seq<u32>,c: Snapshot,to: int)
    -> (d: Snapshot)
    requires sane(a), repeat_parts(a,h,r,w,test,body), widened(a,outside(a,w)),
        halts(a,outside(a,w),x,code,c,to), !declares_label(body@),
        stmt_run(body@,a.scope,x,store(a,x,c)).is_some(),
    ensures ({ let (scope,o,t) = stmt_run(body@,a.scope,x,store(a,x,c)).unwrap();
        halts(a,h,x,code,c,to) && arrived(a,h,x,code,c,d,o,t,to) && (o is Normal ==> scope == h.scope)
    }),
{
    let v = outside(a,w);
    let s = store(a,x,c);
    assert(grows(h,w));
    let av = aim(a,v,code);
    served(x,av,av);
    assert(halts(a,w,x,code,c,to));
    first_part(a,h,w,x,code,c,to);
    assert(body@.take(body@.len() as int) =~= body@);
    let act = upto(body@,a.scope,body@.len() as int);
    let (scope,o,t) = stmt_run(body@,a.scope,x,s).unwrap();
    assert(act(x,s) == Some((scope,o,t)));
    assert(stepped(a,h,x,code,c,to,(scope,o,t)));
    choose |d: Snapshot| #[trigger] arrived(a,h,x,code,c,d,o,t,to)
}

#[verifier::spinoff_prover]
proof fn repeat_unmarked_condition(a:Gen,h:Gen,r:Gen,w:Gen,test:Expr,body:Block,x:Ctx,code:Seq<u32>,c:Snapshot,to:int,t:Store,u:Store)
    requires sane(a), repeat_parts(a,h,r,w,test,body), widened(a,outside(a,w)), halts(a,outside(a,w),x,code,c,to),
        h!=w, repeat_capture_cut(a,r), !declares_label(body@),
        stmt_run(body@,a.scope,x,store(a,x,c)).is_some(),
        stmt_run(body@,a.scope,x,store(a,x,c)).unwrap().1==Outcome::Normal,
        stmt_run(body@,a.scope,x,store(a,x,c)).unwrap().2==t,
        meaning(test,h.scope)(x,t).is_some() && meaning(test,h.scope)(x,t).unwrap().1==u,
    ensures super::super::super::capture::open_below(u.log,a.top),
{
    use super::super::super::capture;
    let (lo,hi)=(a.code.len() as int,r.code.len() as int);
    let owners=scope_owners(Seq::new(a.top as nat,|_:int| true),r.top,false);
    let v=outside(a,w);
    let probe=Seq::new(code.len(),|pc:int| if (pc<lo || hi<=pc) && tag(code[pc])==79 {127u32} else {code[pc]});
    world_threading::masked_allocations(x,code,probe,c);
    assert(halts(a,v,x,probe,c,to)) by {
        reveal(halts); reveal(begins); reveal(starts); reveal(wired);
        assert forall |i:int| lo<=i<w.code.len() implies #[trigger] probe[i]==aim(a,v,probe).code[i] by {
            assert(code[i]==aim(a,v,code).code[i]);
            if hi<=i && !stopped(a,v,i) {
                assert(i==hi || i==hi+1 || i==hi+2 || i==hi+3);
                assert(tag(code[i])!=79);
            }
        }
        if x.l.hidden || v.scope.flags==2 { assert(probe[0]==code[0]); }
        assert forall |j:int| a.exits.len()<=j<v.exits.len() implies jumps_to(probe,#[trigger] v.exits[j] as int,to) by {
            assert(jumps_to(code,v.exits[j] as int,to));
            assert(lo<=v.exits[j]<h.code.len()<=hi);
        }
    }
    let d=repeat_body_run(a,h,r,w,test,body,x,probe,c,to);
    let av=aim(a,v,probe);
    served(x,r,av);
    allocation_schedule_reached(x,probe,c,d);
    assert(starts(h.code.len() as int,r,x,probe,d)) by {
        assert forall |i:int| h.code.len()<=i<hi implies #[trigger] probe[i]==r.code[i] by {
            assert(!stopped(a,v,i));
            assert(probe[i]==av.code[i]);
        }
    }
    let e=run(h.code.len() as int,r,meaning(test,h.scope),h.top,h.top,false,x,probe,d);
    join(x.l,probe,c,d,e);
    let n=choose |n:nat| #[trigger] world_trace(x.l,c,probe,n)==Some(e);
    assert forall |pc:int| 0<=pc<probe.len() && tag(#[trigger] probe[pc])==79 implies
        lo<=pc<hi && probe[pc]==r.code[pc] by {
        assert(tag(127u32)==127) by(bit_vector);
        if stopped(a,v,pc) {
            let j=choose |j:int| a.exits.len()<=j<v.exits.len() && #[trigger] v.exits[j]==pc;
            assert(jumps_to(code,pc,to));
        }
    }
    capture::owners_at_entry(c.1,owners,a.top);
    capture::published(capture::open_slots(c.1),c.0);
    reveal(repeat_capture_cut);
    super::closure_lowering::marked_probe(x,r.code,probe,lo,hi,c,e,n,r.children,owners);
    capture::owners_leave_unmarked(u.log,owners,a.top);
}

proof fn repeat_goto_block(body:Block,test:Expr,g:Scope,x:Ctx,s:Store,last:Scope,o:Outcome,t:Store)
    requires o is Goto, pass(body,test,g,x,s).is_some(), stmt_run(body@,g,x,s)==Some((last,o,t)),
    ensures linear_block_run(body,g,x,s)==Some((o,clip(t,s.locals.len() as int))),
{
    hide(pass_in);
    hide(pass_result);
    hide(block_steps);
    hide(step_in);
    repeat_goto_pass_view(body,test,g,x,s,false);
    assert(pass(body,test,g,x,s)==pass_in(body,test,g,x,s,false)) by { reveal(pass); }
    assert(!declares_label(body@) && !close_pending(s.log,s.locals.len() as int));
    assert(body.len()>0) by { reveal_with_fuel(stmt_run,1); }
    reveal(linear_block_run);
    reveal_with_fuel(run_block,1);
}

#[verifier::spinoff_prover]
proof fn repeat_goto_entry(a:Gen,h:Gen,body:Block,test:Expr,x:Ctx,code:Seq<u32>,c:Snapshot,d:Snapshot,
    last:Scope,o:Outcome,t:Store,to:int)
    requires sane(a), o is Goto, pass(body,test,a.scope,x,store(a,x,c)).is_some(),
        stmt_run(body@,a.scope,x,store(a,x,c))==Some((last,o,t)),
        halts(a,h,x,code,c,to), arrived(a,h,x,code,c,d,o,t,to),
    ensures loop_goto_entry(a,h,body,x,code,c,d,o,clip(t,a.top),to),
{
    hide(run_block);
    hide(pass_in);
    hide(stmt_run);
    let s=store(a,x,c);
    let live=o->Goto_1;
    assert(d.0.len()==c.0.len() && a.top<=live.locals.len() && d.0.take(live.locals.len() as int)==live.locals);
    assert(s.locals.len()==a.top) by { reveal(store); }
    repeat_goto_block(body,test,a.scope,x,s,last,o,t);
    assert(clip(clip(t,a.top),a.top).locals =~= clip(t,a.top).locals);
    assert(arrived(a,h,x,code,c,d,o,clip(t,a.top),to));
    stay(x.l,code,c);
}

#[verifier::spinoff_prover]
#[verifier::rlimit(100)]
proof fn repeat_iterations(a: Gen, h: Gen, r: Gen, w: Gen, test: Expr, body: Block, n: nat, x: Ctx,
                           code: Seq<u32>, c: Snapshot, o: Outcome, out: Store, to: int)
    requires
        sane(a), repeat_parts(a, h, r, w, test, body), widened(a, outside(a, w)),
        halts(a, outside(a, w), x, code, c, to), turns(passes(body, test, a.scope, x), n, store(a, x, c)) == Some((o, out)),
    ensures exists |d: Snapshot| #[trigger] pending_loop_arrived(a,outside(a,w),x,code,c,d,o,out,to)
            && (o is Goto ==> loop_goto_entry(a,h,body,x,code,c,d,o,out,to)),
        o is LoopDone && !declares_closer(body@,body@.len() as int) ==> !close_pending(out.log,a.top)
            && (repeat_capture_cut(a,r) ==> super::super::super::capture::open_below(out.log,a.top)),
    decreases n,
{
    let v = outside(a,w);
    let s = store(a,x,c);
    let round = passes(body,test,a.scope,x);
    assert(round(s) == pass(body,test,a.scope,x,s));
    let got = round(s).unwrap();
    let (hs,oc,t) = stmt_run(body@,a.scope,x,s).unwrap();
    let d = repeat_body_run(a,h,r,w,test,body,x,code,c,to);
    if !(oc is Normal) {
        assert(o == oc && out == clip(t, a.top));
        assert(clip(out, a.top).locals =~= out.locals);
        assert(store(a, x, d) == store(v, x, d));
        if o is Goto {
            assert(grows(h,w));
            widen_pause(a,h,a,v,d,o);
            repeat_goto_entry(a,h,body,test,x,code,c,d,hs,o,t,to);
        }
        assert(pending_loop_arrived(a,v,x,code,c,d,o,out,to));
    } else {
        assert(hs == h.scope);
        assert(ended(h, x, code, c, d, t));
        let value = meaning(test, h.scope)(x, t).unwrap();
        if !declares_closer(body@,body@.len() as int) {
            assert(!close_pending(s.log,a.top));
            body_keeps_registrations(body@,a.scope,x,s,hs,t);
            eval_locals(test,h.scope,x,t);
            assert(!close_pending(value.1.log,a.top)) by { reveal(no_live_exit); }
        }
        if !live(value.0) && !retry_has_close(r,w) || live(value.0) && repeat_capture_cut(a,r)
            && !declares_closer(body@,body@.len() as int) {
            if h==w {
                assert(r==h && value.1==t);
                scope_exit_cells(a,h,body,x,code,c,to,hs,t,d);
            } else { repeat_unmarked_condition(a,h,r,w,test,body,x,code,c,to,t,value.1); }
        }
        let e = repeat_tested(a, h, r, w, test, x, code, c, d, t, to);
        if live(value.0) {
            assert(got == (Some(Outcome::LoopDone(value.1.locals)),clip(value.1,a.top)));
            assert(clip(got.1,a.top).locals =~= got.1.locals);
            assert(reached_with_locals(a,x,code,c,e,got.1,value.1.locals));
            assert(store(a,x,e) == store(v,x,e));
            assert(o == Outcome::LoopDone(value.1.locals) && out == store(v,x,e));
            assert(pending_loop_arrived(a,v,x,code,c,e,o,out,to));
        } else if let Outcome::Raised(err) = leave_store(a.top as usize,value.1).unwrap().0 {
            assert(o == Outcome::Raised(err) && out == store(a,x,e));
            assert(clip(out,a.top).locals =~= out.locals);
            assert(pending_loop_arrived(a,v,x,code,c,e,o,out,to));
        } else {
            allocation_schedule_reached(x,code,c,e);
            assert(halts(a, v, x, code, e, to));
            repeat_iterations(a, h, r, w, test, body, (n - 1) as nat, x, code, e, o, out, to);
            let z = choose |z: Snapshot| #[trigger] pending_loop_arrived(a,v,x,code,e,z,o,out,to)
                && (o is Goto ==> loop_goto_entry(a,h,body,x,code,e,z,o,out,to));
            if o is Goto { prepend_loop_goto(a,h,body,x,code,c,e,z,o,out,to); }
            prepend_pending(a,v,x,code,c,e,z,o,out,to);
            assert(pending_loop_arrived(a,v,x,code,c,z,o,out,to));
        }
    }
}

proof fn retried_words(a: Gen, h: Gen, r: Gen, t: Gen, j: Gen, k: Gen, l: Gen, w: Gen, test: Expr)
    requires
        sane(a), entered(a, h), grows(h, r), emits(h, r, test, h.top, h.top, false),
        emitted(r, t, 66, h.top, 0, 0, true), pushed(t, j, j.code.last()), tag(j.code.last()) == 56,
        k == j || emitted(j, k, 54, a.top, 0, 0, false),
        pushed(k, l, l.code.last()), tag(l.code.last()) == 56, k.code.len() + 1 + delta(l.code.last()) == a.code.len(),
        patched(l, w, t.code.len() as int),
    ensures retried(a, h, r, w, test), grows(h, w), sane(w),
{
    grown(r, t, j);
    if k==j { same(j); }
    grown(r, j, k);
    grown(r, k, l);
    grown(h, r, l);
    let done: int = r.code.len() as int + 1;
    assert(t.code.len() == done);
    assert forall |i: int| 0 <= i < r.code.len() implies #[trigger] w.code[i] == r.code[i] by {
        assert(l.code[i] == r.code[i]);
    }
    assert forall |i: int| 0 <= i < h.code.len() implies #[trigger] w.code[i] == h.code[i] by {
        assert(r.code[i] == h.code[i]);
        assert(w.code[i] == r.code[i]);
    }
    assert(w.code[done - 1] == t.code[done - 1]);
    assert(word(w.code[r.code.len() as int], 66, h.top, 0, 0, true));
    assert(jumps_to(w.code, done, w.code.len() as int));
    assert(w.code[w.code.len() - 1] == l.code.last());
    if k != j {
        assert(w.code[done + 1] == k.code.last());
    }
    assert(grows(r, l));
    patched_closures(r,l,w,t.code.len() as int);
    assert(grows(r, w));
    grown(h, r, w);
}

closed spec fn repeat_clear(a: Gen,w: Gen,body: Block,act: Blocks,unmarked:bool) -> bool {
    !declares_closer(body@,body@.len() as int) ==> forall |x: Ctx,code: Seq<u32>,c: Snapshot,to: int|
        #[trigger] halts(a,w,x,code,c,to) && (#[trigger] act(x,store(a,x,c))).is_some()
        && act(x,store(a,x,c)).unwrap().0 is LoopDone ==> {
            let t=act(x,store(a,x,c)).unwrap().1;
            !close_pending(t.log,a.top) && (unmarked ==> super::super::super::capture::open_below(t.log,a.top))
        }
}

proof fn repeat_runs(a: Gen, h: Gen, r: Gen, w: Gen, test: Expr, body: Block)
    requires sane(a), repeat_parts(a, h, r, w, test, body), sane(w),
    ensures widened(a, outside(a, w)),
        forall |n: nat| pending_loop_runs(a,outside(a,w),#[trigger] turned(body,test,a.scope,n))
            && repeat_clear(a,outside(a,w),body,turned(body,test,a.scope,n),repeat_capture_cut(a,r)),
{
    let v = outside(a, w);
    assert(grows(h, w));
    assert(widened(a, v)) by {
        assert forall |k: int| 0 <= k < a.code.len() implies #[trigger] v.code[k] == a.code[k] by {
            assert(h.code[k] == a.code[k]);
            assert(w.code[k] == h.code[k]);
        }
        assert(prefix(a.constants, v.constants)) by {
            assert forall |k: int| 0 <= k < a.constants.len() implies #[trigger] v.constants[k] == a.constants[k] by {
                assert(h.constants[k] == a.constants[k]);
                assert(w.constants[k] == h.constants[k]);
            }
        }
        assert(prefix(a.captured, v.captured)) by {
            assert forall |k: int| 0 <= k < a.captured.len() implies #[trigger] v.captured[k] == a.captured[k] by {
                assert(h.captured[k] == a.captured[k]);
                assert(w.captured[k] == h.captured[k]);
            }
        }
        assert forall |j: int| a.exits.len() <= j < v.exits.len() implies
            a.code.len() <= #[trigger] v.exits[j] < v.code.len() by { assert(h.exits[j] == v.exits[j]); }
    }
    assert forall |n: nat| pending_loop_runs(a,v,#[trigger] turned(body,test,a.scope,n))
        && repeat_clear(a,v,body,turned(body,test,a.scope,n),repeat_capture_cut(a,r)) by {
        let act = turned(body, test, a.scope, n);
        assert forall |x: Ctx, code: Seq<u32>, c: Snapshot, to: int|
            #[trigger] halts(a, v, x, code, c, to)
                && act(x, store(a, x, c)).is_some() implies
            (exists |d: Snapshot| #[trigger] pending_loop_arrived(a,v,x,code,c,d,act(x,store(a,x,c)).unwrap().0,
                act(x,store(a,x,c)).unwrap().1,to)) by {
            let (o, t) = act(x, store(a, x, c)).unwrap();
            repeat_iterations(a, h, r, w, test, body, n, x, code, c, o, t, to);
        }
        if !declares_closer(body@,body@.len() as int) {
            assert forall |x: Ctx,code: Seq<u32>,c: Snapshot,to: int|
                #[trigger] halts(a,v,x,code,c,to) && (#[trigger] act(x,store(a,x,c))).is_some()
                && act(x,store(a,x,c)).unwrap().0 is LoopDone implies ({
                    let t=act(x,store(a,x,c)).unwrap().1;
                    !close_pending(t.log,a.top) && (repeat_capture_cut(a,r) ==> super::super::super::capture::open_below(t.log,a.top))
                }) by {
                let (o,t) = act(x,store(a,x,c)).unwrap();
                repeat_iterations(a,h,r,w,test,body,n,x,code,c,o,t,to);
            }
        }
    }
}

// The patched final CLOSE consumes the locals retained by the successful
// test branch or by break. A retry error arrives before this epilogue.
#[verifier::spinoff_prover]
proof fn repeat_final_at(a:Gen,w:Gen,f:Gen,b:Gen,x:Ctx,code:Seq<u32>,c:Snapshot,d:Snapshot,to:int,
    o:Outcome,t:Store,unmarked:bool)
    requires control_grows(a,b), halts(a,b,x,code,c,to), pending_loop_arrived(a,w,x,code,c,d,o,t,w.code.len() as int),
        a.code.len()<=w.code.len()<=b.code.len(), w.code.len()==f.code.len(),
        b==f || emitted(f,b,54,a.top,0,0,false), w.goto_sites==f.goto_sites,
        b!=f ==> code[w.code.len() as int]==b.code[w.code.len() as int],
        b==f ==> w.exits==a.exits && unmarked && (o is LoopDone ==> !close_pending(t.log,a.top)
            && super::super::super::capture::open_below(t.log,a.top)),
        !(o is Normal), for_exit(store(a,x,c),Some((o,t))).is_some(),
    ensures ({let out=for_exit(store(a,x,c),Some((o,t))).unwrap(); ran(a,b,x,code,c,to,out.0,out.1)}),
{
    let s=store(a,x,c);
    let out=for_exit(s,Some((o,t))).unwrap();
    if o is Broke || o is LoopDone {
        let live=if o is Broke {o->Broke_0} else {o->LoopDone_0};
        let input=Store {locals:live,..t};
        reached_live_heap(a,x,code,c,d,t,live);
        assert(leave_store(a.top as usize,input)==Some(out));
        if b==f {
            assert(o is LoopDone);
            leave_store_quiet_cut(input,a.top);
            assert(d.3==b.code.len() && b.top==a.top);
            assert(d.0.take(live.len() as int).take(a.top) =~= d.0.take(a.top));
            assert(store(b,x,d)==out.1);
            assert(reflects(b,x,d,out.1));
            assert(arrived(a,b,x,code,c,d,Outcome::Normal,out.1,to));
        } else { scope_word(a,f,b,x,code,c,d,input,to); }
    } else {
        assert(out==(o,t));
        assert(arrived(a,b,x,code,c,d,o,t,to));
    }
}

#[verifier::spinoff_prover]
proof fn repeat_left_entry(a:Gen,w:Gen,f:Gen,b:Gen,x:Ctx,code:Seq<u32>,c:Snapshot,to:int)
    requires widened(a,w), halts(a,b,x,code,c,to), f==(Gen {code:f.code,exits:a.exits,..w}), f.code.len()==w.code.len(),
        b==f || emitted(f,b,54,a.top,0,0,false),
        forall |k:int| 0<=k<w.code.len() && !stopped(a,w,k) ==> #[trigger] f.code[k]==w.code[k],
        forall |j:int| a.exits.len()<=j<w.exits.len() ==> jumps_to(f.code,#[trigger] w.exits[j] as int,w.code.len() as int),
    ensures halts(a,w,x,code,c,w.code.len() as int), b!=f ==> code[w.code.len() as int]==b.code[w.code.len() as int],
{
    plain(a,b,x,code,c,to);
    let end=w.code.len() as int;
    let aw=aim(a,w,code);
    served(x,aw,b);
    assert forall |i:int| a.code.len()<=i<aw.code.len() implies #[trigger] code[i]==aw.code[i] by {
        assert(code[i]==b.code[i] && b.code[i]==f.code[i]);
    }
    assert forall |j:int| a.exits.len()<=j<w.exits.len() implies jumps_to(code,#[trigger] w.exits[j] as int,end) by {
        let i=w.exits[j] as int;
        assert(jumps_to(f.code,i,end) && code[i]==b.code[i] && b.code[i]==f.code[i]);
    }
}

#[verifier::spinoff_prover]
proof fn repeat_left(a: Gen, w: Gen, f: Gen, b: Gen, test: Expr, body: Block, unmarked:bool)
    requires
        sane(a), widened(a,w), forall |n: nat| pending_loop_runs(a,w,#[trigger] turned(body,test,a.scope,n))
            && repeat_clear(a,w,body,turned(body,test,a.scope,n),unmarked),
        closure_extension(a,b), sane(f), f == (Gen { code: f.code, exits: a.exits, ..w }), f.code.len() == w.code.len(),
        forall |k: int| 0 <= k < w.code.len() && !stopped(a,w,k) ==> #[trigger] f.code[k] == w.code[k],
        forall |j: int| a.exits.len() <= j < w.exits.len() ==>
            jumps_to(f.code,#[trigger] w.exits[j] as int,w.code.len() as int),
        b == f || emitted(f,b,54,a.top,0,0,false),
        b == f ==> w.exits==a.exits && !declares_closer(body@,body@.len() as int) && unmarked,
    ensures control_grows(a,b), forall |n: nat| runs(a,b,#[trigger] repeat_finished(body,test,a.scope,n)),
{
    assert(control_grows(a,b)) by {
        assert(later(0,a,Gen {goto_sites:a.goto_sites,..b})) by {
            assert forall |i: int| 0 <= i < a.code.len() implies #[trigger] b.code[i] == a.code[i] by {
                assert(!stopped(a,w,i));
                assert(f.code[i] == w.code[i]);
            }
            assert(prefix(a.constants,b.constants) && prefix(a.captured,b.captured));
        }
    }
    assert forall |n: nat| runs(a,b,#[trigger] repeat_finished(body,test,a.scope,n)) by {
        let act = turned(body,test,a.scope,n);
        let after = repeat_finished(body,test,a.scope,n);
        assert forall |x: Ctx,code: Seq<u32>,c: Snapshot,to: int|
            #[trigger] halts(a,b,x,code,c,to) && after(x,store(a,x,c)).is_some() implies
            ran(a,b,x,code,c,to,after(x,store(a,x,c)).unwrap().0,after(x,store(a,x,c)).unwrap().1) by {
            repeat_left_entry(a,w,f,b,x,code,c,to);
            let s = store(a,x,c);
            let (o,t) = act(x,s).unwrap();
            let end = w.code.len() as int;
            let d = choose |d: Snapshot| #[trigger] pending_loop_arrived(a,w,x,code,c,d,o,t,end);
            turns_not_normal(body,test,a.scope,x,n,s);
            repeat_final_at(a,w,f,b,x,code,c,d,to,o,t,unmarked);
        }
    }
}

proof fn repeat_step(a: Gen, b: Gen, st: Stmt, body: Block, test: Expr)
    requires
        sane(a), st == Stmt::Repeat(body, test), widened(a, b),
        forall |n: nat| runs(a,b,#[trigger] repeat_finished(body,test,a.scope,n)),
    ensures steps(a, b, one(st, a.scope)),
{
    let act = one(st, a.scope);
    assert forall |x: Ctx, code: Seq<u32>, c: Snapshot, to: int|
        #[trigger] halts(a, b, x, code, c, to)
            && act(x, store(a, x, c)).is_some() implies
        stepped(a, b, x, code, c, to, act(x, store(a, x, c)).unwrap()) by {
        let s = store(a, x, c);
        assert(act(x, s) == stmt_step(st, a.scope, x, s));
        let round = passes(body, test, a.scope, x);
        assert(stmt_step(st, a.scope, x, s) == kept(a.scope, lasted(round, s)));
        let n = choose |n: nat| #[trigger] turns(round, n, s).is_some();
        let (o,t) = lasted(round,s).unwrap();
        let after = repeat_finished(body,test,a.scope,n);
        assert(runs(a, b, after));
        assert(after(x, s) == Some((o, t)));
        let d = choose |d: Snapshot| #[trigger] arrived(a, b, x, code, c, d, o, t, to);
        assert(arrived(a, b, x, code, c, d, o, t, to));
    }
}
// A numeric for. The count of further passes and the step sit in the two
// registers below the loop variable, which no name refers to. The meaning
// is defined only when the body leaves those two alone and leaves an
// integer in the variable.
pub(crate) closed spec fn passed_on(u: Store, base: int, n: u64, step: i64) -> Store {
    Store { locals: u.locals.update(base, Value::Int((n - 1) as u64 as i64))
        .update(base + 2, Value::Int(u.locals[base + 2]->Int_0.wrapping_add(step))), ..u }
}

// The control registers remain live, but the visible variable's cell does not.
closed spec fn counted_cut(base:int,u:Store) -> Store {
    Store {log:detached_heap((base+2) as usize,store_heap(u)).log,..u}
}

#[verifier::opaque]
closed spec fn iterate_in(body:Block,h:Scope,x:Ctx,base:int,n:u64,step:i64,t:Store,resolve:bool) -> Run
    decreases body,3int,n,
{
    match run_block(body,h,x,t,resolve) {
        None => None,
        Some((o, u)) => if !(o is Normal) { Some((o, u)) }
            else if !(u.locals.len() == base + 3 && u.locals[base] == Value::Int(n as i64)
                && u.locals[base + 1] == Value::Int(step) && u.locals[base + 2] is Int
                && !close_pending(u.log,base+2)) { None }
            else if n == 0 { Some((o,counted_cut(base,u))) }
            else { iterate_in(body,h,x,base,(n-1) as u64,step,passed_on(counted_cut(base,u),base,n,step),resolve) },
    }
}

pub(crate) closed spec fn iterate(body:Block,h:Scope,x:Ctx,base:int,n:u64,step:i64,t:Store) -> Run {
    iterate_in(body,h,x,base,n,step,t,false)
}

proof fn counted_detached_entry(base:int,u:Store)
    requires 0<=base<=253, u.locals.len()==base+3,
        super::super::super::capture::open_slots(u.log).contains(base+2),
    ensures ({let post=counted_cut(base,u);
        &&& super::super::super::capture::open_below(post.log,base+2)
        &&& post.log.len()==u.log.len()+2
        &&& post.log[u.log.len() as int] is DetachedCells
        &&& post.log[u.log.len() as int]->DetachedCells_0@[base+2]==u.locals[base+2]
    }),
{
    use super::super::super::capture;
    let h=store_heap(u);
    capture::published(capture::open_slots(u.log),u.locals);
    assert(detached_cells((base+2) as usize,h).dom().contains(base+2));
    detached_heap_view((base+2) as usize,h);
}

#[verifier::spinoff_prover]
proof fn counted_final_cell(body:Block,g:Scope,x:Ctx,base:int,t:Store,u:Store,step:i64)
    requires 0<=base<=253, linear_block_run(body,g,x,t)==Some((Outcome::Normal,u)),
        u.locals.len()==base+3, u.locals[base]==Value::Int(0), u.locals[base+1]==Value::Int(step),
        u.locals[base+2] is Int, !close_pending(u.log,base+2),
        super::super::super::capture::open_slots(u.log).contains(base+2),
    ensures ({let post=iterate(body,g,x,base,0,step,t).unwrap().1;
        &&& iterate(body,g,x,base,0,step,t).is_some()
        &&& super::super::super::capture::open_below(post.log,base+2)
        &&& post.log[u.log.len() as int] is DetachedCells
        &&& post.log[u.log.len() as int]->DetachedCells_0@[base+2]==u.locals[base+2]
    }),
{
    reveal_with_fuel(iterate_in,1);
    counted_detached_entry(base,u);
}

#[verifier::opaque]
pub(crate) closed spec fn bounds(first: Expr, last: Expr, step: Expr, g: Scope, x: Ctx, s: Store)
    -> Option<(Value, Value, Value, Store)> {
    match eval(first, g, x, s) {
        Some((i, t)) => match eval(last, g, x, t) {
            Some((l, u)) => match eval(step, g, x, u) {
                Some((k, v)) => Some((i, l, k, v)), None => None,
            },
            None => None,
        },
        None => None,
    }
}

type CountedBody = spec_fn(Scope, Ctx, int, u64, i64, Store) -> Run;

closed spec fn counted_body_in(body:Block,resolve:bool) -> CountedBody
    decreases body,4int,0nat,
{
    |g:Scope,x:Ctx,base:int,n:u64,step:i64,s:Store| iterate_in(body,g,x,base,n,step,s,resolve)
}

closed spec fn counted_body(body:Block) -> CountedBody { counted_body_in(body,false) }

#[verifier::opaque]
pub(crate) closed spec fn counted_run(name: String, first: Expr, last: Expr, step: Expr, round: CountedBody, g: Scope,
                                      x: Ctx, s: Store) -> Run
{
    let base = s.locals.len() as int;
    match bounds(first, last, step, g, x, s) {
        Some((i, l, k, v)) =>
            if !(i is Int && l is Int && k is Int && k->Int_0 != 0) { None } else {
                match countdown(i->Int_0, l->Int_0, k->Int_0) {
                    None => Some((Outcome::Normal, v)),
                    Some(n) => {
                        let t = Store { locals: v.locals.push(Value::Int(n as i64)).push(k).push(i), ..v };
                        match round(counting(g, name, base), x, base, n, k->Int_0, t) {
                            Some((o, u)) => Some((o, clip(u, base))),
                            None => None,
                        }
                    },
                }
            },
        None => None,
    }
}

proof fn counted_inputs(name: String, first: Expr, last: Expr, step: Expr, round: CountedBody, g: Scope, x: Ctx, s: Store)
    -> (input: (Value, Value, Value, Store))
    requires counted_run(name, first, last, step, round, g, x, s).is_some(),
    ensures bounds(first, last, step, g, x, s) == Some(input), ({
        let (i, l, k, v) = input;
        let base = s.locals.len() as int;
        let result = counted_run(name, first, last, step, round, g, x, s);
        &&& i is Int && l is Int && k is Int && k->Int_0 != 0
        &&& match countdown(i->Int_0, l->Int_0, k->Int_0) {
            None => result == Some((Outcome::Normal, v)),
            Some(n) => {
                let t = Store { locals: v.locals.push(Value::Int(n as i64)).push(k).push(i), ..v };
                let run = round(counting(g, name, base), x, base, n, k->Int_0, t);
                run.is_some() && result == Some((run.unwrap().0, clip(run.unwrap().1, base)))
            },
        }
    }),
{
    reveal(counted_run);
    bounds(first, last, step, g, x, s).unwrap()
}

// The scope of the body: the variable is the third register.
pub(crate) closed spec fn counting(g: Scope, name: String, base: int) -> Scope {
    Scope { locals: g.locals.push((name, (base + 2) as usize)), ..g }
}

pub(crate) closed spec fn counted(name: String, first: Expr, last: Expr, step: Expr, body: Block, g: Scope) -> Blocks
    decreases body, 5int, 0nat,
{
    |x: Ctx, s: Store| counted_run(name, first, last, step, counted_body(body), g, x, s)
}

proof fn counted_meaning(name: String, first: Expr, last: Expr, step: Expr, body: Block, g: Scope, x: Ctx, s: Store)
    ensures counted(name, first, last, step, body, g)(x, s) == counted_run(name, first, last, step, counted_body(body), g, x, s),
{
    reveal(counted);
}

#[verifier::spinoff_prover]
proof fn unnamed_capture_scan(a:Gen,b:Gen,reg:usize)
    requires closure_extension(a,b), reg<a.top, !super::closure_lowering::named_slot(a,reg as int),
    ensures !children_capture(b.children,a.children.len() as int,b.children.len() as int,Some(reg)),
{
    if children_capture(b.children,a.children.len() as int,b.children.len() as int,Some(reg)) {
        let first=a.children.len() as int;
        let p=choose |p:int| first<=p<b.children.len() && #[trigger] has_capture(b.children[p],Some(reg),b.children[p].upvalues.len() as int);
        let child=b.children[p];
        let i=choose |i:int| 0<=i<child.upvalues.len() && (#[trigger] child.upvalues@[i]).in_stack && child.upvalues@[i].index==reg;
        assert(super::closure_lowering::captures_named(a,child));
        assert(super::closure_lowering::named_slot(a,reg as int));
    }
}

pub(crate) open spec fn counted_owners(base:int,closed:bool) -> Seq<bool> {
    Seq::new(256,|r:int| r!=base && r!=base+1 && (closed || r!=base+2))
}

#[verifier::spinoff_prover]
proof fn counted_range(p:Gen,q:Gen,base:int,closed:bool)
    requires closure_extension(p,q), 0<=base<=253,
        !children_capture(q.children,p.children.len() as int,q.children.len() as int,Some(base as usize)),
        !children_capture(q.children,p.children.len() as int,q.children.len() as int,Some((base+1) as usize)),
        !closed ==> !children_capture(q.children,p.children.len() as int,q.children.len() as int,Some((base+2) as usize)),
    ensures super::closure_lowering::marked_range(q.code,p.code.len() as int,q.code.len() as int,q.children,counted_owners(base,closed)),
{
    extension_range(p,q);
    let owners=counted_owners(base,closed);
    let first=p.children.len() as int;
    let end=q.children.len() as int;
    assert forall |i:int| first<=i<end implies super::closure_lowering::marked_child(#[trigger] q.children[i],owners) by {
        let child=q.children[i];
        assert forall |j:int| 0<=j<child.upvalues.len() && (#[trigger] child.upvalues@[j]).in_stack implies
            child.upvalues@[j].index<owners.len() && owners[child.upvalues@[j].index as int] by {
            let r=child.upvalues@[j].index as usize;
            if r==base || r==base+1 || (!closed && r==base+2) { scan_mark_child(q.children,first,i,r,j); }
        }
    }
    super::closure_lowering::mark_range_from_children(q.code,p.code.len() as int,q.code.len() as int,first,end,q.children,owners);
}

// The parts of the finished loop: three values, FORPREP, the body, the
// CLOSE of a captured variable and FORLOOP.
pub(crate) closed spec fn counted_parts(a: Gen, v1: Gen, v2: Gen, v3: Gen, p: Gen, q: Gen, w: Gen,
                                        first: Expr, last: Expr, step: Expr, body: Block) -> bool {
    let pc = v3.code.len() as int;
    let back = w.code.len() - 1;
    &&& grows(a, v1) && grows(v1, v2) && grows(v2, v3)
    &&& emits(a, v1, first, a.top, a.top, false)
    &&& emits(v1, v2, last, a.top + 1, a.top + 1, false)
    &&& emits(v2, v3, step, a.top + 2, a.top + 2, false)
    &&& p.top == a.top + 3 && p.top <= p.stack && p.code.len() == pc + 1 && p.exits == a.exits
    &&& widened(p, q) && runs(p, q, block_meaning(body, p.scope))
    &&& w.top == p.top && w.scope == p.scope && w.exits == q.exits && w.outer == q.outer
    &&& w.goto_sites==q.goto_sites && prefix(a.goto_sites,p.goto_sites)
    &&& prefix(q.constants,w.constants) && prefix(q.captured,w.captured) && prefix(q.children,w.children) && q.stack<=w.stack
    &&& prefix(v3.constants, w.constants) && prefix(v3.captured, w.captured) && prefix(v3.children,w.children) && v3.stack <= w.stack
        && v3.outer == w.outer
    &&& q.code.len() <= back <= q.code.len() + 1
    &&& super::closure_lowering::marked_range(q.code,p.code.len() as int,q.code.len() as int,q.children,
        counted_owners(a.top,back==q.code.len()+1))
    &&& forall |k: int| 0 <= k < q.code.len() && k != pc ==> #[trigger] w.code[k] == q.code[k]
    &&& forall |k: int| 0 <= k < v3.code.len() ==> #[trigger] w.code[k] == v3.code[k]
    &&& back == q.code.len() + 1 ==> tag(w.code[q.code.len() as int]) == 54
        && a_of(w.code[q.code.len() as int]) == a.top + 2
    &&& tag(w.code[pc]) == 74 && a_of(w.code[pc]) == a.top && pc + 1 + bx_of(w.code[pc]) == back
    &&& tag(w.code[back]) == 73 && a_of(w.code[back]) == a.top && back + 1 - bx_of(w.code[back]) == pc + 1
}

#[verifier::spinoff_prover]
proof fn counted_cut_step(q:Gen,x:Ctx,code:Seq<u32>,c:Snapshot,d:Snapshot,base:int,u:Store) -> (at:Snapshot)
    requires ended(q,x,code,c,d,u), 0<=base+2<q.top<=x.l.regs.len(), !close_pending(u.log,base+2),
        0<=d.3<code.len(), tag(code[d.3])==54, a_of(code[d.3])==base+2,
    ensures reaches(x.l,code,d,at), at==(d.0,counted_cut(base,u).log,d.2,d.3+1),
        super::super::super::capture::open_below(at.1,base+2),
{
    use super::super::super::capture;
    let r=d.0.take(x.l.regs.len() as int);
    let h=heap(x.l,d);
    let level=(base+2) as usize;
    ended_heap(q,x,code,c,d,u);
    let k=detached_heap(level,h);
    detached_heap_view(level,h);
    assert(drain_scope(level,r,h,None)==Some((None,k))) by { reveal(drain_scope); }
    let at=drained_step(x.l,code,d,base+2,(None,k));
    let slots=capture::open_slots(h.log);
    capture::publish_prefix(slots,d.0,x.l.regs.len() as int);
    assert(h.open==capture::publish(slots,r));
    capture::published(slots,r);
    capture::refresh_length(r,k.open);
    assert(reply_regs(x.l,d,k) =~= r) by {
        assert forall |i:int| 0<=i<r.len() implies #[trigger] capture::refresh(r,k.open)[i]==r[i] by {
            capture::refreshed(r,k.open,i);
            if k.open.dom().contains(i) { assert(k.open[i]==h.open[i]); }
        }
    }
    let size=x.l.regs.len() as int;
    assert(at.0.skip(size)==d.0.skip(size)) by { reveal(heap); }
    assert(at.0.take(size)+at.0.skip(size) =~= at.0);
    assert(d.0.take(size)+d.0.skip(size) =~= d.0);
    assert(at.0==d.0);
    at
}

#[verifier::spinoff_prover]
proof fn counted_body_frame(a:Gen,v1:Gen,v2:Gen,v3:Gen,p:Gen,q:Gen,w:Gen,first:Expr,last:Expr,step:Expr,body:Block,
    x:Ctx,code:Seq<u32>,origin:Snapshot,c:Snapshot,to:int)
    requires counted_parts(a,v1,v2,v3,p,q,w,first,last,step,body), halts(a,outside(a,w),x,code,origin,to),
        reaches(x.l,code,origin,c), c.3==p.code.len(), c.0.len()==origin.0.len(), p.scope.flags==a.scope.flags,
        super::super::super::capture::open_below(c.1,p.top),
    ensures halts(p,q,x,code,c,to), forall |i:int| q.code.len()<=i<w.code.len() ==> #[trigger] code[i]==w.code[i],
{
    let v=outside(a,w);
    let av=aim(a,v,code);
    let pq=aim(p,q,code);
    allocation_schedule_reached(x,code,origin,c);
    served(x,pq,av);
    assert forall |i:int| p.code.len()<=i<q.code.len() implies #[trigger] code[i]==pq.code[i] by {
        if !stopped(p,q,i) {
            assert(!stopped(a,v,i));
            assert(code[i]==av.code[i] && w.code[i]==q.code[i]);
        }
    }
    assert forall |j:int| p.exits.len()<=j<q.exits.len() implies
        jumps_to(code,#[trigger] q.exits[j] as int,to) by { assert(v.exits[j]==q.exits[j]); }
    assert(starts(p.code.len() as int,pq,x,code,c));
    assert forall |i:int| q.code.len()<=i<w.code.len() implies #[trigger] code[i]==w.code[i] by {
        assert(!stopped(a,v,i)) by {
            assert forall |j:int| a.exits.len()<=j<v.exits.len() implies #[trigger] v.exits[j]!=i by {
                assert(q.exits[j]==v.exits[j]);
            }
        }
    }
}

#[verifier::spinoff_prover]
proof fn counted_epilogue(a:Gen,p:Gen,q:Gen,x:Ctx,code:Seq<u32>,c:Snapshot,d:Snapshot,u:Store,pc:int,back:int,n:u64,k:i64)
    -> (e:Snapshot)
    requires 0<=a.top, a.top+3==p.top==q.top<=x.l.regs.len()<=c.0.len(), ended(q,x,code,c,d,u),
        0<=pc<q.code.len()<=back<=q.code.len()+1 && back+1<code.len(),
        back==q.code.len()+1 ==> tag(code[q.code.len() as int])==54 && a_of(code[q.code.len() as int])==a.top+2,
        tag(code[back])==73 && a_of(code[back])==a.top && back+1-bx_of(code[back])==pc+1,
        u.locals[a.top]==Value::Int(n as i64), u.locals[a.top+1]==Value::Int(k), u.locals[a.top+2] is Int,
        !close_pending(u.log,a.top+2),
        super::super::super::capture::cells_owned(u.log,counted_owners(a.top,back==q.code.len()+1)),
    ensures reaches(x.l,code,c,e), e.0.len()==c.0.len(), super::super::super::capture::open_below(e.1,a.top),
        if n==0 {e.3==back+1 && reflects(a,x,e,clip(counted_cut(a.top,u),a.top))}
        else {e.3==pc+1 && reflects(p,x,e,passed_on(counted_cut(a.top,u),a.top,n,k))},
{
    use super::super::super::capture;
    let base=a.top;
    let owners=counted_owners(base,back==q.code.len()+1);
    let cut=counted_cut(base,u);
    let at=if back==q.code.len()+1 {
        counted_cut_step(q,x,code,c,d,base,u)
    } else {
        stay(x.l,code,d);
        capture::owned_cut_below(u.log,owners,base+2,p.top);
        assert(cut==u) by {
            let slots=capture::open_slots(u.log);
            assert(slots.filter(|r:int| 0<=r<base+2) =~= slots);
        }
        d
    };
    detached_heap_view((base+2) as usize,store_heap(u));
    capture::owners_keep(u.log,at.1,owners);
    capture::owned_cut_below(at.1,owners,base,base+2);
    join(x.l,code,c,d,at);
    let size=x.l.regs.len() as int;
    let regs=d.0.take(size);
    assert(regs.take(p.top) =~= u.locals);
    assert((n as i64) as u64 == n) by(bit_vector);
    let next=advance_regs(regs,base);
    let target=if n==0 {back+1} else {pc+1};
    scalar_step(x.l,code,at,next,target);
    let e=(next+at.0.skip(size),at.1,at.2,target);
    join(x.l,code,c,at,e);
    assert(e.0.skip(size) =~= u.outside);
    assert(e.1==cut.log && e.2==u.id);
    if n==0 {
        assert(e.0.take(base) =~= u.locals.take(base));
        assert(reflects(a,x,e,clip(cut,base)));
    } else {
        assert(e.0.take(p.top) =~= passed_on(cut,base,n,k).locals);
        assert(reflects(p,x,e,passed_on(cut,base,n,k)));
    }
    e
}

proof fn counted_iteration(body:Block,g:Scope,x:Ctx,base:int,n:u64,k:i64,t:Store,o:Outcome,out:Store)
    requires iterate(body,g,x,base,n,k,t)==Some((o,out)),
    ensures ({let run=linear_block_run(body,g,x,t); let (oc,u)=run.unwrap();
        &&& run.is_some()
        &&& if oc is Normal {
            let cut=counted_cut(base,u);
            &&& u.locals.len()==base+3 && u.locals[base]==Value::Int(n as i64)
            &&& u.locals[base+1]==Value::Int(k) && u.locals[base+2] is Int && !close_pending(u.log,base+2)
            &&& if n==0 {o==oc && out==cut}
                else {iterate(body,g,x,base,(n-1) as u64,k,passed_on(cut,base,n,k))==Some((o,out))}
        } else {o==oc && out==u}
    }),
{ reveal_with_fuel(iterate_in,1); }

#[verifier::spinoff_prover]
proof fn counted_escape(a:Gen,p:Gen,q:Gen,v:Gen,x:Ctx,code:Seq<u32>,c:Snapshot,d:Snapshot,o:Outcome,u:Store,to:int)
    requires arrived(p,q,x,code,c,d,o,u,to), !(o is Normal), q.code.len()<=v.code.len(), q.exits==v.exits,
        prefix(q.goto_sites,v.goto_sites), a.goto_sites.len()<=p.goto_sites.len(),
        0<=a.top<=p.top<=x.l.regs.len()<=c.0.len(), a.code.len()<=p.code.len(), a.exits==p.exits,
    ensures arrived(a,v,x,code,c,d,o,clip(u,a.top),to),
{
    if o is Goto { widen_pause(p,q,p,v,d,o); }
    assert(arrived(p,v,x,code,c,d,o,u,to));
    arrival_from_suffix(a,p,v,x,code,c,d,o,u,to);
    if a.top<=u.locals.len() {
        assert(u.locals.take(a.top).take(a.top) =~= u.locals.take(a.top));
    }
    assert(clip(clip(u,a.top),a.top)==clip(u,a.top));
}

proof fn same_body_entry(p:Gen,q:Gen,x:Ctx,code:Seq<u32>,c:Snapshot,e:Snapshot,to:int)
    requires halts(p,q,x,code,c,to), reaches(x.l,code,c,e), e.3==c.3, e.0.len()==c.0.len(), p.top<=q.top,
        super::super::super::capture::open_below(e.1,p.top),
    ensures halts(p,q,x,code,e,to),
{
    use super::super::super::capture;
    allocation_schedule_reached(x,code,c,e);
    assert(capture::open_below(e.1,q.top)) by {
        assert forall |r:int| #[trigger] capture::open_slots(e.1).contains(r) implies 0<=r<q.top by {}
    }
}

closed spec fn counted_footer(a:Gen,p:Gen,q:Gen,v:Gen,code:Seq<u32>) -> bool {
    let back=v.code.len()-1;
    &&& entered(p,q) && 0<=a.top && a.top+3==p.top==q.top && v.top==a.top && a.exits==p.exits && q.exits==v.exits
    &&& a.goto_sites.len()<=p.goto_sites.len() && q.goto_sites==v.goto_sites
    &&& a.code.len()<=p.code.len() && 0<p.code.len()<=q.code.len()<=back<=q.code.len()+1 && back+1<code.len()
    &&& tag(code[back])==73 && a_of(code[back])==a.top && back+1-bx_of(code[back])==p.code.len()
    &&& back==q.code.len()+1 ==> tag(code[q.code.len() as int])==54 && a_of(code[q.code.len() as int])==a.top+2
    &&& super::closure_lowering::marked_range(q.code,p.code.len() as int,q.code.len() as int,q.children,
        counted_owners(a.top,back==q.code.len()+1))
}

proof fn counted_body_result(p:Gen,q:Gen,body:Block,x:Ctx,code:Seq<u32>,c:Snapshot,to:int) -> (result:(Outcome,Store,Snapshot))
    requires halts(p,q,x,code,c,to), runs(p,q,block_meaning(body,p.scope)),
        linear_block_run(body,p.scope,x,store(p,x,c)).is_some(),
    ensures linear_block_run(body,p.scope,x,store(p,x,c))==Some((result.0,result.1)),
        arrived(p,q,x,code,c,result.2,result.0,result.1,to),
{
    hide(arrived);
    let t=store(p,x,c);
    block_means(body,p.scope,x,t);
    let (o,u)=linear_block_run(body,p.scope,x,t).unwrap();
    let d=choose |d:Snapshot| #[trigger] arrived(p,q,x,code,c,d,o,u,to);
    (o,u,d)
}

#[verifier::spinoff_prover]
proof fn counted_normal_edge(a:Gen,p:Gen,q:Gen,v:Gen,act:Blocks,x:Ctx,code:Seq<u32>,c:Snapshot,d:Snapshot,n:u64,k:i64,u:Store,to:int)
    -> (e:Snapshot)
    requires counted_footer(a,p,q,v,code), halts(p,q,x,code,c,to), runs(p,q,act),
        act(x,store(p,x,c))==Some((Outcome::Normal,u)), ended(q,x,code,c,d,u),
        super::super::super::capture::cells_owned(c.1,counted_owners(a.top,v.code.len()==q.code.len()+2)),
        u.locals[a.top]==Value::Int(n as i64), u.locals[a.top+1]==Value::Int(k), u.locals[a.top+2] is Int,
        !close_pending(u.log,a.top+2),
    ensures if n==0 { arrived(a,v,x,code,c,e,Outcome::Normal,clip(counted_cut(a.top,u),a.top),to) } else {
        &&& reaches(x.l,code,c,e) && e.0.len()==c.0.len() && halts(p,q,x,code,e,to)
        &&& super::super::super::capture::cells_owned(e.1,counted_owners(a.top,v.code.len()==q.code.len()+2))
        &&& store(p,x,e)==passed_on(counted_cut(a.top,u),a.top,n,k)
    },
{
    use super::super::super::capture;
    let back=v.code.len()-1;
    let owners=counted_owners(a.top,back==q.code.len()+1);
    marked_body_exit(p,q,x,code,c,to,act,Outcome::Normal,u,owners);
    let e=counted_epilogue(a,p,q,x,code,c,d,u,p.code.len()-1,back as int,n,k);
    if n>0 {
        capture::owners_at_entry(e.1,owners,a.top);
        same_body_entry(p,q,x,code,c,e,to);
    }
    e
}

#[verifier::spinoff_prover]
proof fn counted_once(a:Gen,p:Gen,q:Gen,v:Gen,body:Block,x:Ctx,code:Seq<u32>,c:Snapshot,n:u64,k:i64,o:Outcome,out:Store,to:int)
    -> (next:(bool,Snapshot))
    requires counted_footer(a,p,q,v,code), halts(p,q,x,code,c,to), runs(p,q,block_meaning(body,p.scope)),
        super::super::super::capture::cells_owned(c.1,counted_owners(a.top,v.code.len()==q.code.len()+2)),
        iterate(body,p.scope,x,a.top,n,k,store(p,x,c))==Some((o,out)),
    ensures if next.0 { arrived(a,v,x,code,c,next.1,o,clip(out,a.top),to)
        && (o is Goto ==> loop_goto_entry(p,q,body,x,code,c,next.1,o,out,to)) } else {
        &&& n>0 && reaches(x.l,code,c,next.1) && next.1.0.len()==c.0.len()
        &&& halts(p,q,x,code,next.1,to)
        &&& super::super::super::capture::cells_owned(next.1.1,counted_owners(a.top,v.code.len()==q.code.len()+2))
        &&& iterate(body,p.scope,x,a.top,(n-1) as u64,k,store(p,x,next.1))==Some((o,out))
    },
{
    hide(iterate);
    hide(counted_footer);
    let t=store(p,x,c);
    counted_iteration(body,p.scope,x,a.top,n,k,t,o,out);
    let (oc,u,d)=counted_body_result(p,q,body,x,code,c,to);
    if !(oc is Normal) {
        assert(0<=a.top<=p.top==q.top && a.code.len()<=p.code.len() && q.code.len()<=v.code.len()
            && a.exits==p.exits && q.exits==v.exits && a.goto_sites.len()<=p.goto_sites.len()
            && q.goto_sites==v.goto_sites) by { reveal(counted_footer); }
        if o is Goto {
            block_means(body,p.scope,x,t);
            stay(x.l,code,c);
            assert(loop_goto_entry(p,q,body,x,code,c,d,o,out,to));
        }
        counted_escape(a,p,q,v,x,code,c,d,o,u,to);
        (true,d)
    } else {
        block_means(body,p.scope,x,t);
        let e=counted_normal_edge(a,p,q,v,block_meaning(body,p.scope),x,code,c,d,n,k,u,to);
        (n==0,e)
    }
}

// The recursive suffix depends only on the body entry and its footer, not
// on the header expressions that ran before FORPREP.
#[verifier::spinoff_prover]
proof fn counted_passes(a:Gen,p:Gen,q:Gen,v:Gen,body:Block,x:Ctx,code:Seq<u32>,c:Snapshot,n:u64,k:i64,o:Outcome,out:Store,to:int)
    requires counted_footer(a,p,q,v,code), halts(p,q,x,code,c,to), runs(p,q,block_meaning(body,p.scope)),
        super::super::super::capture::cells_owned(c.1,counted_owners(a.top,v.code.len()==q.code.len()+2)),
        iterate(body,p.scope,x,a.top,n,k,store(p,x,c))==Some((o,out)),
    ensures exists |z:Snapshot| #[trigger] arrived(a,v,x,code,c,z,o,clip(out,a.top),to)
            && (o is Goto ==> loop_goto_entry(p,q,body,x,code,c,z,o,out,to)),
    decreases n,
{
    hide(counted_footer);
    hide(iterate);
    hide(arrived);
    let t=clip(out,a.top);
    let (done,e)=counted_once(a,p,q,v,body,x,code,c,n,k,o,out,to);
    if !done {
        counted_passes(a,p,q,v,body,x,code,e,(n-1) as u64,k,o,out,to);
        let z=choose |z:Snapshot| #[trigger] arrived(a,v,x,code,e,z,o,t,to)
            && (o is Goto ==> loop_goto_entry(p,q,body,x,code,e,z,o,out,to));
        if o is Goto { prepend_loop_goto(p,q,body,x,code,c,e,z,o,out,to); }
        prepend_arrival(a,v,x,code,c,e,z,o,t,to);
    }
}

// The three values in their registers, after any replies in the expressions.
#[verifier::spinoff_prover]
proof fn counted_values(a: Gen, v1: Gen, v2: Gen, v3: Gen, w: Gen, first: Expr, last: Expr, step: Expr,
                        x: Ctx, code: Seq<u32>, c: Snapshot, to: int) -> (d: Snapshot)
    requires
        sane(a), grows(a, v1), grows(v1, v2), grows(v2, v3),
        emits(a, v1, first, a.top, a.top, false), emits(v1, v2, last, a.top + 1, a.top + 1, false),
        emits(v2, v3, step, a.top + 2, a.top + 2, false), widened(a, outside(a, w)),
        halts(a, outside(a, w), x, code, c, to), v3.code.len() <= w.code.len(), w.exits.len() >= a.exits.len(),
        forall |k: int| 0 <= k < v3.code.len() ==> #[trigger] w.code[k] == v3.code[k],
        forall |j: int| a.exits.len() <= j < w.exits.len() ==> v3.code.len() <= #[trigger] w.exits[j],
        prefix(v3.constants, w.constants), prefix(v3.captured, w.captured), prefix(v3.children,w.children),
        v3.stack <= w.stack, v3.outer == w.outer,
        bounds(first, last, step, a.scope, x, store(a, x, c)).is_some(),
    ensures
        reaches(x.l, code, c, d), d.3 == v3.code.len(), d.0.len() == c.0.len(),
        bounds(first, last, step, a.scope, x, store(a, x, c))
            == Some((d.0[a.top], d.0[a.top + 1], d.0[a.top + 2], store(a, x, d))),
        super::super::super::capture::open_below(d.1,a.top),
{
    reveal(bounds);
    let v = outside(a, w);
    let av = aim(a, v, code);
    served(x, av, av);
    assert(serves(x, av));
    let s = store(a, x, c);
    assert forall |k: int| a.code.len() <= k < v3.code.len() implies #[trigger] code[k] == v3.code[k] by {
        assert(!stopped(a, v, k)) by {
            assert forall |j: int| a.exits.len() <= j < v.exits.len() implies #[trigger] v.exits[j] != k by {
                assert(v3.code.len() <= w.exits[j]);
            }
        }
        assert(code[k] == av.code[k]);
        assert(w.code[k] == v3.code[k]);
    }
    grown(a, v1, v2);
    grown(a, v2, v3);
    served(x,v3,av);
    assert(starts(a.code.len() as int, v3, x, code, c));
    earlier(a.code.len() as int, v2, v3, x, code, c);
    earlier(a.code.len() as int, v1, v2, x, code, c);
    assert(store(v1, x, c) == s);
    let t = eval(first, a.scope, x, s).unwrap().1;
    let u = eval(last, a.scope, x, t).unwrap().1;
    let d1 = run(a.code.len() as int, v1, meaning(first, a.scope), a.top, a.top, false, x, code, c);
    resume(a.code.len() as int, v1, v2, x, code, c, eval(first, a.scope, x, s).unwrap(), d1, a.top, a.top);
    assert(store(v2, x, d1) == t);
    let d2 = run(v1.code.len() as int, v2, meaning(last, a.scope), a.top + 1, a.top + 1, false, x, code, d1);
    resume(v1.code.len() as int, v2, v3, x, code, d1, eval(last, a.scope, x, t).unwrap(), d2, a.top + 1, a.top + 1);
    assert(store(v3, x, d2) == u);
    let d3 = run(v2.code.len() as int, v3, meaning(step, a.scope), a.top + 2, a.top + 2, false, x, code, d2);
    join(x.l, code, c, d1, d2);
    join(x.l, code, c, d2, d3);
    assert(d3.0[a.top] == d2.0[a.top]);
    assert(d3.0[a.top] == d1.0[a.top]);
    assert(d3.0[a.top + 1] == d2.0[a.top + 1]);
    assert(store(a, x, d3) == eval(step, a.scope, x, u).unwrap().1);
    d3
}

proof fn counted_prep(l: Layout, code: Seq<u32>, d: Snapshot, base: int, back: int) -> (e: Snapshot)
    requires 0 <= d.3 < code.len(), 0 <= base && base + 3 <= l.regs.len() <= d.0.len(),
        tag(code[d.3]) == 74, a_of(code[d.3]) == base, d.3 + 1 + bx_of(code[d.3]) == back,
        back + 1 < code.len(), d.0[base] is Int && d.0[base+1] is Int && d.0[base+2] is Int,
        d.0[base+2]->Int_0 != 0,
    ensures reaches(l, code, d, e), ({
        let size = l.regs.len() as int;
        let got = countdown(d.0[base]->Int_0, d.0[base+1]->Int_0, d.0[base+2]->Int_0);
        &&& e.3 == if got is None { back + 1 } else { d.3 + 1 }
        &&& e.0.len() == d.0.len() && e.1 == d.1 && e.2 == d.2
        &&& e.0.skip(size) == d.0.skip(size)
        &&& e.0.take(base) == d.0.take(base)
        &&& got is Some ==> e.0.take(base + 3) == d.0.take(base)
            .push(Value::Int(got.unwrap() as i64)).push(d.0[base+2]).push(d.0[base])
    }),
{
    let n = l.regs.len() as int;
    let regs = d.0.take(n);
    let got = countdown(d.0[base]->Int_0, d.0[base+1]->Int_0, d.0[base+2]->Int_0);
    assert(prepared(regs, base) == got);
    let ready = prepare_regs(regs, base);
    let at = if got is None { back + 1 } else { d.3 + 1 };
    scalar_step(l, code, d, ready, at);
    let e = (ready + d.0.skip(n), d.1, d.2, at);
    assert(e.0.skip(n) =~= d.0.skip(n));
    assert(e.0.take(base) =~= d.0.take(base));
    if let Some(count) = got {
        assert(e.0.take(base + 3) =~= d.0.take(base).push(Value::Int(count as i64)).push(d.0[base+2]).push(d.0[base]));
    }
    e
}

#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
proof fn counted_entry(a: Gen, v1: Gen, v2: Gen, v3: Gen, p: Gen, q: Gen, w: Gen, name: String,
                      first: Expr, last: Expr, step: Expr, body: Block, x: Ctx, code: Seq<u32>, c: Snapshot, to: int)
    requires
        sane(a), counted_parts(a, v1, v2, v3, p, q, w, first, last, step, body),
        p.scope == counting(a.scope, name, a.top), sane(w), widened(a, outside(a, w)),
        forall |j: int| a.exits.len() <= j < w.exits.len() ==> v3.code.len() <= #[trigger] w.exits[j],
        halts(a, outside(a, w), x, code, c, to), counted_run(name, first, last, step, counted_body(body), a.scope, x, store(a, x, c)).is_some(),
    ensures ({
        let (o, t) = counted_run(name, first, last, step, counted_body(body), a.scope, x, store(a, x, c)).unwrap();
        ran(a, outside(a, w), x, code, c, to, o, t)
    }),
{
    let v = outside(a, w);
    let act = counted(name, first, last, step, body, a.scope);
    let s = store(a, x, c);
    counted_meaning(name, first, last, step, body, a.scope, x, s);
    let input = counted_inputs(name, first, last, step, counted_body(body), a.scope, x, s);
    let (o, out) = act(x, s).unwrap();
    let av = aim(a, v, code);
    served(x, av, av);
    assert(serves(x, av));
    let d = counted_values(a, v1, v2, v3, w, first, last, step, x, code, c, to);
    let i = d.0[a.top];
    let l = d.0[a.top + 1];
    let k = d.0[a.top + 2];
    let bounds_store = store(a, x, d);
    assert(input == (i, l, k, bounds_store));
    assert(s.locals.len() == a.top);
    let pc = v3.code.len() as int;
    let back = w.code.len() - 1;
    assert(!stopped(a, v, pc)) by {
        assert forall |j: int| a.exits.len() <= j < v.exits.len() implies #[trigger] v.exits[j] != pc by {
            assert(q.exits[j] == v.exits[j]);
            assert(p.code.len() <= q.exits[j]);
        }
    }
    assert(code[pc] == av.code[pc]);
    assert(p.top <= x.l.regs.len());
    let got = countdown(i->Int_0, l->Int_0, k->Int_0);
    let e = counted_prep(x.l, code, d, a.top, back);
    join(x.l, code, c, d, e);
    match got {
        None => {
            assert(o is Normal && out == bounds_store);
            assert(store(v, x, e) == bounds_store);
            assert(arrived(a, v, x, code, c, e, o, out, to));
        },
        Some(n) => {
            let t = Store { locals: bounds_store.locals.push(Value::Int(n as i64)).push(k).push(i), ..bounds_store };
            assert(store(p, x, e).locals =~= t.locals);
            assert(store(p, x, e) == t);
            assert(e.0[a.top] == t.locals[a.top] && t.locals[a.top] == Value::Int(n as i64));
            assert(e.0[a.top+1] == t.locals[a.top+1] && t.locals[a.top+1] == k);
            assert(e.0[a.top+2] == t.locals[a.top+2] && t.locals[a.top+2] == i);
            assert(counted_body(body)(p.scope, x, a.top, n, k->Int_0, t)
                == iterate(body, p.scope, x, a.top, n, k->Int_0, t)) by { reveal(counted_body); }
            let (ol, u) = iterate(body, p.scope, x, a.top, n, k->Int_0, t).unwrap();
            assert(o == ol && out == clip(u, a.top));
            super::super::super::capture::owners_at_entry(e.1,counted_owners(a.top,w.code.len()==q.code.len()+2),a.top);
            counted_body_frame(a,v1,v2,v3,p,q,w,first,last,step,body,x,code,c,e,to);
            assert(counted_footer(a,p,q,v,code));
            counted_passes(a,p,q,v,body,x,code,e,n,k->Int_0,ol,u,to);
            let z = choose |z: Snapshot| #[trigger] arrived(a, v, x, code, e, z, ol, clip(u, a.top), to);
            prepend_arrival(a, v, x, code, c, e, z, o, out, to);
            assert(arrived(a, v, x, code, c, z, o, out, to));
        },
    }
}

proof fn counted_runs(a: Gen, v1: Gen, v2: Gen, v3: Gen, p: Gen, q: Gen, w: Gen, name: String,
                      first: Expr, last: Expr, step: Expr, body: Block)
    requires
        sane(a), counted_parts(a, v1, v2, v3, p, q, w, first, last, step, body),
        p.scope == counting(a.scope, name, a.top), sane(w), widened(a, outside(a, w)),
        forall |j: int| a.exits.len() <= j < w.exits.len() ==> v3.code.len() <= #[trigger] w.exits[j],
    ensures runs(a, outside(a, w), counted(name, first, last, step, body, a.scope)),
{
    let v = outside(a, w);
    let act = counted(name, first, last, step, body, a.scope);
    assert forall |x: Ctx, code: Seq<u32>, c: Snapshot, to: int|
        #[trigger] halts(a, v, x, code, c, to)
            && act(x, store(a, x, c)).is_some() implies
        ran(a, v, x, code, c, to, act(x, store(a, x, c)).unwrap().0, act(x, store(a, x, c)).unwrap().1) by {
        counted_meaning(name, first, last, step, body, a.scope, x, store(a, x, c));
        counted_entry(a, v1, v2, v3, p, q, w, name, first, last, step, body, x, code, c, to);
    }
}

// The finished loop, its breaks patched and closed or not.
proof fn counted_left(a: Gen, w: Gen, f: Gen, b: Gen, name: String, first: Expr, last: Expr, step: Expr, body: Block)
    requires
        sane(a), widened(a, w), runs(a, w, counted(name, first, last, step, body, a.scope)),
        sane(f), f == (Gen { code: f.code, exits: a.exits, ..w }), f.code.len() == w.code.len(),
        forall |k: int| 0 <= k < w.code.len() && !stopped(a, w, k) ==> #[trigger] f.code[k] == w.code[k],
        forall |j: int| a.exits.len() <= j < w.exits.len() ==>
            jumps_to(f.code, #[trigger] w.exits[j] as int, w.code.len() as int),
        b == f || emitted(f, b, 54, a.top, 0, 0, false),
        b == f ==> w.exits == a.exits, closure_extension(a,b),
    ensures control_grows(a, b), runs(a, b, left(counted(name, first, last, step, body, a.scope))),
{
    let act = counted(name, first, last, step, body, a.scope);
    assert forall |x: Ctx, s: Store| (#[trigger] act(x, s)).is_some() implies
        act(x, s).unwrap().1.locals.len() <= s.locals.len() by {
        counted_meaning(name, first, last, step, body, a.scope, x, s);
        counted_inputs(name, first, last, step, counted_body(body), a.scope, x, s);
        reveal(bounds);
        let t = eval(first, a.scope, x, s).unwrap().1;
        let u = eval(last, a.scope, x, t).unwrap().1;
        eval_locals(first, a.scope, x, s);
        eval_locals(last, a.scope, x, t);
        eval_locals(step, a.scope, x, u);
    }
    pending_from_runs(a,w,act);
    exited(a, w, f, b, act);
}

proof fn counted_step(a: Gen, b: Gen, st: Stmt, name: String, first: Expr, last: Expr, step: Box<Expr>, body: Block)
    requires
        sane(a), st == Stmt::For(name, first, last, step, body), widened(a, b),
        runs(a, b, left(counted(name, first, last, *step, body, a.scope))),
    ensures steps(a, b, one(st, a.scope)),
{
    let whole = left(counted(name, first, last, *step, body, a.scope));
    assert forall |x: Ctx, s: Store| stmt_step(st, a.scope, x, s).is_some() implies
        #[trigger] stmt_step(st, a.scope, x, s) == kept(a.scope, whole(x, s)) by {}
    same_scope(a, b, st, whole);
}
}

#[path = "../../src/kernels/statement.rs"]
mod kernels;
pub(crate) use kernels::{adjust, call, concat, multiple, parameter_slots, scope, statements, store as emit_store, store_field};

verus! {
pub(crate) proof fn constructor_places(t:usize,k:usize)
    ensures field_of(Op::Settable,t,k)==Some(Place::Index(t,k)),
        field_of(Op::Seti,t,k)==Some(Place::Integer(t,k)),
        field_of(Op::Setfield,t,k)==Some(Place::Field(t,k)),
{
}
}
