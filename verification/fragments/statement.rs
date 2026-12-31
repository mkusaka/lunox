//! Statements over the expression semantics: conditions, stores, value
//! lists, assignments with their conflicts and local declarations.
use super::*;
use crate::places::{adjusted_arity, key, overwritten, rewrite_conflict, rewritten, table};

verus! {
pub(crate) type Act = spec_fn(Ctx, Store) -> Option<Store>;

// Distinct captures of one function name distinct cells. Only
// debug.upvaluejoin breaks this.
pub(crate) closed spec fn begins(start: int, g: Gen, x: Ctx, code: Seq<u32>, c: Snapshot) -> bool {
    starts(start, g, x, code, c)
        && forall |i: int, j: int| 0 <= i < j < x.l.up.len() ==> #[trigger] x.l.up@[i] != #[trigger] x.l.up@[j]
}

pub(crate) closed spec fn ended(g: Gen, x: Ctx, code: Seq<u32>, c: Snapshot, d: Snapshot, t: Store) -> bool {
    reaches(x.l, code, c, d) && d.3 == g.code.len() && d.0.len() == c.0.len() && store(g, x, d) == t
}

// The simulation theorem for a statement. Scratch registers above the
// locals are free afterwards.
pub(crate) closed spec fn performs(a: Gen, b: Gen, act: Act) -> bool {
    forall |x: Ctx, code: Seq<u32>, c: Snapshot| #[trigger] begins(a.code.len() as int, b, x, code, c) ==>
        match act(x, store(a, x, c)) {
            None => true,
            Some(t) => exists |d: Snapshot| #[trigger] ended(b, x, code, c, d, t),
        }
}

proof fn onward(start: int, a: Gen, b: Gen, x: Ctx, code: Seq<u32>, c: Snapshot, d: Snapshot, lo: int)
    requires
        0 <= start <= a.code.len(), later(start, a, b), starts(start, b, x, code, c),
        moved(x, code, c, d, a.code.len() as int, lo), a.top <= lo,
    ensures starts(a.code.len() as int, b, x, code, d), store(b, x, d) == store(b, x, c), store(a, x, c) == store(b, x, c),
{
    assert(d.0.take(b.top) =~= c.0.take(b.top));
    assert(d.0.skip(x.l.regs.len() as int) =~= c.0.skip(x.l.regs.len() as int));
}

proof fn moved_twice(x: Ctx, code: Seq<u32>, c: Snapshot, d: Snapshot, e: Snapshot, pc: int, end: int, lo: int, high: int)
    requires moved(x, code, c, d, pc, lo), moved(x, code, d, e, end, high), lo <= high,
    ensures moved(x, code, c, e, end, lo),
{
    join(x.l, code, c, d, e);
    assert forall |i: int| 0 <= i < c.0.len() && (i < lo || x.l.regs.len() <= i) implies #[trigger] e.0[i] == c.0[i] by {
        assert(d.0[i] == c.0[i]);
    }
}

// A value that landed at or above lo is an ordinary move.
proof fn landed_moved(g: Gen, x: Ctx, code: Seq<u32>, c: Snapshot, out: (Value, Store), d: Snapshot, r: int, lo: int)
    requires lands(g, x, code, c, out, d, r, lo, false), out.1 == store(g, x, c),
    ensures moved(x, code, c, d, g.code.len() as int, lo), d.0[r] == out.0, 0 <= r < x.l.regs.len(),
{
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
            Some(out) => out.1 == store(b, x, c) && exists |d: Snapshot| #[trigger] forked(b, x, code, c, out.0, d, a.top),
        }
}

proof fn compared_choice(a: Gen, t: Gen, b: Gen, e: Expr)
    requires
        grows(a, t), t.code.len() > a.code.len(), tests(a.code.len() as int, t, meaning(e, a.scope), a.top, false),
        pushed(t, b, b.code.last()), tag(b.code.last()) == 56,
    ensures grows(a, b), chooses(a, b, meaning(e, a.scope)),
{
    grown(a, t, b);
    let o = open(b);
    assert(o.code =~= t.code);
    let start = a.code.len() as int;
    let m = meaning(e, a.scope);
    assert forall |x: Ctx, code: Seq<u32>, c: Snapshot| #[trigger] starts(start, open(b), x, code, c) && jumps(b, code)
        && m(x, store(b, x, c)).is_some() implies m(x, store(b, x, c)).unwrap().1 == store(b, x, c)
        && exists |d: Snapshot| #[trigger] forked(b, x, code, c, m(x, store(b, x, c)).unwrap().0, d, a.top) by {
        let s = store(b, x, c);
        earlier(start, t, o, x, code, c);
        pure(e, a.scope, x, s);
        let out = m(x, s).unwrap();
        let d = choose |d: Snapshot| #[trigger] decides(t, x, code, c, out, d, a.top, false);
        assert(code[d.3] == o.code[d.3]);
        let n = x.l.regs.len() as int;
        let regs = d.0.take(n);
        let pc = if follows(code[d.3], regs, x.l.constants@) { d.3 + 2 + delta(code[d.3 + 1]) } else { d.3 + 2 };
        scalar_step(x.l, code, d, regs, pc);
        assert(regs + d.0.skip(n) =~= d.0);
        let f: Snapshot = (d.0, d.1, d.2, pc);
        join(x.l, code, c, d, f);
        assert(forked(b, x, code, c, out.0, f, a.top));
    }
}

proof fn tested_choice(a: Gen, begin: Gen, read: Gen, t: Gen, b: Gen, e: Expr, r: int, next: int)
    requires
        grows(a, begin), a.code == begin.code, grows(begin, read), placed(begin, read, e, r, a.top, next),
        emitted(read, t, 66, r, 0, 0, false), pushed(t, b, b.code.last()), tag(b.code.last()) == 56,
    ensures grows(a, b), chooses(a, b, meaning(e, a.scope)),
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
        && m(x, store(b, x, c)).is_some() implies m(x, store(b, x, c)).unwrap().1 == store(b, x, c)
        && exists |d: Snapshot| #[trigger] forked(b, x, code, c, m(x, store(b, x, c)).unwrap().0, d, a.top) by {
        let s = store(b, x, c);
        earlier(start, read, o, x, code, c);
        pure(e, a.scope, x, s);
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
        Ref::Field(at) => Store { log: s.log.push(Entry { at, value: v }), ..s },
    }
}

pub(crate) closed spec fn written(x: Ctx, d: Snapshot, r: Ref, v: Value, pc: int) -> Snapshot {
    match r {
        Ref::Slot(i) => (d.0.update(i, v), d.1, d.2, pc),
        Ref::Outside(i) => (d.0.update(x.l.regs.len() + i, v), d.1, d.2, pc),
        Ref::Field(at) => (d.0, d.1.push(Entry { at, value: v }), d.2, pc),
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

pub(crate) closed spec fn field_of(op: Op, t: usize, k: usize) -> Option<Place> {
    match op {
        Op::Settabup => Some(Place::Upfield(t, k)),
        Op::Settable => Some(Place::Index(t, k)),
        Op::Seti => Some(Place::Integer(t, k)),
        Op::Setfield => Some(Place::Field(t, k)),
        _ => None,
    }
}

proof fn store_step(g: Gen, x: Ctx, code: Seq<u32>, d: Snapshot, p: Place, r: Ref, value: int, k: bool)
    requires
        serves(x, g), 0 <= d.3 < code.len(), x.l.regs.len() <= d.0.len(), denotes(x, d.0, p, r), store_word(code[d.3], p, value, k),
        forall |i: int| 0 <= i < x.l.up.len() ==> x.l.regs.len() <= #[trigger] x.l.up@[i] < d.0.len(),
        match p { Place::Local(reg) => reg < x.l.regs.len(), _ => true },
        if k { 0 <= value < x.l.constants.len() } else { 0 <= value < x.l.regs.len() },
    ensures reaches(x.l, code, d, written(x, d, r, if k { x.l.constants@[value] } else { d.0[value] }, d.3 + 1)),
{
    let w = code[d.3];
    let v = if k { x.l.constants@[value] } else { d.0[value] };
    if let Place::Local(reg) = p {
        write_value(x, code, d, reg as int, v, d.3 + 1);
    } else {
        assert(((w >> 7) & 255u32) as usize == a_of(w) && ((w >> 16) & 255u32) as usize == b_of(w)
            && ((w >> 24) & 255u32) as usize == c_of(w));
        assert(!super::super::super::numeric::supported(w)) by { reveal(super::super::super::numeric::supported); }
        if !k { assert(x.l.regs@[value] == value); }
        match p {
            Place::Index(t, i) => { assert(x.l.regs@[t as int] == t && x.l.regs@[i as int] == i); },
            Place::Integer(t, _) | Place::Field(t, _) => { assert(x.l.regs@[t as int] == t); },
            _ => {},
        }
        once(x.l, code, d);
        let act = bind::decode_spec(w);
        assert(bind::valid(&x.l, d.0, act));
        assert(transition(&x.l, d.0, d.1, d.2, d.3, code) == written(x, d, r, v, d.3 + 1));
    }
}

pub(crate) closed spec fn field_done(x: Ctx, code: Seq<u32>, c: Snapshot, d: Snapshot, r: Ref, v: Value, pc: int, lo: int) -> bool {
    &&& reaches(x.l, code, c, d) && d.3 == pc && frame(x, c.0, d.0, lo, 0, false) && d.2 == c.2
    &&& r is Field && d.1 == c.1.push(Entry { at: r->Field_0, value: v })
}

// Evaluate the value above the place's registers, then store it.
pub(crate) closed spec fn field_stored(a: Gen, b: Gen, p: Place, e: Expr) -> bool {
    forall |x: Ctx, code: Seq<u32>, c: Snapshot, r: Ref| #[trigger] starts(a.code.len() as int, b, x, code, c)
        && #[trigger] denotes(x, c.0, p, r) && eval(e, a.scope, x, store(b, x, c)).is_some() ==>
        exists |d: Snapshot| #[trigger] field_done(x, code, c, d, r, eval(e, a.scope, x, store(b, x, c)).unwrap().0,
            b.code.len() as int, a.top)
}

proof fn constant_field(a: Gen, mid: Gen, b: Gen, op: Op, t: usize, i: usize, e: Expr, k: Constant, at: int)
    requires
        sane(a), extended(a, mid), stands_constant(e, k), 0 <= at < mid.constants.len(), same_constant(mid.constants[at], k),
        emitted(mid, b, op.number(), t as int, i as int, at, true),
    ensures grows(a, b), forall |p: Place| #[trigger] field_of(op, t, i) == Some(p) ==> field_stored(a, b, p, e),
{
    grown(a, mid, b);
    if let Some(p) = field_of(op, t, i) {
        assert forall |x: Ctx, code: Seq<u32>, c: Snapshot, r: Ref| #[trigger] starts(a.code.len() as int, b, x, code, c)
            && #[trigger] denotes(x, c.0, p, r) && eval(e, a.scope, x, store(b, x, c)).is_some() implies
            exists |d: Snapshot| #[trigger] field_done(x, code, c, d, r, eval(e, a.scope, x, store(b, x, c)).unwrap().0,
                b.code.len() as int, a.top) by {
            assert(code[c.3] == b.code[c.3]);
            assert(b.constants[at] == mid.constants[at]);
            assert(x.l.constants@[at] == constant_value(b.constants[at], x.l));
            store_step(b, x, code, c, p, r, at, true);
            let d = written(x, c, r, x.l.constants@[at], c.3 + 1);
            assert(field_done(x, code, c, d, r, eval(e, a.scope, x, store(b, x, c)).unwrap().0, b.code.len() as int, a.top));
        }
    }
}

proof fn register_field(a: Gen, begin: Gen, read: Gen, b: Gen, op: Op, t: usize, i: usize, e: Expr, reg: int, lo: int, next: int)
    requires
        grows(a, begin), a.code == begin.code, grows(begin, read), placed(begin, read, e, reg, lo, next), a.top <= lo,
        emitted(read, b, op.number(), t as int, i as int, reg, false),
    ensures
        grows(a, b),
        forall |p: Place| #[trigger] field_of(op, t, i) == Some(p) && settled(p, lo) ==> field_stored(a, b, p, e),
{
    grown(a, begin, read);
    grown(a, read, b);
    let start = a.code.len() as int;
    let low = if next == lo { 255 } else { lo };
    if let Some(p) = field_of(op, t, i) {
        if settled(p, lo) {
            assert forall |x: Ctx, code: Seq<u32>, c: Snapshot, r: Ref| #[trigger] starts(start, b, x, code, c)
                && #[trigger] denotes(x, c.0, p, r) && eval(e, a.scope, x, store(b, x, c)).is_some() implies
                exists |d: Snapshot| #[trigger] field_done(x, code, c, d, r, eval(e, a.scope, x, store(b, x, c)).unwrap().0,
                    b.code.len() as int, a.top) by {
                let s = store(b, x, c);
                earlier(start, read, b, x, code, c);
                pure(e, a.scope, x, s);
                let d = run(start, read, meaning(e, a.scope), reg, low, false, x, code, c);
                let out = eval(e, a.scope, x, s).unwrap();
                assert(code[d.3] == b.code[d.3]);
                kept_place(x, c.0, d.0, p, r, low);
                store_step(b, x, code, d, p, r, reg, false);
                let f = written(x, d, r, out.0, d.3 + 1);
                join(x.l, code, c, d, f);
                assert(field_done(x, code, c, f, r, out.0, b.code.len() as int, a.top));
            }
        }
    }
}

// Places

// Later temporaries do not disturb a place whose registers are below them.
proof fn kept_place(x: Ctx, a: Seq<Value>, b: Seq<Value>, p: Place, r: Ref, lo: int)
    requires
        frame(x, a, b, lo, 0, false), denotes(x, a, p, r), settled(p, lo), x.l.regs.len() <= a.len(),
        forall |i: int| 0 <= i < x.l.up.len() ==> x.l.regs.len() <= #[trigger] x.l.up@[i] < a.len(),
    ensures denotes(x, b, p, r),
{
    match p {
        Place::Index(t, k) => { assert(b[t as int] == a[t as int] && b[k as int] == a[k as int]); },
        Place::Integer(t, _) | Place::Field(t, _) => { assert(b[t as int] == a[t as int]); },
        Place::Upfield(id, _) => { assert(b[x.l.up@[id as int] as int] == a[x.l.up@[id as int] as int]); },
        _ => {},
    }
}

pub(crate) closed spec fn conflicts(earlier: Place, target: Place) -> bool {
    overwritten(table(earlier), target) || overwritten(key(earlier), target)
}

// No store to a later target changes what an earlier one denotes.
pub(crate) closed spec fn apart(places: Seq<Place>, top: int) -> bool {
    &&& forall |j: int| 0 <= j < places.len() ==> homed(#[trigger] places[j], top)
    &&& forall |j: int, i: int| 0 <= j < i < places.len() ==> !#[trigger] conflicts(places[j], places[i])
}

pub(crate) closed spec fn places_of(es: Seq<Expr>, g: Scope, x: Ctx, s: Store) -> Option<(Seq<Ref>, Store)>
    decreases es.len(),
{
    if es.len() == 0 { Some((Seq::empty(), s)) } else {
        match places_of(es.drop_last(), g, x, s) {
            Some((refs, t)) => match place_of(es.last(), g, x, t) { Some((r, u)) => Some((refs.push(r), u)), None => None },
            None => None,
        }
    }
}

pub(crate) closed spec fn pointed(x: Ctx, cells: Seq<Value>, places: Seq<Place>, refs: Seq<Ref>) -> bool {
    refs.len() == places.len() && forall |j: int| 0 <= j < places.len() ==> denotes(x, cells, #[trigger] places[j], refs[j])
}

pub(crate) closed spec fn sighted(x: Ctx, code: Seq<u32>, c: Snapshot, d: Snapshot, places: Seq<Place>, refs: Seq<Ref>, pc: int,
                                  lo: int) -> bool {
    moved(x, code, c, d, pc, lo) && pointed(x, d.0, places, refs)
}

pub(crate) closed spec fn located(a: Gen, b: Gen, targets: Seq<Expr>, places: Seq<Place>, next: int) -> bool {
    &&& apart(places, a.top) && places.len() == targets.len()
    &&& forall |j: int| 0 <= j < places.len() ==> settled(#[trigger] places[j], next)
    &&& forall |x: Ctx, code: Seq<u32>, c: Snapshot| #[trigger] begins(a.code.len() as int, b, x, code, c) ==>
        match places_of(targets, a.scope, x, store(b, x, c)) {
            None => true,
            Some(out) => out.1 == store(b, x, c)
                && exists |d: Snapshot| #[trigger] sighted(x, code, c, d, places, out.0, b.code.len() as int, a.top),
        }
}

proof fn no_targets(a: Gen, b: Gen, targets: Seq<Expr>)
    requires grows(a, b), a.code == b.code,
    ensures located(a, b, targets.take(0), Seq::empty(), a.top),
{
    assert forall |x: Ctx, code: Seq<u32>, c: Snapshot| #[trigger] begins(a.code.len() as int, b, x, code, c) implies
        places_of(targets.take(0), a.scope, x, store(b, x, c)).is_some()
        && places_of(targets.take(0), a.scope, x, store(b, x, c)).unwrap().1 == store(b, x, c)
        && exists |d: Snapshot| #[trigger] sighted(x, code, c, d, Seq::empty(),
            places_of(targets.take(0), a.scope, x, store(b, x, c)).unwrap().0, b.code.len() as int, a.top) by {
        assert(places_of(targets.take(0), a.scope, x, store(b, x, c)).unwrap().0 == Seq::<Ref>::empty());
        assert(places_of(targets.take(0), a.scope, x, store(b, x, c)) == Some((Seq::<Ref>::empty(), store(b, x, c))));
        stayed(x, code, c, a.top);
        assert(sighted(x, code, c, c, Seq::empty(), places_of(targets.take(0), a.scope, x, store(b, x, c)).unwrap().0,
            b.code.len() as int, a.top));
    }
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

// Saving a target in temp keeps every earlier place pointing where it did.
proof fn resaved(mid: Gen, b: Gen, x: Ctx, code: Seq<u32>, e: Snapshot, old_places: Seq<Place>, places: Seq<Place>, refs: Seq<Ref>,
                 p: Place, low: int, temp: usize) -> (f: Snapshot)
    requires
        protected(mid, b, old_places, places, p, temp, (temp + 1) as usize), temp < 255, low <= temp, mid.top <= temp,
        starts(mid.code.len() as int, b, x, code, e), pointed(x, e.0, old_places, refs), homed(p, mid.top),
        forall |j: int| 0 <= j < old_places.len() ==> settled(#[trigger] old_places[j], low),
    ensures moved(x, code, e, f, b.code.len() as int, temp as int), pointed(x, f.0, places, refs),
{
    assert(code[e.3] == b.code[e.3]);
    let v = match p {
        Place::Local(q) => e.0[q as int],
        Place::Upvalue(id) => e.0[x.l.up@[id as int] as int],
        _ => Value::Nil,
    };
    match p {
        Place::Local(q) => { write_value(x, code, e, temp as int, v, e.3 + 1); },
        Place::Upvalue(id) => {
            if exists |j: int| 0 <= j < old_places.len() && conflicts(#[trigger] old_places[j], p) {
                let j = choose |j: int| 0 <= j < old_places.len() && conflicts(#[trigger] old_places[j], p);
                assert(denotes(x, e.0, old_places[j], refs[j]));
            }
            upvalue_step(b, x, code, e, temp as int, id as int);
        },
        _ => {},
    }
    let f: Snapshot = (e.0.update(temp as int, v), e.1, e.2, b.code.len() as int);
    assert forall |j: int| 0 <= j < places.len() implies denotes(x, f.0, #[trigger] places[j], refs[j]) by {
        assert(rewritten(old_places[j], places[j], p, temp));
        assert(denotes(x, e.0, old_places[j], refs[j]) && settled(old_places[j], low));
    }
    f
}

proof fn next_found(a: Gen, before: Gen, mid: Gen, b: Gen, targets: Seq<Expr>, i: int, old_places: Seq<Place>, places: Seq<Place>,
                     p: Place, low: int, temp: usize, next: usize)
    requires
        0 <= i < targets.len(), grows(a, before), grows(before, mid), located(a, before, targets.take(i), old_places, low),
        locates(before.code.len() as int, mid, target(targets[i], a.scope), p, low), settled(p, temp as int), homed(p, a.top),
        a.top <= low <= temp <= next, protected(mid, b, old_places, places, p, temp, next),
    ensures
        ({
            let list = targets.take(i + 1);
            forall |x: Ctx, code: Seq<u32>, c: Snapshot| #[trigger] begins(a.code.len() as int, b, x, code, c)
                && places_of(list, a.scope, x, store(b, x, c)).is_some() ==>
                places_of(list, a.scope, x, store(b, x, c)).unwrap().1 == store(b, x, c)
                && exists |d: Snapshot| #[trigger] sighted(x, code, c, d, places.push(p),
                    places_of(list, a.scope, x, store(b, x, c)).unwrap().0, b.code.len() as int, a.top)
        }),
{
    grown(a, before, mid);
    grown(a, mid, b);
    grown(before, mid, b);
    let all = places.push(p);
    let list = targets.take(i + 1);
    assert(list.drop_last() =~= targets.take(i));
    let start = a.code.len() as int;
    assert forall |x: Ctx, code: Seq<u32>, c: Snapshot| #[trigger] begins(start, b, x, code, c)
        && places_of(list, a.scope, x, store(b, x, c)).is_some() implies
        places_of(list, a.scope, x, store(b, x, c)).unwrap().1 == store(b, x, c)
        && exists |d: Snapshot| #[trigger] sighted(x, code, c, d, all, places_of(list, a.scope, x, store(b, x, c)).unwrap().0,
            b.code.len() as int, a.top) by {
        let s = store(b, x, c);
        earlier(start, before, b, x, code, c);
        assert(begins(start, before, x, code, c));
        let (refs, t) = places_of(targets.take(i), a.scope, x, s).unwrap();
        let d = choose |d: Snapshot| #[trigger] sighted(x, code, c, d, old_places, refs, before.code.len() as int, a.top);
        onward(start, before, b, x, code, c, d, a.top);
        earlier(before.code.len() as int, mid, b, x, code, d);
        let r = place_of(targets[i], a.scope, x, s).unwrap().0;
        assert(target(targets[i], a.scope)(x, store(mid, x, d)) == place_of(targets[i], a.scope, x, s));
        let e = choose |e: Snapshot| #[trigger] moved(x, code, d, e, mid.code.len() as int, low) && denotes(x, e.0, p, r);
        moved_twice(x, code, c, d, e, before.code.len() as int, mid.code.len() as int, a.top, low);
        let all_refs = refs.push(r);
        assert(places_of(list, a.scope, x, s) == Some((all_refs, s)));
        assert(places_of(list, a.scope, x, store(b, x, c)).unwrap().0 == all_refs);
        assert forall |j: int| 0 <= j < i implies denotes(x, e.0, #[trigger] old_places[j], refs[j]) by {
            kept_place(x, d.0, e.0, old_places[j], refs[j], low);
        }
        if next == temp {
            assert(sighted(x, code, c, e, all, all_refs, b.code.len() as int, a.top));
        } else {
            onward(start, mid, b, x, code, c, e, a.top);
            let f = resaved(mid, b, x, code, e, old_places, places, refs, p, low, temp);
            moved_twice(x, code, c, e, f, mid.code.len() as int, b.code.len() as int, a.top, temp as int);
            kept_place(x, e.0, f.0, p, r, temp as int);
            assert forall |j: int| 0 <= j < all.len() implies denotes(x, f.0, #[trigger] all[j], all_refs[j]) by {
                if j < i { assert(denotes(x, f.0, places[j], refs[j])); }
            }
            assert(sighted(x, code, c, f, all, all_refs, b.code.len() as int, a.top));
        }
    }
}

proof fn next_target(a: Gen, before: Gen, mid: Gen, b: Gen, targets: Seq<Expr>, i: int, old_places: Seq<Place>, places: Seq<Place>,
                     p: Place, low: int, temp: usize, next: usize)
    requires
        0 <= i < targets.len(), grows(a, before), grows(before, mid), located(a, before, targets.take(i), old_places, low),
        locates(before.code.len() as int, mid, target(targets[i], a.scope), p, low), settled(p, temp as int), homed(p, a.top),
        a.top <= low <= temp <= next, protected(mid, b, old_places, places, p, temp, next),
    ensures grows(a, b), located(a, b, targets.take(i + 1), places.push(p), next as int),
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
    next_found(a, before, mid, b, targets, i, old_places, places, p, low, temp, next);
}

// Value lists

pub(crate) closed spec fn evals(es: Seq<Expr>, g: Scope, x: Ctx, s: Store) -> Option<(Seq<Value>, Store)>
    decreases es.len(),
{
    if es.len() == 0 { Some((Seq::empty(), s)) } else {
        match evals(es.drop_last(), g, x, s) {
            Some((vs, t)) => match eval(es.last(), g, x, t) { Some((v, u)) => Some((vs.push(v), u)), None => None },
            None => None,
        }
    }
}

proof fn evals_pure(es: Seq<Expr>, g: Scope, x: Ctx, s: Store)
    ensures evals(es, g, x, s).is_some() ==> evals(es, g, x, s).unwrap().1 == s && evals(es, g, x, s).unwrap().0.len() == es.len(),
    decreases es.len(),
{
    if es.len() > 0 {
        evals_pure(es.drop_last(), g, x, s);
        pure(es.last(), g, x, s);
    }
}

pub(crate) closed spec fn padded(vs: Seq<Value>, n: int) -> Seq<Value> {
    Seq::new(n as nat, |i: int| if i < vs.len() { vs[i] } else { Value::Nil })
}

pub(crate) closed spec fn holds(x: Ctx, code: Seq<u32>, c: Snapshot, d: Snapshot, vs: Seq<Value>, base: int, pc: int) -> bool {
    &&& moved(x, code, c, d, pc, base)
    &&& vs.len() > 0 ==> base + vs.len() <= x.l.regs.len()
    &&& forall |i: int| 0 <= i < vs.len() ==> d.0[base + i] == #[trigger] vs[i]
}

pub(crate) closed spec fn computed(a: Gen, b: Gen, es: Seq<Expr>, base: int) -> bool {
    forall |x: Ctx, code: Seq<u32>, c: Snapshot| #[trigger] starts(a.code.len() as int, b, x, code, c) ==>
        match evals(es, a.scope, x, store(b, x, c)) {
            None => true,
            Some(out) => exists |d: Snapshot| #[trigger] holds(x, code, c, d, out.0, base, b.code.len() as int),
        }
}

pub(crate) closed spec fn adjusted(a: Gen, b: Gen, es: Seq<Expr>, base: int, count: int) -> bool {
    forall |x: Ctx, code: Seq<u32>, c: Snapshot| #[trigger] starts(a.code.len() as int, b, x, code, c) ==>
        match evals(es, a.scope, x, store(b, x, c)) {
            None => true,
            Some(out) => exists |d: Snapshot| #[trigger] holds(x, code, c, d, padded(out.0, count), base, b.code.len() as int),
        }
}

proof fn no_values(a: Gen, b: Gen, es: Seq<Expr>, base: int)
    requires grows(a, b), a.code == b.code,
    ensures computed(a, b, es.take(0), base),
{
    assert forall |x: Ctx, code: Seq<u32>, c: Snapshot| #[trigger] starts(a.code.len() as int, b, x, code, c) implies
        evals(es.take(0), a.scope, x, store(b, x, c)).is_some()
        && exists |d: Snapshot| #[trigger] holds(x, code, c, d, evals(es.take(0), a.scope, x, store(b, x, c)).unwrap().0, base,
            b.code.len() as int) by {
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
        exists |d: Snapshot| #[trigger] holds(x, code, c, d, evals(list, a.scope, x, store(b, x, c)).unwrap().0, base, b.code.len() as int) by {
        let s = store(b, x, c);
        earlier(start, before, b, x, code, c);
        evals_pure(es.take(i), a.scope, x, s);
        pure(es[i], a.scope, x, s);
        let vs = evals(es.take(i), a.scope, x, s).unwrap().0;
        let d = choose |d: Snapshot| #[trigger] holds(x, code, c, d, vs, base, before.code.len() as int);
        onward(start, before, b, x, code, c, d, base);
        let out = eval(es[i], a.scope, x, s).unwrap();
        let e = run(begin.code.len() as int, b, meaning(es[i], a.scope), base + i, base + i, false, x, code, d);
        landed_moved(b, x, code, d, out, e, base + i, base + i);
        moved_twice(x, code, c, d, e, before.code.len() as int, b.code.len() as int, base, base + i);
        let all = vs.push(out.0);
        assert(evals(list, a.scope, x, s) == Some((all, s)));
        assert forall |j: int| 0 <= j < all.len() implies e.0[base + j] == #[trigger] all[j] by {
            if j < i { assert(d.0[base + j] == vs[j]); assert(e.0[base + j] == d.0[base + j]); }
        }
        assert(evals(list, a.scope, x, store(b, x, c)).unwrap().0 == all);
        assert(holds(x, code, c, e, all, base, b.code.len() as int));
    }
}

// Calls and varargs as the last value have no source meaning here.
proof fn open_values(a: Gen, b: Gen, es: Seq<Expr>, base: int, count: int)
    requires es.len() > 0, es.last() is Call || es.last() is Method || es.last() is Vararg,
    ensures adjusted(a, b, es, base, count),
{
    assert forall |x: Ctx, s: Store| (#[trigger] evals(es, a.scope, x, s)).is_none() by {}
}

proof fn fewer(x: Ctx, code: Seq<u32>, c: Snapshot, d: Snapshot, vs: Seq<Value>, count: int, base: int, pc: int)
    requires holds(x, code, c, d, vs, base, pc), 0 <= count <= vs.len(), 0 <= base, x.l.regs.len() <= d.0.len(),
    ensures holds(x, code, c, d, padded(vs, count), base, pc),
{
    let some = padded(vs, count);
    assert forall |i: int| 0 <= i < some.len() implies d.0[base + i] == #[trigger] some[i] by { assert(some[i] == vs[i]); }
}

proof fn enough(a: Gen, b: Gen, es: Seq<Expr>, base: int, count: int)
    requires computed(a, b, es, base), 0 <= count <= es.len(), 0 <= base,
    ensures adjusted(a, b, es, base, count),
{
    assert forall |x: Ctx, code: Seq<u32>, c: Snapshot| #[trigger] starts(a.code.len() as int, b, x, code, c)
        && evals(es, a.scope, x, store(b, x, c)).is_some() implies
        exists |d: Snapshot| #[trigger] holds(x, code, c, d, padded(evals(es, a.scope, x, store(b, x, c)).unwrap().0, count), base,
            b.code.len() as int) by {
        let vs = evals(es, a.scope, x, store(b, x, c)).unwrap().0;
        evals_pure(es, a.scope, x, store(b, x, c));
        let d = choose |d: Snapshot| #[trigger] holds(x, code, c, d, vs, base, b.code.len() as int);
        fewer(x, code, c, d, vs, count, base, b.code.len() as int);
    }
}

proof fn filled(a: Gen, mid: Gen, b: Gen, es: Seq<Expr>, base: int, count: int)
    requires
        grows(a, mid), computed(a, mid, es, base), es.len() < count, base + count <= b.stack, a.top <= base,
        emitted(mid, b, 8, base + es.len(), count - es.len() - 1, 0, false),
    ensures grows(a, b), adjusted(a, b, es, base, count),
{
    grown(a, mid, b);
    let start = a.code.len() as int;
    assert forall |x: Ctx, code: Seq<u32>, c: Snapshot| #[trigger] starts(start, b, x, code, c)
        && evals(es, a.scope, x, store(b, x, c)).is_some() implies
        exists |d: Snapshot| #[trigger] holds(x, code, c, d, padded(evals(es, a.scope, x, store(b, x, c)).unwrap().0, count), base,
            b.code.len() as int) by {
        let vs = evals(es, a.scope, x, store(b, x, c)).unwrap().0;
        earlier(start, mid, b, x, code, c);
        evals_pure(es, a.scope, x, store(b, x, c));
        let d = choose |d: Snapshot| #[trigger] holds(x, code, c, d, vs, base, mid.code.len() as int);
        assert(code[d.3] == b.code[d.3]);
        let n = x.l.regs.len() as int;
        let from = base + es.len();
        let more = (count - es.len()) as nat;
        let regs = cleared(d.0.take(n), from, more);
        crate::cleared_cell(d.0.take(n), from, more, 0);
        scalar_step(x.l, code, d, regs, d.3 + 1);
        let f: Snapshot = (regs + d.0.skip(n), d.1, d.2, b.code.len() as int);
        join(x.l, code, c, d, f);
        assert forall |i: int| 0 <= i < c.0.len() && (i < base || n <= i) implies #[trigger] f.0[i] == c.0[i] by {
            if i < n { crate::cleared_cell(d.0.take(n), from, more, i); }
            assert(d.0[i] == c.0[i]);
        }
        assert forall |i: int| 0 <= i < count implies f.0[base + i] == #[trigger] padded(vs, count)[i] by {
            crate::cleared_cell(d.0.take(n), from, more, base + i);
            if i < vs.len() { assert(d.0[base + i] == vs[i]); }
        }
        assert(holds(x, code, c, f, padded(vs, count), base, b.code.len() as int));
    }
}

// Assignments

pub(crate) closed spec fn puts(s: Store, refs: Seq<Ref>, vs: Seq<Value>, i: int) -> Store
    decreases refs.len() - i,
{
    if i >= refs.len() { s } else { put(puts(s, refs, vs, i + 1), refs[i], vs[i]) }
}

// Every target and value is computed before the first store, and the
// stores run from the right.
pub(crate) closed spec fn assignment(targets: Seq<Expr>, values: Seq<Expr>, g: Scope) -> Act {
    |x: Ctx, s: Store| match places_of(targets, g, x, s) {
        Some((refs, t)) => match evals(values, g, x, t) {
            Some((vs, u)) => Some(puts(u, refs, padded(vs, refs.len() as int), 0)),
            None => None,
        },
        None => None,
    }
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
        match evals(values, a.scope, x, store(b, x, c)) {
            None => true,
            Some(out) => exists |d: Snapshot| #[trigger] carries(x, code, c, d, padded(out.0, srcs.len() as int), srcs, lo,
                b.code.len() as int),
        }
}

proof fn listed(a: Gen, b: Gen, values: Seq<Expr>, next: int, count: int)
    requires adjusted(a, b, values, next, count), 0 <= next, 0 <= count,
    ensures valued(a, b, values, sources(next, count, None), next),
{
    let srcs = sources(next, count, None);
    assert forall |x: Ctx, code: Seq<u32>, c: Snapshot| #[trigger] starts(a.code.len() as int, b, x, code, c)
        && evals(values, a.scope, x, store(b, x, c)).is_some() implies
        exists |d: Snapshot| #[trigger] carries(x, code, c, d, padded(evals(values, a.scope, x, store(b, x, c)).unwrap().0, count), srcs,
            next, b.code.len() as int) by {
        let vs = padded(evals(values, a.scope, x, store(b, x, c)).unwrap().0, count);
        let d = choose |d: Snapshot| #[trigger] holds(x, code, c, d, vs, next, b.code.len() as int);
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
        && evals(values, a.scope, x, store(b, x, c)).is_some() implies
        exists |d: Snapshot| #[trigger] carries(x, code, c, d, padded(evals(values, a.scope, x, store(b, x, c)).unwrap().0, count), srcs,
            next, b.code.len() as int) by {
        let s = store(b, x, c);
        evals_pure(values.take(count - 1), a.scope, x, s);
        let head = evals(values.take(count - 1), a.scope, x, s).unwrap().0;
        let vs = padded(evals(values, a.scope, x, s).unwrap().0, count);
        let d = choose |d: Snapshot| #[trigger] holds(x, code, c, d, padded(head, count - 1), next, b.code.len() as int);
        assert(place_of(last, a.scope, x, s) == Some((Ref::Slot(reg as int), s)));
        assert(eval(last, a.scope, x, s) == Some((s.locals[reg as int], s)));
        assert(d.0[reg as int] == c.0[reg as int]);
        assert forall |i: int| 0 <= i < srcs.len() implies 0 <= #[trigger] srcs[i] < x.l.regs.len() && d.0[srcs[i]] == vs[i] by {
            if i < count - 1 { assert(d.0[next + i] == padded(head, count - 1)[i]); }
        }
        assert(carries(x, code, c, d, vs, srcs, next, b.code.len() as int));
    }
}

pub(crate) closed spec fn aimed(x: Ctx, cells: Seq<Value>, places: Seq<Place>, refs: Seq<Ref>, srcs: Seq<int>) -> bool {
    pointed(x, cells, places, refs) && srcs.len() == refs.len()
        && forall |j: int| 0 <= j < srcs.len() ==> 0 <= #[trigger] srcs[j] < x.l.regs.len()
}

pub(crate) closed spec fn done(x: Ctx, d: Snapshot, refs: Seq<Ref>, srcs: Seq<int>, i: int, pc: int) -> Snapshot
    decreases refs.len() - i,
{
    if i >= refs.len() { (d.0, d.1, d.2, pc) } else {
        let e = done(x, d, refs, srcs, i + 1, pc);
        written(x, e, refs[i], e.0[srcs[i]], pc)
    }
}

pub(crate) closed spec fn stores_down(a: Gen, b: Gen, places: Seq<Place>, srcs: Seq<int>, i: int) -> bool {
    forall |x: Ctx, code: Seq<u32>, d: Snapshot, refs: Seq<Ref>| #[trigger] begins(a.code.len() as int, b, x, code, d)
        && #[trigger] aimed(x, d.0, places, refs, srcs) ==> reaches(x.l, code, d, done(x, d, refs, srcs, i, b.code.len() as int))
}

proof fn no_stores(a: Gen, places: Seq<Place>, srcs: Seq<int>)
    ensures stores_down(a, a, places, srcs, places.len() as int),
{
    assert forall |x: Ctx, code: Seq<u32>, d: Snapshot, refs: Seq<Ref>| #[trigger] begins(a.code.len() as int, a, x, code, d)
        && #[trigger] aimed(x, d.0, places, refs, srcs) implies
        reaches(x.l, code, d, done(x, d, refs, srcs, places.len() as int, a.code.len() as int)) by {
        stay(x.l, code, d);
    }
}

// What the stores from the right leave alone.
proof fn quiet(g: Gen, x: Ctx, code: Seq<u32>, d: Snapshot, places: Seq<Place>, refs: Seq<Ref>, srcs: Seq<int>, i: int, pc: int)
    requires
        begins(d.3, g, x, code, d), aimed(x, d.0, places, refs, srcs), apart(places, g.top), 0 <= i <= places.len(),
        forall |j: int| 0 <= j < srcs.len() - 1 ==> g.top <= #[trigger] srcs[j],
    ensures ({
        let e = done(x, d, refs, srcs, i, pc);
        &&& e.0.len() == d.0.len() && e.2 == d.2 && e.3 == pc
        &&& forall |j: int| 0 <= j < i ==> denotes(x, e.0, #[trigger] places[j], refs[j])
        &&& forall |j: int| 0 <= j < i ==> e.0[#[trigger] srcs[j]] == d.0[srcs[j]]
    }),
    decreases places.len() - i,
{
    if i < places.len() {
        quiet(g, x, code, d, places, refs, srcs, i + 1, pc);
        let e = done(x, d, refs, srcs, i + 1, pc);
        let f = done(x, d, refs, srcs, i, pc);
        assert(denotes(x, e.0, places[i], refs[i]));
        assert(homed(places[i], g.top));
        assert forall |j: int| 0 <= j < i implies denotes(x, f.0, #[trigger] places[j], refs[j]) by {
            assert(denotes(x, e.0, places[j], refs[j]));
            assert(!conflicts(places[j], places[i]));
        }
        assert forall |j: int| 0 <= j < i implies f.0[#[trigger] srcs[j]] == d.0[srcs[j]] by {
            assert(e.0[srcs[j]] == d.0[srcs[j]]);
        }
    }
}

proof fn next_store(a: Gen, mid: Gen, b: Gen, places: Seq<Place>, srcs: Seq<int>, i: int)
    requires
        grows(a, mid), stores_down(a, mid, places, srcs, i + 1), stored(mid, b, places[i], srcs[i]), 0 <= i < places.len(),
        srcs.len() == places.len(), 0 <= srcs[i] <= usize::MAX, apart(places, a.top),
        forall |j: int| 0 <= j < srcs.len() - 1 ==> a.top <= #[trigger] srcs[j],
    ensures stores_down(a, b, places, srcs, i),
{
    grown(a, mid, b);
    let start = a.code.len() as int;
    assert forall |x: Ctx, code: Seq<u32>, d: Snapshot, refs: Seq<Ref>| #[trigger] begins(start, b, x, code, d)
        && #[trigger] aimed(x, d.0, places, refs, srcs) implies
        reaches(x.l, code, d, done(x, d, refs, srcs, i, b.code.len() as int)) by {
        earlier(start, mid, b, x, code, d);
        assert(begins(start, mid, x, code, d));
        quiet(b, x, code, d, places, refs, srcs, i + 1, mid.code.len() as int);
        let e = done(x, d, refs, srcs, i + 1, mid.code.len() as int);
        other_end(x, d, refs, srcs, i + 1, mid.code.len() as int, b.code.len() as int);
        let v = e.0[srcs[i]];
        let f = written(x, e, refs[i], v, b.code.len() as int);
        assert(denotes(x, e.0, places[i], refs[i]));
        assert(homed(places[i], a.top));
        if places[i] == Place::Local(srcs[i] as usize) {
            assert(e.0.update(srcs[i], v) =~= e.0);
        } else {
            assert(code[e.3] == b.code[e.3]);
            store_step(b, x, code, e, places[i], refs[i], srcs[i], false);
            join(x.l, code, d, e, f);
        }
        assert(f == done(x, d, refs, srcs, i, b.code.len() as int));
    }
}

proof fn other_end(x: Ctx, d: Snapshot, refs: Seq<Ref>, srcs: Seq<int>, i: int, pc: int, end: int)
    ensures ({
        let (e, f) = (done(x, d, refs, srcs, i, pc), done(x, d, refs, srcs, i, end));
        e.0 == f.0 && e.1 == f.1 && e.2 == f.2 && e.3 == pc && f.3 == end
    }),
    decreases refs.len() - i,
{
    if i < refs.len() { other_end(x, d, refs, srcs, i + 1, pc, end); }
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

// The stores do to the source store what they do to the registers.
proof fn mirrored(g: Gen, x: Ctx, code: Seq<u32>, d: Snapshot, places: Seq<Place>, refs: Seq<Ref>, srcs: Seq<int>, vs: Seq<Value>,
                  i: int, pc: int)
    requires
        begins(d.3, g, x, code, d), aimed(x, d.0, places, refs, srcs), apart(places, g.top), 0 <= i <= places.len(),
        0 <= g.top, forall |j: int| 0 <= j < srcs.len() - 1 ==> g.top <= #[trigger] srcs[j], vs.len() == srcs.len(),
        forall |j: int| 0 <= j < srcs.len() ==> d.0[#[trigger] srcs[j]] == vs[j],
    ensures store(g, x, done(x, d, refs, srcs, i, pc)) == puts(store(g, x, d), refs, vs, i),
    decreases places.len() - i,
{
    if i < places.len() {
        mirrored(g, x, code, d, places, refs, srcs, vs, i + 1, pc);
        quiet(g, x, code, d, places, refs, srcs, i + 1, pc);
        let e = done(x, d, refs, srcs, i + 1, pc);
        let f = done(x, d, refs, srcs, i, pc);
        let n = x.l.regs.len() as int;
        assert(denotes(x, e.0, places[i], refs[i]));
        assert(homed(places[i], g.top));
        assert(e.0[srcs[i]] == vs[i]);
        match refs[i] {
            Ref::Slot(r) => {
                assert(f.0.take(g.top) =~= e.0.take(g.top).update(r, vs[i]));
                assert(f.0.skip(n) =~= e.0.skip(n));
            },
            Ref::Outside(r) => {
                assert(places[i] is Upvalue);
                if let Place::Upvalue(id) = places[i] { assert(n + r == x.l.up@[id as int] < d.0.len()); }
                assert(f.0 == e.0.update(n + r, vs[i]));
                assert(g.top <= n <= e.0.len() && 0 <= r);
                assert(f.0.take(g.top) =~= e.0.take(g.top));
                assert(f.0.skip(n) =~= e.0.skip(n).update(r, vs[i]));
            },
            Ref::Field(_) => {},
        }
    }
}

// The values and stores of an assignment whose targets are resolved.
pub(crate) closed spec fn fills(a: Gen, b: Gen, places: Seq<Place>, values: Seq<Expr>) -> bool {
    forall |x: Ctx, code: Seq<u32>, c: Snapshot, refs: Seq<Ref>| #[trigger] begins(a.code.len() as int, b, x, code, c)
        && #[trigger] pointed(x, c.0, places, refs) ==>
        match evals(values, a.scope, x, store(b, x, c)) {
            None => true,
            Some(out) => exists |d: Snapshot| #[trigger] ended(b, x, code, c, d,
                puts(store(b, x, c), refs, padded(out.0, refs.len() as int), 0)),
        }
}

proof fn stored_all(a: Gen, ready: Gen, b: Gen, places: Seq<Place>, values: Seq<Expr>, srcs: Seq<int>, next: int)
    requires
        grows(a, ready), grows(ready, b), valued(a, ready, values, srcs, next), stores_down(ready, b, places, srcs, 0),
        a.top <= next, apart(places, a.top), srcs.len() == places.len(),
        forall |j: int| 0 <= j < places.len() ==> settled(#[trigger] places[j], next),
        forall |j: int| 0 <= j < srcs.len() - 1 ==> a.top <= #[trigger] srcs[j],
    ensures grows(a, b), fills(a, b, places, values),
{
    grown(a, ready, b);
    let start = a.code.len() as int;
    assert forall |x: Ctx, code: Seq<u32>, c: Snapshot, refs: Seq<Ref>| #[trigger] begins(start, b, x, code, c)
        && #[trigger] pointed(x, c.0, places, refs) && evals(values, a.scope, x, store(b, x, c)).is_some() implies
        exists |d: Snapshot| #[trigger] ended(b, x, code, c, d, puts(store(b, x, c), refs,
            padded(evals(values, a.scope, x, store(b, x, c)).unwrap().0, refs.len() as int), 0)) by {
        let s = store(b, x, c);
        earlier(start, ready, b, x, code, c);
        let vs = padded(evals(values, a.scope, x, s).unwrap().0, srcs.len() as int);
        let d = choose |d: Snapshot| #[trigger] carries(x, code, c, d, vs, srcs, next, ready.code.len() as int);
        onward(start, ready, b, x, code, c, d, next);
        assert forall |j: int| 0 <= j < places.len() implies denotes(x, d.0, #[trigger] places[j], refs[j]) by {
            kept_place(x, c.0, d.0, places[j], refs[j], next);
        }
        assert(aimed(x, d.0, places, refs, srcs));
        assert(begins(ready.code.len() as int, b, x, code, d));
        let e = done(x, d, refs, srcs, 0, b.code.len() as int);
        quiet(b, x, code, d, places, refs, srcs, 0, b.code.len() as int);
        mirrored(b, x, code, d, places, refs, srcs, vs, 0, b.code.len() as int);
        join(x.l, code, c, d, e);
        assert(ended(b, x, code, c, e, puts(s, refs, vs, 0)));
    }
}

proof fn one_field(a: Gen, b: Gen, places: Seq<Place>, values: Seq<Expr>)
    requires places.len() == 1, values.len() == 1, grows(a, b), field_stored(a, b, places[0], values[0]),
        !(places[0] is Local || places[0] is Upvalue),
    ensures fills(a, b, places, values),
{
    assert forall |x: Ctx, code: Seq<u32>, c: Snapshot, refs: Seq<Ref>| #[trigger] begins(a.code.len() as int, b, x, code, c)
        && #[trigger] pointed(x, c.0, places, refs) && evals(values, a.scope, x, store(b, x, c)).is_some() implies
        exists |d: Snapshot| #[trigger] ended(b, x, code, c, d, puts(store(b, x, c), refs,
            padded(evals(values, a.scope, x, store(b, x, c)).unwrap().0, refs.len() as int), 0)) by {
        let s = store(b, x, c);
        assert(values.drop_last() =~= Seq::empty());
        assert(evals(values.drop_last(), a.scope, x, s) == Some((Seq::<Value>::empty(), s)));
        let v = eval(values[0], a.scope, x, s).unwrap().0;
        let vs = padded(evals(values, a.scope, x, s).unwrap().0, 1);
        assert(vs[0] == v);
        assert(denotes(x, c.0, places[0], refs[0]));
        let d = choose |d: Snapshot| #[trigger] field_done(x, code, c, d, refs[0], v, b.code.len() as int, a.top);
        assert(d.0.take(b.top) =~= c.0.take(b.top));
        assert(d.0.skip(x.l.regs.len() as int) =~= c.0.skip(x.l.regs.len() as int));
        assert(puts(s, refs, vs, 1) == s);
        assert(puts(s, refs, vs, 0) == put(s, refs[0], v));
        assert(ended(b, x, code, c, d, puts(s, refs, vs, 0)));
    }
}

proof fn all_assigned(a: Gen, mid: Gen, b: Gen, targets: Seq<Expr>, values: Seq<Expr>, places: Seq<Place>, next: int)
    requires grows(a, mid), grows(mid, b), located(a, mid, targets, places, next), fills(mid, b, places, values), a.top <= next,
    ensures performs(a, b, assignment(targets, values, a.scope)),
{
    grown(a, mid, b);
    let start = a.code.len() as int;
    let act = assignment(targets, values, a.scope);
    assert forall |x: Ctx, code: Seq<u32>, c: Snapshot| #[trigger] begins(start, b, x, code, c)
        && act(x, store(a, x, c)).is_some() implies
        exists |d: Snapshot| #[trigger] ended(b, x, code, c, d, act(x, store(a, x, c)).unwrap()) by {
        earlier(start, mid, b, x, code, c);
        assert(begins(start, mid, x, code, c));
        let s = store(b, x, c);
        let refs = places_of(targets, a.scope, x, s).unwrap().0;
        let d = choose |d: Snapshot| #[trigger] sighted(x, code, c, d, places, refs, mid.code.len() as int, a.top);
        onward(start, mid, b, x, code, c, d, a.top);
        assert(begins(mid.code.len() as int, b, x, code, d));
        assert(pointed(x, d.0, places, refs));
        evals_pure(values, a.scope, x, s);
        let t = act(x, s).unwrap();
        let e = choose |e: Snapshot| #[trigger] ended(b, x, code, d, e, t);
        join(x.l, code, c, d, e);
        assert(ended(b, x, code, c, e, t));
    }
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

proof fn kept_local(a: Gen, b: Gen, e: Expr, dest: int)
    requires
        grows(a, b), 0 <= dest < a.top, e is Var || e is Index, dest <= usize::MAX,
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
            && denotes(x, d.0, Place::Local(dest as usize), r);
        assert(d.0[dest] == c.0[dest]);
        assert(lands(b, x, code, c, m(x, s).unwrap(), d, dest, a.top, true));
    }
}

proof fn loaded_local(a: Gen, located: Gen, b: Gen, e: Expr, p: Place, dest: int)
    requires
        grows(a, located), 0 <= dest < a.top, a.top <= b.stack, e is Var || e is Index,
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
        let r = target(e, a.scope)(x, s).unwrap().0;
        let d = choose |d: Snapshot| #[trigger] moved(x, code, c, d, located.code.len() as int, a.top) && denotes(x, d.0, p, r);
        assert(code[d.3] == b.code[d.3]);
        load_place(b, x, code, d, p, r, dest);
        let v = deref(r, s);
        match r {
            Ref::Slot(i) => { assert(d.0[i] == c.0[i]); },
            Ref::Outside(i) => { assert(d.0[x.l.regs.len() + i] == c.0[x.l.regs.len() + i]); },
            Ref::Field(_) => {},
        }
        let f: Snapshot = (d.0.update(dest, v), d.1, d.2, d.3 + 1);
        join(x.l, code, c, d, f);
        assert(lands(b, x, code, c, m(x, s).unwrap(), f, dest, a.top, true));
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
        assert(targets.drop_last() =~= Seq::empty() && values.drop_last() =~= Seq::empty());
        assert(places_of(targets.drop_last(), a.scope, x, s) == Some((Seq::<Ref>::empty(), s)));
        assert(evals(values.drop_last(), a.scope, x, s) == Some((Seq::<Value>::empty(), s)));
        assert(place_of(targets[0], a.scope, x, s) == Some((Ref::Slot(dest), s)));
        let refs = places_of(targets, a.scope, x, s).unwrap().0;
        pure(values[0], a.scope, x, s);
        let out = eval(values[0], a.scope, x, s).unwrap();
        let d = run(start, b, meaning(values[0], a.scope), dest, a.top, true, x, code, c);
        let vs = padded(evals(values, a.scope, x, s).unwrap().0, 1);
        assert(vs[0] == out.0);
        assert(puts(s, refs, vs, 1) == s);
        assert(puts(s, refs, vs, 0) == put(s, Ref::Slot(dest), out.0));
        assert(d.0.take(b.top) =~= c.0.take(b.top).update(dest, out.0));
        assert(d.0.skip(x.l.regs.len() as int) =~= c.0.skip(x.l.regs.len() as int));
        assert(ended(b, x, code, c, d, act(x, s).unwrap()));
    }
}

// Declarations

pub(crate) closed spec fn declaration(names: Seq<String>, values: Seq<Expr>, g: Scope) -> Act {
    |x: Ctx, s: Store| match evals(values, g, x, s) {
        Some((vs, t)) => Some(Store { locals: t.locals + padded(vs, names.len() as int), ..t }),
        None => None,
    }
}

pub(crate) closed spec fn scoped(a: Gen, b: Gen, names: Seq<String>) -> bool {
    let n = a.scope.locals.len();
    &&& sane(b) && b.top == a.top + names.len() && b.outer == a.outer
    &&& b.scope.vararg == a.scope.vararg && b.scope.fixed == a.scope.fixed
    &&& b.scope.locals.len() == n + names.len() && prefix(a.scope.locals, b.scope.locals)
    &&& forall |i: int| 0 <= i < names.len() ==> b.scope.locals[n + i].0@ == #[trigger] names[i]@
        && b.scope.locals[n + i].1 == a.top + i
}

pub(crate) closed spec fn declared(a: Gen, b: Gen, names: Seq<String>) -> bool {
    scoped(a, b, names) && b == (Gen { scope: b.scope, top: b.top, ..a })
}

proof fn next_name(a: Gen, mid: Gen, b: Gen, names: Seq<String>, i: int)
    requires
        0 <= i < names.len(), declared(a, mid, names.take(i)), b.scope.locals.len() == mid.scope.locals.len() + 1,
        b.scope.locals.last().0@ == names[i]@, b.scope.locals.last().1 == mid.top,
        b == (Gen { scope: Scope { locals: mid.scope.locals.push(b.scope.locals.last()), ..mid.scope }, top: mid.top + 1, ..mid }),
    ensures declared(a, b, names.take(i + 1)),
{
    let n = a.scope.locals.len() as int;
    let list = names.take(i + 1);
    assert forall |j: int| 0 <= j < list.len() implies b.scope.locals[n + j].0@ == #[trigger] list[j]@
        && b.scope.locals[n + j].1 == a.top + j by {
        if j < i { assert(names.take(i)[j] == names[j]); assert(mid.scope.locals[n + j].0@ == names.take(i)[j]@); }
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
    ensures scoped(a, b, names), performs(a, b, declaration(names, values, a.scope)),
{
    let start = a.code.len() as int;
    let act = declaration(names, values, a.scope);
    assert forall |x: Ctx, code: Seq<u32>, c: Snapshot| #[trigger] begins(start, b, x, code, c)
        && act(x, store(a, x, c)).is_some() implies
        exists |d: Snapshot| #[trigger] ended(b, x, code, c, d, act(x, store(a, x, c)).unwrap()) by {
        assert(starts(start, ready, x, code, c));
        let s = store(a, x, c);
        evals_pure(values, a.scope, x, s);
        let vs = padded(evals(values, a.scope, x, s).unwrap().0, names.len() as int);
        let d = choose |d: Snapshot| #[trigger] holds(x, code, c, d, vs, a.top, ready.code.len() as int);
        assert forall |i: int| 0 <= i < b.top implies d.0.take(b.top)[i] == #[trigger] (s.locals + vs)[i] by {
            if i < a.top { assert(d.0[i] == c.0[i]); } else { assert(d.0[a.top + (i - a.top)] == vs[i - a.top]); }
        }
        assert(d.0.take(b.top) =~= s.locals + vs);
        assert(d.0.skip(x.l.regs.len() as int) =~= c.0.skip(x.l.regs.len() as int));
        assert(ended(b, x, code, c, d, act(x, s).unwrap()));
    }
}
}

#[path = "../../src/kernels/statement.rs"]
mod kernels;
