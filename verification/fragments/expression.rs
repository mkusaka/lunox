//! Source expressions, their values over an abstract store and the code
//! that the shared lowering functions emit for them. The machine is the
//! mixed trace. A source value of None lies outside its domain.
use super::super::{raw, readable, supported_key, Address, Entry, Layout};
use super::*;
use crate::branch::{compare_pool, compare_small, comparison_order, known, relation};
use crate::constants::MAX_SHORT_STRING;
use crate::lowering::{immediate, indexed_event, indexed_pair, lookup};
use crate::places::{integer_key, key_falls_through, Place};
use crate::{a_of, abc, b_of, branch, bx_of, c_of, cleared, delta, live, lowering, short_constant, tag, Instruction, Result, Value};
use std::rc::Rc;
use vstd::std_specs::hash::hash_set_inv;
use vstd::float::FloatBitsProperties;
use vstd::prelude::*;

#[path = "float_literals.rs"]
mod float_literals;
use float_literals::*;

#[path = "table_lowering.rs"]
mod table_lowering;

#[path = "closure_lowering.rs"]
mod closure_lowering;

#[path = "declarations.rs"]
mod declarations;

#[path = "global_declaration.rs"]
mod global_declaration;

#[path = "global_env.rs"]
mod global_env;

#[path = "function_body.rs"]
mod function_body;

#[path = "function_parameters.rs"]
mod function_parameters;

#[path = "vararg_entry.rs"]
mod vararg_entry;

#[path = "vararg_outcomes.rs"]
mod vararg_outcomes;

#[path = "vararg_scan.rs"]
mod vararg_scan;

#[path = "child_prototype.rs"]
mod child_prototype;

#[path = "reply_frame.rs"]
mod reply_frame;

#[path = "goto_lowering.rs"]
mod goto_lowering;

#[path = "world_threading.rs"]
mod world_threading;

#[path = "close_edge.rs"]
mod closing;

#[path = "iterator_prep.rs"]
mod iterator_prep;
use iterator_prep::*;

#[path = "return_close.rs"]
mod return_close;
use return_close::*;

verus! {
pub(crate) type M = spec_fn(Ctx, Store) -> Option<(Value, Store)>;

// A finished prototype: its layout and the names of its upvalues.
pub(crate) struct Ctx {
    l: Layout, cap: Seq<String>, child_at: Map<usize,usize>, table_widths: Map<usize,int>,
}

// Locals are visible by slot. Every other binding lives outside the frame.
pub(crate) struct Store { locals: Seq<Value>, outside: Seq<Value>, log: Seq<Entry>, id: usize }

// Admission is part of closing, not a call of the close method. A
// successful check returns no values and cannot change Lua-visible state.
pub(crate) closed spec fn check_closer(slot: usize, value: Value, h: Heap) -> Option<closing::CloseEvent<Value>> {
    match world(Request::CheckCloser(slot), seq![value], h) {
        Some((vs, next)) if next == h && vs.len() <= 1 => Some(closing::CloseEvent::Closed(closing::CloseAnswer {
            slots: seq![slot], targets: seq![value], error: if vs.len() == 0 { None } else { Some(vs[0]) },
        })),
        _ => None,
    }
}

pub(crate) closed spec fn register_closer(slot: usize, value: Value, h: Heap) -> Option<Seq<Entry>> {
    let active = bind::close_slots(h.log);
    if active.len() != 0 && active.last() >= slot { None }
    else if !live(value) { Some(h.log) }
    else {
        match check_closer(slot, value, h) {
            Some(closing::CloseEvent::Closed(answer)) if answer.error.is_none() =>
                Some(h.log.push(Entry::Closers(Ghost(active.push(slot))))),
            _ => None,
        }
    }
}

pub(crate) closed spec fn registrations(s: Store) -> Seq<usize> { bind::close_slots(s.log) }

pub(crate) closed spec fn close_pending(log: Seq<Entry>, level: int) -> bool {
    let slots = bind::close_slots(log);
    slots.len() > 0 && slots.last() >= level
}

// The reply runs the requested suffix, or on failure also unwinds the
// rest of this frame. An empty result is success; one value is the error.
#[verifier::opaque]
pub(crate) closed spec fn drain_scope(level: usize, regs: Seq<Value>, h: Heap, incoming: Option<Value>)
    -> Option<(Option<Value>, Heap)>
{
    let h=detached_heap(level,h);
    let active=bind::close_slots(h.log);
    if !close_pending(h.log, level as int) {
        Some((incoming, if incoming.is_some() { Heap { log: h.log.push(Entry::CloseError(incoming.unwrap())), ..h } } else { h }))
    }
    else if (forall |i: int| 0 <= i < active.len() ==> #[trigger] active[i] < regs.len())
        && (exists |n: int| #[trigger] closing::cut_at(active, level, n)) {
        let n = choose |n: int| #[trigger] closing::cut_at(active, level, n);
        let values = active.map_values(|slot: usize| regs[slot as int]);
        match ask(Request::Close(level, active, incoming), closing::newest_first(values), h) {
            Some((vs, next)) if vs.len() <= 1 && (incoming.is_some() ==> vs.len() == 1) => {
                let error = if vs.len() == 0 { None } else { Some(vs[0]) };
                let left = if error.is_none() { n } else { 0int };
                let answer = closing::CloseAnswer {
                    slots: closing::newest_first(active.skip(left)),
                    targets: closing::newest_first(values.skip(left)), error,
                };
                match closing::leave(active, values, level, answer) {
                    Some(closing::CloseEvent::Closed(reply)) => {
                        let log = next.log.push(Entry::Closers(Ghost(active.take(left))));
                        let log = if reply.error.is_some() { log.push(Entry::CloseError(reply.error.unwrap())) } else { log };
                        Some((reply.error, Heap { log, ..next }))
                    },
                    None => None,
                }
            },
            _ => None,
        }
    } else { None }
}

pub(crate) enum Ref { Slot(int), Outside(int), Field(Address), Index(Value,Value) }

pub(crate) closed spec fn is_index(r:Ref) -> bool { r is Field || r is Index }
pub(crate) closed spec fn receiver(r:Ref) -> Value {
    match r { Ref::Field(at)=>Value::Table(at.table), Ref::Index(v,_)=>v, _=>Value::Nil }
}
pub(crate) closed spec fn ref_key(r:Ref) -> Value {
    match r { Ref::Field(at)=>at.key, Ref::Index(_,k)=>k, _=>Value::Nil }
}

pub(crate) closed spec fn deref(r: Ref, s: Store) -> Value {
    match r {
        Ref::Slot(i) => s.locals[i],
        Ref::Outside(i) => s.outside[i],
        Ref::Field(at) => raw(s.log, at),
        Ref::Index(..) => Value::Nil,
    }
}

pub(crate) closed spec fn find(cap: Seq<String>, name: Seq<char>) -> Option<int>
    decreases cap.len(),
{
    if cap.len() == 0 { None } else {
        match find(cap.drop_last(), name) {
            Some(i) => Some(i),
            None => if cap.last()@ == name { Some(cap.len() - 1) } else { None },
        }
    }
}

pub(crate) closed spec fn text(l:Layout,bytes:Seq<u8>) -> Value {
    // An absent resource must not alias an interned string's identity.
    let index=match super::strings::name(&l,bytes) { Some(i)=>i as u64, None=>u64::MAX };
    Value::Text(index,bytes.len() as usize)
}

pub(crate) closed spec fn field(table: Value, key: Value) -> Option<Ref> {
    if table is Table {
        Some(Ref::Field(Address { table: table->Table_0, key }))
    } else { Some(Ref::Index(table,key)) }
}

pub(crate) closed spec fn binding(name: Seq<char>, locals: Seq<(String, usize)>, x: Ctx, s: Store) -> Option<Ref> {
    match lookup(locals, name, locals.len()) {
        Some(r) => if r < s.locals.len() { Some(Ref::Slot(r as int)) } else { None },
        None => match find(x.cap, name) {
            Some(i) => {
                let at = x.l.up@[i] - x.l.regs.len();
                if 0 <= at < s.outside.len() { Some(Ref::Outside(at)) } else { None }
            },
            None => None,
        },
    }
}

// A free name is a field of whichever _ENV is in scope.
pub(crate) closed spec fn variable(name: Seq<char>, locals: Seq<(String, usize)>, x: Ctx, s: Store) -> Option<Ref> {
    match binding(name, locals, x, s) {
        Some(r) => Some(r),
        None => if lookup(locals, name, locals.len()).is_some() || find(x.cap, name).is_some() { None }
            else {
                match binding("_ENV"@, locals, x, s) {
                    Some(env) => field(deref(env, s), text(x.l, vstd::utf8::encode_utf8(name))),
                    None => None,
                }
            },
    }
}

pub(crate) closed spec fn event(op: Seq<char>) -> Option<usize> {
    if op == "+"@ { Some(6) } else if op == "-"@ { Some(7) } else if op == "*"@ { Some(8) }
    else if op == "%"@ { Some(9) } else if op == "^"@ { Some(10) } else if op == "/"@ { Some(11) }
    else if op == "//"@ { Some(12) } else if op == "&"@ { Some(13) } else if op == "|"@ { Some(14) }
    else if op == "~"@ { Some(15) } else if op == "<<"@ { Some(16) } else if op == ">>"@ { Some(17) }
    else { None }
}

pub(crate) closed spec fn operate(op: Seq<char>, a: Value, b: Value) -> Option<Value> {
    if !(a is Int && b is Int) { None } else {
        match event(op) {
            Some(e) => if e==10 || e==11 { None } else { folding::numeric_binary(e,a,b) },
            None => if branch::known(op) { Some(Value::Bool(branch::holds(op,a->Int_0,b->Int_0))) } else { None },
        }
    }
}

pub(crate) closed spec fn unary(op: Seq<char>, a: Value) -> Option<Value> {
    if op == "not"@ { Some(Value::Bool(!live(a))) }
    else if op == "-"@ || op == "~"@ { folding::numeric_unary(op,a) }
    else if op == "#"@ {
        if a is Text && a->Text_1 <= i64::MAX { Some(Value::Int(a->Text_1 as i64)) } else { None }
    } else { None }
}

pub(crate) closed spec fn logical(op: Seq<char>) -> bool { op == "and"@ || op == "or"@ }

// The same variants as the parser.
pub(crate) type Block = Vec<Stmt>;
pub(crate) enum Stmt {
    Local(Vec<String>, Vec<Expr>),
    CloseLocal(Vec<String>, Vec<Expr>, usize),
    Global(Vec<String>, Vec<Expr>),
    LocalFunction(String, Expr),
    Assign(Vec<Expr>, Vec<Expr>),
    Call(Expr),
    Return(Vec<Expr>),
    Break,
    Label(String),
    Goto(String),
    Do(Block),
    If(Vec<(Expr, Block)>, Block),
    While(Expr, Block),
    Repeat(Block, Expr),
    For(String, Expr, Expr, Box<Expr>, Block),
    ForIn(Vec<String>, Vec<Expr>, Block),
}
pub(crate) struct FunctionLines {
    pub(crate) first: u32, pub(crate) last: u32, pub(crate) return_line: u32,
    pub(crate) statements: Rc<Vec<u32>>, pub(crate) captures: Rc<Vec<String>>,
}
pub(crate) enum Expr {
    Nil,
    Bool(bool),
    Int(i64),
    Float(f64),
    Bytes(Rc<Vec<u8>>),
    Var(String),
    Vararg,
    Paren(Box<Expr>),
    Table(Vec<(Option<Expr>, Expr)>),
    Index(Box<Expr>, Box<Expr>),
    Unary(&'static str, Box<Expr>),
    Binary(&'static str, Box<Expr>, Box<Expr>, Option<(u32, u32)>),
    Chain(Box<Expr>, Vec<(&'static str, Expr)>),
    Concat(Vec<Expr>),
    Function(Vec<String>, Option<String>, Block, FunctionLines),
    Call(Box<Expr>, Vec<Expr>, u32),
    Method(Box<Expr>, String, Vec<Expr>, u32),
}

// Operand position can retain a variable rather than its value. A
// compile-time short circuit can select a subexpression without effects.
pub(crate) struct OperandSyntax {
    pub(crate) name:Option<Seq<char>>,
    pub(crate) truth:Option<bool>,
    pub(crate) bytes:Option<Seq<u8>>,
}

pub(crate) closed spec fn operand_syntax(e:Expr) -> OperandSyntax
    decreases e,1int,
{
    match e {
        Expr::Paren(inner) => operand_syntax(*inner),
        Expr::Binary(op,left,right,_) if logical(op@) && operand_syntax(*left).truth==Some(op@=="and"@)
            => operand_syntax(*right),
        Expr::Chain(_,steps) if steps.len()>0 && operand_prefix(e,steps@.len()) => operand_syntax(steps@.last().1),
        _ => operand_leaf_syntax(e),
    }
}

pub(crate) closed spec fn operand_leaf_syntax(e:Expr) -> OperandSyntax
    decreases e,0int,
{
    match e {
        Expr::Var(name) => OperandSyntax {name:Some(name@),truth:None,bytes:None},
        Expr::Nil => OperandSyntax {name:None,truth:Some(false),bytes:None},
        Expr::Bool(b) => OperandSyntax {name:None,truth:Some(b),bytes:None},
        Expr::Bytes(b) => OperandSyntax {name:None,truth:Some(true),bytes:Some(b@)},
        Expr::Unary(op,inner) if op@=="not"@ => OperandSyntax {name:None,bytes:None,
            truth:match operand_syntax(*inner).truth {Some(b)=>Some(!b),None=>None}},
        _ => OperandSyntax {name:None,bytes:None,truth:if folding::unfolded_number(e).is_some() {Some(true)} else {None}},
    }
}

closed spec fn operand_prefix(e:Expr,n:nat) -> bool
    decreases e,0int,n,
{
    if n==0 { true }
    else if !(e is Chain) || n>e->Chain_1@.len() { false }
    else {
        let (op,_)=e->Chain_1@[n-1];
        let prev=if n==1 {*e->Chain_0} else {e->Chain_1@[n-2].1};
        operand_prefix(e,(n-1) as nat) && logical(op@) && operand_syntax(prev).truth==Some(op@=="and"@)
    }
}

proof fn operand_bare(e:Expr)
    ensures operand_syntax(e)==operand_syntax(bare(e)),
    decreases e,
{
    if let Expr::Paren(sub)=e { operand_bare(*sub); }
}

proof fn no_operand_prefix(e:Expr,p:nat,n:nat)
    requires e is Chain, p<=n<=e->Chain_1@.len(), !operand_prefix(e,p),
    ensures !operand_prefix(e,n),
    decreases n,
{
    if n>p { no_operand_prefix(e,p,(n-1) as nat); }
}

pub(crate) closed spec fn operand_slot(e:Expr,g:Scope) -> Option<usize> {
    match operand_syntax(e).name { Some(name)=>slot(name,g), None=>None }
}

proof fn call_operand_is_value(e:Expr,g:Scope)
    requires e is Call || e is Method,
    ensures operand_slot(e,g).is_none(),
{
    reveal(operand_slot);
    reveal_with_fuel(operand_syntax,2);
    reveal_with_fuel(operand_leaf_syntax,2);
}

closed spec fn operand_index(e:Expr,g:Scope) -> int {
    match operand_slot(e,g) {Some(i)=>i as int,None=>-1}
}

closed spec fn operand_read(e:Expr,g:Scope,s:Store,saved:Value) -> Value {
    match operand_slot(e,g) {
        Some(i) if i<s.locals.len() => s.locals[i as int], _ => saved,
    }
}

pub(crate) closed spec fn eval(e: Expr, g: Scope, x: Ctx, s: Store) -> Option<(Value, Store)>
    decreases e, 1int,
{
    match e {
        Expr::Nil => Some((Value::Nil, s)),
        Expr::Bool(b) => Some((Value::Bool(b), s)),
        Expr::Int(i) => Some((Value::Int(i), s)),
        Expr::Float(f) => {
            let v=float_result(f.to_bits_spec());
            if folding::nan_value(v) { None } else { Some((v,s)) }
        },
        Expr::Bytes(b) => Some((text(x.l, b@), s)),
        Expr::Function(..) => child_prototype::make_source_closure(x,s),
        Expr::Table(fields) => table_lowering::eval_table(fields@,constructor_width(x,s.id),g,x,s),
        Expr::Paren(inner) => eval(*inner, g, x, s),
        Expr::Vararg => match extra_values(g, x.l, s) { Some(vs) => Some((first_result(vs), s)), None => None },
        Expr::Index(table, key) if hidden(*table, g) => if hidden_args(g, x.l) {
            match eval(*key, g, x, s) {
                Some((v, t)) => Some((super::variadic::indexed(&x.l, v), t)),
                _ => None,
            }
        } else { None },
        Expr::Var(_) | Expr::Index(..) => match place_of(e, g, x, s) {
            Some((r, t)) => read_ref(x, r, t),
            None => None,
        },
        Expr::Unary(op, inner) => match eval(*inner, g, x, s) {
            Some((v, t)) => unary_action(op@)(x, v, t),
            None => None,
        },
        Expr::Binary(op,left,right,_) => match eval(*left,g,x,s) {
            Some((v,t)) => combine_operand(op@,*left,v,*right,g,x,t),
            None=>None,
        },
        Expr::Chain(first, steps) => match eval(*first, g, x, s) {
            Some((v, t)) => apply(steps@, v, g, x, t),
            None => None,
        },
        Expr::Concat(parts) => concatenate(parts@, g, x, s),
        Expr::Call(..) | Expr::Method(..) => match call_window(e, g, x, s) {
            Some((vs, t)) => requested(vs, x, t), None => None,
        },
    }
}

// Only the final unparenthesized producer sees an all-results request.
pub(crate) closed spec fn argument_values(es: Seq<Expr>, g: Scope, x: Ctx, s: Store) -> Option<(Seq<Value>, Store)>
    decreases es, 4int,
{
    if es.len() > 0 && statement::opens(es[es.len() - 1]) {
        match evals(es.drop_last(), g, x, s) {
            Some((prefix, t)) => match eval_all(es[es.len() - 1], g, x, t) {
                Some((suffix, u)) => Some((prefix + suffix, u)), None => None,
            },
            None => None,
        }
    } else { evals(es, g, x, s) }
}

pub(crate) closed spec fn call_window(e: Expr, g: Scope, x: Ctx, s: Store) -> Option<(Seq<Value>, Store)>
    decreases e, 0int,
{
    match e {
        Expr::Call(func, args, _) => match eval(*func, g, x, s) {
            Some((f, t)) => match argument_values(args@, g, x, t) {
                Some((vs, u)) => Some((seq![f] + vs, u)), None => None,
            },
            None => None,
        },
        Expr::Method(obj, key, args, _) => match eval(*obj, g, x, s) {
            Some((v, t)) => match field(v, text(x.l, vstd::utf8::encode_utf8(key@))) {
                Some(r) => match read_ref(x, r, t) {
                    Some((f, u)) => match argument_values(args@, g, x, u) {
                        Some((vs, w)) => Some((seq![f, v] + vs, w)), None => None,
                    },
                    None => None,
                },
                None => None,
            },
            None => None,
        },
        _ => None,
    }
}

pub(crate) closed spec fn eval_all(e: Expr, g: Scope, x: Ctx, s: Store) -> Option<(Seq<Value>, Store)>
    decreases e, 2int,
{
    if e is Vararg {
        match extra_values(g, x.l, s) { Some(vs) => Some((vs, s)), None => None }
    } else { match call_window(e, g, x, s) {
        Some((args, t)) => match ask(Request::CallAll, args, store_heap(t)) {
            Some((vs, h)) => Some((vs, reply_store(t,h))),
            None => None,
        },
        None => None,
    } }
}

// One result, adjusted to nil if the reply is empty.
pub(crate) closed spec fn requested(vs: Seq<Value>, x: Ctx, s: Store) -> Option<(Value, Store)> {
    request_value(x,Request::Call(1),vs,s)
}

pub(crate) closed spec fn evals(es: Seq<Expr>, g: Scope, x: Ctx, s: Store) -> Option<(Seq<Value>, Store)>
    decreases es, 3int,
{
    if es.len() == 0 { Some((Seq::empty(), s)) } else {
        match evals(es.drop_last(), g, x, s) {
            Some((vs, t)) => match eval(es.last(), g, x, t) { Some((v, u)) => Some((vs.push(v), u)), None => None },
            None => None,
        }
    }
}

pub(crate) closed spec fn concatenate(parts: Seq<Expr>, g: Scope, x: Ctx, s: Store) -> Option<(Value, Store)>
    decreases parts, 4int,
{
    match evals(parts, g, x, s) {
        Some((values, t)) => concat_result(x, values, t),
        None => None,
    }
}

// No explicit call or modeled metamethod request can run.
pub(crate) closed spec fn calls_free(e: Expr, g: Scope, x: Ctx) -> bool
    decreases e,
{
    match e {
        Expr::Call(..) | Expr::Method(..) | Expr::Function(..) => false,
        Expr::Paren(inner) => calls_free(*inner, g, x),
        Expr::Unary(op, inner) => op@ == "not"@ && calls_free(*inner, g, x),
        Expr::Var(name) => slot(name@, g).is_some() || find(x.cap, name@).is_some(),
        Expr::Index(..) => false,
        Expr::Table(_) => false,
        Expr::Binary(op, left, right, _) => op@ != ".."@ && event(op@).is_none() && !known(op@)
            && calls_free(*left, g, x) && calls_free(*right, g, x),
        Expr::Chain(first, steps) => calls_free(*first, g, x)
            && forall |i: int| 0 <= i < steps@.len() ==> quiet_step(#[trigger] steps@[i], g, x),
        Expr::Concat(_) => false,
        _ => true,
    }
}

pub(crate) open spec fn quiet_step(step: (&'static str, Expr), g: Scope, x: Ctx) -> bool
    decreases step,
{
    step.0@ != ".."@ && event(step.0@).is_none() && !known(step.0@) && calls_free(step.1, g, x)
}

pub(crate) closed spec fn quiet_list(es: Seq<Expr>, g: Scope, x: Ctx) -> bool {
    forall |i: int| 0 <= i < es.len() ==> calls_free(#[trigger] es[i], g, x)
}

closed spec fn combine_operand(op:Seq<char>,left:Expr,v:Value,right:Expr,g:Scope,x:Ctx,s:Store)
    -> Option<(Value,Store)>
    decreases right,3int,
{
    if logical(op) || op==".."@ { combine(op,v,right,g,x,s) }
    else if let Some((w,t))=eval(right,g,x,s) {
        source_binary_effect(x,op,operand_read(left,g,t,v),w,t,
            source_arithmetic::subtraction_literal(op,folding::unfolded_number(right)))
    }
    else {None}
}

pub(crate) closed spec fn combine(op: Seq<char>, v: Value, right: Expr, g: Scope, x: Ctx, s: Store) -> Option<(Value, Store)>
    decreases right, 2int,
{
    if logical(op) && live(v) == (op == "or"@) { Some((v, s)) } else {
        match eval(right, g, x, s) {
            Some((w, t)) => if logical(op) { Some((w, t)) } else {
                source_binary_effect(x,op,v,w,t,source_arithmetic::subtraction_literal(op,folding::unfolded_number(right)))
            },
            None => None,
        }
    }
}

pub(crate) closed spec fn apply(steps: Seq<(&'static str, Expr)>, v: Value, g: Scope, x: Ctx, s: Store) -> Option<(Value, Store)>
    decreases steps, 3int,
{
    if steps.len() == 0 { Some((v, s)) } else {
        match apply(steps.drop_last(), v, g, x, s) {
            Some((w, t)) => combine(steps.last().0@, w, steps.last().1, g, x, t),
            None => None,
        }
    }
}

pub(crate) closed spec fn place_of(e: Expr, g: Scope, x: Ctx, s: Store) -> Option<(Ref, Store)>
    decreases e, 0int,
{
    match e {
        Expr::Var(name) => match variable(name@, g.locals, x, s) { Some(r) => Some((r, s)), None => None },
        Expr::Index(table, key) => if hidden(*table, g) { None }
        else if let Some(id)=captured_receiver(*table,g,x) {
            if !(0<=id<x.l.up.len()) { None } else {
                let at=x.l.up@[id]-x.l.regs.len();
                match eval(*key,g,x,s) {
                    Some((k,t)) if 0<=at<t.outside.len() =>
                        match field(t.outside[at],k) { Some(r)=>Some((r,t)), None=>None },
                    _=>None,
                }
            }
        } else {
            match eval(*table,g,x,s) {
                Some((v,t)) => match eval(*key,g,x,t) {
                    Some((k,u)) => match field(operand_read(*table,g,u,v),k) {Some(r)=>Some((r,u)),None=>None},
                    None=>None,
                },
                None=>None,
            }
        },
        _ => None,
    }
}

// The scope seen by an expression. The parser rejects every use of the
// hidden vararg table other than an index, which has its own opcode.
pub(crate) struct Scope {
    locals: Seq<(String, usize)>, vararg: Option<Seq<char>>, fixed: int, flags: u8,
}

pub(crate) closed spec fn hidden_args(g: Scope, l: Layout) -> bool {
    g.flags == 1 && l.hidden && l.fixed == g.fixed && l.fixed < l.regs.len() && l.args.len() <= i64::MAX
}

pub(crate) closed spec fn extra_values(g: Scope, l: Layout, s: Store) -> Option<Seq<Value>> {
    if hidden_args(g, l) { Some(l.args@) }
    else if g.flags == 2 && !l.hidden && l.fixed == g.fixed && l.fixed < l.regs.len() && l.fixed < s.locals.len() {
        super::variadic::packed(&l, s.log, s.locals[g.fixed])
    } else { None }
}

proof fn prepared_args(g: Gen, x: Ctx, d: Snapshot, w: u32, vs: Seq<Value>)
    requires extra_values(g.scope, x.l, store(g, x, d)) == Some(vs),
        b_of(w) == g.scope.fixed && (w & 32768u32 != 0) == (g.scope.flags == 2),
        0 <= g.top <= x.l.regs.len() <= d.0.len(),
    ensures super::variadic::bulk(&x.l, d.0, d.1, w) == Some(vs), x.l.fixed < x.l.regs.len(),
{
    if !hidden_args(g.scope, x.l) {
        assert(store(g, x, d).locals[g.scope.fixed] == d.0[g.scope.fixed]);
    }
}

// These captured receivers are read after the key's operation and reply.
pub(crate) closed spec fn pending(table: Expr, key: Expr, g: Scope, x: Ctx) -> bool {
    unplaced(key) && captured_receiver(table, g, x).is_some()
}

pub(crate) closed spec fn captured_receiver(table: Expr, g: Scope, x: Ctx) -> Option<int> {
    match table {
        Expr::Var(name) => if slot(name@, g).is_none() { find(x.cap, name@) } else { None },
        _ => None,
    }
}

pub(crate) closed spec fn relocation_shape(key:Expr) -> bool {
    key is Index || key is Vararg
        || key is Unary && (key->Unary_0@!="not"@ || negation_tail(*key->Unary_1))
        || key is Binary && event(key->Binary_0@).is_some()
        || chain_math(key)
}

pub(crate) open spec fn relocation_pc(e:Expr,n:int) -> int {
    n - if e is Binary || e is Chain {2int} else {1int}
}

pub(crate) closed spec fn unplaced(key: Expr) -> bool {
    let e = bare(key);
    e is Index || e is Vararg || e is Unary || e is Binary || e is Chain
}

pub(crate) closed spec fn hidden(table: Expr, g: Scope) -> bool {
    match table { Expr::Var(name) => hidden_name(name@, g), _ => false }
}

pub(crate) closed spec fn hidden_name(name: Seq<char>, g: Scope) -> bool {
    g.vararg == Some(name) && lookup(g.locals, name, g.locals.len()) == Some(g.fixed as usize)
}

pub(crate) closed spec fn meaning(e: Expr, g: Scope) -> M { |x: Ctx, s: Store| eval(e, g, x, s) }

closed spec fn source_binary_effect(x:Ctx,op:Seq<char>,a:Value,b:Value,s:Store,immediate:Option<i64>) -> Option<(Value,Store)> {
    if immediate.is_some() && folding::arithmetic_inputs(7,a,b) {
        match source_arithmetic::selected_numeric(op,None,
            Some(source_arithmetic::LiteralNumber::Integer(immediate.unwrap())),a,b) {
            Some(v) => Some((v,s)), None => None,
        }
    } else { binary_effect(x,op,a,b,s) }
}

pub(crate) closed spec fn binary_effect(x: Ctx, op: Seq<char>, a: Value, b: Value, s: Store) -> Option<(Value, Store)> {
    if op == ".."@ { concat_result(x, seq![a, b], s) } else {
        let primitive=match event(op) {
            Some(e) => folding::numeric_binary(e,a,b),
            _ => operate(op,a,b),
        };
        match primitive {
            Some(v) => Some((v, s)),
            None => match event(op) {
                Some(e) => if !folding::arithmetic_inputs(e,a,b) {
                    request_value(x, Request::Arithmetic((e - 6) as usize), seq![a, b], s)
                } else { None },
                None => comparison_effect(x, op, a, b, s),
            },
        }
    }
}

pub(crate) closed spec fn comparison_event(op: Seq<char>) -> Option<u32> {
    if op == "=="@ || op == "~="@ { Some(57) }
    else if op == "<"@ || op == ">"@ { Some(58) }
    else if op == "<="@ || op == ">="@ { Some(59) }
    else { None }
}

// Raw equality of the same table does not invoke __eq. An order request
// involving a table uses the original operands, including immediate forms.
pub(crate) closed spec fn comparison_pair(event: u32, a: Value, b: Value) -> bool {
    if event == 57 { ((a is Table && b is Table) || (a is Userdata && b is Userdata)) && a != b }
    else { (event == 58 || event == 59) && !(folding::model_number(a) && folding::model_number(b))
        && !(a is Text && b is Text) }
}

pub(crate) closed spec fn comparison_effect(x: Ctx, op: Seq<char>, a: Value, b: Value, s: Store) -> Option<(Value, Store)> {
    match comparison_event(op) {
        Some(event) => {
            let (left,right)=if op==">"@ || op==">="@ { (b,a) } else { (a,b) };
            if let Some(v)=comparison::compare(x.l,event,left,right) {
                Some((Value::Bool(v!=(op=="~="@)),s))
            } else if comparison_pair(event,left,right) {
                match request_value(x,Request::Compare(event),seq![left,right],s) {
                    Some((v,t)) => Some((Value::Bool(live(v)!=(op=="~="@)),t)), None => None,
                }
            } else { None }
        },
        None => None,
    }
}

// Everything outside the function. What a request does is not known, and
// both the source and the machine ask with the same operands and heap.
pub(crate) enum Request {
    // A call of the first operand with the others, for this many results.
    Call(int),
    CallAll,
    // Select and invoke the binary metamethod for this event (ADD = 0).
    Arithmetic(usize),
    // UNM, BNOT or LEN. Lua supplies the same operand twice.
    Unary(u32),
    RawLength,
    Compare(u32),
    Index,
    NewIndex,
    Concat,
    // The number-spelling/interning interface, checked against joined bytes.
    CheckCloser(usize),
    Close(usize, Seq<usize>, Option<Value>),
}

// The world sees external cells and the cells open in this frame, not
// unshared locals or scratch registers.
pub(crate) struct Heap { outside: Seq<Value>, open: Map<int,Value>, log: Seq<Entry>, id: usize }

pub(crate) closed spec fn heap_owners(h:Heap,owners:Seq<bool>) -> bool {
    h.open.dom()==super::super::capture::open_slots(h.log)
        && super::super::capture::cells_owned(h.log,owners)
}

// A lexical close detaches upvalues before the first handler sees the heap.
// The closed cells remain in the world history, not in the reused slots.
closed spec fn detached_cells(level:usize,h:Heap) -> Map<int,Value> {
    let before=super::super::capture::open_slots(h.log);
    Map::new(before.difference(before.filter(|i:int| 0<=i<level)),|i:int| h.open[i])
}

closed spec fn detached_heap(level:usize,h:Heap) -> Heap {
    let before=super::super::capture::open_slots(h.log);
    let kept=before.filter(|i:int| 0<=i<level);
    if kept==before { h } else {
        Heap { open:Map::new(h.open.dom().intersect(kept),|i:int| h.open[i]),
            log:h.log.push(Entry::DetachedCells(Ghost(detached_cells(level,h)))).push(Entry::OpenCells(Ghost(kept))), ..h }
    }
}

proof fn detached_heap_view(level:usize,h:Heap)
    ensures ({
        let k=detached_heap(level,h);
        &&& k.outside==h.outside && k.id==h.id
        &&& bind::close_slots(k.log)==bind::close_slots(h.log)
        &&& super::super::capture::open_slots(k.log)==super::super::capture::open_slots(h.log).filter(|i:int| 0<=i<level)
        &&& h.open.dom()==super::super::capture::open_slots(h.log) ==> k.open.dom()==super::super::capture::open_slots(k.log)
        &&& !detached_cells(level,h).dom().is_empty() ==>
            k.log.len()==h.log.len()+2 && k.log[h.log.len() as int]==Entry::DetachedCells(Ghost(detached_cells(level,h)))
    }),
{
    let before=super::super::capture::open_slots(h.log);
    let kept=before.filter(|i:int| 0<=i<level);
    if kept!=before {
        let removed=Entry::DetachedCells(Ghost(detached_cells(level,h)));
        let stamp=Entry::OpenCells(Ghost(kept));
        bind::close_slots_after(h.log,removed);
        bind::close_slots_after(h.log.push(removed),stamp);
        super::super::capture::open_after(h.log.push(removed),stamp);
    } else if h.open.dom().subset_of(before) {
        assert(h.open.dom().intersect(kept) =~= h.open.dom());
    }
}

// The bank may rotate register identities, but a closure continues to
// name the old cell, with the value published to the close callback.
#[verifier::spinoff_prover]
proof fn close_cell_identity<R:crate::aliasing::Detach>(level:usize,h:Heap,before:R,after:R,decode:spec_fn(int)->Value)
    requires super::super::capture::open_below(h.log,before.ids().len() as int),
        crate::aliasing::released(before,after,level as int,before.ids().len() as int),
        forall |i:int| #[trigger] super::super::capture::open_slots(h.log).contains(i) ==>
            before.heap().dom().contains(before.ids()[i]) && decode(before.heap()[before.ids()[i]])==h.open[i],
    ensures ({
        let cells=detached_cells(level,h);
        forall |i:int| #[trigger] cells.dom().contains(i) ==> after.ids()[i]!=before.ids()[i]
            && decode(after.heap()[before.ids()[i]])==cells[i]
    }),
{
    let cells=detached_cells(level,h);
    assert forall |i:int| #[trigger] cells.dom().contains(i) implies after.ids()[i]!=before.ids()[i]
        && decode(after.heap()[before.ids()[i]])==cells[i] by {
        assert(super::super::capture::open_slots(h.log).contains(i));
        assert(level<=i<before.ids().len());
        let old=before.ids()[i];
        assert(before.heap().dom().contains(old));
        assert(after.heap()[old]==before.heap()[old]);
    }
}

// The results and the heap afterwards. None is no answer, which includes an
// error: nothing is stated about such a run.
pub(crate) uninterp spec fn world(r: Request, operands: Seq<Value>, h: Heap) -> Option<(Seq<Value>, Heap)>;

// The reply can write cell values, not reallocate the caller's slots.
closed spec fn reply_shape(h:Heap,k:Heap) -> bool {
    &&& k.outside.len()==h.outside.len()
    &&& k.open.dom()==h.open.dom()
    &&& bind::close_slots(k.log)==bind::close_slots(h.log)
    &&& super::super::capture::open_slots(k.log)==super::super::capture::open_slots(h.log)
}

pub(crate) enum Reply { Raw, Call(Option<(Seq<Value>,Heap)>) }

// A table miss asks for both the handler decision and its reply. An
// assignment supplies its new value only after selecting __newindex.
pub(crate) enum TableAction { Raw, Handler(spec_fn(Option<Value>)->Option<(Seq<Value>,Heap)>) }
pub(crate) uninterp spec fn table_world(r:Request,at:Address,h:Heap) -> TableAction;

closed spec fn table_action(r:Request,at:Address,h:Heap) -> TableAction {
    if raw(h.log,at)!=Value::Nil || bind::no_metatable(h.log,at.table) { TableAction::Raw }
    else { table_world(r,at,h) }
}

pub(crate) closed spec fn response(r:Request,operands:Seq<Value>,h:Heap) -> Reply {
    let reply=if (r is Index && operands.len()==2 || r is NewIndex && operands.len()==3)
        && operands[0] is Table {
        let at=Address {table:operands[0]->Table_0,key:operands[1]};
        match table_action(r,at,h) {
            TableAction::Raw => Reply::Raw,
            TableAction::Handler(call) => Reply::Call(call(if r is NewIndex {Some(operands[2])} else {None})),
        }
    } else {Reply::Call(world(r,operands,h))};
    // Replies preserve registration ownership and the extent of outside cells.
    match reply {
        Reply::Call(Some(out)) if !reply_shape(h,out.1) => Reply::Call(None),
        _ => reply,
    }
}

pub(crate) closed spec fn ask(r: Request, operands: Seq<Value>, h: Heap) -> Option<(Seq<Value>, Heap)> {
    match response(r,operands,h) {Reply::Raw=>None,Reply::Call(answer)=>answer}
}

// These are adapters for the selected string-library handler and the
// byte parser in stdlib::numeric. Replaced handlers use the ordinary reply.
pub(crate) uninterp spec fn builtin_string_arithmetic(e:usize,args:Seq<Value>,h:Heap) -> bool;
pub(crate) uninterp spec fn numeric_string_bytes(bytes:Seq<u8>) -> Option<Value>;

spec fn numeric_coercion(l:Layout,v:Value) -> Option<Value> {
    if folding::model_number(v) { Some(v) }
    else if v is Text {
        match numeric_string_bytes(super::super::strings::data(&l,v)) {
            Some(n) if folding::model_number(n) => Some(n), _ => None,
        }
    } else { None }
}

closed spec fn binary_reply(l:Layout,event:usize,args:Seq<Value>,h:Heap) -> Option<(Seq<Value>,Heap)> {
    if event<7 && args.len()==2 && (args[0] is Text || args[1] is Text)
        && builtin_string_arithmetic(event,args,h) {
        match (numeric_coercion(l,args[0]),numeric_coercion(l,args[1])) {
            (Some(a),Some(b)) => match folding::numeric_binary((event+6) as usize,a,b) {
                Some(v) => Some((seq![v],h)), None => None,
            },
            _ => ask(Request::Arithmetic(event),args,h),
        }
    } else { ask(Request::Arithmetic(event),args,h) }
}

closed spec fn value_reply(l:Layout,req:Request,args:Seq<Value>,h:Heap) -> Option<(Seq<Value>,Heap)> {
    if let Request::Arithmetic(e)=req { binary_reply(l,e,args,h) } else { ask(req,args,h) }
}

// Storage may choose any border for a holey table. The observer supplies
// that choice, while the model checks both neighboring raw entries.
pub(crate) uninterp spec fn length_handler(table:usize,h:Heap) -> bool;

pub(crate) closed spec fn table_border(table:usize,n:i64,h:Heap) -> bool {
    0<=n && (n==0 || raw(h.log,Address { table,key:Value::Int(n) })!=Value::Nil)
        && (n==i64::MAX || raw(h.log,Address { table,key:Value::Int((n+1) as i64) })==Value::Nil)
}

closed spec fn raw_length_answer(table:usize,h:Heap) -> Option<Value> {
    match ask(Request::RawLength,seq![Value::Table(table)],h) {
        Some((vs,t)) if t==h && vs.len()==1 && vs[0] is Int && table_border(table,vs[0]->Int_0,h) => Some(vs[0]),
        _ => None,
    }
}

closed spec fn unary_reply(op:u32,v:Value,h:Heap) -> Option<(Seq<Value>,Heap)> {
    if op==52 && v is Table && !length_handler(v->Table_0,h) {
        match raw_length_answer(v->Table_0,h) { Some(n) => Some((seq![n],h)), None => None }
    } else { ask(Request::Unary(op),seq![v,v],h) }
}

pub(crate) closed spec fn request_value(x: Ctx, req: Request, args: Seq<Value>, s: Store) -> Option<(Value, Store)> {
    match value_reply(x.l,req,args,store_heap(s)) {
        Some((vs,h)) => Some((first_result(vs),reply_store(s,h))),
        None => None,
    }
}

pub(crate) closed spec fn needs_field(req: Request, at: Address, h: Heap) -> bool {
    table_action(req,at,h) is Handler
}

pub(crate) closed spec fn store_heap(s: Store) -> Heap {
    Heap { outside:s.outside, open:super::super::capture::publish(super::super::capture::open_slots(s.log),s.locals), log:s.log, id:s.id }
}

pub(crate) closed spec fn reply_store(s:Store,h:Heap) -> Store {
    Store { locals:super::super::capture::refresh(s.locals,h.open), outside:h.outside, log:h.log, id:h.id }
}

proof fn reply_local(s:Store,h:Heap,i:int)
    requires 0<=i<s.locals.len(),
    ensures reply_store(s,h).locals.len()==s.locals.len(),
        reply_store(s,h).locals[i]==if h.open.dom().contains(i) { h.open[i] } else { s.locals[i] },
{
    super::super::capture::refreshed(s.locals,h.open,i);
}

// Evaluating an expression can open existing slots and write through them.
// It does not exit the lexical scope of the current activation.
pub(crate) closed spec fn keeps_locals(s:Store,t:Store) -> bool {
    let open=super::super::capture::open_slots(t.log);
    &&& s.locals.len()==t.locals.len()
    &&& super::super::capture::open_slots(s.log).subset_of(open)
    &&& super::super::capture::open_below(s.log,s.locals.len() as int) ==>
        super::super::capture::open_below(t.log,t.locals.len() as int)
    &&& forall |i:int| 0<=i<s.locals.len() && !open.contains(i) ==> #[trigger] t.locals[i]==s.locals[i]
}

pub(crate) closed spec fn expression_effect(s:Store,t:Store) -> bool {
    keeps_locals(s,t) && registrations(t)==registrations(s) && t.outside.len()==s.outside.len()
}

proof fn reply_keeps_locals(s:Store,h:Heap)
    requires reply_shape(store_heap(s),h),
    ensures expression_effect(s,reply_store(s,h)),
{
    let open=super::super::capture::open_slots(s.log);
    super::super::capture::published(open,s.locals);
    super::super::capture::refresh_length(s.locals,h.open);
    assert forall |i:int| 0<=i<s.locals.len() && !open.contains(i)
        implies #[trigger] reply_store(s,h).locals[i]==s.locals[i] by { reply_local(s,h,i); }
}

proof fn republish_reply(s:Store,h:Heap)
    requires reply_shape(store_heap(s),h), super::super::capture::open_below(s.log,s.locals.len() as int),
    ensures store_heap(reply_store(s,h))==h,
{
    let slots=super::super::capture::open_slots(s.log);
    super::super::capture::published(slots,s.locals);
    super::super::capture::publish_refreshed(slots,s.locals,h.open);
}

closed spec fn reply_regs(l:Layout,a:Snapshot,h:Heap) -> Seq<Value> {
    super::super::capture::refresh(a.0.take(l.regs.len() as int),h.open)
}

pub(crate) closed spec fn read_ref(x: Ctx, r: Ref, s: Store) -> Option<(Value, Store)> {
    match r {
        Ref::Field(at) => if needs_field(Request::Index, at, store_heap(s)) {
            request_value(x, Request::Index, seq![Value::Table(at.table), at.key], s)
        } else { Some((deref(r, s), s)) },
        Ref::Index(v,k) => request_value(x,Request::Index,seq![v,k],s),
        _ => Some((deref(r, s), s)),
    }
}

pub(crate) closed spec fn write_index(l:Layout,r:Ref,value:Value,h:Heap) -> Option<Heap> {
    if r is Field && !needs_field(Request::NewIndex,r->Field_0,h) {
        let at=r->Field_0;
        if supported_key(at.key) { Some(Heap { log:h.log.push(Entry::Write { at,value }),..h }) }
        else { None }
    } else if is_index(r) {
        match ask(Request::NewIndex,seq![receiver(r),ref_key(r),value],h) {
            Some((_,t))=>Some(t), None=>None,
        }
    } else { None }
}

proof fn write_keeps_registrations(l:Layout,r:Ref,v:Value,h:Heap,out:Heap)
    requires write_index(l,r,v,h)==Some(out),
    ensures reply_shape(h,out),
{
    if r is Field && !needs_field(Request::NewIndex,r->Field_0,h) {
        let at=r->Field_0;
        let record=Entry::Write {at,value:v};
        bind::close_slots_after(h.log,record);
        super::super::capture::open_after(h.log,record);
    }
}

pub(crate) closed spec fn heap(l: Layout, a: Snapshot) -> Heap {
    Heap { outside:a.0.skip(l.regs.len() as int), open:super::super::capture::publish(super::super::capture::open_slots(a.1),a.0), log:a.1, id:a.2 }
}

#[verifier::spinoff_prover]
proof fn reply_projection(l:Layout,a:Snapshot,s:Store,h:Heap)
    requires s.locals.len()<=l.regs.len()<=a.0.len(), s.locals==a.0.take(s.locals.len() as int),
        s.outside==a.0.skip(l.regs.len() as int), s.log==a.1, s.id==a.2,
        forall |i:int| #[trigger] super::super::capture::open_slots(s.log).contains(i) ==> 0<=i<s.locals.len(),
    ensures heap(l,a)==store_heap(s), reply_regs(l,a,h).take(s.locals.len() as int)==reply_store(s,h).locals,
{
    let n = s.locals.len() as int;
    let slots = super::super::capture::open_slots(s.log);
    super::super::capture::publish_prefix(slots,a.0,n);
    let regs = a.0.take(l.regs.len() as int);
    assert(regs.take(n) =~= s.locals);
    super::super::capture::refresh_prefix(regs,h.open,n);
}

// A fixed-window CALL addressed to the same world as source evaluation.
pub(crate) closed spec fn asks(l: Layout, a: Snapshot, code: Seq<u32>) -> bool {
    let w = code[a.3];
    let n = l.regs.len();
    &&& 0 <= a.3 < code.len() && n <= a.0.len()
    &&& tag(w) == 68 && b_of(w) > 0 && c_of(w) > 0 && a_of(w) + b_of(w) <= n && a_of(w) + c_of(w) - 1 <= n
    &&& ask(Request::Call(c_of(w) - 1), a.0.subrange(a_of(w) as int, a_of(w) + b_of(w)), heap(l, a)).is_some()
}

// Install the reply first, then update the selected result window. The
// discarded argument/scratch suffix must not clear a live open cell.
closed spec fn place_reply(l:Layout,d:Snapshot,base:int,count:int,dead:int,vs:Seq<Value>,h:Heap) -> Snapshot {
    let after=reply_regs(l,d,h);
    let regs=Seq::new(l.regs.len() as nat,|i:int|
        if base<=i<base+count { super::variadic::padded(vs,i-base) }
        else if dead<=i && !h.open.dom().contains(i) { Value::Nil } else { after[i] });
    (regs+h.outside,h.log,h.id,d.3+1)
}

proof fn reflected_heap(g:Gen,x:Ctx,d:Snapshot,s:Store)
    requires reflects(g,x,d,s),
    ensures heap(x.l,d)==store_heap(s),
{
    reply_projection(x.l,d,s,store_heap(s));
}

#[verifier::spinoff_prover]
proof fn place_reply_current(g:Gen,x:Ctx,d:Snapshot,s:Store,base:int,count:int,dead:int,vs:Seq<Value>,h:Heap)
    requires reflects(g,x,d,s), g.top<=base<=dead, base<=x.l.regs.len(), reply_shape(store_heap(s),h),
    ensures ({
        let e=place_reply(x.l,d,base,count,dead,vs,h);
        let n=x.l.regs.len() as int;
        &&& reflects(g,x,e,reply_store(s,h)) && frame(x,d,e,base,0,false)
        &&& heap(x.l,e)==h
        &&& forall |i:int| 0<=i<count && base+i<n ==> #[trigger] e.0[base+i]==super::variadic::padded(vs,i)
    }),
{
    let n=x.l.regs.len() as int;
    reveal(reflects);
    assert(g.top<=n<=d.0.len() && s.locals==d.0.take(g.top) && s.locals.len()==g.top);
    let e=place_reply(x.l,d,base,count,dead,vs,h);
    let after=reply_regs(x.l,d,h);
    let open=super::super::capture::open_slots(s.log);
    let regs=d.0.take(n);
    let t=reply_store(s,h);
    reply_projection(x.l,d,s,h);
    super::super::capture::refresh_length(regs,h.open);
    super::super::capture::refresh_length(s.locals,h.open);
    super::super::capture::published(open,s.locals);
    assert forall |i:int| 0<=i<base implies #[trigger] e.0[i]==after[i] by {}
    assert forall |i:int| 0<=i<base && !open.contains(i) implies #[trigger] e.0[i]==d.0[i] by {
        super::super::capture::refreshed(regs,h.open,i);
    }
    assert(e.0.take(g.top) =~= after.take(g.top));
    assert(e.0.take(g.top) == t.locals);
    assert(e.0.skip(n) =~= t.outside);
    assert(reflects(g,x,e,t));
    reflected_heap(g,x,e,t);
    super::super::capture::publish_refreshed(open,s.locals,h.open);
    assert(store_heap(t)==h);
}

pub(crate) closed spec fn answered(l: Layout, a: Snapshot, code: Seq<u32>) -> Snapshot {
    let w = code[a.3];
    let at=a_of(w);
    let out=ask(Request::Call(c_of(w)-1),a.0.subrange(at,at+b_of(w)),heap(l,a)).unwrap();
    place_reply(l,a,at,c_of(w)-1,at+b_of(w),out.0,out.1)
}

// Keep overflow separate from both the fixed frame and the outside cells.
pub(crate) struct OpenTop { pub(crate) end:int, pub(crate) spill:Seq<Value> }

pub(crate) open spec fn fixed_end(top:OpenTop,n:int) -> int {
    if top.end<=n { top.end } else { n }
}

pub(crate) closed spec fn open_values(l:Layout,d:Snapshot,base:int,top:OpenTop) -> Seq<Value> {
    d.0.subrange(base,fixed_end(top,l.regs.len() as int))+top.spill
}

pub(crate) open spec fn written_top(base:int,n:int,vs:Seq<Value>) -> OpenTop {
    let end=base+vs.len();
    let cut=if end<=n { vs.len() as int } else { n-base };
    OpenTop {end,spill:vs.skip(cut)}
}

proof fn open_reconstruct(l:Layout,d:Snapshot,base:int,vs:Seq<Value>)
    requires 0<=base<=l.regs.len()<=d.0.len(),
        forall |i:int| base<=i<base+vs.len() && i<l.regs.len() ==> #[trigger] d.0[i]==vs[i-base],
    ensures open_values(l,d,base,written_top(base,l.regs.len() as int,vs))==vs,
{
    let top=written_top(base,l.regs.len() as int,vs);
    let len=fixed_end(top,l.regs.len() as int)-base;
    assert(d.0.subrange(base,base+len) =~= vs.take(len));
    assert(vs.take(len)+vs.skip(len) =~= vs);
}

proof fn join_top(l:Layout,d:Snapshot,base:int,head:Seq<Value>,tail:Seq<Value>)
    requires 0<=base<=base+head.len()<=l.regs.len()<=d.0.len(),
        d.0.subrange(base,base+head.len())==head,
        open_values(l,d,base+head.len(),written_top(base+head.len(),l.regs.len() as int,tail))==tail,
    ensures written_top(base,l.regs.len() as int,head+tail)==written_top(base+head.len(),l.regs.len() as int,tail),
        open_values(l,d,base,written_top(base,l.regs.len() as int,head+tail))==head+tail,
{
    let n=l.regs.len() as int;
    let p=written_top(base+head.len(),n,tail);
    let m=fixed_end(p,n);
    let k=m-base;
    assert((head+tail).skip(k) =~= tail.skip(k-head.len()));
    assert(d.0.subrange(base,m) =~= head+d.0.subrange(base+head.len(),m));
    assert((head+d.0.subrange(base+head.len(),m))+p.spill =~= head+(d.0.subrange(base+head.len(),m)+p.spill));
}

pub(crate) closed spec fn call_args(l:Layout,d:Snapshot,code:Seq<u32>,top:Option<OpenTop>) -> Option<Seq<Value>> {
    let w=code[d.3];
    let a=a_of(w);
    let n=l.regs.len();
    if !(0<=d.3<code.len() && (tag(w)==68 || tag(w)==69) && a<n<=d.0.len()) { None }
    else if let Some(t)=top {
        if b_of(w)==0 && a<t.end && t.spill.len()==t.end-fixed_end(t,n as int) {
            Some(open_values(l,d,a,t))
        } else { None }
    } else if 0<b_of(w) && a+b_of(w)<=n { Some(d.0.subrange(a,a+b_of(w))) } else { None }
}

pub(crate) closed spec fn open_step(l: Layout, d: Snapshot, code: Seq<u32>, top: Option<OpenTop>) -> Option<(Snapshot, OpenTop)> {
    let w = code[d.3];
    let a = a_of(w);
    let n = l.regs.len();
    if !(0<=d.3<code.len() && a<n<=d.0.len() && c_of(w)==0) { None }
    else if tag(w)==80 && top.is_none() && l.fixed<n && d.3>0 && tag(code[0])==83 {
        match super::variadic::bulk(&l,d.0,d.1,w) {
            Some(vs) => {
                let cells=Seq::new(d.0.len(),|i:int| if a<=i<n && i<a+vs.len() { vs[i-a] } else { d.0[i] });
                Some(((cells,d.1,d.2,d.3+1),written_top(a,n as int,vs)))
            },
            None => None,
        }
    } else if tag(w)!=68 { None } else {
        match call_args(l,d,code,top) {
            Some(args) => match ask(Request::CallAll,args,heap(l,d)) {
                Some((vs,h)) => {
                    Some((place_reply(l,d,a,vs.len() as int,a,vs,h),written_top(a,n as int,vs)))
                },
                None => None,
            },
            None => None,
        }
    }
}

pub(crate) closed spec fn close_open(l:Layout,d:Snapshot,code:Seq<u32>,top:OpenTop) -> Option<Snapshot> {
    let w=code[d.3];
    let a=a_of(w);
    let count=c_of(w)-1;
    let n=l.regs.len();
    if !(0<=d.3<code.len()) { None }
    else if tag(w)==78 { table_lowering::settle_list(l,d,code,top) }
    else if !(tag(w)==68 && 0<=count && a+count<=n) { None } else {
        match call_args(l,d,code,Some(top)) {
            Some(args) => match ask(Request::Call(count),args,heap(l,d)) {
                Some((vs,h)) => {
                    Some(place_reply(l,d,a,count,top.end,vs,h))
                },
                None => None,
            },
            None => None,
        }
    }
}

// The top lives through the consecutive open words, not in the closed
// snapshot. The observable edge consumes the top at a fixed-result CALL.
pub(crate) closed spec fn open_run(l: Layout, d: Snapshot, code: Seq<u32>, top: Option<OpenTop>, n: nat)
    -> Option<(Snapshot, Option<OpenTop>)>
    decreases n,
{
    if n == 0 { Some((d, top)) } else {
        match open_step(l, d, code, top) {
            Some((next, hi)) => open_run(l, next, code, Some(hi), (n - 1) as nat),
            None => None,
        }
    }
}

pub(crate) closed spec fn drain_calls(l: Layout, d: Snapshot, code: Seq<u32>, top: Option<OpenTop>, fuel: nat) -> Option<Snapshot>
    decreases fuel,
{
    if fuel == 0 { None } else {
        match open_step(l, d, code, top) {
            Some((next, hi)) => drain_calls(l, next, code, Some(hi), (fuel - 1) as nat),
            None => if let Some(hi) = top { close_open(l, d, code, hi) } else { None },
        }
    }
}

// Logical return values before any cleanup. The frame layout already
// uses logical register indices (including a vararg frame's adjustment).
pub(crate) closed spec fn return_at(l: Layout, d: Snapshot, code: Seq<u32>, top: Option<OpenTop>) -> Option<(Seq<Value>, Heap)> {
    let w = code[d.3];
    let a = a_of(w);
    let n = l.regs.len();
    let h = heap(l, d);
    if !(0 <= d.3 < code.len() && n <= d.0.len()) { None }
    else if tag(w) == 69 {
        match call_args(l, d, code, top) {
            Some(args) => ask(Request::CallAll, args, h),
            None => None,
        }
    } else if tag(w) == 71 && top.is_none() { Some((Seq::empty(), h)) }
    else if tag(w) == 72 && a < n && top.is_none() { Some((seq![d.0[a]], h)) }
    else if tag(w) == 70 && (b_of(w) == 0) == top.is_some() {
        if let Some(t)=top {
            if a<=fixed_end(t,n as int) && t.spill.len()==t.end-fixed_end(t,n as int) {
                Some((open_values(l,d,a,t),h))
            } else { None }
        } else if a+b_of(w)-1<=n { Some((d.0.subrange(a,a+b_of(w)-1),h)) } else { None }
    } else { None }
}

pub(crate) closed spec fn return_trace(l: Layout, code: Seq<u32>, c: Snapshot, d: Snapshot, values: Seq<Value>, h: Heap) -> bool {
    exists |first: Snapshot, top: Option<OpenTop>, n: nat| #![trigger open_run(l, first, code, None, n), return_at(l, d, code, top)]
        reaches(l, code, c, first) && open_run(l, first, code, None, n) == Some((d, top))
            && return_at(l, d, code, top) == Some((values, h))
}

proof fn return_prepend(l: Layout, code: Seq<u32>, c: Snapshot, prev: Snapshot, d: Snapshot, values: Seq<Value>, h: Heap)
    requires reaches(l, code, c, prev), return_trace(l, code, prev, d, values, h),
    ensures return_trace(l, code, c, d, values, h),
{
    let (first, top, n) = choose |first: Snapshot, top: Option<OpenTop>, n: nat|
        #![trigger open_run(l, first, code, None, n), return_at(l, d, code, top)]
        reaches(l, code, prev, first) && open_run(l, first, code, None, n) == Some((d, top))
            && return_at(l, d, code, top) == Some((values, h));
    join(l, code, c, prev, first);
    assert(open_run(l, first, code, None, n) == Some((d, top)));
}

pub(crate) closed spec fn drained(l: Layout, d: Snapshot, code: Seq<u32>) -> Option<Snapshot> {
    drain_calls(l, d, code, None, (code.len() - d.3) as nat)
}

proof fn drain_after_open(l: Layout, d: Snapshot, code: Seq<u32>, top: Option<OpenTop>, n: nat,
                          last: Snapshot, hi: OpenTop, f: Snapshot, fuel: nat)
    requires
        n < fuel, open_run(l, d, code, top, n) == Some((last, Some(hi))), close_open(l, last, code, hi) == Some(f),
    ensures drain_calls(l, d, code, top, fuel) == Some(f),
    decreases n,
{
    if n > 0 {
        let (next, hi1) = open_step(l, d, code, top).unwrap();
        drain_after_open(l, next, code, Some(hi1), (n - 1) as nat, last, hi, f, (fuel - 1) as nat);
    }
}

proof fn open_run_extend(l: Layout, d: Snapshot, code: Seq<u32>, top: Option<OpenTop>, n: nat,
                         last: Snapshot, pending: Option<OpenTop>, next: Snapshot, hi: OpenTop)
    requires open_run(l, d, code, top, n) == Some((last, pending)), open_step(l, last, code, pending) == Some((next, hi)),
    ensures open_run(l, d, code, top, n + 1) == Some((next, Some(hi))),
    decreases n,
{
    reveal_with_fuel(open_run, 2);
    if n > 0 {
        let (after, h) = open_step(l, d, code, top).unwrap();
        open_run_extend(l, after, code, Some(h), (n - 1) as nat, last, pending, next, hi);
        assert(open_run(l, d, code, top, n + 1) == open_run(l, after, code, Some(h), n));
    } else {
        assert(d == last && top == pending);
        assert(open_run(l, next, code, Some(hi), 0) == Some((next, Some(hi))));
    }
}

proof fn open_run_position(l: Layout, d: Snapshot, code: Seq<u32>, top: Option<OpenTop>, n: nat)
    requires open_run(l, d, code, top, n).is_some(),
    ensures open_run(l, d, code, top, n).unwrap().0.3 == d.3 + n,
    decreases n,
{
    if n > 0 {
        let (next, hi) = open_step(l, d, code, top).unwrap();
        open_run_position(l, next, code, Some(hi), (n - 1) as nat);
    }
}

// A fallback sees the original operation and operands. Its reply runs
// the selected handler (including the string library's coercion).
pub(crate) closed spec fn arithmetic_packet(l: Layout, a: Snapshot, code: Seq<u32>)
    -> Option<(Request, Seq<Value>)> {
    let w = code[a.3];
    let helper = code[a.3 + 1];
    let n = l.regs.len() as int;
    if 0 <= a.3 && a.3 + 1 < code.len() && a_of(w) < n <= a.0.len()
        && tag(helper) == (if 22 <= tag(w) <= 31 { 48u32 }
            else if tag(w) == 21 || 32 <= tag(w) <= 33 { 47u32 }
            else if 34 <= tag(w) <= 45 { 46u32 } else { 0u32 })
        && 46 <= tag(helper) <= 48 {
        match super::super::fallback::plan(helper, a.0.take(n), l.constants@) {
            Ok((event, left, right)) => if !folding::arithmetic_inputs((event + 6) as usize,left,right) {
                Some((Request::Arithmetic(event), seq![left, right]))
            } else { None },
            Err(_) => None,
        }
    } else { None }
}

pub(crate) closed spec fn unary_tag(w: u32) -> bool { tag(w) == 49 || tag(w) == 50 || tag(w) == 52 }

pub(crate) closed spec fn unary_packet(l: Layout, a: Snapshot, code: Seq<u32>) -> Option<(Request, Seq<Value>)> {
    let w = code[a.3];
    let v = a.0[b_of(w)];
    if 0 <= a.3 < code.len() && unary_tag(w) && a_of(w) < l.regs.len() && b_of(w) < l.regs.len() <= a.0.len() {
        Some((Request::Unary(tag(w)), seq![v, v]))
    }
    else { None }
}

spec fn native_binary(e:usize,a:Value,b:Value) -> Option<Value> {
    if e==10 || e==11 || !(a is Int && b is Int) { folding::numeric_binary(e,a,b) } else { None }
}

// Successful primitive arithmetic uses the primary word. The helper's
// original operation and order apply only to the fallback.
pub(crate) closed spec fn numeric_answer(l:Layout,a:Snapshot,code:Seq<u32>) -> Option<Value> {
    let w=code[a.3];
    let op=tag(w);
    let n=l.regs.len() as int;
    if !(0<=a.3<code.len() && a_of(w)<n<=a.0.len()) { None }
    else if (op==49 || op==50) && b_of(w)<n && !(a.0[b_of(w)] is Int) {
        folding::numeric_unary(if op==49 { "-"@ } else { "~"@ },a.0[b_of(w)])
    } else if 21<=op<=45 && a.3+1<code.len() && arithmetic_packet(l,a,code).is_none() {
        let h=code[a.3+1];
        let reg=a.0[b_of(w)];
        if b_of(w)>=n { None }
        else if 22<=op<=31 {
            if tag(h)==48 && c_of(w)<l.constants.len() {
                native_binary((op-16) as usize,reg,l.constants@[c_of(w)])
            } else { None }
        } else if op==21 || 32<=op<=33 {
            let k=Value::Int((c_of(w)-127) as i64);
            if tag(h)!=47 { None }
            else if op==21 { native_binary(6,reg,k) }
            else if op==32 { native_binary(16,k,reg) }
            else { native_binary(17,reg,k) }
        } else if tag(h)==46 && c_of(w)<n {
            native_binary((op-28) as usize,reg,a.0[c_of(w)])
        } else { None }
    } else { None }
}

pub(crate) closed spec fn math_answer(l: Layout, a: Snapshot, code: Seq<u32>) -> Option<(Seq<Value>, Heap)> {
    if let Some(v)=numeric_answer(l,a,code) { Some((seq![v],heap(l,a))) }
    else {
        let packet = if unary_tag(code[a.3]) { unary_packet(l, a, code) } else { arithmetic_packet(l, a, code) };
        match packet {
            Some((Request::Arithmetic(event),args)) => binary_reply(l,event,args,heap(l,a)),
            Some((Request::Unary(op),args)) => unary_reply(op,args[0],heap(l,a)),
            _ => None,
        }
    }
}

pub(crate) closed spec fn first_result(vs: Seq<Value>) -> Value {
    if vs.len() == 0 { Value::Nil } else { vs[0] }
}

pub(crate) closed spec fn math_answered(l: Layout, a: Snapshot, code: Seq<u32>) -> Snapshot {
    let (vs, h) = math_answer(l, a, code).unwrap();
    (reply_regs(l,a,h).update(a_of(code[a.3]),first_result(vs))+h.outside,h.log,h.id,
        a.3 + if unary_tag(code[a.3]) { 1int } else { 2int })
}

pub(crate) closed spec fn concat_pair_result(l: Layout, left: Value, right: Value, h: Heap) -> Option<(Value, Heap)> {
    if (left is Text || folding::model_number(left)) && (right is Text || folding::model_number(right)) {
        match super::super::strings::joined(&l, left, right) { Some(v) => Some((v, h)), None => None }
    } else {
        match ask(Request::Concat,seq![left,right],h) {
            Some((vs,t)) => Some((first_result(vs),t)), None => None,
        }
    }
}

// Reduce from the right, passing the result and heap to the next pair.
pub(crate) closed spec fn concat_reduce(l: Layout, vs: Seq<Value>, h: Heap) -> Option<(Value, Heap)>
    decreases vs.len(),
{
    if vs.len() == 0 { None } else if vs.len() == 1 { Some((vs[0], h)) } else {
        match concat_reduce(l, vs.skip(1), h) {
            Some((r, t)) => concat_pair_result(l, vs[0], r, t), None => None,
        }
    }
}

pub(crate) closed spec fn concat_needs_service(vs: Seq<Value>) -> bool {
    vs.len() >= 2 && exists |i: int| 0 <= i < vs.len() && !(#[trigger] vs[i] is Text)
}

pub(crate) closed spec fn concat_result(x: Ctx, vs: Seq<Value>, s: Store) -> Option<(Value, Store)> {
    match super::super::strings::result(&x.l, vs) {
        Some(v) => Some((v, s)),
        None => if concat_needs_service(vs) {
            match concat_reduce(x.l,vs,store_heap(s)) {
                Some((v,h)) => Some((v,reply_store(s,h))),
                None => None,
            }
        } else { None },
    }
}

// The leftmost table must see the middle/right answer, not the middle table.
proof fn concat_request_order(x: Ctx, s: Store, left: usize, mid: usize, right: usize, interim: usize,
                              h: Heap, k: Heap, v: Value)
    requires
        h.outside.len() == s.outside.len() == k.outside.len(),
        ask(Request::Concat, seq![Value::Table(mid), Value::Table(right)],
            store_heap(s)) == Some((seq![Value::Table(interim)],h)),
        ask(Request::Concat, seq![Value::Table(left), Value::Table(interim)], h) == Some((seq![v], k)),
    ensures concat_result(x, seq![Value::Table(left), Value::Table(mid), Value::Table(right)], s)
        == Some((v, reply_store(s,k))),
{
    let vs = seq![Value::Table(left), Value::Table(mid), Value::Table(right)];
    assert(vs.skip(1) =~= seq![Value::Table(mid), Value::Table(right)]);
    assert(vs.skip(1).skip(1) =~= seq![Value::Table(right)]);
    assert(concat_needs_service(vs)) by { assert(vs[0] is Table); }
    super::super::strings::reject_nontext(&x.l, vs, 0);
    let initial = store_heap(s);
    let rest = vs.skip(1);
    assert(concat_reduce(x.l, rest.skip(1), initial) == Some((Value::Table(right), initial)));
    assert(concat_pair_result(x.l, Value::Table(mid), Value::Table(right), initial) == Some((Value::Table(interim), h)));
    assert(concat_reduce(x.l, rest, initial) == Some((Value::Table(interim), h)));
}

pub(crate) closed spec fn concat_answer(l: Layout, a: Snapshot, code: Seq<u32>) -> Option<(Value, Heap)> {
    let w = code[a.3];
    let base = a_of(w);
    let n = b_of(w);
    let vs = a.0.subrange(base, base + n);
    if 0 <= a.3 < code.len() && tag(w) == 53 && base + n <= l.regs.len() <= a.0.len() && concat_needs_service(vs) {
        concat_reduce(l, vs, heap(l, a))
    } else { None }
}

pub(crate) closed spec fn concat_answered(l: Layout, a: Snapshot, code: Seq<u32>) -> Snapshot {
    let (v,h) = concat_answer(l,a,code).unwrap();
    (reply_regs(l,a,h).update(a_of(code[a.3]),v)+h.outside,h.log,h.id,a.3+1)
}

proof fn concat_keeps_size(l: Layout, vs: Seq<Value>, h: Heap)
    ensures concat_reduce(l, vs, h).is_some() ==> concat_reduce(l, vs, h).unwrap().1.outside.len() == h.outside.len(),
    decreases vs.len(),
{
    if vs.len() >= 2 { concat_keeps_size(l, vs.skip(1), h); }
}

// Decode the event and order from the comparison word, before applying K.
closed spec fn comparison_operands(l:Layout,a:Snapshot,w:u32) -> Option<(u32,Value,Value)> {
    let tag = tag(w);
    let n = l.regs.len();
    let v = a.0[a_of(w)];
    if a_of(w) < n <= a.0.len() {
        if 57<=tag<=59 && b_of(w)<n { Some((tag,v,a.0[b_of(w)])) }
        else if tag==60 && b_of(w)<l.constants.len() { Some((57u32,v,l.constants@[b_of(w)])) }
        else if 61<=tag<=65 && c_of(w)<=1 {
            let n=(b_of(w)-127) as i64;
            let i=if c_of(w)==0 { Value::Int(n) } else { Value::FloatImmediate(n) };
            if tag==61 { Some((57u32,v,i)) }
            else if tag<=63 { Some(((tag-4) as u32,v,i)) }
            else { Some(((tag-6) as u32,i,v)) }
        } else { None }
    } else { None }
}

pub(crate) closed spec fn compare_packet(l:Layout,a:Snapshot,w:u32) -> Option<(Request,Seq<Value>)> {
    match comparison_operands(l,a,w) {
        Some((op,left,right)) if comparison_pair(op,left,right) => Some((Request::Compare(op),seq![left,right])),
        _ => None,
    }
}

pub(crate) closed spec fn compare_vote(l: Layout, a: Snapshot, w: u32) -> Option<(bool, Heap)> {
    let regs = a.0.take(l.regs.len() as int);
    let h = heap(l, a);
    if ready(w, regs, l.constants@) { Some((follows(w, regs, l.constants@), h)) } else {
        let jump= w & 32768u32 != 0;
        match comparison_operands(l,a,w) {
            Some((op,left,right)) => if let Some(v)=comparison::compare(l,op,left,right) { Some((v==jump,h)) }
            else if comparison_pair(op,left,right) {
                match ask(Request::Compare(op),seq![left,right],h) {
                    Some((vs,t)) => Some((live(first_result(vs))==jump,t)), None => None,
                }
            } else { None },
            None => None,
        }
    }
}

pub(crate) closed spec fn comparison_end(code: Seq<u32>, pc: int, jump: bool) -> int {
    if jump { pc + 2 + delta(code[pc + 1]) } else { pc + 2 }
}

pub(crate) closed spec fn compare_answer(l: Layout, a: Snapshot, code: Seq<u32>) -> Option<Snapshot> {
    let w = code[a.3];
    if 0 <= a.3 && a.3 + 2 < code.len() && tag(code[a.3 + 1]) == 56 && l.regs.len()<=a.0.len() {
        match compare_vote(l, a, w) {
            Some((take, h)) => {
                let pc = comparison_end(code, a.3, take);
                if 0<=pc<code.len() { Some((reply_regs(l,a,h)+h.outside,h.log,h.id,pc)) } else { None }
            },
            None => None,
        }
    } else { None }
}

// The binding decoder also records SELF's receiver-copy bit. A reply to
// __index changes the heap, not the registers holding the receiver/key.
pub(crate) closed spec fn index_registers(l: Layout, regs: Seq<Value>, dest: usize, copy: bool, receiver: Value, v: Value)
    -> Seq<Value> {
    let copied = if copy { regs.update(l.regs@[dest as int + 1] as int, receiver) } else { regs };
    copied.update(l.regs@[dest as int] as int, v)
}

// Once an index operation selects a handler, a missing reply is not a
// successful raw load or store.
pub(crate) closed spec fn needs_index_reply(l:Layout, a:Snapshot, w:u32) -> bool {
    if !(11 <= tag(w) <= 18 || tag(w) == 20) { false }
    else {
        let (req, base, key) = match bind::decode_spec(w) {
            bind::Action::Load(_, base, key, _) => (Request::Index, base, key),
            bind::Action::Store(base, key, _) => (Request::NewIndex, base, key),
            _ => (Request::Index, bind::Source::Reg(0), bind::Source::Reg(0)),
        };
        bind::readable(&l,a.0,base) && bind::readable(&l,a.0,key) && ({
            let v=bind::read(&l,a.0,base);
            !(v is Table) || needs_field(req,Address { table:v->Table_0,key:bind::read(&l,a.0,key) },heap(l,a))
        })
    }
}

pub(crate) closed spec fn indexed_answer(l: Layout, a: Snapshot, code: Seq<u32>) -> Option<Snapshot> {
    let w = code[a.3];
    if !(0 <= a.3 < code.len() && l.regs.len() <= a.0.len() && (11 <= tag(w) <= 18 || tag(w) == 20)) { None }
    else {
        let act = bind::decode_spec(w);
        match act {
            bind::Action::Load(dest,base,key,copy) if bind::readable(&l,a.0,base) && bind::readable(&l,a.0,key)
                && lindex_within(l,dest as int) && (!copy || lindex_within(l,dest as int+1)) => {
                let v = bind::read(&l, a.0, base);
                let k = bind::read(&l, a.0, key);
                let at = Address { table: v->Table_0, key: k };
                let h = heap(l, a);
                if v is Table && !needs_field(Request::Index,at,h) { None } else {
                    match ask(Request::Index, seq![v, k], h) {
                        Some((vs, t)) => {
                            let regs = index_registers(l,reply_regs(l,a,t),dest,copy,v,first_result(vs));
                            Some((regs + t.outside, t.log, t.id, a.3 + 1))
                        },
                        None => None,
                    }
                }
            },
            bind::Action::Store(base, key, value) if bind::readable(&l, a.0, base)
                && bind::readable(&l, a.0, key) && bind::readable(&l, a.0, value) => {
                let v = bind::read(&l, a.0, base);
                let k = bind::read(&l, a.0, key);
                let at = Address { table: v->Table_0, key: k };
                let h = heap(l, a);
                if v is Table && !needs_field(Request::NewIndex,at,h) { None } else {
                    match write_index(l,field(v,k).unwrap(),bind::read(&l,a.0,value),h) {
                        Some(t) => Some((reply_regs(l,a,t)+t.outside, t.log, t.id, a.3 + 1)),
                        None => None,
                    }
                }
            },
            _ => None,
        }
    }
}

pub(crate) closed spec fn iterator_request(l: Layout, h: Heap, f: Value, state: Value, ctrl: Value, n: int)
    -> Option<(Seq<Value>, Heap)> {
    ask(Request::Call(n),seq![f,state,ctrl],h)
}

pub(crate) closed spec fn iterator_answer(l: Layout, d: Snapshot, code: Seq<u32>) -> Option<Snapshot> {
    let w = code[d.3];
    let a = a_of(w);
    let count = c_of(w);
    let n = l.regs.len() as int;
    if 0 <= d.3 < code.len() && tag(w) == 76 && 0 < count && a + 3 + count <= n <= d.0.len() {
        match iterator_request(l, heap(l, d), d.0[a], d.0[a+1], d.0[a+3], count) {
            Some((vs, h)) => {
                let after = reply_regs(l,d,h);
                let regs = Seq::new(n as nat,|i:int| if a+3<=i<a+3+count {
                    super::variadic::padded(vs,i-a-3)
                } else { after[i] });
                Some((regs + h.outside, h.log, h.id, d.3 + 1))
            },
            None => None,
        }
    } else { None }
}

proof fn answer_iterator(l: Layout, d: Snapshot, code: Seq<u32>, e: Snapshot)
    requires iterator_answer(l, d, code) == Some(e),
    ensures reaches(l, code, d, e),
{
    let w = code[d.3];
    assert(tag(w)==76);
    assert(world_step(l,d,code)==e);
    assert(world_trace(l, e, code, 0) == Some(e));
    assert(world_trace(l, d, code, 1) == Some(e));
}

pub(crate) closed spec fn admit_closer(slot: usize, regs: Seq<Value>, h: Heap) -> Option<(Option<Value>, Heap)> {
    if slot >= regs.len() || close_pending(h.log, slot as int) { None } else {
        match register_closer(slot, regs[slot as int], h) {
            Some(log) => Some((None, Heap { log, ..h })),
            None => match check_closer(slot, regs[slot as int], h) {
                Some(closing::CloseEvent::Closed(answer)) if answer.error.is_some() =>
                    drain_scope(0, regs, h, answer.error),
                _ => None,
            },
        }
    }
}

#[verifier::opaque]
pub(crate) closed spec fn tbc_answer(l: Layout, a: Snapshot, w: u32) -> Option<(Option<Value>, Heap)> {
    let slot = a_of(w);
    if slot < l.regs.len() <= a.0.len() && live(a.0[slot]) {
        admit_closer(slot as usize, a.0.take(l.regs.len() as int), heap(l, a))
    } else { None }
}

// The mixed trace, which asks the world where its own step does not apply.
pub(crate) closed spec fn world_step(l: Layout, a: Snapshot, code: Seq<u32>) -> Snapshot {
    let w = code[a.3];
    if tag(w) == 54 {
        let (error,h)=drain_scope(a_of(w) as usize,a.0.take(l.regs.len() as int),heap(l,a),None).unwrap();
        (reply_regs(l,a,h)+h.outside,h.log,h.id,if error.is_none() {a.3+1} else {-1int})
    }
    else if let Some(out) = indexed_answer(l, a, code) { out }
    else if numeric_answer(l,a,code).is_some() { math_answered(l,a,code) }
    else if asks(l,a,code) { answered(l,a,code) }
    else if let Some(out)=iterator_answer(l,a,code) { out }
    else if valid(&l,a.0,a.1,a.2,a.3,code) {
        let b = transition(&l,a.0,a.1,a.2,a.3,code);
        if tag(w)==79 { (b.0,super::super::capture::opened(&l,b.1,w),b.2,b.3) } else { b }
    }
    else if tag(w) == 75 && iterator_prep_answer(l,a,code).is_some() { iterator_prep_answer(l,a,code).unwrap() }
    else if tag(code[a.3]) == 55 {
        let (error,h) = tbc_answer(l,a,w).unwrap();
        (a.0.take(l.regs.len() as int) + h.outside, h.log, h.id, if error.is_none() { a.3+1 } else { -1int })
    }
    else if tag(code[a.3]) == 68 || tag(code[a.3]) == 80 { drained(l, a, code).unwrap() }
    else if tag(code[a.3]) == 53 { concat_answered(l, a, code) }
    else if 57 <= tag(code[a.3]) <= 65 { compare_answer(l, a, code).unwrap() }
    else { math_answered(l, a, code) }
}

pub(super) closed spec fn world_enabled(l:Layout,a:Snapshot,code:Seq<u32>) -> bool {
    if tag(code[a.3]) == 54 {
        0 <= a.3 < code.len() && l.regs.len() <= a.0.len() && a_of(code[a.3]) <= l.regs.len()
            && drain_scope(a_of(code[a.3]) as usize, a.0.take(l.regs.len() as int), heap(l,a), None).is_some()
    } else {
    (valid(&l,a.0,a.1,a.2,a.3,code) && !needs_index_reply(l,a,code[a.3]))
        || asks(l,a,code) || math_answer(l,a,code).is_some()
        || concat_answer(l,a,code).is_some() || compare_answer(l,a,code).is_some()
        || indexed_answer(l,a,code).is_some() || iterator_answer(l,a,code).is_some() || drained(l,a,code).is_some()
        || (0 <= a.3 < code.len() && l.regs.len() <= a.0.len() && tag(code[a.3]) == 75
            && iterator_prep_answer(l,a,code).is_some())
        || (0 <= a.3 < code.len() && l.regs.len() <= a.0.len() && tag(code[a.3]) == 55
            && tbc_answer(l,a,code[a.3]).is_some())
    }
}

pub(crate) closed spec fn world_trace(l: Layout, a: Snapshot, code: Seq<u32>, n: nat) -> Option<Snapshot>
    decreases n,
{
    if n == 0 { Some(a) }
    else if !world_enabled(l,a,code) { None }
    else { world_trace(l, world_step(l, a, code), code, (n - 1) as nat) }
}

// Reachability in that trace, with the number of dispatches hidden.
pub(crate) closed spec fn reaches(l: Layout, code: Seq<u32>, a: Snapshot, b: Snapshot) -> bool {
    exists |n: nat| #[trigger] world_trace(l, a, code, n) == Some(b)
}

proof fn drain_calls_keeps_registrations(l: Layout,d: Snapshot,code: Seq<u32>,top: Option<OpenTop>,fuel: nat,b: Snapshot)
    requires drain_calls(l,d,code,top,fuel) == Some(b),
    ensures bind::close_slots(b.1) == bind::close_slots(d.1),
        super::super::capture::open_slots(b.1)==super::super::capture::open_slots(d.1),
    decreases fuel,
{
    if let Some((next,hi)) = open_step(l,d,code,top) {
        assert(bind::close_slots(next.1) == bind::close_slots(d.1));
        assert(super::super::capture::open_slots(next.1)==super::super::capture::open_slots(d.1));
        drain_calls_keeps_registrations(l,next,code,Some(hi),(fuel-1) as nat,b);
    } else if tag(code[d.3])==78 {
        table_lowering::settle_keeps_registrations(l,d,code,top.unwrap(),b);
    }
}

proof fn drain_keeps_lower_registrations(level: usize, regs: Seq<Value>, h: Heap, reply: (Option<Value>,Heap), base: int)
    requires (level <= base || !close_pending(h.log,base)), drain_scope(level,regs,h,None) == Some(reply),
    ensures !close_pending(reply.1.log,base),
{
    reveal(drain_scope);
    detached_heap_view(level,h);
    if close_pending(h.log,level as int) {
        let active=bind::close_slots(h.log);
        let n=choose |n:int| #[trigger] closing::cut_at(active,level,n);
        let values=active.map_values(|slot:usize| regs[slot as int]);
        let (vs,next)=ask(Request::Close(level,active,None),closing::newest_first(values),detached_heap(level,h)).unwrap();
        let left = if vs.len() == 0 { n } else { 0int };
        let stamp = Entry::Closers(Ghost(active.take(left)));
        bind::close_slots_after(next.log,stamp);
        if let Some(err) = reply.0 {
            bind::close_slots_after(next.log.push(stamp),Entry::CloseError(err));
        }
        assert(bind::close_slots(reply.1.log) == active.take(left));
        if left > 0 {
            assert((active.take(left)).last() == active[left-1]);
            assert(active[left-1] < level <= base);
        }
    } else if close_pending(h.log,base) {
        assert(close_pending(h.log,level as int));
    }
}

proof fn concat_keeps_registrations(l:Layout,vs:Seq<Value>,h:Heap,reply:(Value,Heap))
    requires concat_reduce(l,vs,h)==Some(reply),
    ensures reply_shape(h,reply.1),
    decreases vs.len(),
{
    if vs.len() >= 2 {
        concat_keeps_registrations(l,vs.skip(1),h,concat_reduce(l,vs.skip(1),h).unwrap());
    }
}

// Without a registration word, the mixed trace cannot add a closer.
#[verifier::spinoff_prover]
proof fn trace_without_tbc(l: Layout, code: Seq<u32>, a: Snapshot, d: Snapshot, n: nat, level: int)
    requires world_trace(l,a,code,n) == Some(d), !close_pending(a.1,level),
        forall |i: int| 0 <= i < code.len() ==> tag(#[trigger] code[i]) != 55 && tag(code[i]) != 75,
    ensures !close_pending(d.1,level),
    decreases n,
{
    if n > 0 {
        let b = world_step(l,a,code);
        assert(world_enabled(l,a,code));
        assert(0 <= a.3 < code.len());
        let w = code[a.3];
        if tag(w) == 54 {
            let h = heap(l,a);
            let reply = drain_scope(a_of(w) as usize,a.0.take(l.regs.len() as int),h,None).unwrap();
            drain_keeps_lower_registrations(a_of(w) as usize,a.0.take(l.regs.len() as int),h,reply,level);
        } else if indexed_answer(l,a,code).is_some() {
            assert(bind::close_slots(b.1) == bind::close_slots(a.1));
        } else if numeric_answer(l,a,code).is_some() {
            assert(b.1 == a.1);
        } else if asks(l,a,code) || iterator_answer(l,a,code).is_some() {
            assert(bind::close_slots(b.1)==bind::close_slots(a.1));
        } else if valid(&l,a.0,a.1,a.2,a.3,code) {
            transition_keeps_registrations(&l,a.0,a.1,a.2,a.3,code);
            if tag(w)==79 {
                let t=transition(&l,a.0,a.1,a.2,a.3,code);
                super::super::capture::opened_keeps_closers(&l,t.1,w);
            }
        } else if tag(w) == 68 || tag(w) == 80 {
            drain_calls_keeps_registrations(l,a,code,None,(code.len()-a.3) as nat,b);
        } else {
            assert(drained(l,a,code).is_none()) by {
                assert(open_step(l,a,code,None).is_none());
            }
            if tag(w) == 53 {
                assert(concat_answer(l,a,code).is_some());
                let k = a_of(w);
                concat_keeps_registrations(l,a.0.subrange(k,k+b_of(w)),heap(l,a),concat_answer(l,a,code).unwrap());
            } else if 57 <= tag(w) <= 65 {
                assert(compare_answer(l,a,code).is_some());
                assert(bind::close_slots(b.1) == bind::close_slots(a.1));
            } else {
                assert(math_answer(l,a,code).is_some());
                assert(bind::close_slots(b.1) == bind::close_slots(a.1));
            }
        }
        assert(!close_pending(b.1,level));
        trace_without_tbc(l,code,b,d,(n-1) as nat,level);
    }
}

#[verifier::spinoff_prover]
proof fn world_owners_step(l:Layout,a:Snapshot,code:Seq<u32>,owners:Seq<bool>)
    requires world_enabled(l,a,code), super::super::capture::cells_owned(a.1,owners),
        tag(code[a.3])==79 ==> bx_of(code[a.3])<l.descriptors.len()
            && super::super::capture::captured_marked(&l,l.descriptors@[bx_of(code[a.3])]@,owners),
    ensures heap_owners(heap(l,world_step(l,a,code)),owners),
{
    use super::super::capture;
    let w=code[a.3];
    let b=world_step(l,a,code);
    let h=heap(l,a);
    let regs=a.0.take(l.regs.len() as int);
    if tag(w)==54 {
        assert(regs.take(regs.len() as int) =~= regs);
        drain_prefix(a_of(w) as usize,regs,regs,h,None,drain_scope(a_of(w) as usize,regs,h,None).unwrap());
    } else if indexed_answer(l,a,code).is_some() || numeric_answer(l,a,code).is_some() || asks(l,a,code)
        || iterator_answer(l,a,code).is_some() {
        assert(capture::open_slots(b.1)==capture::open_slots(a.1));
    } else if valid(&l,a.0,a.1,a.2,a.3,code) {
        transition_keeps_registrations(&l,a.0,a.1,a.2,a.3,code);
        if tag(w)==79 {
            let t=transition(&l,a.0,a.1,a.2,a.3,code);
            capture::owners_keep(a.1,t.1,owners);
            capture::owners_open(&l,t.1,w,owners);
        }
    } else if tag(w)==75 && iterator_prep_answer(l,a,code).is_some() {
        reveal(iterator_prep_answer);
        let slot=(a_of(w)+2) as usize;
        let swapped=iterator_swap(regs,a_of(w));
        let reply=admit_closer(slot,swapped,h).unwrap();
        capture::published(capture::open_slots(a.1),a.0);
        assert(swapped.take(swapped.len() as int) =~= swapped);
        admission_prefix(slot,swapped,swapped,h,reply);
    } else if tag(w)==55 {
        reveal(tbc_answer);
        let slot=a_of(w) as usize;
        let reply=admit_closer(slot,regs,h).unwrap();
        capture::published(capture::open_slots(a.1),a.0);
        assert(regs.take(regs.len() as int) =~= regs);
        admission_prefix(slot,regs,regs,h,reply);
    } else if tag(w)==68 || tag(w)==80 {
        drain_calls_keeps_registrations(l,a,code,None,(code.len()-a.3) as nat,b);
    } else {
        assert(drained(l,a,code).is_none()) by { assert(open_step(l,a,code,None).is_none()); }
        if tag(w)==53 {
            let k=a_of(w);
            concat_keeps_registrations(l,a.0.subrange(k,k+b_of(w)),h,concat_answer(l,a,code).unwrap());
        }
    }
    if tag(w)!=79 {
        capture::owners_keep(a.1,b.1,owners);
    }
    capture::published(capture::open_slots(b.1),b.0);
}

#[verifier::opaque]
closed spec fn marked_code(l:Layout,code:Seq<u32>,owners:Seq<bool>) -> bool {
    forall |pc:int| 0<=pc<code.len() && tag(#[trigger] code[pc])==79 ==> {
        let child=bx_of(code[pc]);
        child<l.descriptors.len() && super::super::capture::captured_marked(&l,l.descriptors@[child]@,owners)
    }
}

proof fn trace_cell_owners(l:Layout,code:Seq<u32>,a:Snapshot,d:Snapshot,n:nat,owners:Seq<bool>)
    requires world_trace(l,a,code,n)==Some(d), marked_code(l,code,owners), heap_owners(heap(l,a),owners),
    ensures heap_owners(heap(l,d),owners),
    decreases n,
{
    if n>0 {
        reveal(marked_code);
        assert(0<=a.3<code.len());
        world_owners_step(l,a,code,owners);
        trace_cell_owners(l,code,world_step(l,a,code),d,(n-1) as nat,owners);
    }
}

proof fn split(l: Layout, code: Seq<u32>, a: Snapshot, n: nat, m: nat)
    requires world_trace(l, a, code, n).is_some(),
    ensures world_trace(l, a, code, n + m) == world_trace(l, world_trace(l, a, code, n).unwrap(), code, m),
    decreases n,
{
    if n > 0 {
        split(l, code, world_step(l, a, code), (n - 1) as nat, m);
    }
}

proof fn join(l: Layout, code: Seq<u32>, a: Snapshot, b: Snapshot, c: Snapshot)
    requires reaches(l, code, a, b), reaches(l, code, b, c),
    ensures reaches(l, code, a, c),
{
    let n = choose |n: nat| #[trigger] world_trace(l, a, code, n) == Some(b);
    let m = choose |m: nat| #[trigger] world_trace(l, b, code, m) == Some(c);
    split(l, code, a, n, m);
    assert(world_trace(l, a, code, n + m) == Some(c));
}

proof fn stay(l: Layout, code: Seq<u32>, a: Snapshot)
    ensures reaches(l, code, a, a),
{
    assert(world_trace(l, a, code, 0) == Some(a));
}

proof fn once(l: Layout, code: Seq<u32>, a: Snapshot)
    requires valid(&l, a.0, a.1, a.2, a.3, code), !needs_index_reply(l,a,code[a.3]),
        indexed_answer(l,a,code).is_none(), numeric_answer(l,a,code).is_none(),
        !asks(l,a,code), iterator_answer(l,a,code).is_none(), tag(code[a.3])!=79,
        tag(code[a.3])==54 ==> !close_pending(a.1,a_of(code[a.3]))
            && super::super::capture::open_below(a.1,a_of(code[a.3])),
    ensures reaches(l, code, a, transition(&l, a.0, a.1, a.2, a.3, code)),
{
    let b = transition(&l, a.0, a.1, a.2, a.3, code);
    if tag(code[a.3]) == 54 {
        let n=l.regs.len() as int;
        let regs=a.0.take(n);
        let slots=super::super::capture::open_slots(a.1);
        let level=a_of(code[a.3]);
        assert(slots.filter(|i:int| 0<=i<level) =~= slots);
        assert(detached_heap(level as usize,heap(l,a))==heap(l,a));
        super::super::capture::refresh_published(slots,a.0);
        super::super::capture::refresh_prefix(a.0,heap(l,a).open,n);
        assert(drain_scope(level as usize,regs,heap(l,a),None)==Some((None,heap(l,a)))) by { reveal(drain_scope); }
        assert(regs + a.0.skip(l.regs.len() as int) =~= a.0);
        assert(b == (a.0,a.1,a.2,a.3+1));
    }
    assert(world_trace(l, b, code, 0) == Some(b));
    assert(world_trace(l, a, code, 1) == Some(b));
}

// Use the same close answer on the source's local bank and the target's
// full register bank; only registered slots are read by the request.
proof fn drain_prefix(level: usize, regs: Seq<Value>, locals: Seq<Value>, h: Heap,
                      incoming: Option<Value>, reply: (Option<Value>, Heap))
    requires regs.take(locals.len() as int) == locals, locals.len() <= regs.len(),
        drain_scope(level, locals, h, incoming) == Some(reply),
    ensures drain_scope(level, regs, h, incoming) == Some(reply), reply.1.outside.len() == h.outside.len(),
        incoming.is_some() ==> reply.0.is_some(),
        reply.0.is_some() ==> reply.1.log.len()>0 && reply.1.log.last()==Entry::CloseError(reply.0.unwrap()),
        super::super::capture::open_slots(reply.1.log)==super::super::capture::open_slots(h.log).filter(|i:int| 0<=i<level),
        h.open.dom()==super::super::capture::open_slots(h.log) ==> reply.1.open.dom()==super::super::capture::open_slots(reply.1.log),
{
    reveal(drain_scope);
    detached_heap_view(level,h);
    let cut=detached_heap(level,h);
    if close_pending(h.log,level as int) {
        let active = bind::close_slots(h.log);
        assert forall |i: int| 0 <= i < active.len() implies regs[#[trigger] active[i] as int] == locals[active[i] as int] by {};
        let values=active.map_values(|slot:usize| locals[slot as int]);
        assert(active.map_values(|slot:usize| regs[slot as int]) =~= values);
        let (_,next)=ask(Request::Close(level,active,incoming),closing::newest_first(values),cut).unwrap();
        let mark=reply.1.log[next.log.len() as int];
        assert(mark is Closers);
        super::super::capture::open_after(next.log,mark);
        if let Some(e)=reply.0 {
            super::super::capture::open_after(next.log.push(mark),Entry::CloseError(e));
        }
    } else if let Some(e)=incoming {
        super::super::capture::open_after(cut.log,Entry::CloseError(e));
    }
}

#[verifier::spinoff_prover]
proof fn drained_step(l: Layout, code: Seq<u32>, a: Snapshot, level: int, reply: (Option<Value>, Heap)) -> (b: Snapshot)
    requires 0 <= a.3 < code.len(), tag(code[a.3]) == 54, a_of(code[a.3]) == level,
        0 <= level <= l.regs.len() <= a.0.len(),
        drain_scope(level as usize,a.0.take(l.regs.len() as int),heap(l,a),None) == Some(reply),
    ensures reaches(l,code,a,b), b.0.len() == a.0.len(), heap(l,b) == reply.1,
        b.0.take(l.regs.len() as int)==reply_regs(l,a,reply.1),
        b.3==if reply.0.is_none() {a.3+1} else {-1int},
{
    let n=l.regs.len() as int;
    let regs=a.0.take(n);
    let h=heap(l,a);
    let out=reply.1;
    let updated=reply_regs(l,a,out);
    assert(regs.take(n) =~= regs);
    super::super::capture::published(super::super::capture::open_slots(a.1),a.0);
    drain_prefix(level as usize,regs,regs,h,None,reply);
    super::super::capture::refresh_length(regs,out.open);
    let b=(updated+out.outside,out.log,out.id,if reply.0.is_none() {a.3+1} else {-1int});
    assert(world_trace(l,b,code,0)==Some(b));
    assert(world_trace(l,a,code,1)==Some(b));
    assert(b.0.take(n) =~= updated && b.0.skip(n) =~= out.outside);
    let live=super::super::capture::open_slots(out.log);
    super::super::capture::publish_prefix(live,b.0,n);
    super::super::capture::publish_refreshed(live,regs,out.open);
    b
}

proof fn admission_prefix(slot: usize, regs: Seq<Value>, locals: Seq<Value>, h: Heap, reply: (Option<Value>, Heap))
    requires slot < locals.len() <= regs.len(), regs.take(locals.len() as int) == locals,
        admit_closer(slot,locals,h) == Some(reply),
    ensures admit_closer(slot,regs,h) == Some(reply), reply.1.outside.len() == h.outside.len(),
        reply.0.is_some() ==> reply.1.log.len() > 0 && reply.1.log.last() == Entry::CloseError(reply.0.unwrap()),
        reply.0.is_none() ==> bind::close_slots(reply.1.log)
            == if live(regs[slot as int]) {bind::close_slots(h.log).push(slot)} else {bind::close_slots(h.log)},
        reply.0.is_none() ==> reply.1.outside==h.outside && reply.1.open==h.open
            && super::super::capture::open_slots(reply.1.log)==super::super::capture::open_slots(h.log),
        h.open.dom()==super::super::capture::open_slots(h.log) && reply.0.is_some() ==>
            reply.1.open.dom().is_empty() && super::super::capture::open_slots(reply.1.log).is_empty(),
{
    assert(regs[slot as int] == locals[slot as int]);
    if let Some(log) = register_closer(slot,regs[slot as int],h) {
        if live(regs[slot as int]) {
            let stamp = Entry::Closers(Ghost(bind::close_slots(h.log).push(slot)));
            assert(log==h.log.push(stamp));
            bind::close_slots_after(h.log,stamp);
            super::super::capture::open_after(h.log,stamp);
        }
    } else {
        let closing::CloseEvent::Closed(answer) = check_closer(slot,regs[slot as int],h).unwrap();
        drain_prefix(0,regs,locals,h,answer.error,reply);
        assert(super::super::capture::open_slots(reply.1.log) =~= Set::empty());
    }
}

proof fn registered_step(l: Layout, code: Seq<u32>, a: Snapshot, slot: int, reply: (Option<Value>,Heap)) -> (d:Snapshot)
    requires 0 <= a.3 < code.len(), word(code[a.3], 55, slot, 0, 0, false),
        0 <= slot < l.regs.len() <= a.0.len(),
        admit_closer(slot as usize,a.0.take(l.regs.len() as int),heap(l,a)) == Some(reply),
    ensures reaches(l,code,a,d), d.0.len()==a.0.len(), heap(l,d)==reply.1,
        d.0.take(l.regs.len() as int) == a.0.take(l.regs.len() as int),
        d.3 == if reply.0.is_none() { a.3+1 } else { -1int },
{
    let w = code[a.3];
    let n = l.regs.len() as int;
    let regs = a.0.take(n);
    assert(regs.take(n) =~= regs);
    let slots=super::super::capture::open_slots(a.1);
    super::super::capture::published(slots,a.0);
    admission_prefix(slot as usize,regs,regs,heap(l,a),reply);
    if live(a.0[slot]) {
        assert(!super::super::numeric::supported(w)) by { reveal(super::super::numeric::supported); }
        assert(!valid(&l, a.0, a.1, a.2, a.3, code));
        let d = (regs + reply.1.outside, reply.1.log, reply.1.id, if reply.0.is_none() { a.3+1 } else { -1int });
        assert(tbc_answer(l, a, w) == Some(reply)) by { reveal(tbc_answer); }
        assert(world_trace(l,d,code,0) == Some(d));
        assert(world_trace(l,a,code,1) == Some(d));
        assert(d.0.skip(n) =~= reply.1.outside);
        if reply.0.is_none() {
            assert(d.0 =~= a.0);
        } else {
            assert(super::super::capture::open_slots(d.1).is_empty());
            super::super::capture::published(super::super::capture::open_slots(d.1),d.0);
            assert(heap(l,d).open =~= reply.1.open);
        }
        d
    } else {
        assert(reply == (None,heap(l,a)));
        assert(regs + a.0.skip(n) =~= a.0);
        scalar_step(l,code,a,regs,a.3+1);
        (a.0,a.1,a.2,a.3+1)
    }
}

// One arithmetic request; the model fetches the event and operands from
// the emitted helper, writes the first result to A of the primary and
// continues after the pair.
proof fn answer_math(l: Layout, a: Snapshot, code: Seq<u32>, event: usize, left: Value, right: Value, dest: int,
                     vs: Seq<Value>, h: Heap)
    requires
        !valid(&l, a.0, a.1, a.2, a.3, code), a_of(code[a.3]) == dest,
        arithmetic_packet(l,a,code)==Some((Request::Arithmetic(event),seq![left,right])),
        numeric_answer(l,a,code).is_none(),
        binary_reply(l,event,seq![left,right],heap(l,a))==Some((vs,h)),
    ensures reaches(l,code,a,(reply_regs(l,a,h).update(dest,first_result(vs))+h.outside,h.log,h.id,a.3+2)),
{
    assert(!asks(l, a, code));
    let b = math_answered(l, a, code);
    assert(world_trace(l, b, code, 0) == Some(b));
    assert(world_trace(l, a, code, 1) == Some(b));
}

proof fn answer_unary(l: Layout, a: Snapshot, code: Seq<u32>, op: u32, v: Value, dest: int, vs: Seq<Value>, h: Heap)
    requires
        !valid(&l, a.0, a.1, a.2, a.3, code), a_of(code[a.3]) == dest, unary_tag(code[a.3]),
        unary_packet(l, a, code) == Some((Request::Unary(op), seq![v, v])), numeric_answer(l,a,code).is_none(),
        unary_reply(op,v,heap(l,a))==Some((vs,h)),
    ensures reaches(l,code,a,(reply_regs(l,a,h).update(dest,first_result(vs))+h.outside,h.log,h.id,a.3+1)),
{
    assert(!asks(l, a, code));
    let b = math_answered(l, a, code);
    assert(world_trace(l, b, code, 0) == Some(b));
    assert(world_trace(l, a, code, 1) == Some(b));
}

proof fn numeric_completed(x:Ctx,code:Seq<u32>,d:Snapshot,s:Store,dest:int,v:Value)
    requires numeric_answer(x.l,d,code)==Some(v), a_of(code[d.3])==dest,
        0<=dest<x.l.regs.len()<=d.0.len(), heap(x.l,d)==store_heap(s),
    ensures completed_value(x,code,d,s,(v,s),dest,d.3+if unary_tag(code[d.3]) {1int} else {2int}),
{
    let at=d.3+if unary_tag(code[d.3]) {1int} else {2int};
    let b=math_answered(x.l,d,code);
    assert(indexed_answer(x.l,d,code).is_none());
    assert(b==after_value(x,d,(v,s),dest,at));
    assert(world_trace(x.l,b,code,0)==Some(b));
    assert(world_trace(x.l,d,code,1)==Some(b));
}

pub(super) proof fn answer_open(l: Layout, first: Snapshot, code: Seq<u32>, n: nat, last: Snapshot, top: OpenTop, f: Snapshot)
    requires
        n > 0, open_run(l, first, code, None, n) == Some((last, Some(top))),
        close_open(l, last, code, top) == Some(f),
    ensures reaches(l, code, first, f),
{
    assert(open_step(l, first, code, None).is_some());
    let w = code[first.3];
    assert(c_of(w) == 0 && (tag(w) == 80 || tag(w) == 68 && b_of(w) > 0));
    super::super::calls::fixed_count(&l,first.0,w);
    assert(!super::super::numeric::supported(w)) by { reveal(super::super::numeric::supported); }
    assert(!valid(&l, first.0, first.1, first.2, first.3, code));
    open_run_position(l, first, code, None, n);
    assert(last.3 < code.len());
    drain_after_open(l, first, code, None, n, last, top, f, (code.len() - first.3) as nat);
    assert(!asks(l, first, code));
    assert(world_trace(l, f, code, 0) == Some(f));
    assert(world_trace(l, first, code, 1) == Some(f));
}

// One CALL that the world answers.
proof fn answers(l: Layout, code: Seq<u32>, a: Snapshot)
    requires asks(l, a, code),
    ensures reaches(l, code, a, answered(l, a, code)),
{
    let b = answered(l, a, code);
    let w = code[a.3];
    assert(!super::super::numeric::supported(w)) by { reveal(super::super::numeric::supported); }
    assert(world_trace(l, b, code, 0) == Some(b));
    assert(world_trace(l, a, code, 1) == Some(b));
}

// The result window is scratch here. Captured writes happen before result
// adjustment, and the source sees exactly the refreshed live prefix.
#[verifier::spinoff_prover]
proof fn fixed_answer_agrees(l:Layout,d:Snapshot,code:Seq<u32>,s:Store,args:Seq<Value>,vs:Seq<Value>,h:Heap)
    requires 0<=d.3<code.len(), tag(code[d.3])==68, 0<b_of(code[d.3]), 0<c_of(code[d.3]),
        s.locals.len()<=a_of(code[d.3]), a_of(code[d.3])+b_of(code[d.3])<=l.regs.len()<=d.0.len(),
        a_of(code[d.3])+c_of(code[d.3])-1<=l.regs.len(), s.locals==d.0.take(s.locals.len() as int),
        s.outside==d.0.skip(l.regs.len() as int), s.log==d.1, s.id==d.2,
        forall |i:int| #[trigger] super::super::capture::open_slots(s.log).contains(i) ==> 0<=i<s.locals.len(),
        args==d.0.subrange(a_of(code[d.3]),a_of(code[d.3])+b_of(code[d.3])),
        ask(Request::Call(c_of(code[d.3])-1),args,store_heap(s))==Some((vs,h)),
    ensures ({
        let e=answered(l,d,code);
        let a=a_of(code[d.3]);
        &&& reaches(l,code,d,e) && e.3==d.3+1
        &&& e.0.take(s.locals.len() as int)==reply_store(s,h).locals
        &&& e.0.skip(l.regs.len() as int)==h.outside && e.1==h.log && e.2==h.id
        &&& forall |i:int| 0<=i<c_of(code[d.3])-1 ==> #[trigger] e.0[a+i]==super::variadic::padded(vs,i)
    }),
{
    hide(ask);
    let n=s.locals.len() as int;
    reply_projection(l,d,s,h);
    assert(asks(l,d,code));
    answers(l,code,d);
    let e=answered(l,d,code);
    let fresh=reply_regs(l,d,h);
    super::super::capture::refresh_length(d.0.take(l.regs.len() as int),h.open);
    assert forall |i:int| 0<=i<n implies #[trigger] e.0[i]==fresh[i] by {
        assert(i<a_of(code[d.3]));
    }
    assert(e.0.take(n) =~= fresh.take(n));
    assert(e.0.skip(l.regs.len() as int) =~= h.outside);
}

pub(crate) closed spec fn scalar(w: u32) -> bool {
    match tag(w) {
        9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 19 | 20 | 26 | 27 | 38 | 39 | 53 | 54 | 68 | 76
        | 78 | 79 | 80 | 81 | 83 => false,
        _ => true,
    }
}

// One register instruction that writes at most A.
proof fn scalar_step(l: Layout, code: Seq<u32>, a: Snapshot, regs: Seq<Value>, pc: int)
    requires
        0 <= a.3 < code.len(), scalar(code[a.3]), l.regs.len() <= a.0.len(),
        crate::valid(code[a.3], a.0.take(l.regs.len() as int), l.constants@, a.3, code),
        crate::update(code[a.3], a.0.take(l.regs.len() as int), l.constants@, code, a.3) == regs,
        crate::next_pc(code[a.3], a.3, a.0.take(l.regs.len() as int), l.constants@, code) == pc,
    ensures reaches(l, code, a, (regs + a.0.skip(l.regs.len() as int), a.1, a.2, pc)),
{
    assert(!super::super::numeric::supported(code[a.3])) by {
        reveal(super::super::numeric::supported);
    }
    assert(numeric_answer(l,a,code).is_none()) by {
        let w=code[a.3];
        let n=l.regs.len() as int;
        if b_of(w)<n { assert(a.0.take(n)[b_of(w)]==a.0[b_of(w)]); }
        if c_of(w)<n { assert(a.0.take(n)[c_of(w)]==a.0[c_of(w)]); }
    }
    once(l, code, a);
}

// What the emitter knows about one word.
pub(crate) open spec fn word(w: u32, op: u32, a: int, b: int, c: int, k: bool) -> bool {
    tag(w) == op && a_of(w) == a && b_of(w) == b && c_of(w) == c && (w & 32768u32 != 0) == k
}

// The state of the emitter that the theorems observe.
pub(crate) struct Gen {
    pub(crate) code: Seq<u32>, pub(crate) constants: Seq<Constant>, pub(crate) captured: Seq<String>,
    pub(crate) children: Seq<Proto>,
    pub(crate) outer: Set<String>, pub(crate) index: Option<Pool>, pub(crate) hashed: bool, pub(crate) scope: Scope, pub(crate) top: int, pub(crate) stack: int,
    // Jumps of breaks that the enclosing loop still has to patch.
    pub(crate) exits: Seq<usize>,
    pub(crate) goto_sites: Seq<goto_lowering::SiteOrigin>,
}

pub(crate) enum Constant { Nil, Bool(bool), Int(i64), Float(f64), Bytes(Rc<Vec<u8>>) }

pub(crate) closed spec fn constant_value(k: Constant, l: Layout) -> Value {
    match k {
        Constant::Nil => Value::Nil,
        Constant::Float(f) => float_result(f.to_bits_spec()),
        Constant::Bool(b) => Value::Bool(b),
        Constant::Int(i) => Value::Int(i),
        Constant::Bytes(b) => text(l, b@),
    }
}

pub(crate) closed spec fn visible(outer: Set<String>, name: Seq<char>) -> bool {
    name == "_ENV"@ || exists |s: String| #[trigger] outer.contains(s) && s@ == name
}

pub(crate) closed spec fn sane(g: Gen) -> bool {
    &&& lowered_frame::frame_covers(g.code,g.stack)
    &&& lowered_frame::children_fit(g.children,g.stack)
    &&& forall |i: int| 0 <= i < g.scope.locals.len() ==> #[trigger] g.scope.locals[i].1 < g.top
    &&& forall |i: int| 0 <= i < g.captured.len() ==> visible(g.outer, #[trigger] g.captured[i]@)
    &&& 0<=g.top<=g.stack<=255
    &&& 0<=g.scope.fixed<=g.stack
    &&& g.scope.flags==2 ==> g.scope.fixed<g.stack
    &&& g.hashed && distinct(g.constants)
    &&& match g.index { Some(m) => g.constants.len() >= 8 && indexes(m, g.constants), None => true }
}

// The named-vararg slot is reserved just before VARARGPREP.
pub(crate) closed spec fn prelude_sane(g:Gen) -> bool {
    g.code.len()==0 && g.scope.fixed==g.top && sane(Gen {scope:Scope {flags:1,..g.scope},..g})
}

// A recursive local function binds its own name before sizing its result slot.
pub(crate) closed spec fn pending_slot(g:Gen) -> bool {
    &&& g.scope.locals.len()>0 && g.scope.locals.last().1+1==g.top
    &&& sane(Gen {top:g.top-1,scope:Scope {locals:g.scope.locals.drop_last(),..g.scope},..g})
}

pub(crate) closed spec fn prefix<T>(a: Seq<T>, b: Seq<T>) -> bool {
    a.len() <= b.len() && forall |i: int| 0 <= i < a.len() ==> #[trigger] b[i] == a[i]
}

#[verifier::opaque]
closed spec fn descriptor_layout(l:Layout,children:Seq<Proto>) -> bool {
    children.len()<=l.descriptors.len() && forall |i:int| 0<=i<children.len() ==>
        super::super::capture::descriptor_cells(l.descriptors@[i]@,(#[trigger] children[i]).upvalues@)
}

proof fn descriptor_prefix(l:Layout,a:Seq<Proto>,b:Seq<Proto>)
    requires descriptor_layout(l,b), prefix(a,b),
    ensures descriptor_layout(l,a),
{
    reveal(descriptor_layout);
    assert forall |i:int| 0<=i<a.len() implies super::super::capture::descriptor_cells(
        l.descriptors@[i]@,(#[trigger] a[i]).upvalues@) by {
        assert(b[i]==a[i]);
    }
}

pub(crate) closed spec fn serves(x: Ctx, g: Gen) -> bool {
    &&& prefix(g.captured, x.cap) && x.cap.len() == x.l.up.len()
    &&& forall |i: int| 0 <= i < x.cap.len() ==> visible(g.outer, #[trigger] x.cap[i]@)
    &&& g.constants.len() <= x.l.constants.len()
    &&& forall |i: int| 0 <= i < g.constants.len() ==>
        x.l.constants@[i] == constant_value(#[trigger] g.constants[i], x.l)
    &&& g.stack <= x.l.regs.len() <= 255
    &&& forall |i: int| 0 <= i < x.l.regs.len() ==> #[trigger] x.l.regs@[i] == i
    &&& descriptor_layout(x.l,g.children)
}

// These are source list-flush widths, not destinations. Lua can observe
// the width when a record write overlaps a buffered list key.
spec fn constructor_width(x:Ctx,id:usize) -> int {
    if x.table_widths.dom().contains(id) && 0<x.table_widths[id]<=50 { x.table_widths[id] } else { 50 }
}

closed spec fn allocation_word(x:Ctx,code:Seq<u32>,d:Snapshot) -> bool {
    let w=code[d.3];
    if tag(w)==79 {
        valid(&x.l,d.0,d.1,d.2,d.3,code) && child_prototype::child_index(x,d.2)==bx_of(w)
    } else if tag(w)==19 {
        crate::bindings::constructor::fresh(&x.l,d.0,d.1,d.2)
            && constructor_width(x,d.2)==table_lowering::batch_width(a_of(w))
    } else { true }
}

#[verifier::opaque]
pub(crate) closed spec fn allocation_schedule(x:Ctx,code:Seq<u32>,c:Snapshot) -> bool {
    forall |d:Snapshot| #[trigger] reaches(x.l,code,c,d) && x.l.regs.len()<=d.0.len()
        && 0<=d.3<code.len() ==> allocation_word(x,code,d)
}

proof fn allocation_schedule_reached(x:Ctx,code:Seq<u32>,c:Snapshot,d:Snapshot)
    requires allocation_schedule(x,code,c), reaches(x.l,code,c,d),
    ensures allocation_schedule(x,code,d),
{
    reveal(allocation_schedule);
    assert forall |e:Snapshot| #[trigger] reaches(x.l,code,d,e) && x.l.regs.len()<=e.0.len()
        && 0<=e.3<code.len() implies allocation_word(x,code,e) by {
        join(x.l,code,c,d,e);
    }
}

// Word/frame correspondence, also usable by fixed instruction
// sequences that never allocate a closure.
pub(crate) closed spec fn wired(start:int,g:Gen,x:Ctx,code:Seq<u32>,c:Snapshot) -> bool {
    &&& serves(x,g)
    &&& g.code.len() < code.len()
    &&& (x.l.hidden || g.scope.flags == 2 ==> tag(code[0]) == 83)
    &&& forall |i: int| start <= i < g.code.len() ==> #[trigger] code[i] == g.code[i]
    &&& c.3 == start
    &&& g.top <= x.l.regs.len() <= c.0.len()
    &&& super::super::capture::open_below(c.1,g.top as int)
    &&& forall |i: int| 0 <= i < x.l.up.len() ==> x.l.regs.len() <= #[trigger] x.l.up@[i] < c.0.len()
}

pub(crate) closed spec fn starts(start:int,g:Gen,x:Ctx,code:Seq<u32>,c:Snapshot) -> bool {
    wired(start,g,x,code,c) && allocation_schedule(x,code,c)
}

pub(crate) closed spec fn store(g: Gen, x: Ctx, c: Snapshot) -> Store {
    Store { locals: c.0.take(g.top), outside: c.0.skip(x.l.regs.len() as int), log: c.1, id: c.2 }
}

// The scratch frontier and open cells are independent: a reply can write
// below the frontier through a capture, but not through an unshared slot.
pub(crate) closed spec fn frame(x:Ctx,a:Snapshot,b:Snapshot,lo:int,r:int,direct:bool) -> bool {
    let open=super::super::capture::open_slots(b.1);
    &&& a.0.len()==b.0.len()
    &&& super::super::capture::open_slots(a.1).subset_of(open)
    &&& forall |i:int| 0<=i<lo && i<x.l.regs.len() && i<a.0.len()
        && !open.contains(i) && !(direct && i==r) ==> #[trigger] b.0[i]==a.0[i]
}

proof fn compose_frame(x:Ctx,a:Snapshot,b:Snapshot,c:Snapshot,lo1:int,lo2:int,lo:int)
    requires frame(x,a,b,lo1,0,false), frame(x,b,c,lo2,0,false), lo<=lo1 && lo<=lo2,
    ensures frame(x,a,c,lo,0,false),
{
    let open=super::super::capture::open_slots(c.1);
    assert forall |i:int| 0<=i<lo && i<x.l.regs.len() && i<a.0.len() && !open.contains(i)
        implies #[trigger] c.0[i]==a.0[i] by {
        assert(!super::super::capture::open_slots(b.1).contains(i));
        assert(c.0[i]==b.0[i]);
    }
}

pub(crate) closed spec fn lands(g: Gen, x: Ctx, code: Seq<u32>, c: Snapshot, out: (Value, Store), d: Snapshot,
              r: int, lo: int, direct: bool) -> bool {
    let (v, s) = out;
    &&& reaches(x.l, code, c, d) && d.3 == g.code.len()
    &&& frame(x,c,d,lo,r,direct) && 0<=r<x.l.regs.len() && d.0[r]==v
    &&& reflects(g,x,d,if direct && r<g.top { Store { locals:s.locals.update(r,v),..s } } else { s })
}

// The simulation theorem for one emitted range. If the source gives a
// value and a store, the words reach the end with that value in r and
// that store. Below lo, unshared slots are unchanged except for a direct
// destination, whose write follows the expression's store effects.
pub(crate) closed spec fn yields(start: int, g: Gen, m: M, r: int, lo: int, direct: bool) -> bool {
    forall |x: Ctx, code: Seq<u32>, c: Snapshot| #[trigger] starts(start, g, x, code, c) ==>
        match m(x, store(g, x, c)) {
            None => true,
            Some(out) => exists |d: Snapshot| #[trigger] lands(g, x, code, c, out, d, r, lo, direct),
        }
}

// Emission appends code. It may add constants and captures and widen the
// frame, but never changes the lexical scope. Words before start may
// have been patched.
pub(crate) closed spec fn later(start: int, a: Gen, b: Gen) -> bool {
    &&& sane(b) && a.code.len() <= b.code.len()
    &&& forall |i: int| start <= i < a.code.len() ==> #[trigger] b.code[i] == a.code[i]
    &&& prefix(a.constants, b.constants) && prefix(a.captured, b.captured) && prefix(a.children,b.children)
    &&& a.goto_sites==b.goto_sites
    &&& a.outer == b.outer && a.scope == b.scope && a.top == b.top && a.stack <= b.stack && a.exits == b.exits
}

pub(crate) closed spec fn grows(a: Gen, b: Gen) -> bool { later(0, a, b) && closure_lowering::closure_extension(a,b) }

pub(crate) open spec fn control_grows(a:Gen,b:Gen) -> bool {
    grows(a,Gen {goto_sites:a.goto_sites,..b}) && prefix(a.goto_sites,b.goto_sites)
}

proof fn earlier(start: int, a: Gen, b: Gen, x: Ctx, code: Seq<u32>, c: Snapshot)
    requires later(start,a,b), starts(start,b,x,code,c),
    ensures starts(start,a,x,code,c), store(a,x,c)==store(b,x,c),
{ earlier_wired(start,a,b,x,code,c); }

proof fn earlier_wired(start: int, a: Gen, b: Gen, x: Ctx, code: Seq<u32>, c: Snapshot)
    requires later(start,a,b), wired(start,b,x,code,c),
    ensures wired(start,a,x,code,c), store(a,x,c)==store(b,x,c),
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

proof fn resume(start: int, a: Gen, b: Gen, x: Ctx, code: Seq<u32>, c: Snapshot, out: (Value, Store),
                d: Snapshot, r: int, lo: int)
    requires
        0 <= start <= a.code.len(), later(start, a, b), starts(start, b, x, code, c),
        lands(a, x, code, c, out, d, r, lo, false),
    ensures starts(a.code.len() as int, b, x, code, d), store(b, x, d) == out.1,
{
    allocation_schedule_reached(x,code,c,d);
    assert(wired(a.code.len() as int,b,x,code,d)) by { reveal(wired); }
}

proof fn run(start: int, g: Gen, m: M, r: int, lo: int, direct: bool, x: Ctx, code: Seq<u32>, c: Snapshot)
    -> (d: Snapshot)
    requires yields(start, g, m, r, lo, direct), starts(start, g, x, code, c), m(x, store(g, x, c)).is_some(),
    ensures lands(g, x, code, c, m(x, store(g, x, c)).unwrap(), d, r, lo, direct), allocation_schedule(x,code,d),
{
    let d=choose |d: Snapshot| #[trigger] lands(g, x, code, c, m(x, store(g, x, c)).unwrap(), d, r, lo, direct);
    allocation_schedule_reached(x,code,c,d);
    d
}

// The emitted code may compute more than the source asks for.
pub(crate) closed spec fn refines(source: M, m: M) -> bool {
    forall |x: Ctx, s: Store| (#[trigger] source(x, s)).is_some() ==> m(x, s) == source(x, s)
}

proof fn weaken(start: int, g: Gen, m: M, source: M, r: int, lo: int, direct: bool)
    requires yields(start, g, m, r, lo, direct), refines(source, m),
    ensures yields(start, g, source, r, lo, direct),
{
    assert forall |x: Ctx, code: Seq<u32>, c: Snapshot| #[trigger] starts(start, g, x, code, c)
        && source(x, store(g, x, c)).is_some() implies
        exists |d: Snapshot| #[trigger] lands(g, x, code, c, source(x, store(g, x, c)).unwrap(), d, r, lo, direct) by {
        let d = run(start, g, m, r, lo, direct, x, code, c);
    }
}

// Drop the direct-write exception only for a scratch destination.
proof fn relax(start: int, g: Gen, m: M, r: int, lo: int, direct: bool, low: int)
    requires yields(start, g, m, r, lo, direct), g.top <= r, low <= lo || lo == 255, direct ==> low <= r,
    ensures yields(start, g, m, r, low, false),
{
    assert forall |x: Ctx, code: Seq<u32>, c: Snapshot| #[trigger] starts(start, g, x, code, c)
        && m(x, store(g, x, c)).is_some() implies
        exists |d: Snapshot| #[trigger] lands(g, x, code, c, m(x, store(g, x, c)).unwrap(), d, r, low, false) by {
        let d = run(start, g, m, r, lo, direct, x, code, c);
        assert(lands(g, x, code, c, m(x, store(g, x, c)).unwrap(), d, r, low, false));
    }
}

pub(crate) type ValueAction = spec_fn(Ctx, Value, Store) -> Option<(Value, Store)>;

pub(crate) closed spec fn acted(m: M, f: ValueAction) -> M {
    |x: Ctx, s: Store| match m(x, s) { Some((v, t)) => f(x, v, t), None => None }
}

pub(crate) closed spec fn unary_action(op: Seq<char>) -> ValueAction {
    |x: Ctx, v: Value, s: Store| match unary(op,v) {
        Some(w) => Some((w, s)),
        None => if op=="#"@ && v is Table && !length_handler(v->Table_0,store_heap(s)) {
            match raw_length_answer(v->Table_0,store_heap(s)) { Some(n) => Some((n,s)), None => None }
        } else if op == "-"@ || op == "~"@ || op == "#"@ {
            request_value(x, Request::Unary(unary_code(op)), seq![v, v], s)
        } else { None },
    }
}

// Append one word that turns the value in src into f of it in dest.
pub(crate) closed spec fn mapped(m: M, f: spec_fn(Ctx, Value) -> Option<Value>) -> M {
    |x: Ctx, s: Store| match m(x, s) {
        Some((v, t)) => match f(x, v) { Some(w) => Some((w, t)), None => None },
        None => None,
    }
}

pub(crate) closed spec fn pushed(a: Gen, b: Gen, w: u32) -> bool {
    a.code.push(w) == b.code && grows(a, b)
}

proof fn write_value(x: Ctx, code: Seq<u32>, d: Snapshot, dest: int, v: Value, pc: int)
    requires
        0 <= d.3 < code.len(), scalar(code[d.3]), 0 <= dest < x.l.regs.len() <= d.0.len(),
        crate::valid(code[d.3], d.0.take(x.l.regs.len() as int), x.l.constants@, d.3, code),
        crate::update(code[d.3], d.0.take(x.l.regs.len() as int), x.l.constants@, code, d.3)
            == d.0.take(x.l.regs.len() as int).update(dest, v),
        crate::next_pc(code[d.3], d.3, d.0.take(x.l.regs.len() as int), x.l.constants@, code) == pc,
    ensures reaches(x.l, code, d, (d.0.update(dest, v), d.1, d.2, pc)),
{
    let n = x.l.regs.len() as int;
    scalar_step(x.l, code, d, d.0.take(n).update(dest, v), pc);
    assert(d.0.take(n).update(dest, v) + d.0.skip(n) =~= d.0.update(dest, v));
}

// A handled operation writes its destination and adopts the resulting heap.
pub(crate) closed spec fn after_value(x:Ctx,d:Snapshot,out:(Value,Store),dest:int,end:int) -> Snapshot {
    (reply_regs(x.l,d,store_heap(out.1)).update(dest,out.0)+out.1.outside,out.1.log,out.1.id,end)
}

pub(crate) closed spec fn completed_value(x: Ctx, code: Seq<u32>, d: Snapshot, s: Store, out: (Value, Store),
                                         dest: int, end: int) -> bool {
    &&& keeps_locals(s,out.1) && out.1.outside.len()==s.outside.len()
    &&& reaches(x.l,code,d,after_value(x,d,out,dest,end))
}

// A direct destination is updated after the reply, even if it is itself
// captured. Other live slots are read back from the current store.
#[verifier::spinoff_prover]
proof fn action_projection(g:Gen,x:Ctx,d:Snapshot,s:Store,out:(Value,Store),dest:int,pc:int)
    requires reflects(g,x,d,s), keeps_locals(s,out.1), s.outside.len()==out.1.outside.len(),
        0<=dest<x.l.regs.len(),
    ensures ({
        let e=after_value(x,d,out,dest,pc);
        &&& frame(x,d,e,x.l.regs.len() as int,dest,true)
        &&& e.0[dest]==out.0
        &&& reflects(g,x,e,if dest<g.top {
            Store { locals:out.1.locals.update(dest,out.0),..out.1 }
        } else { out.1 })
    }),
{
    let n=x.l.regs.len() as int;
    let e=after_value(x,d,out,dest,pc);
    let open=super::super::capture::open_slots(out.1.log);
    let regs=d.0.take(n);
    let h=store_heap(out.1);
    super::super::capture::published(open,out.1.locals);
    super::super::capture::refresh_length(regs,h.open);
    let result=reply_regs(x.l,d,h).update(dest,out.0);
    assert(result.len()==n && e.0.len()==d.0.len() && e.0.skip(n) =~= h.outside);
    assert forall |i:int| 0<=i<n implies #[trigger] e.0[i]==result[i] by {}
    assert forall |i:int| 0<=i<n && i!=dest && !open.contains(i)
        implies #[trigger] e.0[i]==d.0[i] by {
        super::super::capture::refreshed(regs,h.open,i);
    }
    assert(out.1.locals.len()==g.top);
    let live=if dest<g.top {out.1.locals.update(dest,out.0)} else {out.1.locals};
    assert forall |i:int| 0<=i<g.top implies #[trigger] e.0[i]==live[i] by {
        if i!=dest { super::super::capture::refreshed(regs,h.open,i); }
    }
    assert(e.0.take(g.top) =~= live);
}

proof fn land_action(a: Gen, b: Gen, x: Ctx, code: Seq<u32>, c: Snapshot, d: Snapshot, old: (Value, Store),
                     out: (Value, Store), src: int, lo: int, dest: int) -> (e: Snapshot)
    requires
        lands(a, x, code, c, old, d, src, lo, false), grows(a, b), 0 <= dest < x.l.regs.len() <= c.0.len(),
        completed_value(x, code, d, old.1, out, dest, b.code.len() as int),
    ensures lands(b, x, code, c, out, e, dest, lo, true),
{
    let n = x.l.regs.len() as int;
    let e = after_value(x, d, out, dest, b.code.len() as int);
    join(x.l,code,c,d,e);
    action_projection(b,x,d,old.1,out,dest,b.code.len() as int);
    let open=super::super::capture::open_slots(e.1);
    assert forall |i:int| 0<=i<lo && i<n && i!=dest && !open.contains(i)
        implies #[trigger] e.0[i]==c.0[i] by {
        assert(!super::super::capture::open_slots(d.1).contains(i));
        assert(e.0[i]==d.0[i]);
    }
    e
}

proof fn primitive_completed(x: Ctx, code: Seq<u32>, d: Snapshot, v: Value, s: Store, dest: int, end: int)
    requires
        0<=dest<x.l.regs.len()<=d.0.len(), store_heap(s)==heap(x.l,d),
        reaches(x.l,code,d,(d.0.update(dest,v),d.1,d.2,end)),
    ensures completed_value(x, code, d, s, (v, s), dest, end),
{
    let regs=d.0.take(x.l.regs.len() as int);
    let open=super::super::capture::open_slots(d.1);
    super::super::capture::refresh_published(open,d.0);
    super::super::capture::refresh_prefix(d.0,store_heap(s).open,regs.len() as int);
    assert(after_value(x,d,(v,s),dest,end).0 =~= d.0.update(dest,v));
}

pub(crate) closed spec fn unary_code(op: Seq<char>) -> u32 {
    if op == "not"@ { 51 } else if op == "-"@ { 49 } else if op == "~"@ { 50 } else { 52 }
}

pub(crate) closed spec fn unary_meaning(op: Seq<char>, m: M) -> M { acted(m, unary_action(op)) }

proof fn unary_word(start: int, a: Gen, b: Gen, m: M, op: Seq<char>, src: int, lo: int, dest: int, w: u32)
    requires
        0 <= start <= a.code.len(), yields(start, a, m, src, lo, false), pushed(a, b, w),
        word(w, unary_code(op), dest, src, 0, false), dest < b.stack, a.top <= lo,
    ensures yields(start, b, unary_meaning(op, m), dest, lo, true),
{
    unary_step(a, b, op, dest, src);
    step_one(start, a, b, m, unary_action(op), src, lo, dest);
}

// Syntax

pub(crate) closed spec fn bare(e: Expr) -> Expr
    decreases e,
{
    match e { Expr::Paren(inner) => bare(*inner), _ => e }
}

pub(crate) closed spec fn within(out: Expr, e: Expr) -> bool { out == e || decreases_to!(e => out) }

pub(crate) closed spec fn slot(name: Seq<char>, g: Scope) -> Option<usize> { lookup(g.locals, name, g.locals.len()) }

pub(crate) closed spec fn reads_local(e: Expr, g: Scope) -> bool {
    bare(e) is Var && slot(bare(e)->Var_0@, g).is_some()
}

pub(crate) closed spec fn direct(e: Expr, g: Scope) -> bool {
    match e {
        Expr::Nil | Expr::Bool(_) | Expr::Int(_) | Expr::Float(_) | Expr::Bytes(_) | Expr::Function(..) => true,
        Expr::Unary(_, v) => reads_local(*v, g),
        _ => false,
    }
}

pub(crate) closed spec fn truth(e: Expr) -> Option<bool>
    decreases e,
{
    match e {
        Expr::Nil => Some(false),
        Expr::Bool(b) => Some(b),
        Expr::Int(_) | Expr::Float(_) | Expr::Bytes(_) => Some(true),
        Expr::Paren(inner) => truth(*inner),
        Expr::Unary(op, inner) => if op@ == "not"@ {
            match truth(*inner) { Some(b) => Some(!b), None => None }
        } else { None },
        _ => None,
    }
}

pub(crate) closed spec fn stands_for(out: Expr, e: Expr) -> bool {
    forall |g: Scope, x: Ctx, s: Store| (#[trigger] eval(e, g, x, s)).is_some() ==> eval(out, g, x, s) == eval(e, g, x, s)
}

pub(crate) closed spec fn known_truth(e: Expr, b: bool) -> bool {
    forall |g: Scope, x: Ctx, s: Store| (#[trigger] eval(e, g, x, s)).is_some()
        ==> live(eval(e, g, x, s).unwrap().0) == b && eval(e, g, x, s).unwrap().1 == s
}

#[verifier::spinoff_prover]
proof fn leaf_operand_agrees(e:Expr,g:Scope,x:Ctx,s:Store,v:Value,t:Store)
    requires eval(e,g,x,s)==Some((v,t)), operand_syntax(e)==operand_leaf_syntax(e),
        !(e is Unary && e->Unary_0@=="not"@),
    ensures operand_syntax(e).truth.is_some() ==> t==s && live(v)==operand_syntax(e).truth.unwrap(),
        operand_slot(e,g).is_some() ==> operand_slot(e,g).unwrap()<s.locals.len()
            && t==s && v==s.locals[operand_slot(e,g).unwrap() as int],
{
    if let Expr::Var(name)=e {
        if let Some(i)=slot(name@,g) {
            assert(place_of(e,g,x,s)==Some((Ref::Slot(i as int),s)));
        }
    } else if !(e is Nil || e is Bool || e is Bytes) {
        if let Some(k)=folding::unfolded_number(e) {
            folding::folded_is_number(e);
            folding::unfolded_agrees(e,g,x,s,k);
        }
    }
}

#[verifier::spinoff_prover]
proof fn operand_syntax_agrees(e:Expr,g:Scope,x:Ctx,s:Store,v:Value,t:Store)
    requires eval(e,g,x,s)==Some((v,t)),
    ensures operand_syntax(e).truth.is_some() ==> t==s && live(v)==operand_syntax(e).truth.unwrap(),
        operand_slot(e,g).is_some() ==> operand_slot(e,g).unwrap()<s.locals.len()
            && t==s && v==s.locals[operand_slot(e,g).unwrap() as int],
    decreases e,1int,
{
    if operand_syntax(e).truth.is_none() && operand_slot(e,g).is_none() { return; }
    match e {
        Expr::Paren(inner)=>operand_syntax_agrees(*inner,g,x,s,v,t),
        Expr::Unary(op,inner) if op@=="not"@ => {
            let (w,u)=eval(*inner,g,x,s).unwrap();
            operand_syntax_agrees(*inner,g,x,s,w,u);
            assert((v,t)==(Value::Bool(!live(w)),u));
        },
        Expr::Binary(op,l,r,_) if logical(op@) && operand_syntax(*l).truth==Some(op@=="and"@) => {
            let (w,u)=eval(*l,g,x,s).unwrap();
            operand_syntax_agrees(*l,g,x,s,w,u);
            assert(combine_operand(op@,*l,w,*r,g,x,u)==combine(op@,w,*r,g,x,u));
            reveal(combine);
            assert(eval(*r,g,x,s)==Some((v,t)));
            operand_syntax_agrees(*r,g,x,s,v,t);
        },
        Expr::Chain(first,steps) if steps@.len()>0 && operand_prefix(e,steps@.len()) => {
            assert(steps@.take(steps@.len() as int) =~= steps@);
            assert(eval(e,g,x,s)==chained(*first,steps@,g,x,s));
            let rhs=steps@.last().1;
            prefix_operand_agrees(e,steps@.len(),g,x,s,v,t);
            operand_syntax_agrees(rhs,g,x,s,v,t);
        },
        _=>leaf_operand_agrees(e,g,x,s,v,t),
    }
}

proof fn prefix_operand_agrees(e:Expr,i:nat,g:Scope,x:Ctx,s:Store,v:Value,t:Store)
    requires e is Chain, i<=e->Chain_1@.len(), operand_prefix(e,i),
        chained(*e->Chain_0,e->Chain_1@.take(i as int),g,x,s)==Some((v,t)),
    ensures eval(if i==0 {*e->Chain_0} else {e->Chain_1@[i-1].1},g,x,s)==Some((v,t)),
    decreases e,0int,i,
{
    let first=*e->Chain_0;
    let steps=e->Chain_1@;
    if i==0 { assert(steps.take(0) =~= Seq::empty()); }
    else {
        let pre=steps.take((i-1) as int);
        let full=steps.take(i as int);
        assert(full.drop_last() =~= pre);
        assert(full.last()==steps[i-1]);
        let prev=if i==1 {first} else {steps[i-2].1};
        let (a,u)=chained(first,pre,g,x,s).unwrap();
        prefix_operand_agrees(e,(i-1) as nat,g,x,s,a,u);
        operand_syntax_agrees(prev,g,x,s,a,u);
        assert(chained(first,full,g,x,s)==combine(steps[i-1].0@,a,steps[i-1].1,g,x,u));
    }
}

// logical_not can skip its right subtree only at a logical binary. A
// second NOT around a comparison instead emits the comparison's jumps.
pub(crate) closed spec fn negation_tail(e:Expr) -> bool
    decreases e,
{
    match e {
        Expr::Paren(inner) => negation_tail(*inner),
        Expr::Binary(op,l,r,_) if logical(op@) => known_truth(*l,op@=="and"@) && negation_tail(*r),
        Expr::Unary(op,v) if op@=="not"@ => !(bare(*v) is Binary && known(bare(*v)->Binary_0@)),
        _ => true,
    }
}

proof fn not_paren_bare(e:Expr)
    ensures !(bare(e) is Paren), decreases e,
{
    if let Expr::Paren(inner)=e { not_paren_bare(*inner); }
}

proof fn negation_at_bare(e:Expr)
    ensures negation_tail(e)==negation_tail(bare(e)), decreases e,
{
    if let Expr::Paren(inner)=e { negation_at_bare(*inner); }
}

// A folded number is the value of the whole expression.
pub(crate) closed spec fn folds_to(e: Expr, k: Constant) -> bool {
    (k is Int || k is Float) && stands_constant(e,k)
}

proof fn bare_value(e: Expr)
    ensures forall |g: Scope, x: Ctx, s: Store| #[trigger] eval(e, g, x, s) == eval(bare(e), g, x, s),
    decreases e,
{
    if let Expr::Paren(inner) = e {
        bare_value(*inner);
        assert forall |g: Scope, x: Ctx, s: Store| #[trigger] eval(e, g, x, s) == eval(bare(e), g, x, s) by {
            assert(eval(e, g, x, s) == eval(*inner, g, x, s));
        }
    }
}

proof fn truth_value(e: Expr)
    ensures truth(e).is_some() ==> known_truth(e, truth(e).unwrap()),
    decreases e,
{
    if truth(e).is_some() {
        match e {
            Expr::Paren(inner) => truth_value(*inner),
            Expr::Unary(_, inner) => truth_value(*inner),
            _ => {},
        }
        assert forall |g: Scope, x: Ctx, s: Store| (#[trigger] eval(e, g, x, s)).is_some() implies
            live(eval(e, g, x, s).unwrap().0) == truth(e).unwrap() && eval(e, g, x, s).unwrap().1 == s by {
            match e {
                Expr::Paren(inner) => { assert(eval(*inner, g, x, s).is_some()); },
                Expr::Unary(_, inner) => { assert(eval(*inner, g, x, s).is_some()); },
                _ => {},
            }
        }
    }
}
}

verus! {
pub(crate) closed spec fn chained(first: Expr, steps: Seq<(&'static str, Expr)>, g: Scope, x: Ctx, s: Store) -> Option<(Value, Store)> {
    match eval(first, g, x, s) { Some((v, t)) => apply(steps, v, g, x, t), None => None }
}

proof fn apply_prefix(steps: Seq<(&'static str, Expr)>, n: int, v: Value, g: Scope, x: Ctx, s: Store)
    requires 0 <= n <= steps.len(), apply(steps, v, g, x, s).is_some(),
    ensures apply(steps.take(n), v, g, x, s).is_some(),
    decreases steps.len(),
{
    if n < steps.len() {
        apply_prefix(steps.drop_last(), n, v, g, x, s);
        assert(steps.drop_last().take(n) =~= steps.take(n));
    } else { assert(steps.take(n) =~= steps); }
}

pub(crate) closed spec fn reached(e: Expr, first: Expr, steps: Seq<(&'static str, Expr)>, lhs: Expr) -> bool {
    forall |g: Scope, x: Ctx, s: Store| (#[trigger] eval(e, g, x, s)).is_some()
        ==> chained(first, steps, g, x, s) == eval(lhs, g, x, s)
}

proof fn reach_first(e: Expr)
    requires e is Chain,
    ensures reached(e, *e->Chain_0, e->Chain_1@.take(0), *e->Chain_0), decreases_to!(e => *e->Chain_0),
{
    let steps = e->Chain_1@.take(0);
    assert forall |g: Scope, x: Ctx, s: Store| (#[trigger] eval(e, g, x, s)).is_some() implies
        chained(*e->Chain_0, steps, g, x, s) == eval(*e->Chain_0, g, x, s) by {}
}

proof fn reach_next(e: Expr, i: int, lhs: Expr, conjunction: bool)
    requires
        e is Chain, 0 <= i < e->Chain_1.len(), reached(e, *e->Chain_0, e->Chain_1@.take(i), lhs),
        known_truth(lhs, conjunction),
        e->Chain_1@[i].0@ == (if conjunction { "and"@ } else { "or"@ }),
    ensures
        reached(e, *e->Chain_0, e->Chain_1@.take(i + 1), e->Chain_1@[i].1),
        decreases_to!(e => e->Chain_1@[i].1),
{
    broadcast use vstd::std_specs::vec::group_vec_axioms;
    let steps = e->Chain_1@;
    words();
    assert(steps.take(i + 1).drop_last() =~= steps.take(i));
    assert forall |g: Scope, x: Ctx, s: Store| (#[trigger] eval(e, g, x, s)).is_some() implies
        chained(*e->Chain_0, steps.take(i + 1), g, x, s) == eval(steps[i].1, g, x, s) by {
        let (v, t) = eval(*e->Chain_0, g, x, s).unwrap();
        apply_prefix(steps, i, v, g, x, t);
        let (w, u) = eval(lhs, g, x, s).unwrap();
        assert(apply(steps.take(i), v, g, x, t) == Some((w, u)));
        assert(steps.take(i + 1).last() == steps[i]);
        assert(apply(steps.take(i + 1), v, g, x, t) == combine(steps[i].0@, w, steps[i].1, g, x, u));
        assert(eval(steps[i].1, g, x, u) == combine(steps[i].0@, w, steps[i].1, g, x, u));
    }
    let step = e->Chain_1[i];
    assert(decreases_to!(e->Chain_1 => step));
}

proof fn reach_end(e: Expr, lhs: Expr)
    requires e is Chain, reached(e, *e->Chain_0, e->Chain_1@.take(e->Chain_1.len() as int), lhs),
    ensures stands_for(lhs, e),
{
    let steps = e->Chain_1@;
    assert(steps.take(steps.len() as int) =~= steps);
    assert forall |g: Scope, x: Ctx, s: Store| (#[trigger] eval(e, g, x, s)).is_some() implies
        eval(lhs, g, x, s) == eval(e, g, x, s) by {
        assert(chained(*e->Chain_0, steps, g, x, s) == eval(e, g, x, s));
    }
}

proof fn truth_of_bare(e: Expr, inner: Expr, b: bool)
    requires stands_for(inner, e), known_truth(inner, b),
    ensures known_truth(e, b),
{
    assert forall |g: Scope, x: Ctx, s: Store| (#[trigger] eval(e, g, x, s)).is_some() implies
        live(eval(e, g, x, s).unwrap().0) == b && eval(e, g, x, s).unwrap().1 == s by {
        assert(eval(inner, g, x, s).is_some());
    }
}

proof fn truth_of_not(e: Expr, b: bool)
    requires e is Unary, e->Unary_0@ == "not"@, known_truth(*e->Unary_1, b),
    ensures known_truth(e, !b),
{
    assert forall |g: Scope, x: Ctx, s: Store| (#[trigger] eval(e, g, x, s)).is_some() implies
        live(eval(e, g, x, s).unwrap().0) == !b && eval(e, g, x, s).unwrap().1 == s by {
        assert(eval(*e->Unary_1, g, x, s).is_some());
    }
}

proof fn stands_trans(c: Expr, b: Expr, a: Expr)
    requires stands_for(c, b), stands_for(b, a),
    ensures stands_for(c, a),
{
    assert forall |g: Scope, x: Ctx, s: Store| (#[trigger] eval(a, g, x, s)).is_some() implies
        eval(c, g, x, s) == eval(a, g, x, s) by { assert(eval(b, g, x, s).is_some()); }
}

proof fn stands_bare(e: Expr)
    ensures stands_for(bare(e), e),
{
    bare_value(e);
}

// Skipping a literal left operand keeps the value of the right one.
proof fn stands_right(e: Expr, conjunction: bool)
    requires
        e is Binary, known_truth(*e->Binary_1, conjunction),
        e->Binary_0@ == (if conjunction { "and"@ } else { "or"@ }),
    ensures stands_for(*e->Binary_2, e),
{
    words();
    assert forall |g: Scope, x: Ctx, s: Store| (#[trigger] eval(e, g, x, s)).is_some() implies
        eval(*e->Binary_2, g, x, s) == eval(e, g, x, s) by {
        assert(eval(*e->Binary_1, g, x, s).is_some());
        let (v, t) = eval(*e->Binary_1, g, x, s).unwrap();
        let op=e->Binary_0@;
        let (left,right)=(*e->Binary_1,*e->Binary_2);
        assert(eval(e,g,x,s)==combine_operand(op,left,v,right,g,x,t));
        assert(logical(op));
        assert(combine_operand(op,left,v,right,g,x,t)==combine(op,v,right,g,x,t)) by { reveal(combine_operand); }
        assert(eval(*e->Binary_2, g, x, t) == combine(e->Binary_0@, v, *e->Binary_2, g, x, t));
    }
}

// Distinct operator spellings.
proof fn words()
    ensures
        "and"@ != "or"@, "=="@ != "~="@, "not"@ != "-"@, "not"@ != "~"@, "not"@ != "#"@, "-"@ != "~"@, "-"@ != "#"@, "~"@ != "#"@,
        event("and"@).is_none(), event("or"@).is_none(), event(".."@).is_none(),
        !known("and"@), !known("or"@), !known(".."@), !logical(".."@),
        forall |op: Seq<char>| known(op) ==> #[trigger] event(op).is_none() && !logical(op),
{
    reveal_strlit("and"); reveal_strlit("or"); reveal_strlit("not"); reveal_strlit("#"); reveal_strlit("..");
    reveal_strlit("+"); reveal_strlit("-"); reveal_strlit("*"); reveal_strlit("%"); reveal_strlit("^");
    reveal_strlit("/"); reveal_strlit("//"); reveal_strlit("&"); reveal_strlit("|"); reveal_strlit("~");
    reveal_strlit("<<"); reveal_strlit(">>"); reveal_strlit("=="); reveal_strlit("~="); reveal_strlit("<");
    reveal_strlit("<="); reveal_strlit(">"); reveal_strlit(">=");
    assert("-"@[0] == '-' && "~"@[0] == '~' && "#"@[0] == '#' && "+"@[0] == '+' && "*"@[0] == '*');
    assert("%"@[0] == '%' && "^"@[0] == '^' && "/"@[0] == '/' && "&"@[0] == '&' && "|"@[0] == '|');
    assert("//"@[0] == '/' && "<<"@[0] == '<' && ">>"@[0] == '>' && ".."@[0] == '.' && "or"@[0] == 'o');
    assert("=="@[0] != "~="@[0]);
    assert("=="@[0] == '=' && "~="@[0] == '~' && "<="@[0] == '<' && ">="@[0] == '>' && "<"@[0] == '<');
    assert(">"@[0] == '>' && "<<"@[1] == '<' && ">>"@[1] == '>' && "<="@[1] == '=' && ">="@[1] == '=');
}
}

verus! {
// Composition

proof fn grown(a: Gen, b: Gen, c: Gen)
    requires grows(a, b), grows(b, c),
    ensures grows(a, c),
{
    assert forall |i: int| 0 <= i < a.code.len() implies #[trigger] c.code[i] == a.code[i] by { assert(b.code[i] == a.code[i]); }
    assert forall |i: int| 0 <= i < a.constants.len() implies #[trigger] c.constants[i] == a.constants[i] by {
        assert(b.constants[i] == a.constants[i]);
    }
    assert forall |i: int| 0 <= i < a.captured.len() implies #[trigger] c.captured[i] == a.captured[i] by {
        assert(b.captured[i] == a.captured[i]);
    }
    closure_lowering::closure_extensions_join(a,b,c);
}

proof fn kept(a: Gen, b: Gen)
    requires
        sane(a), prefix(a.code, b.code), a.constants == b.constants, a.index == b.index, a.hashed == b.hashed,
        a.captured == b.captured, a.outer == b.outer,
        a.scope == b.scope, a.top == b.top, a.stack <= b.stack <= 255, a.exits == b.exits,
        lowered_frame::frame_covers(b.code,b.stack), a.children==b.children, closure_lowering::closure_extension(a,b), a.goto_sites==b.goto_sites,
    ensures grows(a,b),
{
    assert forall |i:int| 0<=i<b.children.len() implies lowered_frame::framed(#[trigger] b.children[i])
        && lowered_frame::capture_fits(b.children[i],b.stack) by {
        assert(a.children[i]==b.children[i]);
    }
}

proof fn same(a: Gen)
    requires sane(a),
    ensures grows(a, a),
{
    closure_lowering::unchanged_closures(a,a);
}

pub(crate) closed spec fn emits(a: Gen, b: Gen, e: Expr, r: int, lo: int, direct: bool) -> bool {
    yields(a.code.len() as int, b, meaning(e, a.scope), r, lo, direct)
}

pub(crate) closed spec fn expression_emitted(a:Gen,b:Gen,e:Expr,dest:int) -> bool {
    &&& grows(a,b) && dest<255 && dest<b.stack
    &&& a.top<=dest ==> emits(a,b,e,dest,dest,false)
    &&& a.top<=dest && (e matches Expr::Binary(_,_,_,Some(_))) ==> emits(a,b,without_binary_span(e),dest,dest,false)
    &&& table_lowering::table_expr(e) ==> table_lowering::placed_table(a,b,e,dest)
    &&& (e is Index || e is Vararg) ==> tail_reached(a,b,e,dest,b.code.len()-1)
    &&& direct(e,a.scope) ==> emits(a,b,e,dest,255,true)
    &&& e is Float ==> float_words(b,a.code.len() as int,dest,e->Float_0.to_bits_spec())
    &&& e is Table ==> {
        let fs=e->Table_0@;
        &&& table_lowering::constructor_header(a,b,fs,dest)
        &&& table_lowering::contextual_table(a,b,e,dest)
        &&& !table_lowering::open_field(fs) ==> table_lowering::constructed(a,b,fs,dest)
    }
}

pub(crate) closed spec fn result_suffix(b:Gen,dest:int,at:int) -> bool {
    &&& 0<=at<b.code.len() && a_of(b.code[at])==dest && retarget::result_word(b.code[at])
    &&& b.code.len()==at+if 21<=tag(b.code[at])<=45 {2int} else {1int}
    &&& forall |i:int| at<i<b.code.len() ==> fallback_word(#[trigger] b.code[i])
}

pub(crate) closed spec fn tail_for(start:int,b:Gen,m:M,dest:int,at:int) -> bool {
    &&& 0<=start<=at && result_suffix(b,dest,at)
    &&& forall |x:Ctx,code:Seq<u32>,s:Snapshot| #[trigger] starts(start,b,x,code,s)
        && m(x,store(b,x,s)).is_some() ==>
        exists |n:nat| #[trigger] retarget::replied_prefix_to(x.l,code,s,at,n).is_some()
}

pub(crate) closed spec fn tail_reached(a:Gen,b:Gen,e:Expr,dest:int,at:int) -> bool {
    a.top==b.top && tail_for(a.code.len() as int,b,meaning(e,a.scope),dest,at)
}

proof fn narrow_tail(start:int,b:Gen,m:M,source:M,dest:int,at:int)
    requires tail_for(start,b,m,dest,at),refines(source,m),
    ensures tail_for(start,b,source,dest,at),
{
    assert forall |x:Ctx,code:Seq<u32>,s:Snapshot| #[trigger] starts(start,b,x,code,s)
        && source(x,store(b,x,s)).is_some() implies
        exists |n:nat| #[trigger] retarget::replied_prefix_to(x.l,code,s,at,n).is_some() by {
        assert(m(x,store(b,x,s)).is_some());
    }
}

#[verifier::spinoff_prover]
proof fn finish_binary_emission(a:Gen,m:Gen,b:Gen,e:Expr,dest:int)
    requires e is Binary, extended(a,m), grows(m,b), a.top<=dest<b.stack, dest<255,
        emits(m,b,e,dest,dest,false),
        event(e->Binary_0@).is_some() ==> tail_reached(m,b,e,dest,b.code.len()-2)
            && statement::raised::arithmetic_faults(m,b,e,dest),
        known(e->Binary_0@) || logical(e->Binary_0@) ==> statement::raised::faults(m,b,e,dest,dest,false),
    ensures expression_emitted(a,b,e,dest), statement::raised::faults(a,b,e,dest,dest,false),
        event(e->Binary_0@).is_some() ==> tail_reached(a,b,e,dest,b.code.len()-2),
{
    grown(a,m,b);
    if event(e->Binary_0@).is_some() {
        tail_same_entry(a,m,b,e,dest,b.code.len()-2);
        statement::raised::rebase_arithmetic_fault(a,m,b,e,dest);
        statement::raised::finish_arithmetic_fault(a,b,e,dest);
    } else if known(e->Binary_0@) || logical(e->Binary_0@) {
        same(b);
        statement::raised::extend_operand_fault(a,m,b,b,e,dest,dest);
    } else { statement::raised::no_expression_fault(a,b,e,dest,dest,false); }
    if e matches Expr::Binary(_,_,_,Some(_)) { binary_span_erasure(a,b,e,dest); }
}

proof fn tail_same_entry(a:Gen,m:Gen,b:Gen,e:Expr,dest:int,at:int)
    requires grows(a,m), a.code==m.code, tail_reached(m,b,e,dest,at),
    ensures tail_reached(a,b,e,dest,at),
{}

proof fn tail_after_value(a:Gen,m:Gen,b:Gen,source:M,dest:int,prefix_value:M,r:int,lo:int)
    requires grows(a,m), grows(m,b), result_suffix(b,dest,m.code.len() as int),
        yields(a.code.len() as int,m,prefix_value,r,lo,false),
        forall |x:Ctx,s:Store| (#[trigger] source(x,s)).is_some() ==> prefix_value(x,s).is_some(),
    ensures tail_for(a.code.len() as int,b,source,dest,m.code.len() as int),
{
    let start=a.code.len() as int;
    let at=m.code.len() as int;
    assert forall |x:Ctx,code:Seq<u32>,c:Snapshot| #[trigger] starts(start,b,x,code,c)
        && source(x,store(b,x,c)).is_some() implies
        exists |n:nat| #[trigger] retarget::replied_prefix_to(x.l,code,c,at,n).is_some() by {
        earlier(start,m,b,x,code,c);
        assert(code[at]==b.code[at]);
        let probe=retarget::tail_probe(code,at);
        retarget::probe_starts(start,m,x,code,c,at);
        let d=run(start,m,prefix_value,r,lo,false,x,probe,c);
        retarget::lift_probe(x.l,code,c,at,d);
    }
}

pub(crate) proof fn equivalent_operand(a: Gen, b: Gen, target: Expr, original: Expr, dest: int)
    requires stands_for(target, original), emits(a, b, target, dest, dest, false),
    ensures emits(a, b, original, dest, dest, false),
{
    assert forall |x: Ctx, code: Seq<u32>, c: Snapshot|
        #[trigger] starts(a.code.len() as int, b, x, code, c)
        && meaning(original, a.scope)(x, store(b, x, c)).is_some()
        implies exists |d: Snapshot| #[trigger] lands(b, x, code, c,
            meaning(original, a.scope)(x, store(b, x, c)).unwrap(), d, dest, dest, false) by {
        assert(meaning(target, a.scope)(x, store(b, x, c))
            == meaning(original, a.scope)(x, store(b, x, c)));
    }
}

proof fn fixed_arg(a: Gen, m: Gen, b: Gen, dest: int)
    requires grows(a, m), a.code == m.code, 0 <= dest < m.stack, a.top<=dest,
        emitted(m, b, 80, dest, m.scope.fixed, 2, m.scope.flags == 2),
    ensures grows(a, b), emits(a, b, Expr::Vararg, dest, dest, false),
        tail_reached(a,b,Expr::Vararg,dest,b.code.len()-1),
{
    grown(a, m, b);
    assert(word(b.code.last(),80,dest,m.scope.fixed,2,m.scope.flags==2));
    retarget::immediate_tail(a,b,meaning(Expr::Vararg,a.scope),dest);
    let start = a.code.len() as int;
    assert forall |x: Ctx, code: Seq<u32>, c: Snapshot| #[trigger] starts(start, b, x, code, c)
        && eval(Expr::Vararg, a.scope, x, store(b, x, c)).is_some() implies
        exists |d: Snapshot| #[trigger] lands(b, x, code, c, eval(Expr::Vararg, a.scope, x, store(b, x, c)).unwrap(),
            d, dest, dest, false) by {
        let w = code[c.3];
        let vs = extra_values(a.scope, x.l, store(b, x, c)).unwrap();
        let v = first_result(vs);
        assert(word(w, 80, dest, m.scope.fixed, 2, m.scope.flags == 2));
        assert(x.l.hidden || b.scope.flags == 2);
        assert(0 < c.3 < code.len() && 0 <= dest < x.l.regs.len() <= c.0.len());
        prepared_args(b, x, c, w, vs);
        assert(super::variadic::valid(&x.l, c.0, c.1, w, c.3, code));
        assert(valid(&x.l, c.0, c.1, c.2, c.3, code));
        assert(super::variadic::padded(vs, 0) == v);
        super::variadic::one_value(&x.l, c.0, c.1, w, vs);
        once(x.l, code, c);
        landed(b, x, code, c, start, dest, v);
        let d: Snapshot = (c.0.update(dest, v), c.1, c.2, b.code.len() as int);
        let out = eval(Expr::Vararg, a.scope, x, store(b, x, c)).unwrap();
        assert(out == (v, store(b, x, c)));
        assert(lands(b, x, code, c, out, d, dest, dest, false));
    }
}

proof fn hidden_lookup(a: Gen, m: Gen, b: Gen, e: Expr, table: Expr, key: Expr, dest: int)
    requires grows(a, m), hidden(table, a.scope), a.top <= dest < m.stack,
        e matches Expr::Index(t, k) && *t == table && *k == key,
        emits(a, m, key, dest, dest, false), emitted(m, b, 81, dest, m.scope.fixed, dest, false),
    ensures grows(a, b), emits(a, b, e, dest, dest, false),
        tail_reached(a,b,e,dest,b.code.len()-1),
{
    grown(a, m, b);
    let start = a.code.len() as int;
    assert(word(b.code.last(),81,dest,m.scope.fixed,dest,false));
    tail_after_value(a,m,b,meaning(e,a.scope),dest,meaning(key,a.scope),dest,dest);
    assert forall |x: Ctx, code: Seq<u32>, c: Snapshot| #[trigger] starts(start, b, x, code, c)
        && eval(e, a.scope, x, store(b, x, c)).is_some() implies
        exists |f: Snapshot| #[trigger] lands(b, x, code, c, eval(e, a.scope, x, store(b, x, c)).unwrap(),
            f, dest, dest, false) by {
        earlier(start, m, b, x, code, c);
        let out = eval(key, a.scope, x, store(m, x, c)).unwrap();
        let d = choose |d: Snapshot| #[trigger] lands(m, x, code, c, out, d, dest, dest, false);
        let w = code[d.3];
        let v = super::variadic::indexed(&x.l, out.0);
        assert(word(w, 81, dest, m.scope.fixed, dest, false) && d.3 > 0);
        assert(valid(&x.l, d.0, d.1, d.2, d.3, code));
        super::variadic::indexed_value(&x.l, d.0, d.1, w);
        once(x.l, code, d);
        reflected_heap(m,x,d,out.1);
        primitive_completed(x, code, d, v, out.1, dest, b.code.len() as int);
        let f = land_action(m, b, x, code, c, d, out, (v, out.1), dest, dest, dest);
        let result = eval(e, a.scope, x, store(b, x, c)).unwrap();
        assert(result == (v, out.1));
        assert(lands(b, x, code, c, result, f, dest, dest, false));
    }
}

pub(crate) closed spec fn constant(k: Constant) -> M { |x: Ctx, s: Store| Some((constant_value(k, x.l), s)) }

pub(crate) closed spec fn negation(m: M) -> M { unary_meaning("not"@, m) }

// Where an operand ended up. A local stays where it is, so nothing
// below the frontier was written. Any other value is in the slot at lo.
pub(crate) closed spec fn placed(a: Gen, b: Gen, e: Expr, r: int, lo: int, next: int) -> bool {
    &&& yields(a.code.len() as int, b, meaning(e, a.scope), r, if next == lo { 255 } else { lo }, false)
    &&& if next == lo { 0 <= r < a.top } else { next == lo + 1 && r == lo && a.top <= lo && r < b.stack }
    &&& operand_index(e,a.scope)==if next==lo {r} else {-1}
}

// Both result forms of a rule that reads one operand.
pub(crate) closed spec fn finished(a: Gen, b: Gen, m: M, dest: int, local: bool) -> bool {
    &&& a.top <= dest ==> yields(a.code.len() as int, b, m, dest, dest, false)
    &&& local ==> yields(a.code.len() as int, b, m, dest, 255, true)
}

proof fn settle(a: Gen, b: Gen, e: Expr, dest: int, lo: int, direct: bool)
    requires emits(a, b, e, dest, lo, direct), b.top <= dest <= lo,
    ensures emits(a, b, e, dest, dest, false),
{
    relax(a.code.len() as int, b, meaning(e, a.scope), dest, lo, direct, dest);
}

// A register write straight from the start of the range.
proof fn landed(b: Gen, x: Ctx, code: Seq<u32>, c: Snapshot, start: int, dest: int, v: Value)
    requires
        starts(start, b, x, code, c), 0 <= b.top, 0 <= dest < b.stack,
        reaches(x.l, code, c, (c.0.update(dest, v), c.1, c.2, b.code.len() as int)),
    ensures lands(b, x, code, c, (v, store(b, x, c)), (c.0.update(dest, v), c.1, c.2, b.code.len() as int), dest, 255, true),
{
    let d:Snapshot=(c.0.update(dest,v),c.1,c.2,b.code.len() as int);
    assert(d.0.skip(x.l.regs.len() as int) =~= c.0.skip(x.l.regs.len() as int));
    assert(d.0.take(b.top) =~= if dest<b.top { c.0.take(b.top).update(dest,v) } else { c.0.take(b.top) });
}

pub(crate) closed spec fn stands_constant(e: Expr, k: Constant) -> bool {
    forall |g: Scope, x: Ctx, s: Store| (#[trigger] eval(e, g, x, s)).is_some()
        ==> eval(e, g, x, s) == Some((constant_value(k, x.l), s))
}

proof fn small_loaded(a: Gen, b: Gen, value: Constant, dest: int)
    requires
        pushed(a, b, b.code.last()), 0 <= dest < a.stack, a_of(b.code.last()) == dest,
        value is Int ==> tag(b.code.last()) == 1 && bx_of(b.code.last()) == value->Int_0 + 65535,
        value is Float ==> tag(b.code.last()) == 2 && immediate_float(value->Float_0.to_bits_spec())
            == Some((bx_of(b.code.last()) - 65535) as i64),
        value is Int || value is Float,
    ensures yields(a.code.len() as int, b, constant(value), dest, 255, true),
{
    {
        let start = a.code.len() as int;
        assert forall |x: Ctx, code: Seq<u32>, c: Snapshot| #[trigger] starts(start, b, x, code, c) implies
            exists |d: Snapshot| #[trigger] lands(b, x, code, c, constant(value)(x, store(b, x, c)).unwrap(), d, dest, 255, true) by {
            assert(code[c.3] == b.code[c.3]);
            let v = constant_value(value, x.l);
            write_value(x, code, c, dest, v, c.3 + 1);
            landed(b, x, code, c, start, dest, v);
            assert(lands(b, x, code, c, constant(value)(x, store(b, x, c)).unwrap(),
                (c.0.update(dest, v), c.1, c.2, b.code.len() as int), dest, 255, true));
        }
    }
}

proof fn pool_loaded(a: Gen, mid: Gen, b: Gen, value: Constant, index: int, dest: int)
    requires
        sane(a), extended(a, mid), 0 <= index < mid.constants.len(), same_constant(mid.constants[index], value),
        index_load(mid, b, dest, index), dest < a.stack,
    ensures grows(a, b), yields(a.code.len() as int, b, constant(value), dest, 255, true),
        pool_consumers::selected_at(b,a.code.len() as int,pool_consumers::PoolUse::Load,value),
{
    grown(a, mid, b);
    assert(b.constants[index]==mid.constants[index]);
    pool_consumers::certify_load(mid,b,dest,index,value);
    {
        let start = a.code.len() as int;
        assert forall |x: Ctx, code: Seq<u32>, c: Snapshot| #[trigger] starts(start, b, x, code, c) implies
            exists |d: Snapshot| #[trigger] lands(b, x, code, c, constant(value)(x, store(b, x, c)).unwrap(), d, dest, 255, true) by {
            assert(code[c.3] == b.code[c.3]);
            if b.code.len() == start + 2 { assert(code[c.3 + 1] == b.code[c.3 + 1]); }
            let v = constant_value(value, x.l);
            assert(b.constants[index] == mid.constants[index]);
            pool_consumers::load_index(mid,b,code,dest,index);
            pool_consumers::read_pool(b,x,code,c.3,pool_consumers::PoolUse::Load,index,value);
            write_value(x, code, c, dest, v, b.code.len() as int);
            landed(b, x, code, c, start, dest, v);
            assert(lands(b, x, code, c, constant(value)(x, store(b, x, c)).unwrap(),
                (c.0.update(dest, v), c.1, c.2, b.code.len() as int), dest, 255, true));
        }
    }
}

proof fn folded_load(a: Gen, begin: Gen, b: Gen, e: Expr, k: Constant, dest: int)
    requires
        grows(a, begin), a.code == begin.code, grows(begin, b), stands_constant(e, k) || folds_to(e, k), dest < 255,
        yields(begin.code.len() as int, b, constant(k), dest, 255, true),
        pool_consumers::pool_index(b.code,a.code.len() as int,pool_consumers::PoolUse::Load).is_some()
            ==> pool_consumers::selected_at(b,a.code.len() as int,pool_consumers::PoolUse::Load,k),
    ensures grows(a, b), emits(a, b, e, dest, 255, true), a.top <= dest ==> emits(a, b, e, dest, dest, false),
        pool_consumers::pool_index(b.code,a.code.len() as int,pool_consumers::PoolUse::Load).is_some()
            ==> pool_consumers::selected_source_at(b,a.code.len() as int,pool_consumers::PoolUse::Load,e),
{
    grown(a, begin, b);
    if pool_consumers::pool_index(b.code,a.code.len() as int,pool_consumers::PoolUse::Load).is_some() {
        if folds_to(e,k) { literal_constant(e,k); }
        pool_consumers::certify_source(b,a.code.len() as int,pool_consumers::PoolUse::Load,e,k);
    }
    let m = meaning(e, a.scope);
    assert forall |x: Ctx, s: Store| (#[trigger] m(x, s)).is_some() implies constant(k)(x, s) == m(x, s) by {
        assert(eval(e, a.scope, x, s).is_some());
    }
    weaken(a.code.len() as int, b, constant(k), m, dest, 255, true);
    if a.top<=dest { settle(a, b, e, dest, 255, true); }
}

proof fn simple_load(a: Gen, begin: Gen, b: Gen, e: Expr, dest: int)
    requires
        grows(a, begin), a.code == begin.code, dest < begin.stack,
        emitted(begin, b, if e is Nil { 8 } else if e == Expr::Bool(true) { 7 } else { 5 }, dest, 0, 0, false),
        e is Nil || e is Bool,
    ensures grows(a, b), emits(a, b, e, dest, 255, true), a.top <= dest ==> emits(a, b, e, dest, dest, false),
{
    grown(a, begin, b);
    let start = a.code.len() as int;
    let m = meaning(e, a.scope);
    assert forall |x: Ctx, code: Seq<u32>, c: Snapshot| #[trigger] starts(start, b, x, code, c)
        && m(x, store(b, x, c)).is_some() implies
        exists |d: Snapshot| #[trigger] lands(b, x, code, c, m(x, store(b, x, c)).unwrap(), d, dest, 255, true) by {
        assert(code[c.3] == b.code[c.3]);
        let v = m(x, store(b, x, c)).unwrap().0;
        let regs = c.0.take(x.l.regs.len() as int);
        reveal_with_fuel(cleared, 2);
        assert(e is Nil ==> cleared(regs, dest, 1) =~= regs.update(dest, Value::Nil));
        write_value(x, code, c, dest, v, c.3 + 1);
        landed(b, x, code, c, start, dest, v);
        assert(lands(b, x, code, c, m(x, store(b, x, c)).unwrap(),
            (c.0.update(dest, v), c.1, c.2, b.code.len() as int), dest, 255, true));
    }
    if a.top<=dest { settle(a, b, e, dest, 255, true); }
}

proof fn indexed_primitive_load(a:Gen,b:Gen,k:Constant,dest:int)
    requires sane(a), dest<a.stack,
        k is Nil || k is Bool,
        emitted(a,b,if k is Nil {8} else if k==Constant::Bool(true) {7} else {5},dest,0,0,false),
    ensures grows(a,b), yields(a.code.len() as int,b,constant(k),dest,255,true),
{
    let e=if k is Nil {Expr::Nil} else {Expr::Bool(k->Bool_0)};
    same(a);
    simple_load(a,a,b,e,dest);
    let source=meaning(e,a.scope);
    assert forall |x:Ctx,s:Store| #[trigger] constant(k)(x,s).is_some()
        implies source(x,s)==constant(k)(x,s) by {
        assert(eval(e,a.scope,x,s)==source(x,s));
    }
    weaken(a.code.len() as int,b,source,constant(k),dest,255,true);
}

proof fn parenthesized(a: Gen, begin: Gen, b: Gen, e: Expr, dest: int)
    requires
        grows(a, begin), a.code == begin.code, grows(begin, b), e is Paren,
        a.top <= dest ==> emits(begin, b, *e->Paren_0, dest, dest, false),
    ensures grows(a, b), a.top <= dest ==> emits(a, b, e, dest, dest, false),
{
    grown(a, begin, b);
    if a.top <= dest {
        let m = meaning(*e->Paren_0, a.scope);
        assert forall |x: Ctx, s: Store| (#[trigger] meaning(e, a.scope)(x, s)).is_some() implies
            m(x, s) == meaning(e, a.scope)(x, s) by {}
        weaken(a.code.len() as int, b, m, meaning(e, a.scope), dest, dest, false);
    }
}

// Ordinary evaluation has no result-window argument, even when the
// parenthesized operand allocates a table or a function identity.
proof fn parenthesized_allocations(table:Expr,child:Expr,g:Scope,x:Ctx,s:Store)
    requires table is Paren, *table->Paren_0 is Table, (*table->Paren_0)->Table_0@==seq![(None,Expr::Int(1))],
        child is Paren, *child->Paren_0 is Function, s.id<usize::MAX, s.log.len()<usize::MAX,
        super::super::capture::open_below(child_prototype::source_closure_log(x,s.id,s.log),s.locals.len() as int),
    ensures eval(table,g,x,s)==Some((Value::Table(s.id),Store {
            log:s.log.push(Entry::Write {at:Address {table:s.id,key:Value::Int(1)},value:Value::Int(1)}),
            id:(s.id+1) as usize,..s })),
        eval(child,g,x,s)==child_prototype::make_source_closure(x,s), eval(child,g,x,s).is_some(),
{
    table_lowering::singleton_table_value((*table->Paren_0)->Table_0@,g,x,s,1);
    reveal_with_fuel(eval,2);
}

// Locals

proof fn slot_below(g: Gen, name: Seq<char>)
    requires sane(g), slot(name, g.scope).is_some(),
    ensures slot(name, g.scope).unwrap() < g.top,
{
    lowering::newest(g.scope.locals, name, g.scope.locals.len());
}

proof fn bare_local(g: Gen, e: Expr, name: Seq<char>, reg: int, lo: int)
    requires
        sane(g), slot(name, g.scope) == Some(reg as usize), 0 <= reg <= usize::MAX,
        operand_slot(e,g.scope)==Some(reg as usize),
        exists |v: Expr| v is Var && v->Var_0@ == name && #[trigger] stands_for(v, e),
    ensures placed(g, g, e, reg, lo, lo),
{
    let v = choose |v: Expr| v is Var && v->Var_0@ == name && #[trigger] stands_for(v, e);
    slot_below(g, name);
    let m = meaning(e, g.scope);
    let start = g.code.len() as int;
    assert forall |x: Ctx, code: Seq<u32>, c: Snapshot| #[trigger] starts(start, g, x, code, c)
        && m(x, store(g, x, c)).is_some() implies
        exists |d: Snapshot| #[trigger] lands(g, x, code, c, m(x, store(g, x, c)).unwrap(), d, reg, 255, false) by {
        let s = store(g, x, c);
        assert(eval(e, g.scope, x, s).is_some());
        assert(eval(v, g.scope, x, s) == eval(e, g.scope, x, s));
        assert(binding(name, g.scope.locals, x, s) == Some(Ref::Slot(reg)));
        assert(place_of(v, g.scope, x, s) == Some((Ref::Slot(reg), s)));
        assert(eval(v, g.scope, x, s) == Some((s.locals[reg], s)));
        stay(x.l, code, c);
        assert(lands(g, x, code, c, m(x, s).unwrap(), c, reg, 255, false));
    }
}

proof fn local_found(e: Expr, out: Expr, g: Gen)
    requires !(bare(e) is Binary || bare(e) is Chain) ==> out == bare(e), reads_local(e, g.scope),
    ensures out == bare(e), out is Var, slot(out->Var_0@, g.scope).is_some(),
{
}

// One more operand after the first

// A reused local is read by the eventual instruction, not snapshotted
// before the next operand. A temporary retains the earlier value.
closed spec fn operand_value(s:Store,slot:int,held:Value) -> Value {
    if 0<=slot<s.locals.len() { s.locals[slot] } else { held }
}

pub(crate) closed spec fn paired(start: int, g: Gen, m1: M, m2: M, r1: int, r2: int, lo: int) -> bool {
    forall |x: Ctx, code: Seq<u32>, c: Snapshot| #[trigger] starts(start, g, x, code, c) ==>
        match m1(x, store(g, x, c)) {
            None => true,
            Some((v, s)) => match m2(x, s) {
                None => true,
                Some(out) => exists |d: Snapshot| #[trigger] lands(g, x, code, c, out, d, r2, lo, false)
                    && 0<=r1<x.l.regs.len() && d.0[r1]==operand_value(out.1,r1,v),
            },
        }
}

proof fn pair(start: int, a: Gen, b: Gen, m1: M, m2: M, r1: int, r2: int, lo1: int, lo2: int, lo: int)
    requires
        0 <= start <= a.code.len(), yields(start, a, m1, r1, lo1, false), grows(a, b),
        yields(a.code.len() as int, b, m2, r2, lo2, false), a.top <= lo1 || lo1 == 255, lo <= lo1 || lo1 == 255, lo <= lo2 || lo2 == 255,
        r1 < lo2 || (r1 < a.top && lo2 == 255),
    ensures paired(start, b, m1, m2, r1, r2, lo),
{
    assert forall |x: Ctx, code: Seq<u32>, c: Snapshot| #[trigger] starts(start, b, x, code, c)
        && m1(x, store(b, x, c)).is_some() && m2(x, m1(x, store(b, x, c)).unwrap().1).is_some() implies
        exists |d: Snapshot| #[trigger] lands(b, x, code, c, m2(x, m1(x, store(b, x, c)).unwrap().1).unwrap(), d, r2, lo, false)
            && 0<=r1<x.l.regs.len() && d.0[r1]==operand_value(m2(x,m1(x,store(b,x,c)).unwrap().1).unwrap().1,
                r1,m1(x,store(b,x,c)).unwrap().0) by {
        earlier(start, a, b, x, code, c);
        let one = m1(x, store(b, x, c)).unwrap();
        let d = run(start, a, m1, r1, lo1, false, x, code, c);
        resume(start, a, b, x, code, c, one, d, r1, lo1);
        let e = run(a.code.len() as int, b, m2, r2, lo2, false, x, code, d);
        join(x.l,code,c,d,e);
        let n=x.l.regs.len() as int;
        let bound=if lo<n {lo} else {n};
        compose_frame(x,c,d,e,lo1,lo2,bound);
        let out=m2(x,one.1).unwrap();
        if r1<b.top {
            assert(out.1.locals[r1]==e.0[r1]);
        } else {
            assert(!super::super::capture::open_slots(e.1).contains(r1));
            assert(e.0[r1]==d.0[r1]);
        }
        assert(e.0[r1]==operand_value(out.1,r1,one.0));
        assert(lands(b,x,code,c,out,e,r2,lo,false));
    }
}

// The appended words compute op on two registers in one step or more.
pub(crate) closed spec fn operated(a: Gen, b: Gen, op: Seq<char>, dest: int, l: int, r: int) -> bool {
    &&& grows(a,b)
    &&& event(op).is_some() ==> b.code.len()==a.code.len()+2 && result_suffix(b,dest,a.code.len() as int)
    &&& forall |x: Ctx, code: Seq<u32>, d: Snapshot| #[trigger] starts(a.code.len() as int, b, x, code, d)
        && l < x.l.regs.len() && r < x.l.regs.len()
        ==> match binary_effect(x, op, d.0[l], d.0[r], store(b, x, d)) {
            Some(out) => completed_value(x, code, d, store(b, x, d), out, dest, b.code.len() as int),
            None => true,
        }
}

pub(crate) closed spec fn applied(op:Seq<char>,m1:M,m2:M) -> M { applied_at(op,m1,m2,-1) }

closed spec fn applied_at(op:Seq<char>,m1:M,m2:M,left:int) -> M {
    |x:Ctx,s:Store| match m1(x,s) {
        Some((v,t)) => match m2(x,t) {
            Some((w,u)) => binary_effect(x,op,operand_value(u,left,v),w,u),
            None => None,
        },
        None => None,
    }
}

proof fn operate_pair(start: int, a: Gen, b: Gen, op: Seq<char>, m1: M, m2: M, r1: int, r2: int, lo: int, dest: int)
    requires
        0 <= start <= a.code.len(), paired(start, a, m1, m2, r1, r2, lo), operated(a, b, op, dest, r1, r2),
        a.top <= lo || lo == 255, 0 <= dest < b.stack,
    ensures yields(start,b,applied_at(op,m1,m2,if r1<a.top {r1} else {-1}),dest,lo,true),
        event(op).is_some() ==> tail_for(start,b,applied_at(op,m1,m2,if r1<a.top {r1} else {-1}),dest,b.code.len()-2),
{
    let left=if r1<a.top {r1} else {-1};
    let f=applied_at(op,m1,m2,left);
    if event(op).is_some() {
        let at=a.code.len() as int;
        assert forall |x:Ctx,code:Seq<u32>,c:Snapshot| #[trigger] starts(start,b,x,code,c)
            && f(x,store(b,x,c)).is_some() implies
            exists |n:nat| #[trigger] retarget::replied_prefix_to(x.l,code,c,at,n).is_some() by {
            earlier(start,a,b,x,code,c);
            assert(code[at]==b.code[at]);
            let probe=retarget::tail_probe(code,at);
            retarget::probe_starts(start,a,x,code,c,at);
            let one=m1(x,store(b,x,c)).unwrap();
            let two=m2(x,one.1).unwrap();
            let d=choose |d:Snapshot| #[trigger] lands(a,x,probe,c,two,d,r2,lo,false)
                && 0<=r1<x.l.regs.len() && d.0[r1]==operand_value(two.1,r1,one.0);
            retarget::lift_probe(x.l,code,c,at,d);
        }
    }
    assert forall |x: Ctx, code: Seq<u32>, c: Snapshot| #[trigger] starts(start, b, x, code, c)
        && f(x, store(b, x, c)).is_some() implies
        exists |d: Snapshot| #[trigger] lands(b, x, code, c, f(x, store(b, x, c)).unwrap(), d, dest, lo, true) by {
        earlier(start, a, b, x, code, c);
        let one = m1(x, store(b, x, c)).unwrap();
        let two = m2(x, one.1).unwrap();
        let lhs=operand_value(two.1,r1,one.0);
        let d=choose |d:Snapshot| #[trigger] lands(a,x,code,c,two,d,r2,lo,false)
            && 0<=r1<x.l.regs.len() && d.0[r1]==lhs;
        resume(start,a,b,x,code,c,two,d,r2,lo);
        assert(store(b,x,d)==two.1);
        assert(two.1.locals.len()==a.top);
        assert(lhs==operand_value(two.1,left,one.0));
        let out=binary_effect(x,op,lhs,two.0,two.1).unwrap();
        let e = land_action(a, b, x, code, c, d, two, out, r2, lo, dest);
        assert(lands(b, x, code, c, f(x, store(b, x, c)).unwrap(), e, dest, lo, true));
    }
}

// The same with one register and an operand held by the instruction.
pub(crate) closed spec fn stepped(a: Gen, b: Gen, f: ValueAction, dest: int, r: int) -> bool {
    grows(a, b) && forall |x: Ctx, code: Seq<u32>, d: Snapshot| #[trigger] starts(a.code.len() as int, b, x, code, d)
        && r < x.l.regs.len() ==> match f(x, d.0[r], store(b, x, d)) {
            Some(out) => completed_value(x, code, d, store(b, x, d), out, dest, b.code.len() as int),
            None => true,
        }
}

proof fn rebase_stepped(a:Gen, read:Gen, b:Gen, f:ValueAction, r:int)
    requires grows(a,read), a.code==read.code, stepped(read,b,f,r,r),
    ensures stepped(a,b,f,r,r),
{
    grown(a,read,b);
}

proof fn step_one(start: int, a: Gen, b: Gen, m: M, f: ValueAction, src: int, lo: int, dest: int)
    requires
        0 <= start <= a.code.len(), yields(start, a, m, src, lo, false), stepped(a, b, f, dest, src),
        a.top <= lo || lo == 255, 0 <= dest < b.stack,
    ensures yields(start, b, acted(m, f), dest, lo, true),
{
    let q = acted(m, f);
    assert forall |x: Ctx, code: Seq<u32>, c: Snapshot| #[trigger] starts(start, b, x, code, c)
        && q(x, store(b, x, c)).is_some() implies
        exists |d: Snapshot| #[trigger] lands(b, x, code, c, q(x, store(b, x, c)).unwrap(), d, dest, lo, true) by {
        earlier(start, a, b, x, code, c);
        let out = m(x, store(b, x, c)).unwrap();
        let d = run(start, a, m, src, lo, false, x, code, c);
        resume(start, a, b, x, code, c, out, d, src, lo);
        assert(store(b, x, d) == out.1);
        let e = land_action(a, b, x, code, c, d, out, f(x, out.0, out.1).unwrap(), src, lo, dest);
        assert(lands(b, x, code, c, q(x, store(b, x, c)).unwrap(), e, dest, lo, true));
    }
}

// An operand followed by one step, in both result forms.
proof fn operand_step(a: Gen, read: Gen, b: Gen, e: Expr, f: ValueAction, src: int, dest: int, next: int)
    requires grows(a, read), placed(a, read, e, src, dest, next), stepped(read, b, f, dest, src), 0 <= dest < b.stack,
    ensures grows(a, b), finished(a, b, acted(meaning(e, a.scope), f), dest, next == dest),
{
    grown(a, read, b);
    let start = a.code.len() as int;
    let lo = if next == dest { 255 } else { dest };
    let m = acted(meaning(e, a.scope), f);
    step_one(start, read, b, meaning(e, a.scope), f, src, lo, dest);
    if a.top<=dest { relax(start, b, m, dest, lo, true, dest); }
}

proof fn canonical_numeric_unary(x:Ctx,code:Seq<u32>,d:Snapshot,s:Store,op:Seq<char>,dest:int,src:int,v:Value)
    requires op=="-"@ || op=="~"@, 0<=d.3<code.len(), 0<=src<x.l.regs.len()<=d.0.len(),
        0<=dest<x.l.regs.len(), heap(x.l,d)==store_heap(s),
        word(code[d.3],unary_code(op),dest,src,0,false), folding::numeric_unary(op,d.0[src])==Some(v),
    ensures completed_value(x,code,d,s,(v,s),dest,d.3+1),
{
    words();
    if d.0[src] is Int {
        write_value(x,code,d,dest,v,d.3+1);
        primitive_completed(x,code,d,v,s,dest,d.3+1);
    } else {
        assert(numeric_answer(x.l,d,code)==Some(v));
        numeric_completed(x,code,d,s,dest,v);
    }
}

proof fn unary_step(a: Gen, b: Gen, op: Seq<char>, dest: int, src: int)
    requires emitted(a, b, unary_code(op), dest, src, 0, false), 0 <= dest < b.stack,
    ensures stepped(a, b, unary_action(op), dest, src),
{
    let f = unary_action(op);
    words();
    assert forall |x: Ctx, code: Seq<u32>, d: Snapshot| #[trigger] starts(a.code.len() as int, b, x, code, d)
        && src < x.l.regs.len() && f(x, d.0[src], store(b, x, d)).is_some() implies
        completed_value(x, code, d, store(b, x, d), f(x, d.0[src], store(b, x, d)).unwrap(), dest, b.code.len() as int) by {
        assert(code[d.3] == b.code[d.3]);
        let w = code[d.3];
        let v = d.0[src];
        let s=store(b,x,d);
        reflected_heap(b,x,d,s);
        if let Some(result) = unary(op, v) {
            if op=="-"@ || op=="~"@ {
                canonical_numeric_unary(x,code,d,s,op,dest,src,result);
            } else {
                write_value(x, code, d, dest, result, d.3 + 1);
                primitive_completed(x, code, d, result, s, dest, d.3 + 1);
            }
        } else {
            let req = Request::Unary(unary_code(op));
            let (vs,h)=unary_reply(unary_code(op),v,heap(x.l,d)).unwrap();
            let regs = d.0.take(x.l.regs.len() as int);
            assert(regs[src] == v);
            assert(numeric_answer(x.l,d,code).is_none());
            assert(!crate::valid(w, regs, x.l.constants@, d.3, code));
            assert(unary_packet(x.l, d, code) == Some((req, seq![v, v])));
            answer_unary(x.l, d, code, unary_code(op), v, dest, vs, h);
            if op=="#"@ && v is Table && !length_handler(v->Table_0,store_heap(s)) {
                assert(h==store_heap(s));
                super::super::capture::refresh_published(super::super::capture::open_slots(s.log),s.locals);
                assert(reply_store(s,h)==s);
            } else {
                assert(ask(req,seq![v,v],store_heap(s))==Some((vs,h)));
            }
            reply_keeps_locals(s,h);
            assert(f(x,v,s)==Some((first_result(vs),reply_store(s,h))));
            republish_reply(s,h);
        }
    }
}

proof fn negated_operand(a: Gen, read: Gen, b: Gen, e: Expr, src: int, dest: int, next: int)
    requires grows(a, read), placed(a, read, e, src, dest, next), emitted(read, b, 51, dest, src, 0, false), 0 <= dest < b.stack,
    ensures grows(a, b), finished(a, b, negation(meaning(e, a.scope)), dest, next == dest),
        tail_for(a.code.len() as int,b,negation(meaning(e,a.scope)),dest,b.code.len()-1),
        reads_local(e,a.scope) ==> next==dest,
{
    if reads_local(e,a.scope) {
        assert(bare(e) is Var) by { reveal(reads_local); }
        local_operand(e,a.scope);
        assert(next==dest) by { reveal(placed); reveal(operand_index); reveal(reads_local); }
    }
    unary_step(read, b, "not"@, dest, src);
    operand_step(a, read, b, e, unary_action("not"@), src, dest, next);
    tail_after_value(a,read,b,negation(meaning(e,a.scope)),dest,meaning(e,a.scope),src,if next==dest {255} else {dest});
}

proof fn unary_operand(a: Gen, begin: Gen, read: Gen, b: Gen, e: Expr, src: int, dest: int, next: int)
    requires
        grows(a, begin), a.code == begin.code, e is Unary, e->Unary_0@ == "-"@ || e->Unary_0@ == "~"@ || e->Unary_0@ == "#"@,
        grows(begin, read), placed(begin, read, *e->Unary_1, src, dest, next), 0 <= dest < b.stack,
        statement::raised::faults(begin,read,*e->Unary_1,src,dest,false),
        emitted(read, b, unary_code(e->Unary_0@), dest, src, 0, false),
    ensures
        grows(a, b), a.top <= dest ==> emits(a, b, e, dest, dest, false),
        direct(e, a.scope) ==> emits(a, b, e, dest, 255, true),
        tail_reached(a,b,e,dest,b.code.len()-1),
        statement::raised::faulting(a,b,|x:Ctx,s:Store| statement::raised::unary_failure(e,a.scope,x,s),dest,dest,false),
        next==dest ==> statement::raised::faulting(a,b,|x:Ctx,s:Store| statement::raised::unary_failure(e,a.scope,x,s),dest,255,true),
{
    statement::raised::unary_faults_emitted(a,begin,read,b,e,src,dest,next);
    let op = e->Unary_0@;
    if direct(e,a.scope) {
        reveal(direct);
        reveal(reads_local);
        local_operand(*e->Unary_1,a.scope);
        assert(next==dest) by { reveal(placed); reveal(operand_index); reveal(grows); reveal(later); }
    }
    unary_step(read, b, op, dest, src);
    operand_step(begin, read, b, *e->Unary_1, unary_action(op), src, dest, next);
    grown(a, begin, b);
    grown(a, begin, read);
    assert(word(b.code.last(),unary_code(op),dest,src,0,false));
    tail_after_value(a,read,b,meaning(e,a.scope),dest,meaning(*e->Unary_1,a.scope),src,if next==dest {255} else {dest});
    unary_forms(a, b, e, dest);
}

proof fn unary_forms(a: Gen, b: Gen, e: Expr, dest: int)
    requires
        e is Unary,
        a.top <= dest ==> yields(a.code.len() as int, b, unary_meaning(e->Unary_0@, meaning(*e->Unary_1, a.scope)), dest, dest, false),
        direct(e, a.scope) ==> yields(a.code.len() as int, b, unary_meaning(e->Unary_0@, meaning(*e->Unary_1, a.scope)), dest, 255, true),
    ensures
        a.top <= dest ==> emits(a, b, e, dest, dest, false),
        direct(e, a.scope) ==> emits(a, b, e, dest, 255, true),
{
    let m = unary_meaning(e->Unary_0@, meaning(*e->Unary_1, a.scope));
    assert forall |x: Ctx, s: Store| (#[trigger] meaning(e, a.scope)(x, s)).is_some() implies
        m(x, s) == meaning(e, a.scope)(x, s) by {}
    if a.top <= dest { weaken(a.code.len() as int, b, m, meaning(e, a.scope), dest, dest, false); }
    if direct(e, a.scope) { weaken(a.code.len() as int, b, m, meaning(e, a.scope), dest, 255, true); }
}

proof fn not_operand(a: Gen, begin: Gen, b: Gen, e: Expr, dest: int)
    requires
        grows(a, begin), a.code == begin.code, e is Unary, e->Unary_0@ == "not"@, grows(begin, b),
        a.top <= dest ==> yields(begin.code.len() as int, b, negation(meaning(*e->Unary_1, a.scope)), dest, dest, false),
        direct(e, a.scope) ==> yields(begin.code.len() as int, b, negation(meaning(*e->Unary_1, a.scope)), dest, 255, true),
        negation_tail(*e->Unary_1) ==>
            tail_for(begin.code.len() as int,b,negation(meaning(*e->Unary_1,a.scope)),dest,b.code.len()-1),
    ensures
        grows(a, b), a.top <= dest ==> emits(a, b, e, dest, dest, false),
        direct(e, a.scope) ==> emits(a, b, e, dest, 255, true),
        negation_tail(*e->Unary_1) ==> tail_reached(a,b,e,dest,b.code.len()-1),
{
    grown(a, begin, b);
    unary_forms(a, b, e, dest);
    if negation_tail(*e->Unary_1) {
        let m=negation(meaning(*e->Unary_1,a.scope));
        assert(refines(meaning(e,a.scope),m));
        narrow_tail(a.code.len() as int,b,m,meaning(e,a.scope),dest,b.code.len()-1);
    }
}

proof fn not_fresh_value(e:Expr,g:Scope,x:Ctx,s:Store)
    requires e is Unary, e->Unary_0@=="not"@, s.id<usize::MAX, s.log.len()<usize::MAX,
        if *e->Unary_1 is Function { child_prototype::make_source_closure(x,s).is_some() }
        else { *e->Unary_1 is Table && (*e->Unary_1)->Table_0@==seq![(None,Expr::Int(1))] },
    ensures eval(e,g,x,s).is_some(), eval(e,g,x,s).unwrap().0==Value::Bool(false),
        eval(e,g,x,s).unwrap().1.id==s.id+1,
{
    let inner=*e->Unary_1;
    if inner is Table { table_lowering::singleton_table_value(inner->Table_0@,g,x,s,1); }
    let (v,t)=eval(inner,g,x,s).unwrap();
    assert(live(v) && t.id==s.id+1);
    assert(eval(e,g,x,s)==unary_action("not"@)(x,v,t));
}

proof fn negated_literal(a: Gen, b: Gen, e: Expr, truth_value: bool, dest: int)
    requires truth(e) == Some(truth_value), emitted(a, b, if truth_value { 5 } else { 7 }, dest, 0, 0, false), 0 <= dest < b.stack,
    ensures
        yields(a.code.len() as int, b, negation(meaning(e, a.scope)), dest, 255, true),
        a.top <= dest ==> yields(a.code.len() as int, b, negation(meaning(e, a.scope)), dest, dest, false),
        tail_for(a.code.len() as int,b,negation(meaning(e,a.scope)),dest,b.code.len()-1),
{
    let start = a.code.len() as int;
    let m = negation(meaning(e, a.scope));
    retarget::immediate_tail(a,b,m,dest);
    truth_value_known(e);
    assert forall |x: Ctx, code: Seq<u32>, c: Snapshot| #[trigger] starts(start, b, x, code, c)
        && m(x, store(b, x, c)).is_some() implies
        exists |d: Snapshot| #[trigger] lands(b, x, code, c, m(x, store(b, x, c)).unwrap(), d, dest, 255, true) by {
        assert(code[c.3] == b.code[c.3]);
        assert(eval(e, a.scope, x, store(b, x, c)).is_some());
        let v = Value::Bool(!truth_value);
        write_value(x, code, c, dest, v, c.3 + 1);
        landed(b, x, code, c, start, dest, v);
        assert(lands(b, x, code, c, m(x, store(b, x, c)).unwrap(),
            (c.0.update(dest, v), c.1, c.2, b.code.len() as int), dest, 255, true));
    }
    if a.top<=dest { relax(start, b, m, dest, 255, true, dest); }
}

proof fn truth_value_known(e: Expr)
    ensures truth(e).is_some() ==> known_truth(e, truth(e).unwrap()),
{
    truth_value(e);
}

// Short circuits

pub(crate) closed spec fn shortcut(m1: M, m2: M, keep: bool) -> M {
    |x: Ctx, s: Store| match m1(x, s) {
        Some((v, t)) => if live(v) == keep { Some((v, t)) } else { m2(x, t) },
        None => None,
    }
}

// The test keeps the first value and jumps over the second one.
pub(crate) closed spec fn tested(a: Gen, t: Gen, src: int, dest: int, keep: bool) -> bool {
    let n = a.code.len() as int;
    &&& grows(a, t) && t.code.len() == n + 2 && (t.code[n] & 32768u32 != 0) == keep && a_of(t.code[n]) == dest
    &&& if src == dest { tag(t.code[n]) == 66 } else { tag(t.code[n]) == 67 && b_of(t.code[n]) == src }
}

proof fn skipped(start: int, a: Gen, t: Gen, b: Gen, e: Gen, m1: M, m2: M, keep: bool, src: int, lo: int, dest: int)
    requires
        0 <= start <= a.code.len(), yields(start, a, m1, src, lo, false), tested(a, t, src, dest, keep), grows(t, b),
        yields(t.code.len() as int, b, m2, dest, dest, false), patched(b, e, a.code.len() as int + 1),
        a.top <= dest <= lo, dest < a.stack,
    ensures yields(start, e, shortcut(m1, m2, keep), dest, dest, false),
{
    let m = shortcut(m1, m2, keep);
    let n = a.code.len() as int;
    grown(a, t, b);
    closure_lowering::kept_closures(a,b,e);
    assert(b.code[n] == t.code[n]);
    assert(later(start, a, e));
    assert((1u32 << 15) == 32768u32) by(bit_vector);
    assert forall |x: Ctx, code: Seq<u32>, c: Snapshot| #[trigger] starts(start, e, x, code, c)
        && m(x, store(e, x, c)).is_some() implies
        exists |d: Snapshot| #[trigger] lands(e, x, code, c, m(x, store(e, x, c)).unwrap(), d, dest, dest, false) by {
        earlier(start, a, e, x, code, c);
        let out = m1(x, store(e, x, c)).unwrap();
        let d = run(start, a, m1, src, lo, false, x, code, c);
        let k = x.l.regs.len() as int;
        let regs = d.0.take(k);
        assert(code[n] == e.code[n] && code[n + 1] == e.code[n + 1]);
        if live(out.0) == keep {
            let r = regs.update(dest, out.0);
            assert(src == dest ==> r =~= regs);
            write_value_or_keep(x, code, d, dest, src, out.0, e.code.len() as int);
            let f: Snapshot = (d.0.update(dest, out.0), d.1, d.2, e.code.len() as int);
            join(x.l, code, c, d, f);
            assert(f.0.skip(k) =~= d.0.skip(k));
            assert(f.0.take(e.top) =~= d.0.take(e.top));
            assert(frame(x,d,f,dest,0,false));
            compose_frame(x,c,d,f,lo,dest,dest);
            assert(lands(e, x, code, c, m(x, store(e, x, c)).unwrap(), f, dest, dest, false));
        } else {
            scalar_step(x.l, code, d, regs, n + 2);
            assert(regs + d.0.skip(k) =~= d.0);
            let f: Snapshot = (d.0, d.1, d.2, n + 2);
            join(x.l, code, c, d, f);
            allocation_schedule_reached(x,code,c,f);
            assert(starts(t.code.len() as int, b, x, code, f));
            assert(store(b, x, f) == out.1);
            let h = run(t.code.len() as int, b, m2, dest, dest, false, x, code, f);
            join(x.l, code, c, f, h);
            assert(frame(x,c,f,lo,0,false));
            compose_frame(x,c,f,h,lo,dest,dest);
            assert(lands(e, x, code, c, m(x, store(e, x, c)).unwrap(), h, dest, dest, false));
        }
    }
}

proof fn write_value_or_keep(x: Ctx, code: Seq<u32>, d: Snapshot, dest: int, src: int, v: Value, pc: int)
    requires
        0 <= d.3, d.3 + 2 < code.len(), 0 <= dest < x.l.regs.len() <= d.0.len(), 0 <= src < x.l.regs.len(), d.0[src] == v,
        a_of(code[d.3]) == dest, if src == dest { tag(code[d.3]) == 66 } else { tag(code[d.3]) == 67 && b_of(code[d.3]) == src },
        live(v) == (code[d.3] & (1u32 << 15) != 0), tag(code[d.3 + 1]) == 56, pc == d.3 + 2 + delta(code[d.3 + 1]),
        0 <= pc < code.len(),
    ensures reaches(x.l, code, d, (d.0.update(dest, v), d.1, d.2, pc)),
{
    let regs = d.0.take(x.l.regs.len() as int);
    assert(src == dest ==> regs.update(dest, v) =~= regs);
    write_value(x, code, d, dest, v, pc);
}

proof fn logical_binary(a: Gen, first: Gen, t: Gen, second: Gen, b: Gen, e: Expr, src: int, dest: int, next: int)
    requires
        e is Binary, logical(e->Binary_0@), grows(a, first), placed(a, first, *e->Binary_1, src, dest, next),
        tested(first, t, src, dest, e->Binary_0@ == "or"@), grows(t, second), emits(t, second, *e->Binary_2, dest, dest, false),
        patched(second, b, first.code.len() as int + 1), a.top <= dest < a.stack,
    ensures grows(a, b), emits(a, b, e, dest, dest, false),
{
    let keep = e->Binary_0@ == "or"@;
    let (m1, m2) = (meaning(*e->Binary_1, a.scope), meaning(*e->Binary_2, a.scope));
    let start = a.code.len() as int;
    skipped(start, first, t, second, b, m1, m2, keep, src, if next == dest { 255 } else { dest }, dest);
    assert forall |x: Ctx, s: Store| (#[trigger] meaning(e, a.scope)(x, s)).is_some() implies
        shortcut(m1, m2, keep)(x, s) == meaning(e, a.scope)(x, s) by {
        let op=e->Binary_0@;
        let (left,right)=(*e->Binary_1,*e->Binary_2);
        assert(eval(left,a.scope,x,s).is_some());
        let (v,u)=eval(left,a.scope,x,s).unwrap();
        assert(eval(e,a.scope,x,s)==combine_operand(op,left,v,right,a.scope,x,u));
        assert(combine_operand(op,left,v,right,a.scope,x,u)==combine(op,v,right,a.scope,x,u)) by { reveal(combine_operand); }
    }
    weaken(start, b, shortcut(m1, m2, keep), meaning(e, a.scope), dest, dest, false);
    patch_grows(a, first, t, second, b);
}

proof fn patch_grows(a: Gen, first: Gen, t: Gen, second: Gen, b: Gen)
    requires grows(a, first), grows(first, t), t.code.len() == first.code.len() + 2, grows(t, second),
        patched(second, b, first.code.len() as int + 1),
    ensures grows(a, b),
{
    grown(a, first, t);
    grown(a, t, second);
    closure_lowering::kept_closures(a,second,b);
}

spec fn constructor_or(e:Expr) -> bool {
    e is Binary && e->Binary_0@=="or"@ && *e->Binary_1 is Bool && *e->Binary_2 is Table
        && (*e->Binary_2)->Table_0@==seq![(None,Expr::Int(1))]
}

proof fn short_circuit_constructor(e:Expr,g:Scope,x:Ctx,s:Store)
    requires constructor_or(e), s.id<usize::MAX, s.log.len()<usize::MAX,
    ensures eval(e,g,x,s)==(if (*e->Binary_1)->Bool_0 { Some((Value::Bool(true),s)) } else {
        Some((Value::Table(s.id),Store {
            log:s.log.push(Entry::Write {at:Address {table:s.id,key:Value::Int(1)},value:Value::Int(1)}),
            id:(s.id+1) as usize,..s
        }))
    }),
{
    reveal(constructor_or);
    let l=*e->Binary_1;
    let r=*e->Binary_2;
    let v=Value::Bool(l->Bool_0);
    assert(eval(l,g,x,s)==Some((v,s)));
    assert(eval(e,g,x,s)==combine_operand("or"@,l,v,r,g,x,s));
    assert(combine_operand("or"@,l,v,r,g,x,s)==combine("or"@,v,r,g,x,s)) by { reveal(combine_operand); }
    if l->Bool_0 {
        assert(live(v));
    } else {
        assert(!live(v));
        table_lowering::singleton_table_value(r->Table_0@,g,x,s,1);
    }
    reveal(combine);
}

#[verifier::spinoff_prover]
#[verifier::rlimit(50)]
proof fn negated_logical(a: Gen, first: Gen, t: Gen, second: Gen, b: Gen, e: Expr, op: Seq<char>, l: Expr, r: Expr, dest: int)
    requires
        bare(e) is Binary, bare(e)->Binary_0@ == op, *bare(e)->Binary_1 == l, *bare(e)->Binary_2 == r, logical(op),
        grows(a, first), yields(a.code.len() as int, first, negation(meaning(l, a.scope)), dest, dest, false),
        tested(first, t, dest, dest, op == "and"@), grows(t, second),
        yields(t.code.len() as int, second, negation(meaning(r, a.scope)), dest, dest, false),
        patched(second, b, first.code.len() as int + 1), a.top <= dest < a.stack,
        negation_tail(r) ==> tail_for(t.code.len() as int,second,negation(meaning(r,a.scope)),dest,second.code.len()-1),
    ensures grows(a, b), yields(a.code.len() as int, b, negation(meaning(e, a.scope)), dest, dest, false),
        negation_tail(e) ==> tail_for(a.code.len() as int,b,negation(meaning(e,a.scope)),dest,b.code.len()-1),
{
    let keep = op == "and"@;
    let (m1, m2) = (negation(meaning(l, a.scope)), negation(meaning(r, a.scope)));
    let start = a.code.len() as int;
    words();
    skipped(start, first, t, second, b, m1, m2, keep, dest, dest, dest);
    let m = negation(meaning(e, a.scope));
    assert forall |x: Ctx, s: Store| (#[trigger] m(x, s)).is_some() implies shortcut(m1, m2, keep)(x, s) == m(x, s) by {
        bare_value(e);
        assert(eval(e, a.scope, x, s) == eval(bare(e), a.scope, x, s));
        assert(eval(l,a.scope,x,s).is_some());
        let (v,u)=eval(l,a.scope,x,s).unwrap();
        assert(eval(bare(e),a.scope,x,s)==combine_operand(op,l,v,r,a.scope,x,u));
        assert(combine_operand(op,l,v,r,a.scope,x,u)==combine(op,v,r,a.scope,x,u)) by { reveal(combine_operand); }
    }
    weaken(start, b, shortcut(m1, m2, keep), m, dest, dest, false);
    patch_grows(a, first, t, second, b);
    if negation_tail(e) {
        negation_at_bare(e);
        let p=first.code.len() as int;
        let at=b.code.len()-1;
        assert(known_truth(l,keep) && negation_tail(r));
        assert(b.code[at]==second.code[at]);
        assert(result_suffix(b,dest,at));
        assert forall |x:Ctx,code:Seq<u32>,c:Snapshot| #[trigger] starts(start,b,x,code,c)
            && m(x,store(b,x,c)).is_some() implies
            exists |n:nat| #[trigger] retarget::replied_prefix_to(x.l,code,c,at,n).is_some() by {
            let probe=retarget::tail_probe(code,at);
            retarget::probe_starts(start,b,x,code,c,at);
            earlier(start,first,b,x,probe,c);
            let s=store(b,x,c);
            let left=eval(l,a.scope,x,s).unwrap();
            let out=m1(x,s).unwrap();
            assert(left==eval(l,a.scope,x,s).unwrap() && live(left.0)==keep);
            assert(live(out.0)!=keep);
            assert(m2(x,out.1).is_some());
            let d=run(start,first,m1,dest,dest,false,x,probe,c);
            let regs=d.0.take(x.l.regs.len() as int);
            assert(probe[p]==t.code[p] && probe[p+1]==b.code[p+1]);
            assert(tag(t.code[p])==66 && a_of(t.code[p])==dest && (t.code[p]&32768u32!=0)==keep);
            assert(1u32<<15==32768u32) by(bit_vector);
            assert(regs[dest]==out.0);
            assert(!crate::taken(probe[p],regs));
            scalar_step(x.l,probe,d,regs,p+2);
            let entry=(d.0,d.1,d.2,p+2);
            assert(regs+d.0.skip(x.l.regs.len() as int) =~= d.0);
            join(x.l,probe,c,d,entry);
            allocation_schedule_reached(x,probe,c,entry);
            assert(starts(t.code.len() as int,second,x,probe,entry));
            assert(store(second,x,entry)==out.1);
            let fuel=choose |n:nat| #[trigger] retarget::replied_prefix_to(x.l,probe,entry,at,n).is_some();
            let hit=retarget::replied_prefix_to(x.l,probe,entry,at,fuel).unwrap();
            retarget::replied_prefix_reaches(x.l,probe,entry,at,fuel,hit);
            join(x.l,probe,c,entry,hit);
            assert(code[at]==b.code[at]);
            retarget::lift_probe(x.l,code,c,at,hit);
        }
    }
}

proof fn not_logical_constructor(e:Expr,g:Scope,x:Ctx,s:Store)
    requires e is Unary, e->Unary_0@=="not"@, *e->Unary_1 is Paren,
        constructor_or(*(*e->Unary_1)->Paren_0),
        s.id<usize::MAX, s.log.len()<usize::MAX,
    ensures eval(e,g,x,s)==Some((Value::Bool(false),eval(*e->Unary_1,g,x,s).unwrap().1)),
        eval(*e->Unary_1,g,x,s).is_some(),
{
    let p=*e->Unary_1;
    let b=*p->Paren_0;
    short_circuit_constructor(b,g,x,s);
    assert(eval(p,g,x,s)==eval(b,g,x,s));
    let (v,t)=eval(p,g,x,s).unwrap();
    assert(live(v));
    assert(eval(e,g,x,s)==unary_action("not"@)(x,v,t));
}

proof fn double_negation(a: Gen, b: Gen, e: Expr, inner: Expr, dest: int)
    requires
        bare(e) is Unary, bare(e)->Unary_0@ == "not"@, *bare(e)->Unary_1 == inner, bare(inner) is Binary,
        known(bare(inner)->Binary_0@), emits(a, b, inner, dest, dest, false),
    ensures yields(a.code.len() as int, b, negation(meaning(e, a.scope)), dest, dest, false),
{
    let m = negation(meaning(e, a.scope));
    words();
    assert forall |x: Ctx, s: Store| (#[trigger] m(x, s)).is_some() implies meaning(inner, a.scope)(x, s) == m(x, s) by {
        bare_value(e);
        bare_value(inner);
        assert(eval(e, a.scope, x, s) == eval(bare(e), a.scope, x, s));
        assert(eval(inner, a.scope, x, s) == eval(bare(inner), a.scope, x, s));
        let op = bare(inner)->Binary_0@;
        let (v, u) = eval(*bare(inner)->Binary_1, a.scope, x, s).unwrap();
        assert(eval(bare(inner),a.scope,x,s)==combine_operand(op,*bare(inner)->Binary_1,v,*bare(inner)->Binary_2,a.scope,x,u));
        assert(event(op).is_none() && !logical(op));
        assert(eval(bare(inner),a.scope,x,s).unwrap().0 is Bool) by { reveal(combine_operand); }
    }
    weaken(a.code.len() as int, b, meaning(inner, a.scope), m, dest, dest, false);
}

// Expressions without a value in this model.
proof fn outside(a: Gen, b: Gen, e: Expr, dest: int)
    requires forall |g: Scope, x: Ctx, s: Store| (#[trigger] eval(e, g, x, s)).is_none() || g != a.scope, dest <= 255,
    ensures emits(a, b, e, dest, dest, false),
{
    let m = meaning(e, a.scope);
    assert forall |x: Ctx, s: Store| (#[trigger] m(x, s)).is_none() by { assert(eval(e, a.scope, x, s).is_none()); }
}
}

verus! {
// Arithmetic

// Decode the three emitted helper forms before composing their answers
// with the source operator and the surrounding expression.
proof fn register_request(l: Layout, a: Snapshot, code: Seq<u32>, event: usize, dest: u8, left: u8, right: u8)
    requires
        6 <= event <= 17, 0 <= a.3 && a.3 + 1 < code.len(), l.regs.len() <= a.0.len(),
        dest < l.regs.len(), left < l.regs.len(), right < l.regs.len(),
        code[a.3] == lowering::packed((event + 28) as u32, dest, left, right),
        code[a.3 + 1] == lowering::packed(46, left, right, event as u8),
    ensures
        a_of(code[a.3]) == dest,
        numeric_answer(l,a,code)==native_binary(event,a.0[left as int],a.0[right as int]),
        !folding::arithmetic_inputs(event,a.0[left as int],a.0[right as int]) ==>
            !valid(&l, a.0, a.1, a.2, a.3, code) && arithmetic_packet(l, a, code) ==
                Some((Request::Arithmetic((event - 6) as usize),seq![a.0[left as int], a.0[right as int]])),
{
    lowering::fields((event + 28) as u32, dest, left, right);
    lowering::fields(46, left, right, event as u8);
    let w = code[a.3];
    let regs = a.0.take(l.regs.len() as int);
    assert(regs[left as int] == a.0[left as int] && regs[right as int] == a.0[right as int]);
    if !folding::arithmetic_inputs(event,a.0[left as int],a.0[right as int]) {
        if super::super::numeric::supported(w) {
            super::super::numeric::rejects_nonnumber(&l, a.0, w);
        } else {
            assert(!crate::valid(w, regs, l.constants@, a.3, code));
        }
    }
}

// The canonical, unfolded arithmetic form does not flip or negate an
// operand. Its native boundary and the source call have the same input.
proof fn canonical_numeric_pair(x:Ctx,code:Seq<u32>,d:Snapshot,s:Store,e:usize,dest:u8,l:u8,r:u8,v:Value)
    requires 6<=e<=17, 0<=d.3 && d.3+1<code.len(), x.l.regs.len()<=d.0.len(),
        dest<x.l.regs.len(), l<x.l.regs.len(), r<x.l.regs.len(), heap(x.l,d)==store_heap(s),
        code[d.3]==lowering::packed((e+28) as u32,dest,l,r),
        code[d.3+1]==lowering::packed(46,l,r,e as u8),
        folding::numeric_binary(e,d.0[l as int],d.0[r as int])==Some(v),
    ensures completed_value(x,code,d,s,(v,s),dest as int,d.3+2),
{
    register_request(x.l,d,code,e,dest,l,r);
    if numeric_answer(x.l,d,code).is_some() {
        lowering::fields((e+28) as u32,dest,l,r);
        assert(!unary_tag(code[d.3]));
        numeric_completed(x,code,d,s,dest as int,v);
    } else {
        let regs=d.0.take(x.l.regs.len() as int);
        lowering::register_math(e,dest,l,r,regs,x.l.constants@,code,d.3);
        write_value(x,code,d,dest as int,v,d.3+2);
        primitive_completed(x,code,d,v,s,dest as int,d.3+2);
    }
}

proof fn immediate_request(l: Layout, a: Snapshot, code: Seq<u32>, event: usize, flip: bool, value: i64,
                           immediate: lowering::Immediate, dest: u8, reg: u8)
    requires
        lowering::encodable(event, flip, value), lowering::correct(immediate, event, flip, value),
        0 <= a.3 && a.3 + 1 < code.len(), l.regs.len() <= a.0.len(), dest < l.regs.len(), reg < l.regs.len(),
        code[a.3] == lowering::emitted(Seq::empty(), immediate, dest, reg)[0],
        code[a.3 + 1] == lowering::emitted(Seq::empty(), immediate, dest, reg)[1],
        !folding::arithmetic_inputs(event,
            if flip { Value::Int(value) } else { a.0[reg as int] },
            if flip { a.0[reg as int] } else { Value::Int(value) }),
    ensures
        a_of(code[a.3]) == dest, !valid(&l, a.0, a.1, a.2, a.3, code),
        arithmetic_packet(l, a, code) == Some((Request::Arithmetic((event - 6) as usize),
            if flip { seq![Value::Int(value), a.0[reg as int]] } else { seq![a.0[reg as int], Value::Int(value)] })),
{
    lowering::immediate_fields(immediate, event, flip, value, dest, reg);
    assert(a.0.take(l.regs.len() as int)[reg as int] == a.0[reg as int]);
}

// In the subtraction case, the primary immediate is the negated literal.
// Keep the helper's original value for the fallback instead.
proof fn selected_subtraction_word(x:Ctx,code:Seq<u32>,d:Snapshot,s:Store,k:i64,
                                  w:lowering::Immediate,dest:u8,reg:u8,prior:Seq<u32>,v:Value)
    requires
        lowering::encodable(7,false,k), lowering::correct(w,7,false,k),
        0<=d.3==prior.len(), d.3+1<code.len(), x.l.regs.len()<=d.0.len(),
        dest<x.l.regs.len(), reg<x.l.regs.len(), heap(x.l,d)==store_heap(s),
        code[d.3]==lowering::emitted(prior,w,dest,reg)[d.3],
        code[d.3+1]==lowering::emitted(prior,w,dest,reg)[d.3+1],
        source_arithmetic::selected_numeric("-"@,None,Some(source_arithmetic::LiteralNumber::Integer(k)),
            d.0[reg as int],Value::Int(k))==Some(v),
    ensures completed_value(x,code,d,s,(v,s),dest as int,d.3+2),
{
    words();
    lowering::emitted_words(prior,w,dest,reg);
    lowering::immediate_fields(w,7,false,k,dest,reg);
    let a=d.0[reg as int];
    assert(folding::numeric_binary(6,a,Value::Int((-k) as i64))==Some(v));
    if let Value::Int(i)=a {
        let regs=d.0.take(x.l.regs.len() as int);
        source_arithmetic::integer_selection("-"@,None,Some(source_arithmetic::LiteralNumber::Integer(k)),i,k);
        lowering::immediate_math(w,7,false,k,dest,reg,prior,regs,x.l.constants@,code,d.3);
        write_value(x,code,d,dest as int,v,d.3+2);
        primitive_completed(x,code,d,v,s,dest as int,d.3+2);
    } else {
        assert(numeric_answer(x.l,d,code)==Some(v));
        numeric_completed(x,code,d,s,dest as int,v);
    }
}

proof fn indexed_request(l: Layout, a: Snapshot, code: Seq<u32>, event: usize, flip: bool, dest: int, reg: int, k: int)
    requires
        6 <= event <= 15, 0 <= a.3 && a.3 + 1 < code.len(), l.regs.len() <= a.0.len(),
        0 <= dest < l.regs.len(), 0 <= reg < l.regs.len(), 0 <= k < l.constants.len(),
        tag(code[a.3]) == event + 16, a_of(code[a.3]) == dest, b_of(code[a.3]) == reg, c_of(code[a.3]) == k,
        tag(code[a.3 + 1]) == 48, a_of(code[a.3 + 1]) == reg, b_of(code[a.3 + 1]) == k,
        c_of(code[a.3 + 1]) == event, (code[a.3 + 1] & (1u32 << 15) != 0) == flip,
        !folding::arithmetic_inputs(event,if flip { l.constants@[k] } else { a.0[reg] },
            if flip { a.0[reg] } else { l.constants@[k] }),
    ensures
        !valid(&l, a.0, a.1, a.2, a.3, code),
        arithmetic_packet(l, a, code) == Some((Request::Arithmetic((event - 6) as usize),
            if flip { seq![l.constants@[k], a.0[reg]] } else { seq![a.0[reg], l.constants@[k]] })),
{
    let w = code[a.3];
    let regs = a.0.take(l.regs.len() as int);
    assert(regs[reg] == a.0[reg]);
    if super::super::numeric::supported(w) {
        super::super::numeric::rejects_nonnumber(&l, a.0, w);
    } else {
        assert(!crate::valid(w, regs, l.constants@, a.3, code));
    }
}

proof fn arithmetic_completed(x: Ctx, code: Seq<u32>, d: Snapshot, s: Store, op: Seq<char>, event_id: usize,
                              left: Value, right: Value, dest: int)
    requires
        event(op) == Some(event_id), !folding::arithmetic_inputs(event_id,left,right),
        !valid(&x.l, d.0, d.1, d.2, d.3, code), a_of(code[d.3]) == dest,
        arithmetic_packet(x.l, d, code) == Some((Request::Arithmetic((event_id - 6) as usize), seq![left, right])),
        heap(x.l,d)==store_heap(s), super::super::capture::open_below(s.log,s.locals.len() as int),
        numeric_answer(x.l,d,code).is_none(),
        binary_effect(x,op,left,right,s).is_some(),
    ensures completed_value(x,code,d,s,binary_effect(x,op,left,right,s).unwrap(),dest,d.3+2),
{
    let req=Request::Arithmetic((event_id-6) as usize);
    let args=seq![left,right];
    let (vs,h)=value_reply(x.l,req,args,store_heap(s)).unwrap();
    value_reply_shape(x.l,req,args,store_heap(s),h);
    republish_reply(s,h);
    reply_keeps_locals(s,h);
    answer_math(x.l,d,code,(event_id-6) as usize,left,right,dest,vs,h);
}

proof fn math_operated(a: Gen, b: Gen, op: Seq<char>, e: usize, dest: int, l: int, r: int)
    requires
        event(op) == Some(e), grows(a, b), 0 <= dest <= 255, 0 <= l <= 255, 0 <= r <= 255, dest < b.stack,
        b.code == a.code.push(lowering::packed((e + 28) as u32, dest as u8, l as u8, r as u8))
            .push(lowering::packed(46, l as u8, r as u8, e as u8)),
    ensures operated(a, b, op, dest, l, r), statement::raised::register_faults(a,b,op,l,r),
{
    statement::raised::register_faults_emitted(a,b,op,e,dest,l,r);
    words();
    lowering::fields((e+28) as u32,dest as u8,l as u8,r as u8);
    lowering::fields(46,l as u8,r as u8,e as u8);
    assert forall |x: Ctx, code: Seq<u32>, d: Snapshot| #[trigger] starts(a.code.len() as int, b, x, code, d)
        && l < x.l.regs.len() && r < x.l.regs.len() && binary_effect(x, op, d.0[l], d.0[r], store(b, x, d)).is_some()
        implies completed_value(x, code, d, store(b, x, d), binary_effect(x, op, d.0[l], d.0[r], store(b, x, d)).unwrap(),
            dest, b.code.len() as int) by {
        assert(code[d.3] == b.code[d.3] && code[d.3 + 1] == b.code[d.3 + 1]);
        let s=store(b,x,d);
        reflected_heap(b,x,d,s);
        let (left,right)=(d.0[l],d.0[r]);
        if let Some(v)=folding::numeric_binary(e,left,right) {
            canonical_numeric_pair(x,code,d,s,e,dest as u8,l as u8,r as u8,v);
        } else {
            register_request(x.l,d,code,e,dest as u8,l as u8,r as u8);
            arithmetic_completed(x, code, d, s, op, e, left, right, dest);
        }
    }
}

// The register model first tries its batch of strings. Otherwise it reduces
// the emitted register window from the right and keeps the resulting heap.
proof fn execute_concat(g:Gen,x:Ctx,code:Seq<u32>,d:Snapshot,vs:Seq<Value>,s:Store,out:(Value,Store),dest:int)
    -> (e: Snapshot)
    requires
        0 <= d.3 < code.len(), tag(code[d.3]) == 53, a_of(code[d.3]) == dest, b_of(code[d.3]) == vs.len(),
        0 <= dest && dest + vs.len() <= x.l.regs.len() <= d.0.len(), 2 <= vs.len(),
        forall |j: int| 0 <= j < vs.len() ==> d.0[dest + j] == #[trigger] vs[j],
        g.top<=dest, reflects(g,x,d,s), concat_result(x,vs,s)==Some(out),
    ensures
        reaches(x.l,code,d,e), e.3==d.3+1, e.0[dest]==out.0, e.0.len()==d.0.len(),
        reflects(g,x,e,out.1), frame(x,d,e,dest,0,false),
        vs.len()==2 ==> completed_value(x,code,d,s,out,dest,d.3+1),
{
    let w = code[d.3];
    let end = d.3 + 1;
    let n=x.l.regs.len() as int;
    reflected_heap(g,x,d,s);
    if super::super::strings::result(&x.l,vs).is_some() {
        super::super::strings::execute_window(&x.l, d.0, vs, w);
        let e = transition(&x.l, d.0, d.1, d.2, d.3, code);
        once(x.l, code, d);
        assert(e.0.skip(n) =~= d.0.skip(n));
        assert(e.0.take(g.top) =~= s.locals);
        if vs.len()==2 {
            assert(e.0 =~= d.0.update(dest, out.0));
            primitive_completed(x, code, d, out.0, s, dest, end);
        }
        return e;
    }
    if valid(&x.l, d.0, d.1, d.2, d.3, code) {
        super::super::strings::admitted_window(&x.l, d.0, vs, w);
        assert(false);
    }
    assert(d.0.subrange(dest, dest + vs.len()) =~= vs);
    concat_keeps_size(x.l, vs, heap(x.l, d));
    assert(!asks(x.l,d,code));
    let h=store_heap(s);
    let reply=concat_reduce(x.l,vs,h).unwrap();
    concat_keeps_registrations(x.l,vs,h,reply);
    republish_reply(s,reply.1);
    concat_effect(x,vs,s);
    let e=concat_answered(x.l,d,code);
    assert(e==after_value(x,d,out,dest,end));
    action_projection(g,x,d,s,out,dest,end);
    assert(frame(x,d,e,dest,0,false));
    assert(world_trace(x.l,e,code,0)==Some(e));
    assert(world_trace(x.l,d,code,1)==Some(e));
    e
}

proof fn concatenated(a: Gen, b: Gen, op: Seq<char>, dest: int, l: int, r: int)
    requires op==".."@, emitted(a,b,53,dest,2,0,false), a.top<=dest, l==dest, r==dest+1,
    ensures operated(a, b, op, dest, l, r),
{
    words();
    assert forall |x: Ctx, code: Seq<u32>, d: Snapshot| #[trigger] starts(a.code.len() as int, b, x, code, d)
        && l < x.l.regs.len() && r < x.l.regs.len() && binary_effect(x, op, d.0[l], d.0[r], store(b, x, d)).is_some()
        implies completed_value(x, code, d, store(b, x, d), binary_effect(x, op, d.0[l], d.0[r], store(b, x, d)).unwrap(),
            dest, b.code.len() as int) by {
        let vs = seq![d.0[l], d.0[r]];
        let w = code[d.3];
        assert(w == b.code.last());
        assert forall |j: int| 0 <= j < vs.len() implies d.0[dest + j] == #[trigger] vs[j] by { }
        let s = store(b, x, d);
        execute_concat(b,x,code,d,vs,s,binary_effect(x,op,d.0[l],d.0[r],s).unwrap(),dest);
    }
}

// A comparison word whose operands are integers.
pub(crate) closed spec fn ready(w: u32, regs: Seq<Value>, constants: Seq<Value>) -> bool {
    &&& 57 <= tag(w) <= 65 && a_of(w) < regs.len() && regs[a_of(w)] is Int
    &&& match tag(w) {
        57 | 58 | 59 => b_of(w) < regs.len() && regs[b_of(w)] is Int,
        60 => b_of(w) < constants.len() && constants[b_of(w)] is Int,
        _ => c_of(w) <= 1,
    }
}

// Whether the comparison follows its jump.
pub(crate) closed spec fn follows(w: u32, regs: Seq<Value>, constants: Seq<Value>) -> bool {
    crate::compare(w, regs, constants) == (w & (1u32 << 15) != 0)
}

// Take the comparison's branch using the heap after its answer.
#[verifier::spinoff_prover]
proof fn compare_step(x: Ctx, code: Seq<u32>, d: Snapshot, on: bool, h: Heap) -> (e: Snapshot)
    requires
        0 <= d.3 && d.3 + 2 < code.len() && tag(code[d.3 + 1]) == 56,
        0 <= d.3 + 2 + delta(code[d.3 + 1]) < code.len(), x.l.regs.len() <= d.0.len(),
        compare_vote(x.l, d, code[d.3]) == Some((on, h)),
        super::super::capture::open_below(d.1,x.l.regs.len() as int),
    ensures
        reaches(x.l, code, d, e), e.3 == comparison_end(code, d.3, on),
        frame(x,d,e,x.l.regs.len() as int,0,false),
        e.0.take(x.l.regs.len() as int) == reply_regs(x.l,d,h), heap(x.l, e) == h,
{
    let w = code[d.3];
    let n = x.l.regs.len() as int;
    let regs = d.0.take(n);
    let pc = comparison_end(code, d.3, on);
    let after=reply_regs(x.l,d,h);
    let e: Snapshot = (after + h.outside, h.log, h.id, pc);
    let slots=super::super::capture::open_slots(d.1);
    super::super::capture::published(slots,d.0);
    super::super::capture::refresh_length(regs,h.open);
    if ready(w, regs, x.l.constants@) {
        assert(h==heap(x.l,d));
        super::super::capture::refresh_published(slots,d.0);
        super::super::capture::refresh_prefix(d.0,h.open,n);
        assert(after==regs);
        scalar_step(x.l, code, d, regs, pc);
    } else {
        assert(!crate::valid(w, regs, x.l.constants@, d.3, code));
        assert(!valid(&x.l, d.0, d.1, d.2, d.3, code));
        assert(compare_answer(x.l, d, code) == Some(e));
        assert(world_trace(x.l, e, code, 0) == Some(e));
        assert(world_trace(x.l, d, code, 1) == Some(e));
    }
    assert(reply_shape(heap(x.l,d),h));
    super::super::capture::publish_refreshed(slots,regs,h.open);
    super::super::capture::publish_prefix(slots,e.0,n);
    assert(e.0.skip(n) =~= h.outside);
    assert(e.0.take(n) =~= after);
    assert forall |i:int| 0<=i<n && !slots.contains(i) implies #[trigger] e.0[i]==d.0[i] by {
        super::super::capture::refreshed(regs,h.open,i);
    }
    assert(frame(x,d,e,n,0,false));
    e
}

proof fn materialize(t: Gen, b: Gen, x: Ctx, code: Seq<u32>, d: Snapshot, dest: int) -> (f: Snapshot)
    requires
        0 <= d.3, t.code.len() == d.3 + 1, boolean_tail(t, b, dest), b.code.len() < code.len(),
        forall |i: int| d.3 <= i < b.code.len() ==> #[trigger] code[i] == b.code[i],
        compare_vote(x.l, d, code[d.3]).is_some(), 0 <= dest < x.l.regs.len() <= d.0.len(),
        super::super::capture::open_below(d.1,x.l.regs.len() as int),
    ensures
        reaches(x.l, code, d, f), f.3 == b.code.len(), f.0.len() == d.0.len(),
        frame(x,d,f,dest,0,false),
        ({let (vote,h)=compare_vote(x.l,d,code[d.3]).unwrap();
            &&& f.0.take(x.l.regs.len() as int)==reply_regs(x.l,d,h).update(dest,Value::Bool(vote))
            &&& f.0.skip(x.l.regs.len() as int)==h.outside && f.1==h.log && f.2==h.id
        }),
{
    let n = d.3;
    let (on, h) = compare_vote(x.l, d, code[n]).unwrap();
    assert(code[n + 1] == b.code[n + 1] && code[n + 2] == b.code[n + 2] && code[n + 3] == b.code[n + 3]);
    let e = compare_step(x, code, d, on, h);
    write_value(x, code, e, dest, Value::Bool(on), n + 4);
    let f: Snapshot = (e.0.update(dest, Value::Bool(on)), e.1, e.2, n + 4);
    join(x.l, code, d, e, f);
    assert(frame(x,e,f,dest,0,false));
    compose_frame(x,d,e,f,x.l.regs.len() as int,dest,dest);
    assert(f.0.take(x.l.regs.len() as int) =~= reply_regs(x.l,d,h).update(dest, Value::Bool(on)));
    assert(f.0.skip(x.l.regs.len() as int) =~= e.0.skip(x.l.regs.len() as int));
    f
}

proof fn decoded_vote(x:Ctx,d:Snapshot,w:u32,op:Seq<char>,l:Value,r:Value,jump:bool,s:Store,out:(Value,Store))
    requires
        known(op), binary_effect(x,op,l,r,s)==Some(out), heap(x.l,d)==store_heap(s),
        super::super::capture::open_below(s.log,s.locals.len() as int), x.l.regs.len()<=d.0.len(),
        comparison_operands(x.l,d,w)==Some((comparison_event(op).unwrap(),
            if op==">"@ || op==">="@ { r } else { l }, if op==">"@ || op==">="@ { l } else { r })),
        (w & 32768u32 != 0)==((op=="~="@)!=jump),
    ensures
        out.0 is Bool, out.1.outside.len()==s.outside.len(),
        compare_vote(x.l,d,w)==Some((live(out.0)==jump,store_heap(out.1))),
{
    words();
    let (e,a,b)=comparison_operands(x.l,d,w).unwrap();
    if l is Int && r is Int {
        comparison::scalar(x.l,e,a,b);
        assert(comparison::compare(x.l,e,a,b)==Some(live(out.0)!=(op=="~="@)));
    }
    assert(binary_effect(x,op,l,r,s)==comparison_effect(x,op,l,r,s));
    let regs=d.0.take(x.l.regs.len() as int);
    if ready(w,regs,x.l.constants@) {
        assert(regs[a_of(w)]==d.0[a_of(w)]);
        if 57<=tag(w)<=59 { assert(regs[b_of(w)]==d.0[b_of(w)]); }
        comparison::scalar(x.l,e,a,b);
        assert(comparison::compare(x.l,e,a,b)==Some(crate::compare(w,regs,x.l.constants@)));
    }
    assert(1u32<<15==32768u32) by(bit_vector);
    let k=w & 32768u32 != 0;
    if let Some(v)=comparison::compare(x.l,e,a,b) {
        assert(out==(Value::Bool(v!=(op=="~="@)),s));
        assert(compare_vote(x.l,d,w)==Some((v==k,store_heap(s))));
    } else {
        let args=seq![a,b];
        assert(comparison_pair(e,a,b));
        let req=Request::Compare(e);
        let (vs,h)=ask(req,args,heap(x.l,d)).unwrap();
        assert(request_value(x,req,args,s)==Some((first_result(vs),out.1)));
        assert(out.1==reply_store(s,h));
        republish_reply(s,h);
        assert(out.0==Value::Bool(live(first_result(vs))!=(op=="~="@)));
        assert(compare_vote(x.l,d,w)==Some((live(first_result(vs))==k,h)));
    }
}

proof fn register_vote(x: Ctx, d: Snapshot, w: u32, op: Seq<char>, l: int, r: int, jump: bool, s: Store, out: (Value, Store))
    requires
        known(op), 0 <= l <= 255, 0 <= r <= 255, l < x.l.regs.len(), r < x.l.regs.len() <= d.0.len(),
        w == branch::relation_word(op, l as u8, r as u8, jump),
        heap(x.l,d)==store_heap(s), super::super::capture::open_below(s.log,s.locals.len() as int),
        binary_effect(x, op, d.0[l], d.0[r], s) == Some(out),
    ensures
        out.0 is Bool, out.1.outside.len() == s.outside.len(),
        compare_vote(x.l,d,w)==Some((live(out.0)==jump,store_heap(out.1))),
{
    words();
    branch::relation_word_fields(op, l as u8, r as u8, jump);
    assert(1u32<<15==32768u32) by(bit_vector);
    decoded_vote(x,d,w,op,d.0[l],d.0[r],jump,s,out);
}

proof fn relation_operated(a: Gen, t: Gen, b: Gen, op: Seq<char>, dest: int, l: int, r: int, w: u32)
    requires
        known(op), 0 <= l <= 255, 0 <= r <= 255, w == branch::relation_word(op, l as u8, r as u8, true),
        pushed(a, t, w), boolean_tail(t, b, dest), 0 <= dest < b.stack,
    ensures operated(a, b, op, dest, l, r), statement::raised::relation_faults(a,b,op,l,r),
{
    reveal(boolean_tail);
    statement::raised::relation_faults_emitted(a,t,b,op,true,l,r,w);
    grown(a, t, b);
    words();
    branch::relation_word_fields(op, l as u8, r as u8, true);
    assert(b.code[a.code.len() as int] == t.code[a.code.len() as int]);
    assert forall |x: Ctx, code: Seq<u32>, d: Snapshot| #[trigger] starts(a.code.len() as int, b, x, code, d)
        && l < x.l.regs.len() && r < x.l.regs.len() && binary_effect(x, op, d.0[l], d.0[r], store(b, x, d)).is_some()
        implies completed_value(x, code, d, store(b, x, d), binary_effect(x, op, d.0[l], d.0[r], store(b, x, d)).unwrap(),
            dest, b.code.len() as int) by {
        assert(code[d.3] == w);
        let s = store(b, x, d);
        let out = binary_effect(x, op, d.0[l], d.0[r], s).unwrap();
        reflected_heap(b,x,d,s);
        binary_keeps_locals(x,op,d.0[l],d.0[r],s);
        register_vote(x, d, w, op, l, r, true, s, out);
        let f = materialize(t, b, x, code, d, dest);
        let n = x.l.regs.len() as int;
        assert(f.0 =~= f.0.take(n) + f.0.skip(n));
        assert(f == after_value(x, d, out, dest, b.code.len() as int));
    }
}

// The negated fast immediate must not reach the source request for t - 17.
proof fn sub_table_example(e: Expr, table: Expr, g: Scope, x: Ctx, s: Store, id: usize, v: Value, h: Heap)
    requires
        e == Expr::Binary("-", Box::new(table), Box::new(Expr::Int(17)), None),
        table is Var, slot(table->Var_0@, g) == Some(0usize), s.locals.len() > 0, s.locals[0] == Value::Table(id),
        h.outside.len() == s.outside.len(),
        ask(Request::Arithmetic(1), seq![Value::Table(id), Value::Int(17)],
            store_heap(s)) == Some((seq![v],h)),
    ensures eval(e, g, x, s) == Some((v, reply_store(s,h))),
{
    assert(place_of(table, g, x, s) == Some((Ref::Slot(0), s)));
    assert(eval(table, g, x, s) == Some((Value::Table(id), s)));
    local_operand(table,g);
    assert(eval(e,g,x,s)==combine_operand("-"@,table,Value::Table(id),Expr::Int(17),g,x,s));
}

pub(super) closed spec fn plain_binary(op:Seq<char>,rhs:Expr) -> bool {
    source_arithmetic::subtraction_literal(op,folding::unfolded_number(rhs)).is_none()
}

proof fn applied_meaning(e:Expr,g:Scope,left:int)
    requires e is Binary, !logical(e->Binary_0@), plain_binary(e->Binary_0@,*e->Binary_2),
        e->Binary_0@!=".."@ ==> left==operand_index(*e->Binary_1,g),
        e->Binary_0@==".."@ ==> left<0,
    ensures refines(meaning(e,g),applied_at(e->Binary_0@,meaning(*e->Binary_1,g),meaning(*e->Binary_2,g),left)),
{
    let m1=meaning(*e->Binary_1,g);
    let m2=meaning(*e->Binary_2,g);
    let op=e->Binary_0@;
    let m=applied_at(op,m1,m2,left);
    assert forall |x:Ctx,s:Store| (#[trigger] meaning(e,g)(x,s)).is_some() implies m(x,s)==meaning(e,g)(x,s) by {
        assert(eval(e,g,x,s).is_some());
        assert(eval(*e->Binary_1,g,x,s).is_some());
        let (v,t)=eval(*e->Binary_1,g,x,s).unwrap();
        assert(eval(e,g,x,s)==combine_operand(op,*e->Binary_1,v,*e->Binary_2,g,x,t));
        reveal(combine_operand);
        reveal(combine);
        assert(eval(*e->Binary_2,g,x,t).is_some());
        let (w,u)=eval(*e->Binary_2,g,x,t).unwrap();
        let lhs=if op==".."@ {v} else {operand_read(*e->Binary_1,g,u,v)};
        assert(lhs==operand_value(u,left,v));
        assert(eval(e,g,x,s)==binary_effect(x,op,lhs,w,u));
    }
}

proof fn local_operand(e:Expr,g:Scope)
    requires bare(e) is Var,
    ensures operand_slot(e,g)==slot(bare(e)->Var_0@,g),
    decreases e,
{
    reveal(operand_slot);
    reveal_with_fuel(operand_syntax,2);
    reveal_with_fuel(operand_leaf_syntax,2);
    match e {
        Expr::Paren(inner) => {
            local_operand(*inner,g);
            assert(operand_syntax(e)==operand_syntax(*inner));
        },
        Expr::Var(name) => { assert(operand_syntax(e).name==Some(name@)); },
        _ => { assert(false); },
    }
}

proof fn local_pair(a: Gen, b: Gen, e: Expr, l: int, r: int, dest: int)
    requires
        sane(a), e is Binary, !logical(e->Binary_0@), e->Binary_0@!=".."@,
        operated(a, b, e->Binary_0@, dest, l, r), 0 <= dest < b.stack,
        0 <= l <= usize::MAX, 0 <= r <= usize::MAX,
        bare(*e->Binary_1) is Var, slot(bare(*e->Binary_1)->Var_0@, a.scope) == Some(l as usize),
        bare(*e->Binary_2) is Var, slot(bare(*e->Binary_2)->Var_0@, a.scope) == Some(r as usize),
    ensures grows(a, b), emits(a, b, e, dest, 255, true),
        event(e->Binary_0@).is_some() ==> tail_reached(a,b,e,dest,b.code.len()-2),
{
    let (m1, m2) = (meaning(*e->Binary_1, a.scope), meaning(*e->Binary_2, a.scope));
    let start = a.code.len() as int;
    stands_bare(*e->Binary_1);
    stands_bare(*e->Binary_2);
    local_operand(*e->Binary_1,a.scope);
    local_operand(*e->Binary_2,a.scope);
    bare_local(a, *e->Binary_1, bare(*e->Binary_1)->Var_0@, l, 0);
    bare_local(a, *e->Binary_2, bare(*e->Binary_2)->Var_0@, r, 0);
    same(a);
    pair(start, a, a, m1, m2, l, r, 255, 255, 255);
    operate_pair(start, a, b, e->Binary_0@, m1, m2, l, r, 255, dest);
    folding::variable_does_not_fold(*e->Binary_2);
    applied_meaning(e,a.scope,l);
    let model=applied_at(e->Binary_0@,m1,m2,l);
    weaken(start,b,model,meaning(e,a.scope),dest,255,true);
    if event(e->Binary_0@).is_some() {
        narrow_tail(start,b,model,meaning(e,a.scope),dest,b.code.len()-2);
    }
}

#[verifier::spinoff_prover]
proof fn late_numeral(a:Gen,begin:Gen,first:Gen,second:Gen,b:Gen,e:Expr,k:Constant,l:int,r:int,dest:int)
    requires grows(a,begin), a.code==begin.code, grows(begin,first), grows(first,second),
        e is Binary, !logical(e->Binary_0@), event(e->Binary_0@).is_some(),
        stands_constant(*e->Binary_1,k), operand_slot(*e->Binary_1,a.scope).is_none(),
        placed(begin,first,*e->Binary_2,r,dest,l),
        yields(first.code.len() as int,second,constant(k),l,255,true),
        operated(second,b,e->Binary_0@,dest,l,r), a.top<=dest<b.stack,
        0<=l<second.stack, plain_binary(e->Binary_0@,*e->Binary_2),
    ensures grows(a,b), emits(a,b,e,dest,dest,false), tail_reached(a,b,e,dest,b.code.len()-2),
        paired(a.code.len() as int,second,constant(k),meaning(*e->Binary_2,a.scope),l,r,dest),
{
    let start=a.code.len() as int;
    let left=constant(k);
    let right=meaning(*e->Binary_2,a.scope);
    grown(a,begin,first);
    grown(a,first,second);
    grown(a,second,b);
    relax(first.code.len() as int,second,left,l,255,true,l);
    pair(start,first,second,right,left,r,l,if l==dest {255} else {dest},l,dest);
    assert forall |x:Ctx,code:Seq<u32>,c:Snapshot| #[trigger] starts(start,second,x,code,c)
        && left(x,store(second,x,c)).is_some() && right(x,left(x,store(second,x,c)).unwrap().1).is_some()
        implies ({
            let one=left(x,store(second,x,c)).unwrap();
            let last=right(x,one.1).unwrap();
            exists |d:Snapshot| #[trigger] lands(second,x,code,c,last,d,r,dest,false)
                && 0<=l<x.l.regs.len() && d.0[l]==one.0
        }) by {
        let s=store(second,x,c);
        let one=left(x,s).unwrap();
        let last=right(x,s).unwrap();
        let d=choose |d:Snapshot| #[trigger] lands(second,x,code,c,(one.0,last.1),d,l,dest,false)
            && 0<=r<x.l.regs.len() && d.0[r]==operand_value(last.1,r,last.0);
        if r<a.top {
            operand_syntax_agrees(*e->Binary_2,a.scope,x,s,last.0,last.1);
            assert(operand_slot(*e->Binary_2,a.scope)==Some(r as usize));
        }
        assert(d.0[r]==last.0);
        assert(lands(second,x,code,c,last,d,r,dest,false));
    }
    assert(paired(start,second,left,right,l,r,dest));
    operate_pair(start,second,b,e->Binary_0@,left,right,l,r,dest,dest);
    applied_meaning(e,a.scope,-1);
    let m=applied(e->Binary_0@,left,right);
    assert forall |x:Ctx,s:Store| (#[trigger] meaning(e,a.scope)(x,s)).is_some() implies
        m(x,s)==meaning(e,a.scope)(x,s) by {
        assert(eval(*e->Binary_1,a.scope,x,s).is_some());
    }
    weaken(start,b,m,meaning(e,a.scope),dest,dest,true);
    settle(a,b,e,dest,dest,true);
    narrow_tail(start,b,m,meaning(e,a.scope),dest,b.code.len()-2);
}

proof fn operand_pair(a: Gen, begin: Gen, first: Gen, second: Gen, b: Gen, e: Expr, l: int, r: int, dest: int, n1: int, n2: int)
    requires
        grows(a, begin), a.code == begin.code, e is Binary, !logical(e->Binary_0@), e->Binary_0@!=".."@,
        grows(begin, first), grows(first, second),
        placed(begin, first, *e->Binary_1, l, dest, n1), placed(first, second, *e->Binary_2, r, n1, n2),
        plain_binary(e->Binary_0@,*e->Binary_2), operated(second, b, e->Binary_0@, dest, l, r), a.top <= dest < b.stack,
    ensures grows(a, b), emits(a, b, e, dest, dest, false),
        event(e->Binary_0@).is_some() ==> tail_reached(a,b,e,dest,b.code.len()-2),
{
    let (m1, m2) = (meaning(*e->Binary_1, a.scope), meaning(*e->Binary_2, a.scope));
    let start = a.code.len() as int;
    grown(a, begin, first);
    grown(a, first, second);
    grown(a, second, b);
    pair(start, first, second, m1, m2, l, r, if n1 == dest { 255 } else { dest }, if n2 == n1 { 255 } else { n1 }, dest);
    operate_pair(start, second, b, e->Binary_0@, m1, m2, l, r, dest, dest);
    let left=if l<a.top {l} else {-1};
    applied_meaning(e,a.scope,left);
    let model=applied_at(e->Binary_0@,m1,m2,left);
    weaken(start,b,model,meaning(e,a.scope),dest,dest,true);
    settle(a,b,e,dest,dest,true);
    if event(e->Binary_0@).is_some() {
        narrow_tail(start,b,model,meaning(e,a.scope),dest,b.code.len()-2);
    }
}

proof fn pair_binary(a: Gen, first: Gen, second: Gen, b: Gen, e: Expr, l: int, next: int, dest: int)
    requires
        e is Binary, !logical(e->Binary_0@), grows(a, first), grows(first, second),
        if e->Binary_0@ == ".."@ { l == dest && next == dest + 1 && emits(a, first, *e->Binary_1, dest, dest, false) }
        else { placed(a, first, *e->Binary_1, l, dest, next) },
        emits(first, second, *e->Binary_2, next, next, false), dest <= next,
        plain_binary(e->Binary_0@,*e->Binary_2), operated(second, b, e->Binary_0@, dest, l, next), a.top <= dest < b.stack,
    ensures grows(a, b), emits(a, b, e, dest, dest, false),
        event(e->Binary_0@).is_some() ==> tail_reached(a,b,e,dest,b.code.len()-2),
{
    let (m1, m2) = (meaning(*e->Binary_1, a.scope), meaning(*e->Binary_2, a.scope));
    let start = a.code.len() as int;
    grown(a, first, second);
    grown(a, second, b);
    let left=if l<a.top {l} else {-1};
    applied_meaning(e,a.scope,left);
    pair(start, first, second, m1, m2, l, next, if next == dest { 255 } else { dest }, next, dest);
    operate_pair(start, second, b, e->Binary_0@, m1, m2, l, next, dest, dest);
    let model=applied_at(e->Binary_0@,m1,m2,left);
    weaken(start,b,model,meaning(e,a.scope),dest,dest,true);
    settle(a,b,e,dest,dest,true);
    if event(e->Binary_0@).is_some() {
        narrow_tail(start,b,model,meaning(e,a.scope),dest,b.code.len()-2);
    }
}

// A literal operand travels in the instruction or in the pool.

pub(crate) closed spec fn against(op: Seq<char>, flip: bool, i: i64) -> ValueAction {
    against_constant(op, flip, Constant::Int(i))
}

spec fn against_constant(op: Seq<char>, flip: bool, k: Constant) -> ValueAction {
    |x: Ctx, v: Value, s: Store| {
        let n=constant_value(k,x.l);
        if flip {
            if folding::nan_value(n) { None } else { binary_effect(x,op,n,v,s) }
        } else { source_binary_effect(x,op,v,n,s,source_arithmetic::subtraction_literal(op,Some(n))) }
    }
}

proof fn against_meaning(e: Expr, g: Scope, flip: bool, k: Constant)
    requires
        e is Binary, event(e->Binary_0@).is_some(),
        flip ==> e->Binary_0@!="-"@,
        folding::unfolded_number(if flip { *e->Binary_1 } else { *e->Binary_2 })==Some(folding::number_constant(k)),
        k is Int || k is Float,
        folds_to(if flip { *e->Binary_1 } else { *e->Binary_2 }, k),
    ensures refines(meaning(e, g),
        acted(meaning(if flip { *e->Binary_2 } else { *e->Binary_1 }, g), against_constant(e->Binary_0@, flip, k))),
{
    let input = if flip { *e->Binary_2 } else { *e->Binary_1 };
    let m = acted(meaning(input, g), against_constant(e->Binary_0@, flip, k));
    assert forall |x: Ctx, s: Store| (#[trigger] meaning(e, g)(x, s)).is_some() implies m(x, s) == meaning(e, g)(x, s) by {
        let left=*e->Binary_1;
        let right=*e->Binary_2;
        let op=e->Binary_0@;
        let (v,u)=eval(left,g,x,s).unwrap();
        assert(eval(e,g,x,s)==combine_operand(op,left,v,right,g,x,u));
        assert(eval(right,g,x,u).is_some());
        let (w,t)=eval(right,g,x,u).unwrap();
        let n=folding::number_constant(k);
        if flip {
            folding::unfolded_agrees(left,g,x,s,n);
            folding::numeral_operand(left,g);
            folding::folded_literal_not_nan(left,g,x,s,n);
        } else {
            folding::unfolded_agrees(right,g,x,u,n);
            operand_syntax_agrees(left,g,x,s,v,u);
            assert(operand_read(left,g,t,v)==v);
        }
    }
}

// The result forms shared by both literal encodings.
pub(crate) closed spec fn math_done(a: Gen, b: Gen, e: Expr, dest: int) -> bool {
    &&& grows(a, b)
    &&& a.top <= dest ==> emits(a, b, e, dest, dest, false)
    &&& reads_local(*e->Binary_1, a.scope) || reads_local(*e->Binary_2, a.scope) ==> emits(a, b, e, dest, 255, true)
    &&& tail_reached(a,b,e,dest,b.code.len()-2)
}

proof fn literal_math(a: Gen, begin: Gen, read: Gen, b: Gen, e: Expr, flip: bool, k: Constant, reg: int, dest: int, next: int)
    requires
        grows(a, begin), a.code == begin.code, grows(begin, read), e is Binary, event(e->Binary_0@).is_some(),
        flip ==> e->Binary_0@!="-"@, k is Int || k is Float,
        folding::unfolded_number(if flip { *e->Binary_1 } else { *e->Binary_2 })==Some(folding::number_constant(k)),
        folds_to(if flip { *e->Binary_1 } else { *e->Binary_2 }, k),
        !(bare(if flip { *e->Binary_1 } else { *e->Binary_2 }) is Var),
        placed(begin, read, if flip { *e->Binary_2 } else { *e->Binary_1 }, reg, dest, next),
        stepped(read, b, against_constant(e->Binary_0@, flip, k), dest, reg), 0 <= dest < b.stack,
        b.code.len()==read.code.len()+2, result_suffix(b,dest,read.code.len() as int),
    ensures math_done(a, b, e, dest),
{
    let input = if flip { *e->Binary_2 } else { *e->Binary_1 };
    let f = against_constant(e->Binary_0@, flip, k);
    let start = a.code.len() as int;
    grown(a, begin, read);
    operand_step(begin, read, b, input, f, reg, dest, next);
    grown(a, begin, b);
    against_meaning(e, a.scope, flip, k);
    let m = acted(meaning(input, a.scope), f);
    if a.top <= dest { weaken(start, b, m, meaning(e, a.scope), dest, dest, false); }
    if reads_local(*e->Binary_1,a.scope) || reads_local(*e->Binary_2,a.scope) {
        assert(reads_local(input,a.scope)) by { reveal(reads_local); }
        local_operand(input,a.scope);
        assert(next==dest) by { reveal(placed); reveal(operand_index); reveal(reads_local); reveal(grows); reveal(later); }
    }
    if next == dest { weaken(start, b, m, meaning(e, a.scope), dest, 255, true); }
    assert forall |x:Ctx,s:Store| (#[trigger] eval(e,a.scope,x,s)).is_some()
        implies meaning(input,a.scope)(x,s).is_some() by {
        assert(meaning(e,a.scope)(x,s).is_some());
        assert(m(x,s)==meaning(e,a.scope)(x,s));
        reveal(acted);
    }
    tail_after_value(a,read,b,meaning(e,a.scope),dest,meaning(input,a.scope),reg,if next==dest {255} else {dest});
}

proof fn immediate_action(read: Gen, b: Gen, op: Seq<char>, event_id: usize, flip: bool, i: i64,
                          w: lowering::Immediate, reg: int, dest: int)
    requires
        event(op) == Some(event_id),
        lowering::encodable(event_id, flip, i), lowering::correct(w, event_id, flip, i), grows(read, b),
        0 <= dest <= 255, 0 <= reg <= 255, dest < b.stack, b.code == lowering::emitted(read.code, w, dest as u8, reg as u8),
    ensures stepped(read,b,against(op,flip,i),dest,reg),
        b.code.len()==read.code.len()+2, result_suffix(b,dest,read.code.len() as int),
        statement::raised::action_faults(read,b,statement::raised::against_fault(op,flip,Constant::Int(i)),reg),
{
    statement::raised::immediate_faults_emitted(read,b,op,event_id,flip,i,w,reg,dest);
    let f = against(op, flip, i);
    words();
    lowering::emitted_words(read.code, w, dest as u8, reg as u8);
    lowering::immediate_primary(w,event_id,flip,i);
    lowering::immediate_fields(w,event_id,flip,i,dest as u8,reg as u8);
    assert forall |x: Ctx, code: Seq<u32>, d: Snapshot| #[trigger] starts(read.code.len() as int, b, x, code, d)
        && reg < x.l.regs.len() && f(x, d.0[reg], store(b, x, d)).is_some() implies
        completed_value(x, code, d, store(b, x, d), f(x, d.0[reg], store(b, x, d)).unwrap(), dest, b.code.len() as int) by {
        assert(code[d.3] == b.code[d.3] && code[d.3 + 1] == b.code[d.3 + 1]);
        let s=store(b,x,d);
        reflected_heap(b,x,d,s);
        let (left, right) = if flip { (Value::Int(i), d.0[reg]) } else { (d.0[reg], Value::Int(i)) };
        if folding::arithmetic_inputs(event_id,left,right) {
            let v=f(x,d.0[reg],s).unwrap().0;
            if event_id == 7 {
                assert(op=="-"@ && !flip);
                selected_subtraction_word(x,code,d,s,i,w,dest as u8,reg as u8,read.code,v);
            } else if d.0[reg] is Int {
                let regs = d.0.take(x.l.regs.len() as int);
                lowering::immediate_math(w, event_id, flip, i, dest as u8, reg as u8, read.code, regs, x.l.constants@, code, d.3);
                write_value(x, code, d, dest, v, d.3 + 2);
                primitive_completed(x, code, d, v, s, dest, d.3 + 2);
            } else {
                lowering::immediate_fields(w,event_id,flip,i,dest as u8,reg as u8);
                if event_id==6 && flip { folding::numeric_commutes(6,left,right); }
                if event_id==16 && !flip { folding::numeric_shift_negation(left,i); }
                assert(numeric_answer(x.l,d,code)==Some(v));
                numeric_completed(x,code,d,s,dest,v);
            }
        } else {
            immediate_request(x.l, d, code, event_id, flip, i, w, dest as u8, reg as u8);
            arithmetic_completed(x, code, d, s, op, event_id, left, right, dest);
        }
    }
}

proof fn immediate_math(a: Gen, read: Gen, b: Gen, e: Expr, event_id: usize, flip: bool, i: i64, w: lowering::Immediate,
                        reg: int, dest: int, next: int)
    requires
        sane(a), grows(a, read), e is Binary, event(e->Binary_0@) == Some(event_id),
        folding::unfolded_number(if flip { *e->Binary_1 } else { *e->Binary_2 })==Some(Value::Int(i)),
        folds_to(if flip { *e->Binary_1 } else { *e->Binary_2 }, Constant::Int(i)),
        !(bare(if flip { *e->Binary_1 } else { *e->Binary_2 }) is Var),
        placed(a, read, if flip { *e->Binary_2 } else { *e->Binary_1 }, reg, dest, next),
        statement::raised::faults(a,read,if flip {*e->Binary_2} else {*e->Binary_1},reg,dest,false),
        lowering::encodable(event_id, flip, i), lowering::correct(w, event_id, flip, i), grows(read, b),
        0 <= dest <= 255, 0 <= reg <= 255, dest < b.stack, b.code == lowering::emitted(read.code, w, dest as u8, reg as u8),
    ensures math_done(a, b, e, dest), statement::raised::arithmetic_faults(a,b,e,dest),
{
    immediate_action(read,b,e->Binary_0@,event_id,flip,i,w,reg,dest);
    same(a);
    literal_math(a, a, read, b, e, flip, Constant::Int(i), reg, dest, next);
    statement::raised::literal_arithmetic_fault(a,a,read,b,e,flip,Constant::Int(i),reg,dest,next);
}

#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
proof fn indexed_action(read: Gen, b: Gen, op: Seq<char>, event_id: usize, flip: bool, value: Constant,
                        index: int, reg: int, dest: int, w: u32, helper: u32)
    requires
        event(op) == Some(event_id), lowering::allowed(event_id, flip, value is Int), grows(read, b),
        value is Int ==> !lowering::encodable(event_id,flip,value->Int_0),
        0 <= dest <= 255, 0 <= reg <= 255, dest < b.stack,
        0 <= index <= 255, index < read.constants.len(), same_constant(read.constants[index], value),
        b.code == read.code.push(w).push(helper), tag(w) == event_id + 16, a_of(w) == dest, b_of(w) == reg, c_of(w) == index,
        tag(helper) == 48, a_of(helper) == reg, b_of(helper) == index, c_of(helper) == event_id,
        (helper & (1u32 << 15) != 0) == flip,
    ensures stepped(read,b,against_constant(op,flip,value),dest,reg),
        b.code.len()==read.code.len()+2, result_suffix(b,dest,read.code.len() as int),
        statement::raised::action_faults(read,b,statement::raised::against_fault(op,flip,value),reg),
{
    statement::raised::indexed_faults_emitted(read,b,op,event_id,flip,value,index,reg,dest,w,helper);
    words();
    assert(b.code[read.code.len() as int]==w && b.code[read.code.len() as int+1]==helper);
    {
        let f = against_constant(op, flip, value);
        assert forall |x: Ctx, code: Seq<u32>, d: Snapshot| #[trigger] starts(read.code.len() as int, b, x, code, d)
            && reg < x.l.regs.len() && f(x, d.0[reg], store(b, x, d)).is_some() implies
            completed_value(x, code, d, store(b, x, d), f(x, d.0[reg], store(b, x, d)).unwrap(), dest, b.code.len() as int) by {
            assert(code[d.3] == b.code[d.3] && code[d.3 + 1] == b.code[d.3 + 1]);
            assert(b.constants[index] == read.constants[index]);
            let operand=constant_value(value,x.l);
            pool_consumers::read_pool(b,x,code,d.3,pool_consumers::PoolUse::Arithmetic,index,value);
            pool_consumers::read_pool(b,x,code,d.3+1,pool_consumers::PoolUse::Helper,index,value);
            let s = store(b, x, d);
            reflected_heap(b,x,d,s);
            let (left, right) = if flip { (operand, d.0[reg]) } else { (d.0[reg], operand) };
            if let Some(v) = folding::numeric_binary(event_id,left,right) {
                if left is Int && right is Int && event_id!=10 && event_id!=11 {
                    let regs = d.0.take(x.l.regs.len() as int);
                    lowering::indexed_math(event_id, flip, dest as u8, reg as u8, index as u8, w, helper, regs, x.l.constants@,
                        code, d.3);
                    write_value(x, code, d, dest, v, d.3 + 2);
                    primitive_completed(x, code, d, v, s, dest, d.3 + 2);
                } else {
                    if flip { folding::numeric_commutes(event_id,left,right); }
                    assert(numeric_answer(x.l,d,code)==Some(v));
                    numeric_completed(x,code,d,s,dest,v);
                }
            } else {
                indexed_request(x.l, d, code, event_id, flip, dest, reg, index);
                arithmetic_completed(x, code, d, s, op, event_id, left, right, dest);
            }
        }
    }
}

pub(crate) open spec fn arithmetic_sources(b:Gen,e:Expr) -> bool {
    pool_consumers::selected_source_at(b,b.code.len()-2,pool_consumers::PoolUse::Arithmetic,e)
        && pool_consumers::selected_source_at(b,b.code.len()-1,pool_consumers::PoolUse::Helper,e)
}

proof fn certify_indexed_arithmetic(read:Gen,fast:Gen,b:Gen,e:Expr,k:Constant,i:int,event:int,flip:bool,w:u32,h:u32)
    requires pushed(read,fast,w), pushed(fast,b,h), 6<=event<=15,
        tag(w)==event+16, c_of(w)==i, w&32768u32==0,
        tag(h)==48, b_of(h)==i, c_of(h)==event, (h&32768u32!=0)==flip,
        0<=i<read.constants.len(), same_constant(read.constants[i],k), folds_to(e,k),
    ensures arithmetic_sources(b,e),
{
    reveal(pushed); reveal(emitted); reveal(grows); reveal(later); reveal(prefix);
    literal_constant(e,k);
    assert(fast.constants[i]==read.constants[i] && b.constants[i]==fast.constants[i]);
    assert(prefix(fast.code,b.code));
    pool_consumers::certify_abc(read,fast,b,tag(w),a_of(w),b_of(w),i,false,pool_consumers::PoolUse::Arithmetic,i,k);
    pool_consumers::certify_source(b,read.code.len() as int,pool_consumers::PoolUse::Arithmetic,e,k);
    pool_consumers::certify_abc(fast,b,b,48,a_of(h),i,event,flip,pool_consumers::PoolUse::Helper,i,k);
    pool_consumers::certify_source(b,fast.code.len() as int,pool_consumers::PoolUse::Helper,e,k);
}

proof fn indexed_math(a: Gen, pooled: Gen, read: Gen, b: Gen, e: Expr, event_id: usize, flip: bool, value: Constant,
                      index: int, reg: int, dest: int, next: int, w: u32, helper: u32)
    requires
        extended(a, pooled), grows(pooled, read), e is Binary, event(e->Binary_0@) == Some(event_id),
        value is Int || value is Float,
        value is Int ==> !lowering::encodable(event_id,flip,value->Int_0),
        folding::unfolded_number(if flip { *e->Binary_1 } else { *e->Binary_2 })==Some(folding::number_constant(value)),
        folds_to(if flip { *e->Binary_1 } else { *e->Binary_2 }, value),
        !(bare(if flip { *e->Binary_1 } else { *e->Binary_2 }) is Var),
        placed(pooled, read, if flip { *e->Binary_2 } else { *e->Binary_1 }, reg, dest, next),
        statement::raised::faults(pooled,read,if flip {*e->Binary_2} else {*e->Binary_1},reg,dest,false),
        lowering::allowed(event_id, flip, value is Int), grows(read, b), 0 <= dest <= 255, 0 <= reg <= 255, dest < b.stack,
        0 <= index <= 255, index < pooled.constants.len(), same_constant(pooled.constants[index], value),
        b.code == read.code.push(w).push(helper), tag(w) == event_id + 16, a_of(w) == dest, b_of(w) == reg, c_of(w) == index,
        tag(helper) == 48, a_of(helper) == reg, b_of(helper) == index, c_of(helper) == event_id,
        (helper & (1u32 << 15) != 0) == flip,
    ensures math_done(a, b, e, dest), statement::raised::arithmetic_faults(a,b,e,dest),
{
    assert(read.constants[index]==pooled.constants[index]);
    indexed_action(read,b,e->Binary_0@,event_id,flip,value,index,reg,dest,w,helper);
    literal_math(a, pooled, read, b, e, flip, value, reg, dest, next);
    statement::raised::literal_arithmetic_fault(a,pooled,read,b,e,flip,value,reg,dest,next);
}

// Chains

pub(crate) closed spec fn folded(first: Expr, steps: Seq<(&'static str, Expr)>, g: Scope) -> M {
    |x: Ctx, s: Store| chained(first, steps, g, x, s)
}

proof fn step_smaller(e: Expr, i: int)
    requires e is Chain, 0 <= i < e->Chain_1.len(),
    ensures decreases_to!(e => e->Chain_1@[i].1),
{
    broadcast use vstd::std_specs::vec::group_vec_axioms;
    let step = e->Chain_1[i];
    assert(decreases_to!(e->Chain_1 => step));
}

proof fn chain_start(a: Gen, b: Gen, first: Expr, steps: Seq<(&'static str, Expr)>, dest: int)
    requires emits(a, b, first, dest, dest, false),
    ensures yields(a.code.len() as int, b, folded(first, steps.take(0), a.scope), dest, dest, false),
{
    let m = folded(first, steps.take(0), a.scope);
    assert forall |x: Ctx, s: Store| (#[trigger] m(x, s)).is_some() implies meaning(first, a.scope)(x, s) == m(x, s) by {}
    weaken(a.code.len() as int, b, meaning(first, a.scope), m, dest, dest, false);
}

proof fn chain_step(first: Expr, steps: Seq<(&'static str, Expr)>, i: int, g: Scope, x: Ctx, s: Store)
    requires 0 <= i < steps.len(), folded(first, steps.take(i + 1), g)(x, s).is_some(),
    ensures
        folded(first, steps.take(i), g)(x, s).is_some(),
        ({
            let (w, u) = folded(first, steps.take(i), g)(x, s).unwrap();
            folded(first, steps.take(i + 1), g)(x, s) == combine(steps[i].0@, w, steps[i].1, g, x, u)
        }),
{
    assert(steps.take(i + 1).drop_last() =~= steps.take(i));
    assert(steps.take(i + 1).last() == steps[i]);
}

proof fn chain_logical(a: Gen, left: Gen, t: Gen, right: Gen, b: Gen, first: Expr, steps: Seq<(&'static str, Expr)>, i: int, dest: int)
    requires
        0 <= i < steps.len(), logical(steps[i].0@), grows(a, left),
        yields(a.code.len() as int, left, folded(first, steps.take(i), a.scope), dest, dest, false),
        tested(left, t, dest, dest, steps[i].0@ == "or"@), grows(t, right), emits(t, right, steps[i].1, dest, dest, false),
        patched(right, b, left.code.len() as int + 1), a.top <= dest < left.stack,
    ensures grows(a, b), yields(a.code.len() as int, b, folded(first, steps.take(i + 1), a.scope), dest, dest, false),
{
    let keep = steps[i].0@ == "or"@;
    let (m1, m2) = (folded(first, steps.take(i), a.scope), meaning(steps[i].1, a.scope));
    let m = folded(first, steps.take(i + 1), a.scope);
    let start = a.code.len() as int;
    skipped(start, left, t, right, b, m1, m2, keep, dest, dest, dest);
    assert forall |x: Ctx, s: Store| (#[trigger] m(x, s)).is_some() implies shortcut(m1, m2, keep)(x, s) == m(x, s) by {
        chain_step(first, steps, i, a.scope, x, s);
    }
    weaken(start, b, shortcut(m1, m2, keep), m, dest, dest, false);
    patch_grows(a, left, t, right, b);
}

proof fn chain_binary(a: Gen, left: Gen, begin: Gen, right: Gen, b: Gen, first: Expr, steps: Seq<(&'static str, Expr)>, i: int, dest: int)
    requires
        0 <= i < steps.len(), !logical(steps[i].0@), plain_binary(steps[i].0@,steps[i].1), grows(a, left),
        yields(a.code.len() as int, left, folded(first, steps.take(i), a.scope), dest, dest, false),
        extended(left, begin), grows(begin, right), emits(begin, right, steps[i].1, dest + 1, dest + 1, false),
        operated(right, b, steps[i].0@, dest, dest, dest + 1), a.top <= dest < b.stack,
    ensures grows(a, b), yields(a.code.len() as int, b, folded(first, steps.take(i + 1), a.scope), dest, dest, false),
        event(steps[i].0@).is_some() ==> tail_for(a.code.len() as int,b,folded(first,steps.take(i+1),a.scope),dest,b.code.len()-2),
{
    let op = steps[i].0@;
    let (m1, m2) = (folded(first, steps.take(i), a.scope), meaning(steps[i].1, a.scope));
    let m = folded(first, steps.take(i + 1), a.scope);
    let start = a.code.len() as int;
    grown(left, begin, right);
    grown(a, left, right);
    grown(a, right, b);
    pair(start, left, right, m1, m2, dest, dest + 1, dest, dest + 1, dest);
    operate_pair(start, right, b, op, m1, m2, dest, dest + 1, dest, dest);
    assert forall |x: Ctx, s: Store| (#[trigger] m(x, s)).is_some() implies applied(op, m1, m2)(x, s) == m(x, s) by {
        chain_step(first, steps, i, a.scope, x, s);
    }
    weaken(start, b, applied(op, m1, m2), m, dest, dest, true);
    relax(start, b, m, dest, dest, true, dest);
    if event(op).is_some() { narrow_tail(start,b,applied(op,m1,m2),m,dest,b.code.len()-2); }
}

pub(crate) closed spec fn chain_math(e:Expr) -> bool {
    e is Chain && e->Chain_1.len()>0 && event(e->Chain_1@.last().0@).is_some()
}

proof fn chain_literal(a: Gen, left: Gen, b: Gen, first: Expr, steps: Seq<(&'static str, Expr)>,
                       i: int, dest: int, value: Constant)
    requires
        0 <= i < steps.len(), event(steps[i].0@).is_some(), grows(a,left), 0 <= a.top <= dest < left.stack,
        yields(a.code.len() as int,left,folded(first,steps.take(i),a.scope),dest,dest,false),
        value is Int || value is Float, folding::unfolded_number(steps[i].1)==Some(folding::number_constant(value)),
        folds_to(steps[i].1,value), stepped(left,b,against_constant(steps[i].0@,false,value),dest,dest),
        b.code.len()==left.code.len()+2, result_suffix(b,dest,left.code.len() as int),
    ensures grows(a,b), yields(a.code.len() as int,b,folded(first,steps.take(i+1),a.scope),dest,dest,false),
        tail_for(a.code.len() as int,b,folded(first,steps.take(i+1),a.scope),dest,b.code.len()-2),
{
    let start=a.code.len() as int;
    let f=against_constant(steps[i].0@,false,value);
    let prefix=folded(first,steps.take(i),a.scope);
    let m=folded(first,steps.take(i+1),a.scope);
    step_one(start,left,b,prefix,f,dest,dest,dest);
    grown(a,left,b);
    assert forall |x:Ctx,s:Store| (#[trigger] m(x,s)).is_some() implies acted(prefix,f)(x,s)==m(x,s) by {
        chain_step(first,steps,i,a.scope,x,s);
        let (v,t)=prefix(x,s).unwrap();
        assert(eval(steps[i].1,a.scope,x,t).is_some());
    }
    tail_after_value(a,left,b,m,dest,prefix,dest,dest);
    weaken(start,b,acted(prefix,f),m,dest,dest,true);
    relax(start,b,m,dest,dest,true,dest);
    assert forall |x:Ctx,s:Store| (#[trigger] m(x,s)).is_some() implies prefix(x,s).is_some() by { reveal(acted); }
    tail_after_value(a,left,b,m,dest,prefix,dest,dest);
}

proof fn chain_end(a: Gen, b: Gen, e: Expr, dest: int)
    requires e is Chain,
        yields(a.code.len() as int, b, folded(*e->Chain_0, e->Chain_1@.take(e->Chain_1.len() as int), a.scope), dest, dest, false),
        chain_math(e) ==> tail_for(a.code.len() as int,b,folded(*e->Chain_0,e->Chain_1@.take(e->Chain_1.len() as int),a.scope),dest,b.code.len()-2),
        grows(a,b),
    ensures emits(a, b, e, dest, dest, false), chain_math(e) ==> tail_reached(a,b,e,dest,b.code.len()-2),
{
    let steps = e->Chain_1@;
    assert(steps.take(steps.len() as int) =~= steps);
    let m = folded(*e->Chain_0, steps, a.scope);
    assert forall |x: Ctx, s: Store| (#[trigger] meaning(e, a.scope)(x, s)).is_some() implies m(x, s) == meaning(e, a.scope)(x, s) by {}
    weaken(a.code.len() as int, b, m, meaning(e, a.scope), dest, dest, false);
    if chain_math(e) { narrow_tail(a.code.len() as int,b,m,meaning(e,a.scope),dest,b.code.len()-2); }
}
}

verus! {
// Captured names

proof fn find_first(cap: Seq<String>, name: Seq<char>, i: int)
    requires 0 <= i < cap.len(), cap[i]@ == name, forall |j: int| 0 <= j < i ==> #[trigger] cap[j]@ != name,
    ensures find(cap, name) == Some(i),
    decreases cap.len(),
{
    let front = cap.drop_last();
    if i < front.len() {
        assert forall |j: int| 0 <= j < i implies #[trigger] front[j]@ != name by { assert(cap[j]@ != name); }
        find_first(front, name, i);
    } else {
        assert forall |j: int| 0 <= j < front.len() implies #[trigger] front[j]@ != name by { assert(cap[j]@ != name); }
        find_none(front, name);
    }
}

proof fn find_none(cap: Seq<String>, name: Seq<char>)
    requires forall |j: int| 0 <= j < cap.len() ==> #[trigger] cap[j]@ != name,
    ensures find(cap, name).is_none(),
    decreases cap.len(),
{
    if cap.len() > 0 {
        let front = cap.drop_last();
        assert forall |j: int| 0 <= j < front.len() implies #[trigger] front[j]@ != name by { assert(cap[j]@ != name); }
        assert(cap[cap.len() - 1]@ != name);
        find_none(front, name);
    }
}

proof fn served(x: Ctx, g: Gen, name: Seq<char>, id: int)
    requires serves(x, g), captures(g, name, id),
    ensures find(x.cap, name) == Some(id), 0 <= id < x.l.up.len(),
{
    assert forall |j: int| 0 <= j < id implies #[trigger] x.cap[j]@ != name by { assert(g.captured[j]@ != name); }
    assert(x.cap[id] == g.captured[id]);
    find_first(x.cap, name, id);
}

proof fn unserved(x: Ctx, g: Gen, name: Seq<char>)
    requires serves(x, g), !visible(g.outer, name),
    ensures find(x.cap, name).is_none(),
{
    assert forall |j: int| 0 <= j < x.cap.len() implies #[trigger] x.cap[j]@ != name by { assert(visible(g.outer, x.cap[j]@)); }
    find_none(x.cap, name);
}

proof fn captures_later(a: Gen, b: Gen, name: Seq<char>, id: int)
    requires captures(a, name, id), grows(a, b),
    ensures captures(b, name, id),
{
    assert forall |j: int| 0 <= j < id implies #[trigger] b.captured[j]@ != name by { assert(a.captured[j]@ != name); }
    assert(b.captured[id] == a.captured[id]);
}

// One captured-cell read. Field loads also have a request path below.
proof fn bind_step(x: Ctx, code: Seq<u32>, d: Snapshot, dest: int, v: Value)
    requires
        0 <= d.3 < code.len(), tag(code[d.3]) == 9, x.l.regs.len() <= d.0.len(),
        bind::valid(&x.l, d.0, bind::decode_spec(code[d.3])),
        bind::writes(&x.l, d.0, d.1, bind::decode_spec(code[d.3])) == d.0.update(dest, v),
        bind::stores(&x.l, d.0, d.1, bind::decode_spec(code[d.3])) == d.1,
    ensures reaches(x.l, code, d, (d.0.update(dest, v), d.1, d.2, d.3 + 1)),
{
    assert(!super::super::numeric::supported(code[d.3])) by { reveal(super::super::numeric::supported); }
    once(x.l, code, d);
}

pub(crate) closed spec fn lindex_within(l: Layout, i: int) -> bool {
    0 <= i < l.regs.len() && l.regs@[i] < l.regs.len()
}

proof fn read_binding(x:Ctx,code:Seq<u32>,d:Snapshot,dest:usize,v:Value,k:Value,copy:bool,s:Store,out:(Value,Store))
    -> (f:Snapshot)
    requires
        0 <= d.3 < code.len(), x.l.regs.len() <= d.0.len(), read_ref(x, field(v,k).unwrap(), s) == Some(out),
        heap(x.l,d)==store_heap(s), super::super::capture::open_below(s.log,s.locals.len() as int),
        11<=tag(code[d.3])<=14 || tag(code[d.3])==20,
        lindex_within(x.l,dest as int), copy ==> lindex_within(x.l,dest as int+1),
        match bind::decode_spec(code[d.3]) {
            bind::Action::Load(a,base,key,c) => a==dest && c==copy
                && bind::readable(&x.l,d.0,base) && bind::readable(&x.l,d.0,key)
                && bind::read(&x.l,d.0,base)==v && bind::read(&x.l,d.0,key)==k,
            _ => false,
        },
    ensures
        reaches(x.l, code, d, f), f.3 == d.3 + 1, f.0.len() == d.0.len(),
        f.0.take(x.l.regs.len() as int)==index_registers(x.l,reply_regs(x.l,d,store_heap(out.1)),dest,copy,
            v,out.0),
        f.0.skip(x.l.regs.len() as int)==out.1.outside, f.1==out.1.log, f.2==out.1.id,
        expression_effect(s,out.1),
        super::super::capture::open_slots(out.1.log)==super::super::capture::open_slots(s.log),
{
    let w=code[d.3];
    let n=x.l.regs.len() as int;
    let h=store_heap(out.1);
    let regs=index_registers(x.l,reply_regs(x.l,d,h),dest,copy,v,out.0);
    let f:Snapshot=(regs+out.1.outside,out.1.log,out.1.id,d.3+1);
    read_effect(x,field(v,k).unwrap(),s);
    super::super::capture::refresh_length(d.0.take(n),h.open);
    if needs_index_reply(x.l,d,w) {
        let (_,reply)=ask(Request::Index,seq![v,k],store_heap(s)).unwrap();
        republish_reply(s,reply);
        assert(indexed_answer(x.l,d,code)==Some(f));
        assert(world_trace(x.l, f, code, 0) == Some(f));
        assert(world_trace(x.l, d, code, 1) == Some(f));
    } else {
        assert(!super::super::numeric::supported(w)) by { reveal(super::super::numeric::supported); }
        once(x.l, code, d);
        let raw=transition(&x.l,d.0,d.1,d.2,d.3,code);
        let slots=super::super::capture::open_slots(d.1);
        super::super::capture::refresh_published(slots,d.0);
        super::super::capture::refresh_prefix(d.0,h.open,n);
        assert(raw.0 =~= f.0);
        assert(raw == f);
    }
    assert(f.0.take(n) =~= regs);
    assert(f.0.skip(n) =~= out.1.outside);
    f
}

proof fn upvalue_step(g: Gen, x: Ctx, code: Seq<u32>, d: Snapshot, dest: int, id: int)
    requires
        serves(x, g), 0 <= d.3 < code.len(), word(code[d.3], 9, dest, id, 0, false), 0 <= dest < x.l.regs.len() <= d.0.len(),
        0 <= id < x.l.up.len(), x.l.up@[id] < d.0.len(),
    ensures reaches(x.l, code, d, (d.0.update(dest, d.0[x.l.up@[id] as int]), d.1, d.2, d.3 + 1)),
{
    let w = code[d.3];
    assert(((w >> 7) & 255u32) as usize == dest && ((w >> 16) & 255u32) as usize == id);
    assert(x.l.regs@[dest] == dest);
    bind_step(x, code, d, dest, d.0[x.l.up@[id] as int]);
}

proof fn upvalue_read(a: Gen, mid: Gen, b: Gen, e: Expr, id: int, dest: int)
    requires
        grows(a, mid), a.code == mid.code, e is Var, slot(e->Var_0@, a.scope).is_none(), captures(mid, e->Var_0@, id),
        emitted(mid, b, 9, dest, id, 0, false), 0 <= dest < b.stack,
    ensures grows(a, b), emits(a, b, e, dest, 255, true), a.top<=dest ==> emits(a, b, e, dest, dest, false),
{
    grown(a, mid, b);
    captures_later(mid, b, e->Var_0@, id);
    let start = a.code.len() as int;
    let m = meaning(e, a.scope);
    assert forall |x: Ctx, code: Seq<u32>, c: Snapshot| #[trigger] starts(start, b, x, code, c)
        && m(x, store(b, x, c)).is_some() implies
        exists |d: Snapshot| #[trigger] lands(b, x, code, c, m(x, store(b, x, c)).unwrap(), d, dest, 255, true) by {
        let s = store(b, x, c);
        assert(code[c.3] == b.code[c.3]);
        served(x, b, e->Var_0@, id);
        let at = x.l.up@[id] - x.l.regs.len();
        assert(place_of(e, a.scope, x, s) == Some((Ref::Outside(at), s)));
        let v = c.0[x.l.up@[id] as int];
        assert(s.outside[at] == v);
        assert(eval(e, a.scope, x, s) == Some((v, s)));
        upvalue_step(b, x, code, c, dest, id);
        landed(b, x, code, c, start, dest, v);
        assert(lands(b, x, code, c, m(x, s).unwrap(), (c.0.update(dest, v), c.1, c.2, b.code.len() as int), dest, 255, true));
    }
    if a.top<=dest { settle(a, b, e, dest, 255, true); }
}

// Comparisons

pub(crate) closed spec fn decides(g: Gen, x: Ctx, code: Seq<u32>, c: Snapshot, out: (Value, Store), d: Snapshot, lo: int,
                                  jump: bool) -> bool {
    let w = g.code.last();
    let vote = compare_vote(x.l, d, w);
    &&& reaches(x.l, code, c, d) && d.3 == g.code.len() - 1 && frame(x,c,d, lo, 0, false)
    &&& vote.is_some() && out.0 == Value::Bool(vote.unwrap().0 == jump)
    &&& vote.unwrap().1 == store_heap(out.1)
    &&& g.top<=x.l.regs.len()<=d.0.len()
    &&& super::super::capture::open_below(d.1,g.top as int)
    &&& super::super::capture::open_below(vote.unwrap().1.log,g.top as int)
    &&& reply_regs(x.l,d,vote.unwrap().1).take(g.top)==out.1.locals
}

// The last word tests the condition. Its jump is taken when the
// value equals the requested outcome.
pub(crate) closed spec fn tests(start: int, g: Gen, m: M, lo: int, jump: bool) -> bool {
    forall |x: Ctx, code: Seq<u32>, c: Snapshot| #[trigger] starts(start, g, x, code, c) ==>
        match m(x, store(g, x, c)) {
            None => true,
            Some(out) => exists |d: Snapshot| #[trigger] decides(g, x, code, c, out, d, lo, jump),
        }
}

pub(crate) closed spec fn swapped(e: Expr, var: Expr, literal: Expr, swap: bool) -> bool {
    e is Binary && if swap { *e->Binary_1 == literal && *e->Binary_2 == var } else {
        *e->Binary_1 == var && *e->Binary_2 == literal
    }
}

pub(crate) closed spec fn reorders(source: Seq<char>, op: Seq<char>, swap: bool) -> bool {
    known(source) && known(op) && forall |x: i64, y: i64| #[trigger] branch::holds(op, x, y) ==
        if swap { branch::holds(source, y, x) } else { branch::holds(source, x, y) }
}

pub(crate) closed spec fn compared_with(op: Seq<char>, k: Value) -> ValueAction {
    |x: Ctx, v: Value, s: Store| binary_effect(x, op, v, k, s)
}

proof fn reorder_literal_comparison(source: Seq<char>, op: Seq<char>, swap: bool, v: Value, k: Value, x: Ctx, s: Store)
    requires reorders(source, op, swap), !(k is Table || k is Userdata),
    ensures binary_effect(x, op, v, k, s) == if swap { binary_effect(x, source, k, v, s) }
        else { binary_effect(x, source, v, k, s) },
{
    words();
    assert(branch::holds(op, 0, 0) == branch::holds(source, 0, 0));
    assert(branch::holds(op, 0, 1) == if swap { branch::holds(source, 1, 0) } else { branch::holds(source, 0, 1) });
    assert(branch::holds(op, 1, 0) == if swap { branch::holds(source, 0, 1) } else { branch::holds(source, 1, 0) });
    if comparison_event(source)==Some(57) && swap { comparison::symmetric(x.l,v,k); }
    if v is Int && k is Int {
        let i = k->Int_0;
        assert(branch::holds(op, v->Int_0, i) == if swap { branch::holds(source, i, v->Int_0) }
            else { branch::holds(source, v->Int_0, i) });
    }
}

#[verifier::spinoff_prover]
proof fn ordered_meaning(e: Expr, g: Scope, op: Seq<char>, var: Expr, literal: Expr, swap: bool, k: Constant)
    requires swapped(e, var, literal, swap), reorders(e->Binary_0@, op, swap), stands_constant(literal, k),
        operand_slot(literal,g).is_none(),
    ensures forall |x: Ctx, s: Store| (#[trigger] meaning(e, g)(x, s)).is_some() ==>
        acted(meaning(var, g), compared_with(op, constant_value(k, x.l)))(x, s) == meaning(e, g)(x, s),
{
    let source = e->Binary_0@;
    words();
    assert(event(source).is_none() && !logical(source));
    assert(event(op).is_none());
    assert forall |x: Ctx, s: Store| (#[trigger] meaning(e, g)(x, s)).is_some() implies
        acted(meaning(var, g), compared_with(op, constant_value(k, x.l)))(x, s) == meaning(e, g)(x, s) by {
        let (l,r)=(*e->Binary_1,*e->Binary_2);
        assert(eval(l,g,x,s).is_some());
        let (v,u)=eval(l,g,x,s).unwrap();
        assert(eval(e,g,x,s)==combine_operand(source,l,v,r,g,x,u));
        assert(eval(r,g,x,u).is_some()) by { reveal(combine_operand); }
        let (w,z)=eval(r,g,x,u).unwrap();
        if swap { assert(u==s && v==constant_value(k,x.l)); }
        else {
            assert(z==u && w==constant_value(k,x.l));
            operand_syntax_agrees(l,g,x,s,v,u);
        }
        assert(operand_read(l,g,z,v)==v);
        assert(eval(e,g,x,s)==binary_effect(x,source,v,w,z)) by {
            reveal(combine_operand); reveal(source_binary_effect); reveal(source_arithmetic::subtraction_literal);
        }
        let (y,t)=eval(var,g,x,s).unwrap();
        reorder_literal_comparison(source, op, swap, y, constant_value(k, x.l), x, t);
    }
}

spec fn against_encoded(w:u32,g:Gen,op:Seq<char>,a:int,k:Constant,jump:bool) -> bool {
    &&& a_of(w)==a && (w & 32768u32 != 0)==((op=="~="@)!=jump)
    &&& if tag(w)==60 {
        comparison_event(op)==Some(57) && 0<=b_of(w)<g.constants.len() && same_constant(g.constants[b_of(w)],k)
    } else {
        tag(w)==branch::small_tag(op) && match k {
            Constant::Int(i) => c_of(w)==0 && b_of(w)-127==i,
            Constant::Float(f) => c_of(w)==1 && float_result(f.to_bits_spec())==Value::FloatImmediate((b_of(w)-127) as i64),
            _ => false,
        }
    }
}

proof fn literal_vote(x:Ctx,d:Snapshot,w:u32,g:Gen,op:Seq<char>,r:int,k:Constant,jump:bool,s:Store,out:(Value,Store))
    requires known(op), against_encoded(w,g,op,r,k,jump), serves(x,g), 0<=r<x.l.regs.len()<=d.0.len(),
        heap(x.l,d)==store_heap(s), super::super::capture::open_below(s.log,s.locals.len() as int),
        compared_with(op,constant_value(k,x.l))(x,d.0[r],s)==Some(out),
    ensures out.0 is Bool, compare_vote(x.l,d,w)==Some((live(out.0)==jump,store_heap(out.1))),
{
    words();
    if tag(w)==60 {
        pool_consumers::read_pool(g,x,seq![w],0,pool_consumers::PoolUse::Compare,b_of(w),k);
    } else { branch::small_tags(op); }
    decoded_vote(x,d,w,op,d.0[r],constant_value(k,x.l),jump,s,out);
}

pub(crate) open spec fn comparison_source(b:Gen,e:Expr) -> bool {
    e is Binary && tag(b.code.last())==60 ==> {
        let pc=b.code.len()-1;
        pool_consumers::selected_source_at(b,pc,pool_consumers::PoolUse::Compare,*e->Binary_1)
            || pool_consumers::selected_source_at(b,pc,pool_consumers::PoolUse::Compare,*e->Binary_2)
    }
}

proof fn certify_comparison(read:Gen,b:Gen,e:Expr,op:Seq<char>,reg:int,k:Constant,jump:bool,w:u32)
    requires pushed(read,b,w), against_encoded(w,read,op,reg,k,jump), tag(w)==60, stands_constant(e,k),
    ensures pool_consumers::selected_source_at(b,b.code.len()-1,pool_consumers::PoolUse::Compare,e),
{
    reveal(pushed); reveal(emitted); reveal(grows); reveal(later); reveal(prefix);
    let i=b_of(w);
    assert(b.constants[i]==read.constants[i]);
    pool_consumers::certify_abc(read,b,b,60,a_of(w),i,c_of(w),w&32768u32!=0,pool_consumers::PoolUse::Compare,i,k);
    pool_consumers::certify_source(b,b.code.len()-1,pool_consumers::PoolUse::Compare,e,k);
}

#[verifier::spinoff_prover]
proof fn comparison_projection(g:Gen,x:Ctx,d:Snapshot,op:Seq<char>,a:Value,b:Value,s:Store,out:(Value,Store))
    requires reflects(g,x,d,s), known(op), binary_effect(x,op,a,b,s)==Some(out),
    ensures super::super::capture::open_below(out.1.log,g.top as int),
        reply_regs(x.l,d,store_heap(out.1)).take(g.top)==out.1.locals,
{
    let event=comparison_event(op).unwrap();
    let (left,right)=if op==">"@ || op==">="@ {(b,a)} else {(a,b)};
    let req=Request::Compare(event);
    let args=seq![left,right];
    words();
    if a is Int && b is Int { comparison::scalar(x.l,event,left,right); }
    assert(comparison_effect(x,op,a,b,s)==Some(out));
    let scalar=comparison::compare(x.l,event,left,right).is_some();
    let h=if scalar {store_heap(s)} else {value_reply(x.l,req,args,store_heap(s)).unwrap().1};
    if scalar {
        super::super::capture::refresh_published(super::super::capture::open_slots(s.log),s.locals);
    }
    assert(out.1==reply_store(s,h) && reply_shape(store_heap(s),h));
    republish_reply(s,h);
    reply_projection(x.l,d,s,h);
}

#[verifier::spinoff_prover]
proof fn literal_test(a: Gen, read: Gen, b: Gen, e: Expr, op: Seq<char>, var: Expr, literal: Expr, swap: bool, k: Constant,
                      reg: int, scratch: int, jump: bool, w: u32)
    requires
        swapped(e, var, literal, swap), reorders(e->Binary_0@, op, swap), stands_constant(literal, k),
        operand_slot(literal,a.scope).is_none(), grows(a, read), pushed(read, b, w), against_encoded(w,read,op,reg,k,jump),
        statement::raised::quiet_literal(literal), statement::raised::faults(a,read,var,reg,scratch,false),
        yields(a.code.len() as int, read, meaning(var, a.scope), reg, scratch, false)
            || yields(a.code.len() as int, read, meaning(var, a.scope), reg, 255, false),
    ensures grows(a, b), tests(a.code.len() as int, b, meaning(e, a.scope), scratch, jump), comparison_source(b,e),
        statement::raised::comparison_faults(a,b,e,scratch),
{
    reveal(pushed);
    statement::raised::literal_compare_fault(a,read,b,e,op,var,literal,swap,k,reg,scratch,jump);
    grown(a, read, b);
    if tag(w)==60 { certify_comparison(read,b,literal,op,reg,k,jump,w); }
    let start = a.code.len() as int;
    let (m, mv) = (meaning(e, a.scope), meaning(var, a.scope));
    ordered_meaning(e, a.scope, op, var, literal, swap, k);
    words();
    let bound=if yields(start,read,mv,reg,scratch,false) { scratch } else { 255 };
    assert forall |x:Ctx,code:Seq<u32>,c:Snapshot| #[trigger] starts(start,b,x,code,c)
        && m(x,store(b,x,c)).is_some() implies
        exists |d:Snapshot| #[trigger] decides(b,x,code,c,m(x,store(b,x,c)).unwrap(),d,scratch,jump) by {
        earlier(start,read,b,x,code,c);
        let out=mv(x,store(b,x,c)).unwrap();
        let fixed=constant_value(k,x.l);
        assert(m(x,store(b,x,c))==acted(mv,compared_with(op,fixed))(x,store(b,x,c)));
        let d=run(start,read,mv,reg,bound,false,x,code,c);
        assert(frame(x,c,d,scratch,0,false));
        assert(b.code.last()==w);
        let result=m(x,store(b,x,c)).unwrap();
        reflected_heap(read,x,d,out.1);
        comparison_projection(read,x,d,op,out.0,fixed,out.1,result);
        literal_vote(x,d,w,read,op,reg,k,jump,out.1,result);
        assert(decides(b,x,code,c,m(x,store(b,x,c)).unwrap(),d,scratch,jump));
    }
}

proof fn rebase_read(a:Gen,ready:Gen,first:Gen,read:Gen,e:Expr,r:int,lo:int,next:int)
    requires extended(a,ready), grows(ready,first), extended(first,read), placed(ready,first,e,r,lo,next),
    ensures grows(a,read), placed(a,read,e,r,lo,next),
{
    grown(a,ready,first);
    grown(a,first,read);
    let start=a.code.len() as int;
    let m=meaning(e,a.scope);
    let low=if next==lo {255} else {lo};
    assert forall |x:Ctx,code:Seq<u32>,c:Snapshot| #[trigger] starts(start,read,x,code,c)
        && m(x,store(read,x,c)).is_some() implies
        exists |d:Snapshot| #[trigger] lands(read,x,code,c,m(x,store(read,x,c)).unwrap(),d,r,low,false) by {
        earlier(start,first,read,x,code,c);
        let d=run(start,first,m,r,low,false,x,code,c);
        assert(lands(read,x,code,c,m(x,store(read,x,c)).unwrap(),d,r,low,false));
    }
}

#[verifier::spinoff_prover]
proof fn late_equality_test(a:Gen,first:Gen,read:Gen,b:Gen,e:Expr,k:Constant,swap:bool,r:int,l:int,scratch:int,jump:bool,w:u32)
    requires e is Binary, e->Binary_0@=="=="@ || e->Binary_0@=="~="@,
        stands_constant(if swap {*e->Binary_1} else {*e->Binary_2},k),
        operand_slot(if swap {*e->Binary_1} else {*e->Binary_2},a.scope).is_none(),
        grows(a,first), grows(first,read), pushed(read,b,w),
        placed(a,first,if swap {*e->Binary_2} else {*e->Binary_1},r,scratch,l), a.top<=scratch, 0<=l<read.stack,
        statement::raised::quiet_literal(if swap {*e->Binary_1} else {*e->Binary_2}),
        statement::raised::faults(a,first,if swap {*e->Binary_2} else {*e->Binary_1},r,scratch,false),
        yields(first.code.len() as int,read,constant(k),l,255,true),
        0<=r<=255, 0<=l<=255, w==branch::relation_word(e->Binary_0@,r as u8,l as u8,jump),
    ensures grows(a,b), tests(a.code.len() as int,b,meaning(e,a.scope),scratch,jump),
        statement::raised::comparison_faults(a,b,e,scratch),
{
    reveal(pushed);
    grown(first,read,b);
    let start=a.code.len() as int;
    let op=e->Binary_0@;
    let m=meaning(e,a.scope);
    let input=if swap {*e->Binary_2} else {*e->Binary_1};
    let literal=if swap {*e->Binary_1} else {*e->Binary_2};
    let rhs=meaning(input,a.scope);
    let lhs=constant(k);
    grown(a,first,read);
    grown(a,read,b);
    relax(first.code.len() as int,read,lhs,l,255,true,l);
    pair(start,first,read,rhs,lhs,r,l,if l==scratch {255} else {scratch},l,scratch);
    words();
    if swap {
        assert(reorders(op,op,true)) by {
            assert forall |x:i64,y:i64| #[trigger] branch::holds(op,x,y)==branch::holds(op,y,x) by {
                reveal(branch::holds);
            }
        }
    }
    statement::raised::late_equality_fault(a,first,b,e,k,swap,r,scratch);
    ordered_meaning(e,a.scope,op,input,literal,swap,k);
    branch::relation_word_fields(op,r as u8,l as u8,jump);
    assert forall |x:Ctx,code:Seq<u32>,c:Snapshot| #[trigger] starts(start,b,x,code,c)
        && m(x,store(b,x,c)).is_some() implies
        exists |d:Snapshot| #[trigger] decides(b,x,code,c,m(x,store(b,x,c)).unwrap(),d,scratch,jump) by {
        earlier(start,read,b,x,code,c);
        let s=store(b,x,c);
        let fixed=constant_value(k,x.l);
        assert(m(x,s)==acted(rhs,compared_with(op,fixed))(x,s));
        let (v,t)=rhs(x,s).unwrap();
        let d=choose |d:Snapshot| #[trigger] lands(read,x,code,c,lhs(x,t).unwrap(),d,l,scratch,false)
            && 0<=r<x.l.regs.len() && d.0[r]==operand_value(t,r,v);
        if r<a.top {
            operand_syntax_agrees(input,a.scope,x,s,v,t);
            assert(operand_slot(input,a.scope)==Some(r as usize));
        }
        assert(d.0[r]==v && d.0[l]==fixed);
        assert(reflects(read,x,d,t));
        reflected_heap(read,x,d,t);
        comparison_projection(read,x,d,op,v,fixed,t,m(x,s).unwrap());
        register_vote(x,d,w,op,r,l,jump,t,m(x,s).unwrap());
        assert(decides(b,x,code,c,m(x,s).unwrap(),d,scratch,jump));
    }
}

proof fn register_test(a: Gen, mid: Gen, read: Gen, b: Gen, e: Expr, op: Seq<char>, var: Expr, literal: Expr, swap: bool,
                       k: Constant, reg: int, scratch: int, jump: bool, w: u32)
    requires
        swapped(e, var, literal, swap), reorders(e->Binary_0@, op, swap), stands_constant(literal, k), var is Var,
        operand_slot(literal,a.scope).is_none(), sane(a), extended(a, mid), grows(mid, read), pushed(read, b, w), 0 <= reg <= 255, 0 <= scratch <= 255,
        slot(var->Var_0@, a.scope) == Some(reg as usize), emits(mid, read, literal, scratch, scratch, false),
        w == branch::relation_word(op, reg as u8, scratch as u8, jump), a.top <= scratch < b.stack,
        statement::raised::quiet_literal(literal),
    ensures grows(a, b), tests(a.code.len() as int, b, meaning(e, a.scope), scratch, jump),
        statement::raised::comparison_faults(a,b,e,scratch),
{
    grown(a, mid, read);
    grown(a, read, b);
    let start = a.code.len() as int;
    let (m, mv, ml) = (meaning(e, a.scope), meaning(var, a.scope), meaning(literal, a.scope));
    ordered_meaning(e, a.scope, op, var, literal, swap, k);
    words();
    slot_below(a, var->Var_0@);
    stands_bare(var);
    local_operand(var,a.scope);
    bare_local(a, var, var->Var_0@, reg, 0);
    assert(read.code.len() >= mid.code.len());
    pair(start, a, read, mv, ml, reg, scratch, 255, scratch, scratch);
    same(b);
    statement::raised::relation_faults_emitted(read,b,b,op,jump,reg,scratch,w);
    statement::raised::register_literal_compare_fault(a,read,b,e,op,var,literal,swap,k,reg,scratch);
    branch::relation_word_fields(op, reg as u8, scratch as u8, jump);
    assert forall |x: Ctx, code: Seq<u32>, c: Snapshot| #[trigger] starts(start, b, x, code, c)
        && m(x, store(b, x, c)).is_some() implies
        exists |d: Snapshot| #[trigger] decides(b, x, code, c, m(x, store(b, x, c)).unwrap(), d, scratch, jump) by {
        earlier(start, read, b, x, code, c);
        let s = store(b, x, c);
        let fixed = constant_value(k, x.l);
        assert(m(x, s) == acted(mv, compared_with(op, fixed))(x, s));
        let (v, t) = mv(x, s).unwrap();
        pure(var, a.scope, x, s);
        literal_some(e, a.scope, var, literal, swap, k, x, s);
        let d = choose |d: Snapshot| #[trigger] lands(read, x, code, c, ml(x, t).unwrap(), d, scratch, scratch, false)
            && 0 <= reg < x.l.regs.len() && d.0[reg] == v;
        assert(b.code.last() == w);
        assert(d.0[scratch] == fixed);
        reflected_heap(read,x,d,s);
        comparison_projection(read,x,d,op,v,fixed,s,m(x,s).unwrap());
        register_vote(x, d, w, op, reg, scratch, jump, s, m(x, s).unwrap());
        assert(decides(b, x, code, c, m(x, s).unwrap(), d, scratch, jump));
    }
}

proof fn literal_some(e: Expr, g: Scope, var: Expr, literal: Expr, swap: bool, k: Constant, x: Ctx, s: Store)
    requires swapped(e, var, literal, swap), meaning(e, g)(x, s).is_some(), stands_constant(literal, k), known(e->Binary_0@),
        var is Var, calls_free(var, g, x),
    ensures eval(literal, g, x, s) == Some((constant_value(k, x.l), s)),
{
    words();
    pure(var, g, x, s);
    let (l,r)=(*e->Binary_1,*e->Binary_2);
    assert(eval(l,g,x,s).is_some());
    let (v,u)=eval(l,g,x,s).unwrap();
    assert(eval(e,g,x,s)==combine_operand(e->Binary_0@,l,v,r,g,x,u));
    assert(eval(r,g,x,u).is_some()) by { reveal(combine_operand); }
}

proof fn materialized(a: Gen, t: Gen, b: Gen, e: Expr, dest: int)
    requires
        grows(a, t), t.code.len() > a.code.len(), tests(a.code.len() as int, t, meaning(e, a.scope), dest, true),
        boolean_tail(t, b, dest), a.top <= dest < b.stack,
    ensures grows(a, b), emits(a, b, e, dest, dest, false),
{
    grown(a, t, b);
    let start = a.code.len() as int;
    let m = meaning(e, a.scope);
    assert forall |x: Ctx, code: Seq<u32>, c: Snapshot| #[trigger] starts(start, b, x, code, c)
        && m(x, store(b, x, c)).is_some() implies
        exists |d: Snapshot| #[trigger] lands(b, x, code, c, m(x, store(b, x, c)).unwrap(), d, dest, dest, false) by {
        earlier(start, t, b, x, code, c);
        let out = m(x, store(b, x, c)).unwrap();
        let d = choose |d: Snapshot| #[trigger] decides(t, x, code, c, out, d, dest, true);
        assert(code[d.3] == b.code[d.3] && b.code[d.3] == t.code[d.3]);
        assert(t.code.last() == code[d.3]);
        let f = materialize(t, b, x, code, d, dest);
        join(x.l, code, c, d, f);
        let n = x.l.regs.len() as int;
        let regs = f.0.take(n);
        let h=store_heap(out.1);
        assert(regs==reply_regs(x.l,d,h).update(dest,out.0));
        assert(regs[dest]==out.0 && f.0[dest]==regs[dest]);
        compose_frame(x,c,d,f,dest,dest,dest);
        assert(f.0.take(b.top) =~= out.1.locals);
        assert(lands(b, x, code, c, out, f, dest, dest, false));
    }
}

proof fn effect_trans(s:Store,t:Store,u:Store)
    requires expression_effect(s,t), expression_effect(t,u),
    ensures expression_effect(s,u),
{
    let open=super::super::capture::open_slots(u.log);
    assert forall |i:int| 0<=i<s.locals.len() && !open.contains(i)
        implies #[trigger] u.locals[i]==s.locals[i] by {
        assert(!super::super::capture::open_slots(t.log).contains(i));
        assert(u.locals[i]==t.locals[i]);
    }
}

proof fn value_reply_shape(l:Layout,req:Request,args:Seq<Value>,h:Heap,k:Heap)
    requires value_reply(l,req,args,h).is_some(), value_reply(l,req,args,h).unwrap().1==k,
    ensures reply_shape(h,k),
{}

proof fn request_effect(x:Ctx,req:Request,args:Seq<Value>,s:Store)
    ensures request_value(x,req,args,s).is_some() ==> ({
        let t=request_value(x,req,args,s).unwrap().1;
        &&& expression_effect(s,t)
        &&& super::super::capture::open_slots(t.log)==super::super::capture::open_slots(s.log)
    }),
{
    if let Some((_,h))=value_reply(x.l,req,args,store_heap(s)) {
        value_reply_shape(x.l,req,args,store_heap(s),h);
        reply_keeps_locals(s,h);
    }
}

proof fn read_effect(x:Ctx,r:Ref,s:Store)
    ensures read_ref(x,r,s).is_some() ==> ({
        let t=read_ref(x,r,s).unwrap().1;
        &&& expression_effect(s,t)
        &&& super::super::capture::open_slots(t.log)==super::super::capture::open_slots(s.log)
    }),
{
    if is_index(r) {
        request_effect(x,Request::Index,seq![receiver(r),ref_key(r)],s);
    }
}

proof fn concat_effect(x:Ctx,vs:Seq<Value>,s:Store)
    ensures concat_result(x,vs,s).is_some() ==> expression_effect(s,concat_result(x,vs,s).unwrap().1),
{
    let h=store_heap(s);
    if let Some(reply)=concat_reduce(x.l,vs,h) {
        concat_keeps_registrations(x.l,vs,h,reply);
        reply_keeps_locals(s,reply.1);
    }
}

#[verifier::spinoff_prover]
proof fn binary_keeps_locals(x:Ctx,op:Seq<char>,a:Value,b:Value,s:Store)
    ensures binary_effect(x,op,a,b,s).is_some() ==> expression_effect(s,binary_effect(x,op,a,b,s).unwrap().1),
{
    if op==".."@ { concat_effect(x,seq![a,b],s); }
    else if let Some(e)=event(op) { request_effect(x,Request::Arithmetic((e-6) as usize),seq![a,b],s); }
    else if let Some(e)=comparison_event(op) {
        let args=if op==">"@ || op==">="@ { seq![b,a] } else { seq![a,b] };
        request_effect(x,Request::Compare(e),args,s);
    }
}

#[verifier::spinoff_prover]
proof fn source_binary_keeps_locals(x:Ctx,op:Seq<char>,a:Value,b:Value,s:Store,i:Option<i64>)
    ensures source_binary_effect(x,op,a,b,s,i).is_some() ==> expression_effect(s,source_binary_effect(x,op,a,b,s,i).unwrap().1),
{
    if i.is_none() || !folding::arithmetic_inputs(7,a,b) { binary_keeps_locals(x,op,a,b,s); }
}

proof fn operand_effect(op:Seq<char>,left:Expr,v:Value,right:Expr,g:Scope,x:Ctx,s:Store)
    requires eval(right,g,x,s).is_some() ==> expression_effect(s,eval(right,g,x,s).unwrap().1),
    ensures combine_operand(op,left,v,right,g,x,s).is_some() ==>
        expression_effect(s,combine_operand(op,left,v,right,g,x,s).unwrap().1),
{
    if let Some((_,after))=combine_operand(op,left,v,right,g,x,s) {
        reveal(combine);
        if logical(op) && live(v)==(op=="or"@) { assert(after==s); }
        else {
            let (w,t)=eval(right,g,x,s).unwrap();
            if logical(op) { assert(after==t); }
            else {
                let lhs=if op==".."@ {v} else {operand_read(left,g,t,v)};
                let i=source_arithmetic::subtraction_literal(op,folding::unfolded_number(right));
                source_binary_keeps_locals(x,op,lhs,w,t,i);
                assert(source_binary_effect(x,op,lhs,w,t,i).unwrap().1==after);
                effect_trans(s,t,after);
            }
        }
    }
}

#[verifier::spinoff_prover]
#[verifier::rlimit(30)]
proof fn eval_locals(e: Expr, g: Scope, x: Ctx, s: Store)
    ensures eval(e,g,x,s).is_some() ==> expression_effect(s,eval(e,g,x,s).unwrap().1),
    decreases e,1int,
{
    reveal(combine);
    let preserved=eval(e,g,x,s).is_some() ==> expression_effect(s,eval(e,g,x,s).unwrap().1);
    match e {
        Expr::Table(fields) => table_lowering::table_keeps_locals(fields@,constructor_width(x,s.id),g,x,s),
        Expr::Function(..) => child_prototype::source_closure_effect(x,s),
        Expr::Paren(inner) => { eval_locals(*inner, g, x, s); assert(preserved); },
        Expr::Unary(op,inner) => {
            eval_locals(*inner,g,x,s);
            if let Some((v,t))=eval(*inner,g,x,s) {
                request_effect(x,Request::Unary(unary_code(op@)),seq![v,v],t);
            }
            assert(preserved);
        },
        Expr::Var(_) => {
            if let Some((r,t))=place_of(e,g,x,s) { read_effect(x,r,t); }
            assert(preserved);
        },
        Expr::Index(table, key) => {
            if hidden(*table,g) || captured_receiver(*table,g,x).is_some() {
                eval_locals(*key,g,x,s);
            } else {
                eval_locals(*table,g,x,s);
                if let Some((_,t))=eval(*table,g,x,s) { eval_locals(*key,g,x,t); }
            }
            if let Some((r,t))=place_of(e,g,x,s) { read_effect(x,r,t); }
            assert(preserved);
        },
        Expr::Binary(op,left,right,_) => {
            if let Some((_,u))=eval(e,g,x,s) {
                eval_locals(*left,g,x,s);
                let (v,t)=eval(*left,g,x,s).unwrap();
                eval_locals(*right,g,x,t);
                operand_effect(op@,*left,v,*right,g,x,t);
                assert(eval(e,g,x,s)==combine_operand(op@,*left,v,*right,g,x,t));
                effect_trans(s,t,u);
            }
        },
        Expr::Chain(first, steps) => {
            eval_locals(*first, g, x, s);
            if let Some((v, t)) = eval(*first, g, x, s) { apply_locals(steps@, v, g, x, t); }
            assert(preserved);
        },
        Expr::Concat(parts) => {
            evals_locals(parts@, g, x, s);
            if let Some((vs,t)) = evals(parts@,g,x,s) {
                concat_effect(x,vs,t);
            }
            assert(eval(e, g, x, s) == concatenate(parts@, g, x, s));
            assert(preserved);
        },
        Expr::Call(..) | Expr::Method(..) => {
            reveal(requested);
            call_window_locals(e,g,x,s);
            if let Some((args,t))=call_window(e,g,x,s) { request_effect(x,Request::Call(1),args,t); }
            assert(preserved);
        },
        _ => { assert(preserved); },
    }
}

proof fn call_window_locals(e: Expr, g: Scope, x: Ctx, s: Store)
    ensures call_window(e,g,x,s).is_some() ==> expression_effect(s,call_window(e,g,x,s).unwrap().1),
    decreases e, 0int,
{
    match e {
        Expr::Call(first, args, _) => {
            eval_locals(*first, g, x, s);
            if let Some((_, t)) = eval(*first, g, x, s) { args_locals(args@, g, x, t); }
        },
        Expr::Method(first, name, args, _) => {
            eval_locals(*first, g, x, s);
            if let Some((v, t)) = eval(*first, g, x, s) {
                if let Some(r) = field(v, text(x.l, vstd::utf8::encode_utf8(name@))) {
                    read_effect(x,r,t);
                    if let Some((_,u))=read_ref(x,r,t) { args_locals(args@,g,x,u); }
                }
            }
        },
        _ => {},
    }
}

proof fn eval_all_locals(e:Expr,g:Scope,x:Ctx,s:Store)
    ensures eval_all(e,g,x,s).is_some() ==> expression_effect(s,eval_all(e,g,x,s).unwrap().1),
    decreases e,2int,
{
    if !(e is Vararg) {
        call_window_locals(e,g,x,s);
        if let Some((args,t))=call_window(e,g,x,s) {
            if let Some((_,h))=ask(Request::CallAll,args,store_heap(t)) { reply_keeps_locals(t,h); }
        }
    }
}

proof fn args_locals(es:Seq<Expr>,g:Scope,x:Ctx,s:Store)
    ensures argument_values(es,g,x,s).is_some() ==> expression_effect(s,argument_values(es,g,x,s).unwrap().1),
    decreases es, 4int,
{
    if es.len() > 0 && statement::opens(es[es.len() - 1]) {
        evals_locals(es.drop_last(), g, x, s);
        if let Some((_, t)) = evals(es.drop_last(), g, x, s) {
            assert(es.last() == es[es.len() - 1]);
            eval_all_locals(es.last(),g,x,t);
        }
    } else { evals_locals(es,g,x,s); }
}

proof fn apply_locals(steps: Seq<(&'static str, Expr)>, v: Value, g: Scope, x: Ctx, s: Store)
    ensures apply(steps,v,g,x,s).is_some() ==> expression_effect(s,apply(steps,v,g,x,s).unwrap().1),
    decreases steps, 3int,
{
    if steps.len() > 0 {
        apply_locals(steps.drop_last(), v, g, x, s);
        assert(steps.last() == steps[steps.len() - 1]);
        if let Some((w, t)) = apply(steps.drop_last(), v, g, x, s) {
            eval_locals(steps.last().1, g, x, t);
            if let Some((right,u)) = eval(steps.last().1,g,x,t) {
                let (op,rhs)=steps.last();
                source_binary_keeps_locals(x,op@,w,right,u,source_arithmetic::subtraction_literal(op@,folding::unfolded_number(rhs)));
            }
            assert(apply(steps, v, g, x, s) == combine(steps.last().0@, w, steps.last().1, g, x, t));
        }
    }
}

proof fn evals_locals(es: Seq<Expr>, g: Scope, x: Ctx, s: Store)
    ensures evals(es,g,x,s).is_some() ==> expression_effect(s,evals(es,g,x,s).unwrap().1),
    decreases es, 3int,
{
    if es.len() > 0 {
        evals_locals(es.drop_last(), g, x, s);
        assert(es.last() == es[es.len() - 1]);
        if let Some((_, t)) = evals(es.drop_last(), g, x, s) { eval_locals(es.last(), g, x, t); }
    }
}

proof fn quiet_combine(op:Seq<char>,left:Expr,v:Value,right:Expr,g:Scope,x:Ctx,s:Store)
    requires op!=".."@, event(op).is_none(), !known(op),
        eval(right,g,x,s).is_some() ==> eval(right,g,x,s).unwrap().1==s,
    ensures combine(op,v,right,g,x,s).is_some() ==> combine(op,v,right,g,x,s).unwrap().1==s,
        combine_operand(op,left,v,right,g,x,s).is_some() ==> combine_operand(op,left,v,right,g,x,s).unwrap().1==s,
{
    reveal(combine);
    reveal(combine_operand);
    reveal(source_binary_effect);
    reveal(binary_effect);
    reveal(comparison_effect);
    reveal(operate);
}

// An expression with neither a reply nor an allocation leaves the store unchanged.
#[verifier::spinoff_prover]
proof fn pure(e: Expr, g: Scope, x: Ctx, s: Store)
    requires calls_free(e, g, x),
    ensures
        eval(e, g, x, s).is_some() ==> eval(e, g, x, s).unwrap().1 == s,
        place_of(e, g, x, s).is_some() ==> place_of(e, g, x, s).unwrap().1 == s,
    decreases e, 1int,
{
    match e {
        Expr::Paren(inner) => pure(*inner, g, x, s),
        Expr::Unary(_, inner) => pure(*inner, g, x, s),
        Expr::Index(..) => { assert(false); },
        Expr::Var(_) => { assert(place_of(e, g, x, s).is_some() ==> place_of(e, g, x, s).unwrap().1 == s); },
        Expr::Binary(op, left, right, _) => {
            pure(*left, g, x, s);
            pure(*right, g, x, s);
            if let Some((v,_))=eval(*left,g,x,s) {
                quiet_combine(op@,*left,v,*right,g,x,s);
                assert(eval(e,g,x,s)==combine_operand(op@,*left,v,*right,g,x,s));
            }
        },
        Expr::Chain(first, steps) => {
            pure(*first, g, x, s);
            if let Some((v, _)) = eval(*first, g, x, s) {
                pure_steps(steps@, v, g, x, s);
                assert(eval(e, g, x, s) == apply(steps@, v, g, x, s));
            }
        },
        Expr::Concat(_) => { assert(false); },
        _ => {},
    }
}

proof fn pure_steps(steps: Seq<(&'static str, Expr)>, v: Value, g: Scope, x: Ctx, s: Store)
    requires forall |i: int| 0 <= i < steps.len() ==> quiet_step(#[trigger] steps[i], g, x),
    ensures apply(steps, v, g, x, s).is_some() ==> apply(steps, v, g, x, s).unwrap().1 == s,
    decreases steps, 3int,
{
    if steps.len() > 0 {
        assert forall |i: int| 0 <= i < steps.drop_last().len() implies quiet_step(#[trigger] steps.drop_last()[i], g, x) by {
            assert(steps.drop_last()[i] == steps[i]);
        }
        pure_steps(steps.drop_last(), v, g, x, s);
        assert(steps.last() == steps[steps.len() - 1]);
        assert(quiet_step(steps.last(), g, x));
        pure(steps.last().1, g, x, s);
        if let Some((w, _)) = apply(steps.drop_last(), v, g, x, s) {
            quiet_combine(steps.last().0@,steps.last().1,w,steps.last().1,g,x,s);
            assert(apply(steps, v, g, x, s) == combine(steps.last().0@, w, steps.last().1, g, x, s));
        }
    }
}
}

verus! {
// Places

pub(crate) type N = spec_fn(Ctx, Store) -> Option<(Ref, Store)>;

pub(crate) closed spec fn target(e: Expr, g: Scope) -> N { |x: Ctx, s: Store| place_of(e, g, x, s) }

pub(crate) closed spec fn named(name: Seq<char>, g: Scope) -> N {
    |x: Ctx, s: Store| match binding("_ENV"@, g.locals, x, s) {
        Some(env) => match field(deref(env, s), text(x.l, vstd::utf8::encode_utf8(name))) {
            Some(r) => Some((r, s)),
            None => None,
        },
        None => None,
    }
}

// The binding that a place names, given the registers.
pub(crate) closed spec fn denotes(x: Ctx, cells: Seq<Value>, p: Place, r: Ref) -> bool {
    let n = x.l.regs.len();
    match p {
        Place::Local(reg) => r == Ref::Slot(reg as int),
        Place::Upvalue(id) => id < x.l.up.len() && r == Ref::Outside(x.l.up@[id as int] - n),
        Place::Index(t, k) => t < n && k < n && field(cells[t as int], cells[k as int]) == Some(r),
        Place::Integer(t, k) => t < n && k <= 255 && field(cells[t as int], Value::Int(k as i64)) == Some(r),
        Place::Field(t, k) => t < n && k < x.l.constants.len() && field(cells[t as int], x.l.constants@[k as int]) == Some(r),
        Place::Upfield(id, k) => id < x.l.up.len() && k < x.l.constants.len()
            && field(cells[x.l.up@[id as int] as int], x.l.constants@[k as int]) == Some(r),
    }
}

// The actual operands, including receivers handled by a metamethod.
pub(crate) closed spec fn place_pair(x:Ctx,cells:Seq<Value>,p:Place) -> Option<(Value,Value)> {
    let n=x.l.regs.len();
    match p {
        Place::Index(t,k) if t<n && k<n => Some((cells[t as int],cells[k as int])),
        Place::Integer(t,k) if t<n && k<=255 => Some((cells[t as int],Value::Int(k as i64))),
        Place::Field(t,k) if t<n && k<x.l.constants.len() => Some((cells[t as int],x.l.constants@[k as int])),
        Place::Upfield(t,k) if t<x.l.up.len() && k<x.l.constants.len() =>
            Some((cells[x.l.up@[t as int] as int],x.l.constants@[k as int])),
        _ => None,
    }
}

pub(crate) closed spec fn named_access(start:int,b:Gen,name:Seq<char>,p:Place,lo:int) -> bool {
    forall |x:Ctx,code:Seq<u32>,d:Snapshot| #[trigger] wired(start,b,x,code,d)
        && binding("_ENV"@,b.scope.locals,x,store(b,x,d)).is_some() ==>
        exists |e:Snapshot| #[trigger] moved(x,code,d,e,b.code.len() as int,lo)
            && place_pair(x,e.0,p)==Some((deref(binding("_ENV"@,b.scope.locals,x,store(b,x,d)).unwrap(),store(b,x,d)),
                text(x.l,vstd::utf8::encode_utf8(name)))) && heap(x.l,e)==heap(x.l,d)
            && store(b,x,e)==store(b,x,d)
}

// The registers of a place stay below the next free one, and a named
// local is active.
pub(crate) closed spec fn settled(p: Place, next: int) -> bool {
    match p {
        Place::Index(t, k) => t < next && k < next,
        Place::Integer(t, _) | Place::Field(t, _) => t < next,
        _ => true,
    }
}

pub(crate) closed spec fn homed(p: Place, top: int) -> bool { match p { Place::Local(r) => r < top, _ => true } }

// Compare the live source locals to the reached registers, not the entry
// registers. The open-cell view is a projection of the same live prefix.
pub(crate) closed spec fn reflects(g:Gen,x:Ctx,d:Snapshot,s:Store) -> bool {
    &&& g.top<=x.l.regs.len()<=d.0.len() && s.locals.len()==g.top
    &&& super::super::capture::open_below(d.1,g.top as int)
    &&& store(g,x,d)==s
}

pub(crate) closed spec fn moved(x: Ctx, code: Seq<u32>, c: Snapshot, d: Snapshot, pc: int, lo: int) -> bool {
    reaches(x.l, code, c, d) && d.3 == pc && frame(x,c,d, lo, 0, false)
}

// The words find the place without storing or loading through it. The
// register of a local is not compared with the frontier here.
pub(crate) closed spec fn locates(start: int, g: Gen, n: N, p: Place, lo: int) -> bool {
    forall |x: Ctx, code: Seq<u32>, c: Snapshot| #[trigger] starts(start, g, x, code, c) ==>
        match n(x, store(g, x, c)) {
            None => true,
            Some((r, s)) => (match p { Place::Local(reg) => reg < g.top, _ => true })
                && exists |d: Snapshot| #[trigger] moved(x, code, c, d, g.code.len() as int, lo) && denotes(x, d.0, p, r)
                    && reflects(g,x,d, s),
        }
}

pub(crate) closed spec fn source_ok(source: TableSource, x: Ctx, lo: int) -> bool {
    match source {
        TableSource::Register(r) => r < lo && r < x.l.regs.len(),
        TableSource::Upvalue(id) => id < x.l.up.len(),
    }
}

pub(crate) closed spec fn source_value(source: TableSource, x: Ctx, cells: Seq<Value>) -> Value {
    match source {
        TableSource::Register(r) => cells[r as int],
        TableSource::Upvalue(id) => cells[x.l.up@[id as int] as int],
    }
}

pub(crate) closed spec fn selected_field(source:TableSource,k:usize,compact:bool,lo:int,hi:int,p:Place) -> bool {
    match source {
        TableSource::Register(r) => if compact { hi==lo && p==Place::Field(r,k) }
            else { hi==lo+1 && p==Place::Index(r,lo as usize) },
        TableSource::Upvalue(id) => if compact { hi==lo && p==Place::Upfield(id,k) }
            else { hi==lo+2 && p==Place::Index(lo as usize,(lo+1) as usize) },
    }
}

pub(crate) closed spec fn global_place_layout(a:Gen,b:Gen,name:Seq<char>,p:Place,k:usize,lo:int,hi:int) -> bool {
    let compact = vstd::utf8::encode_utf8(name).len()<=MAX_SHORT_STRING && k<=255;
    match slot("_ENV"@,a.scope) {
        Some(reg) => selected_field(TableSource::Register(reg),k,compact,lo,hi,p),
        None => exists |id:usize| #[trigger] captures(b,"_ENV"@,id as int)
            && selected_field(TableSource::Upvalue(id),k,compact,lo,hi,p),
    }
}

// A constant string key of a table that is already at hand.
pub(crate) closed spec fn field_place(a: Gen, b: Gen, source: TableSource, k: int, p: Place, lo: int) -> bool {
    forall |x: Ctx, code: Seq<u32>, d: Snapshot| #[trigger] wired(a.code.len() as int, b, x, code, d) && source_ok(source, x, lo)
        ==> exists |e: Snapshot| #[trigger] moved(x, code, d, e, b.code.len() as int, lo)
            && place_pair(x,e.0,p)==Some((source_value(source,x,d.0),constant_value(a.constants[k],x.l)))
            && (field(source_value(source,x,d.0),constant_value(a.constants[k],x.l)).is_some()
                ==> denotes(x,e.0,p,field(source_value(source,x,d.0),constant_value(a.constants[k],x.l)).unwrap()))
            && heap(x.l, e) == heap(x.l, d)
            && (b.top<=lo ==> store(b,x,e)==store(b,x,d))
}

proof fn stayed(x: Ctx, code: Seq<u32>, c: Snapshot, lo: int)
    ensures moved(x, code, c, c, c.3, lo),
{
    stay(x.l, code, c);
}

proof fn direct_field(a: Gen, source: TableSource, k: int, p: Place, lo: int)
    requires
        sane(a), 0 <= k < a.constants.len(), a.constants[k] is Bytes,
        p == (match source {
            TableSource::Register(r) => Place::Field(r, k as usize),
            TableSource::Upvalue(id) => Place::Upfield(id, k as usize),
        }), k <= usize::MAX,
    ensures grows(a, a), field_place(a, a, source, k, p, lo), !(p is Local),
{
    same(a);
    assert forall |x: Ctx, code: Seq<u32>, d: Snapshot| #[trigger] wired(a.code.len() as int, a, x, code, d) && source_ok(source, x, lo) implies
        exists |e: Snapshot| #[trigger] moved(x, code, d, e, a.code.len() as int, lo)
            && place_pair(x,e.0,p)==Some((source_value(source,x,d.0),constant_value(a.constants[k],x.l)))
            && (field(source_value(source,x,d.0),constant_value(a.constants[k],x.l)).is_some()
                ==> denotes(x,e.0,p,field(source_value(source,x,d.0),constant_value(a.constants[k],x.l)).unwrap()))
            && heap(x.l, e) == heap(x.l, d)
            && (a.top<=lo ==> store(a,x,e)==store(a,x,d)) by {
        stayed(x, code, d, lo);
        assert(x.l.constants@[k] == constant_value(a.constants[k], x.l));
    }
}

proof fn load_step(a: Gen, b: Gen, x: Ctx, code: Seq<u32>, d: Snapshot, dest: int, k: int)
    requires
        index_load(a, b, dest, k), wired(a.code.len() as int, b, x, code, d), 0 <= dest < b.stack,
        0 <= k < a.constants.len(), a.constants[k] is Bytes,
    ensures reaches(x.l, code, d, (d.0.update(dest, constant_value(a.constants[k], x.l)), d.1, d.2, b.code.len() as int)),
{
    assert(code[d.3] == b.code[d.3]);
    if b.code.len() == a.code.len() + 2 { assert(code[d.3 + 1] == b.code[d.3 + 1]); }
    pool_consumers::load_index(a,b,code,dest,k);
    pool_consumers::read_pool(b,x,code,d.3,pool_consumers::PoolUse::Load,k,a.constants[k]);
    write_value(x, code, d, dest, constant_value(a.constants[k], x.l), b.code.len() as int);
}

proof fn indirect_field(a: Gen, load: Gen, mid: Gen, b: Gen, source: TableSource, k: int, table: int, key: int, lo: int)
    requires
        sane(a), 0 <= k < a.constants.len(), a.constants[k] is Bytes, extended(load, mid), index_load(mid, b, key, k),
        key < mid.stack, 0 <= table <= usize::MAX, a.top <= lo,
        match source {
            TableSource::Register(r) => load == a && table == r && key == lo,
            TableSource::Upvalue(id) => table == lo && key == lo + 1 && 0 <= lo < load.stack && exists |r: Gen|
                extended(a, r) && #[trigger] emitted(r, load, 9, lo, id as int, 0, false),
        },
    ensures grows(a, b), field_place(a, b, source, k, Place::Index(table as usize, key as usize), lo),
{
    if let TableSource::Upvalue(id) = source {
        let r = choose |r: Gen| extended(a, r) && #[trigger] emitted(r, load, 9, lo, id as int, 0, false);
        grown(a, r, load);
    } else { same(a); }
    grown(a, load, mid);
    grown(a, mid, b);
    let p = Place::Index(table as usize, key as usize);
    assert(mid.constants[k] == a.constants[k]);
    assert forall |x: Ctx, code: Seq<u32>, d: Snapshot| #[trigger] wired(a.code.len() as int, b, x, code, d) && source_ok(source, x, lo) implies
        exists |e: Snapshot| #[trigger] moved(x, code, d, e, b.code.len() as int, lo)
            && place_pair(x,e.0,p)==Some((source_value(source,x,d.0),constant_value(a.constants[k],x.l)))
            && (field(source_value(source,x,d.0),constant_value(a.constants[k],x.l)).is_some()
                ==> denotes(x,e.0,p,field(source_value(source,x,d.0),constant_value(a.constants[k],x.l)).unwrap()))
            && heap(x.l, e) == heap(x.l, d)
            && (b.top<=lo ==> store(b,x,e)==store(b,x,d)) by {
        let v = constant_value(a.constants[k], x.l);
        let tv = source_value(source, x, d.0);
        let e = if let TableSource::Upvalue(id) = source {
            assert(b.code[d.3] == mid.code[d.3] && mid.code[d.3] == load.code[d.3]);
            assert(code[d.3] == b.code[d.3]);
            upvalue_step(b, x, code, d, lo, id as int);
            let f: Snapshot = (d.0.update(lo, tv), d.1, d.2, d.3 + 1);
            assert(wired(mid.code.len() as int, b, x, code, f));
            load_step(mid, b, x, code, f, key, k);
            let e: Snapshot = (f.0.update(key, v), d.1, d.2, b.code.len() as int);
            join(x.l,code,d,f,e);
            e
        } else {
            load_step(mid,b,x,code,d,key,k);
            (d.0.update(key,v),d.1,d.2,b.code.len() as int)
        };
        assert(e.0.skip(x.l.regs.len() as int) =~= d.0.skip(x.l.regs.len() as int));
        assert(e.0.take(b.top) =~= d.0.take(b.top));
        assert(reflects(b,x,e,store(b,x,d)) && reflects(b,x,d,store(b,x,d)));
        reflected_heap(b,x,e,store(b,x,d));
        reflected_heap(b,x,d,store(b,x,d));
        assert(moved(x,code,d,e,b.code.len() as int,lo));
    }
}

proof fn local_place(g: Gen, e: Expr, reg: int, lo: int)
    requires sane(g), e is Var, slot(e->Var_0@, g.scope) == Some(reg as usize), 0 <= reg <= usize::MAX,
    ensures grows(g, g), locates(g.code.len() as int, g, target(e, g.scope), Place::Local(reg as usize), lo),
        statement::assignment_places::target_locates(g,g,e,Place::Local(reg as usize),lo),
{
    same(g);
    statement::assignment_places::local_target(g,e,reg as usize,lo);
    slot_below(g, e->Var_0@);
    assert forall |x: Ctx, code: Seq<u32>, c: Snapshot| #[trigger] starts(g.code.len() as int, g, x, code, c) implies
        exists |d: Snapshot| #[trigger] moved(x, code, c, d, g.code.len() as int, lo) && denotes(x, d.0, Place::Local(reg as usize), Ref::Slot(reg))
            && reflects(g,x,d, target(e, g.scope)(x, store(g, x, c)).unwrap().1) by {
        stayed(x, code, c, lo);
    }
}

proof fn upvalue_place(a: Gen, b: Gen, e: Expr, id: int, lo: int)
    requires extended(a, b), e is Var, slot(e->Var_0@, a.scope).is_none(), captures(b, e->Var_0@, id), id <= usize::MAX,
    ensures locates(a.code.len() as int, b, target(e, a.scope), Place::Upvalue(id as usize), lo),
        statement::assignment_places::target_locates(a,b,e,Place::Upvalue(id as usize),lo),
{
    statement::assignment_places::capture_target(a,b,e,id as usize,lo);
    assert forall |x: Ctx, code: Seq<u32>, c: Snapshot| #[trigger] starts(a.code.len() as int, b, x, code, c)
        && target(e, a.scope)(x, store(b, x, c)).is_some() implies
        target(e, a.scope)(x, store(b, x, c)).unwrap().1 == store(b, x, c)
        && exists |d: Snapshot| #[trigger] moved(x, code, c, d, b.code.len() as int, lo)
            && denotes(x, d.0, Place::Upvalue(id as usize), target(e, a.scope)(x, store(b, x, c)).unwrap().0)
            && reflects(b,x,d, target(e, a.scope)(x, store(b, x, c)).unwrap().1) by {
        served(x, b, e->Var_0@, id);
        stayed(x, code, c, lo);
    }
}

// The environment is a table source like any other.
proof fn global_field(a: Gen, mid: Gen, b: Gen, source: TableSource, name: Seq<char>, k: int, p: Place, lo: int)
    requires
        sane(a), extended(a, mid), grows(mid, b), a.top <= lo, 0 <= k < mid.constants.len(), mid.constants[k] is Bytes,
        mid.constants[k]->Bytes_0@ == vstd::utf8::encode_utf8(name), field_place(mid, b, source, k, p, lo), !(p is Local),
        match source {
            TableSource::Register(r) => slot("_ENV"@, a.scope) == Some(r),
            TableSource::Upvalue(id) => slot("_ENV"@, a.scope).is_none() && captures(b, "_ENV"@, id as int),
        },
    ensures grows(a, b), locates(a.code.len() as int, b, named(name, a.scope), p, lo),
        named_access(a.code.len() as int,b,name,p,lo),
{
    grown(a, mid, b);
    if source is Register { slot_below(a, "_ENV"@); }
    assert forall |x:Ctx,code:Seq<u32>,c:Snapshot| #[trigger] wired(a.code.len() as int,b,x,code,c)
        && binding("_ENV"@,b.scope.locals,x,store(b,x,c)).is_some() implies
        exists |d:Snapshot| #[trigger] moved(x,code,c,d,b.code.len() as int,lo)
            && place_pair(x,d.0,p)==Some((deref(binding("_ENV"@,b.scope.locals,x,store(b,x,c)).unwrap(),store(b,x,c)),
                text(x.l,vstd::utf8::encode_utf8(name)))) && heap(x.l,d)==heap(x.l,c)
            && store(b,x,d)==store(b,x,c) by {
        let s=store(b,x,c);
        if let TableSource::Upvalue(id)=source { served(x,b,"_ENV"@,id as int); }
        let env=binding("_ENV"@,b.scope.locals,x,s).unwrap();
        assert(deref(env,s)==source_value(source,x,c.0));
        assert(wired(mid.code.len() as int,b,x,code,c));
    }
    assert forall |x: Ctx, code: Seq<u32>, c: Snapshot| #[trigger] starts(a.code.len() as int, b, x, code, c)
        && named(name, a.scope)(x, store(b, x, c)).is_some() implies
        named(name, a.scope)(x, store(b, x, c)).unwrap().1 == store(b, x, c)
        && exists |d: Snapshot| #[trigger] moved(x, code, c, d, b.code.len() as int, lo)
            && denotes(x, d.0, p, named(name, a.scope)(x, store(b, x, c)).unwrap().0)
            && reflects(b,x,d, named(name, a.scope)(x, store(b, x, c)).unwrap().1) by {
        let s = store(b, x, c);
        if let TableSource::Upvalue(id) = source {
            served(x, b, "_ENV"@, id as int);
            assert(s.outside[x.l.up@[id as int] - x.l.regs.len()] == c.0[x.l.up@[id as int] as int]);
        }
        let env = binding("_ENV"@, a.scope.locals, x, s).unwrap();
        assert(deref(env, s) == source_value(source, x, c.0));
        assert(starts(mid.code.len() as int, b, x, code, c));
        let tv = source_value(source, x, c.0);
        let e = choose |e: Snapshot| #[trigger] moved(x, code, c, e, b.code.len() as int, lo)
            && denotes(x, e.0, p, field(tv, constant_value(mid.constants[k], x.l)).unwrap())
            && heap(x.l, e) == heap(x.l, c);
    }
}

proof fn global_place(a:Gen,mid:Gen,b:Gen,e:Expr,p:Place,k:usize,lo:int,hi:int)
    requires
        sane(a), extended(a,mid), e is Var, slot(e->Var_0@,a.scope).is_none(), !visible(a.outer,e->Var_0@), grows(mid,b),
        locates(mid.code.len() as int,b,named(e->Var_0@,a.scope),p,lo),
        named_access(a.code.len() as int,b,e->Var_0@,p,lo), global_place_layout(a,b,e->Var_0@,p,k,lo,hi),
        k<b.constants.len(), constant_key(b.constants[k as int])==Key::Bytes(vstd::utf8::encode_utf8(e->Var_0@)), a.top<=lo<=hi<=usize::MAX,
    ensures grows(a,b), locates(a.code.len() as int,b,target(e,a.scope),p,lo),
        statement::assignment_places::target_locates(a,b,e,p,lo),
{
    grown(a,mid,b);
    statement::assignment_places::global_target(a,b,e,p,k,lo,hi);
    let name = e->Var_0@;
    assert forall |x: Ctx, code: Seq<u32>, c: Snapshot| #[trigger] starts(a.code.len() as int, b, x, code, c) implies
        target(e, a.scope)(x, store(b, x, c)) == named(name, a.scope)(x, store(b, x, c)) by {
        unserved(x, b, name);
        assert(binding(name, a.scope.locals, x, store(b, x, c)).is_none());
    }
}

// The word loads what the place denotes.
pub(crate) closed spec fn loads(w: u32, p: Place, dest: int) -> bool {
    match p {
        Place::Local(r) => word(w, 0, dest, r as int, 0, false),
        Place::Upvalue(id) => word(w, 9, dest, id as int, 0, false),
        Place::Index(t, k) => word(w, 12, dest, t as int, k as int, false),
        Place::Integer(t, k) => word(w, 13, dest, t as int, k as int, false),
        Place::Field(t, k) => word(w, 14, dest, t as int, k as int, false),
        Place::Upfield(id, k) => word(w, 11, dest, id as int, k as int, false),
    }
}

proof fn load_place(g: Gen, x: Ctx, code: Seq<u32>, d: Snapshot, p: Place, r: Ref, dest: int, s: Store, out: (Value, Store))
    requires
        serves(x, g), 0 <= d.3 < code.len(), x.l.regs.len() <= d.0.len(), 0 <= dest < x.l.regs.len(),
        forall |i: int| 0 <= i < x.l.up.len() ==> x.l.regs.len() <= #[trigger] x.l.up@[i] < d.0.len(),
        loads(code[d.3], p, dest), denotes(x, d.0, p, r),
        match p { Place::Local(reg) => reg < g.top <= x.l.regs.len(), _ => true },
        reflects(g,x,d,s), read_ref(x,r,s)==Some(out),
    ensures completed_value(x,code,d,s,out,dest,d.3+1),
{
    let w=code[d.3];
    reflected_heap(g,x,d,s);
    match p {
        Place::Local(reg) => {
            assert(r == Ref::Slot(reg as int) && s.locals == d.0.take(g.top));
            assert(out.0 == s.locals[reg as int] && out.0 == d.0[reg as int]);
            assert(d.0.take(x.l.regs.len() as int)[reg as int] == out.0);
            write_value(x, code, d, dest, out.0, d.3 + 1);
            primitive_completed(x, code, d, out.0, s, dest, d.3 + 1);
        },
        Place::Upvalue(id) => {
            upvalue_step(g, x, code, d, dest, id as int);
            assert(d.0.skip(x.l.regs.len() as int)[r->Outside_0] == d.0[x.l.up@[id as int] as int]);
            primitive_completed(x, code, d, out.0, s, dest, d.3 + 1);
        },
        _ => {
            assert(((w >> 7) & 255u32) as usize == dest && ((w >> 16) & 255u32) as usize == b_of(w)
                && ((w >> 24) & 255u32) as usize == c_of(w));
            assert(x.l.regs@[dest] == dest);
            match p {
                Place::Index(t, k) => { assert(x.l.regs@[t as int] == t && x.l.regs@[k as int] == k); },
                Place::Integer(t, _) | Place::Field(t, _) => { assert(x.l.regs@[t as int] == t); },
                _ => {},
            }
            if p is Field || p is Upfield {
                assert(pool_consumers::pool_index(code,d.3,pool_consumers::PoolUse::Key)==Some(c_of(w)));
                assert(ref_key(r)==x.l.constants@[c_of(w)]);
            }
            let f=read_binding(x,code,d,dest as usize,receiver(r),ref_key(r),false,s,out);
            let n = x.l.regs.len() as int;
            assert(f.0 =~= f.0.take(n) + f.0.skip(n));
            assert(f == after_value(x, d, out, dest, d.3 + 1));
        },
    }
}

#[verifier::spinoff_prover]
proof fn loaded_place(a: Gen, begin: Gen, located: Gen, b: Gen, e: Expr, p: Place, dest: int)
    requires
        grows(a, begin), a.code == begin.code, grows(begin, located),
        e is Var || (e matches Expr::Index(table, _) && !hidden(*table, a.scope)),
        locates(begin.code.len() as int, located, target(e, a.scope), p, dest),
        pushed(located, b, b.code.last()), loads(b.code.last(), p, dest), 0 <= dest < b.stack, a.top <= dest,
    ensures grows(a, b), emits(a, b, e, dest, dest, false),
        tail_reached(a,b,e,dest,b.code.len()-1),
{
    grown(a, begin, located);
    grown(a, located, b);
    let start = a.code.len() as int;
    let at=located.code.len() as int;
    let m = meaning(e, a.scope);
    assert(retarget::result_word(b.code.last()) && a_of(b.code.last())==dest) by {
        match p { Place::Local(_) | Place::Upvalue(_) | Place::Integer(..) | Place::Index(..)
            | Place::Field(..) | Place::Upfield(..) => {} }
    }
    assert forall |x:Ctx,code:Seq<u32>,c:Snapshot| #[trigger] starts(start,b,x,code,c)
        && eval(e,a.scope,x,store(a,x,c)).is_some() implies
        exists |n:nat| #[trigger] retarget::replied_prefix_to(x.l,code,c,at,n).is_some() by {
        assert(code[at]==b.code.last());
        let probe=retarget::tail_probe(code,at);
        retarget::probe_starts(start,b,x,code,c,at);
        earlier(start,located,b,x,probe,c);
        let s=store(a,x,c);
        let (r,u)=target(e,a.scope)(x,s).unwrap();
        let d=choose |d:Snapshot| #[trigger] moved(x,probe,c,d,at,dest) && denotes(x,d.0,p,r)
            && reflects(located,x,d,u);
        assert(code[at]==b.code.last());
        retarget::lift_probe(x.l,code,c,at,d);
    }
    assert forall |x: Ctx, code: Seq<u32>, c: Snapshot| #[trigger] starts(start, b, x, code, c)
        && m(x, store(b, x, c)).is_some() implies
        exists |d: Snapshot| #[trigger] lands(b, x, code, c, m(x, store(b, x, c)).unwrap(), d, dest, dest, false) by {
        earlier(start, located, b, x, code, c);
        let s = store(b, x, c);
        let (r, u) = target(e, a.scope)(x, s).unwrap();
        assert(eval(e, a.scope, x, s) == read_ref(x, r, u));
        let d = choose |d: Snapshot| #[trigger] moved(x, code, c, d, located.code.len() as int, dest) && denotes(x, d.0, p, r)
            && reflects(located,x,d, u);
        assert(code[d.3] == b.code[d.3]);
        assert(reflects(b,x,d,u));
        let out = m(x, s).unwrap();
        load_place(b, x, code, d, p, r, dest, u, out);
        let f = after_value(x, d, out, dest, d.3 + 1);
        action_projection(b,x,d,u,out,dest,d.3+1);
        join(x.l, code, c, d, f);
        assert(frame(x,d,f,dest,0,false));
        compose_frame(x,c,d,f,dest,dest,dest);
        assert(lands(b, x, code, c, out, f, dest, dest, false));
    }
}
}

verus! {
proof fn moved_on(x: Ctx, code: Seq<u32>, c: Snapshot, d: Snapshot, e: Snapshot, at: int, pc: int, lo1: int, lo2: int, lo: int)
    requires moved(x, code, c, d, at, lo1), moved(x, code, d, e, pc, lo2), lo <= lo1, lo <= lo2,
    ensures moved(x, code, c, e, pc, lo),
{
    join(x.l,code,c,d,e);
    compose_frame(x,c,d,e,lo1,lo2,lo);
}

// Table and key are both values before the lookup. The key may change the
// store without changing a captured receiver.
pub(crate) closed spec fn pure_key(key:Expr) -> bool {
    forall |g:Scope,x:Ctx,s:Store| (#[trigger] eval(key,g,x,s)).is_some() ==> eval(key,g,x,s).unwrap().1==s
}

proof fn pure_not_key(e:Expr,b:bool)
    requires e is Unary, e->Unary_0@=="not"@, known_truth(*e->Unary_1,b),
    ensures pure_key(e),
{
    assert forall |g:Scope,x:Ctx,s:Store| (#[trigger] eval(e,g,x,s)).is_some()
        implies eval(e,g,x,s).unwrap().1==s by {
        assert(eval(*e->Unary_1,g,x,s).is_some());
    }
}

proof fn index_target(e: Expr, key: Expr, g: Scope, x: Ctx, s: Store)
    requires e is Index, stands_for(key, *e->Index_1), target(e, g)(x, s).is_some(),
        captured_receiver(*e->Index_0,g,x).is_some() ==> pure_key(key),
    ensures
        eval(*e->Index_0,g,x,s).is_some(),
        ({
            let table=*e->Index_0;
            let (v,t)=eval(table,g,x,s).unwrap();
            let out=eval(key,g,x,t);
            let r=field(operand_read(table,g,out.unwrap().1,v),out.unwrap().0);
            &&& out.is_some() && r.is_some()
            &&& target(e,g)(x,s)==Some((r.unwrap(),out.unwrap().1))
        }),
{
    let table=*e->Index_0;
    assert(place_of(e,g,x,s).is_some());
    if let Some(id)=captured_receiver(table,g,x) {
        let at=x.l.up@[id]-x.l.regs.len();
        assert(table is Var && slot(table->Var_0@,g).is_none());
        local_operand(table,g);
        assert(eval(*e->Index_1,g,x,s).is_some());
        assert(eval(key,g,x,s)==eval(*e->Index_1,g,x,s));
        assert(pure_key(key) && eval(key,g,x,s).unwrap().1==s);
        assert(place_of(table,g,x,s)==Some((Ref::Outside(at),s)));
        assert(eval(table,g,x,s)==Some((s.outside[at],s)));
    }
    let (v,t)=eval(table,g,x,s).unwrap();
    assert(eval(*e->Index_1,g,x,t).is_some());
}

proof fn target_after_key(e:Expr,key:Expr,g:Scope,x:Ctx,s:Store,id:int)
    requires e is Index, stands_for(key,*e->Index_1), target(e,g)(x,s).is_some(),
        captured_receiver(*e->Index_0,g,x)==Some(id), 0<=id<x.l.up.len(),
    ensures ({
        let out=eval(key,g,x,s);
        let at=x.l.up@[id]-x.l.regs.len();
        &&& out.is_some()
        &&& field(out.unwrap().1.outside[at],out.unwrap().0).is_some()
        &&& target(e,g)(x,s)==Some((field(out.unwrap().1.outside[at],out.unwrap().0).unwrap(),out.unwrap().1))
    }),
{
    assert(place_of(e,g,x,s).is_some());
    assert(eval(*e->Index_1,g,x,s).is_some());
    assert(eval(key,g,x,s)==eval(*e->Index_1,g,x,s));
}

proof fn captured_value(g: Gen, table: Expr, id: int, x: Ctx, c: Snapshot, start: int, code: Seq<u32>)
    requires
        starts(start, g, x, code, c), table is Var, slot(table->Var_0@, g.scope).is_none(), captures(g, table->Var_0@, id),
        eval(table, g.scope, x, store(g, x, c)).is_some(),
    ensures
        0 <= id < x.l.up.len(), eval(table, g.scope, x, store(g, x, c)).unwrap().0 == c.0[x.l.up@[id] as int],
{
    served(x, g, table->Var_0@, id);
    let s = store(g, x, c);
    let at = x.l.up@[id] - x.l.regs.len();
    assert(place_of(table, g.scope, x, s) == Some((Ref::Outside(at), s)));
    assert(s.outside[at] == c.0[x.l.up@[id] as int]);
}

pub(crate) closed spec fn located_pool_key(b:Gen,e:Expr,p:Place) -> bool {
    match pool_consumers::place_key(p) {
        Some(i) => 0<=i<b.constants.len() && match e {
            Expr::Var(name)=>constant_key(b.constants[i])==Key::Bytes(vstd::utf8::encode_utf8(name@)),
            Expr::Index(_,key)=>stands_constant(*key,b.constants[i]),
            _=>false,
        },
        None => true,
    }
}

proof fn certify_read_key(a:Gen,b:Gen,e:Expr,p:Place)
    requires located_pool_key(a,e,p), pool_consumers::place_key(p).is_some(),
        pool_consumers::selected_at(b,a.code.len() as int,pool_consumers::PoolUse::Key,a.constants[pool_consumers::place_key(p).unwrap()]),
    ensures match e {
        Expr::Var(name)=>pool_consumers::selected_key_at(b,a.code.len() as int,vstd::utf8::encode_utf8(name@)),
        Expr::Index(_,key)=>pool_consumers::selected_source_at(b,a.code.len() as int,pool_consumers::PoolUse::Key,*key),
        _=>false,
    },
{
    let k=a.constants[pool_consumers::place_key(p).unwrap()];
    match e {
        Expr::Var(name)=>pool_consumers::certify_key_source(b,a.code.len() as int,vstd::utf8::encode_utf8(name@),k),
        Expr::Index(_,key)=>pool_consumers::certify_source(b,a.code.len() as int,pool_consumers::PoolUse::Key,*key,k),
        _=>{},
    }
}

proof fn string_place(a: Gen, begin: Gen, read: Gen, pool: Gen, b: Gen, e: Expr, key: Expr, from: TableSource, k: int, p: Place, lo: int, low: int)
    requires
        extended(a,begin), grows(begin,read), extended(read,pool), grows(pool,b), e is Index, stands_for(key,*e->Index_1),
        operand_syntax(key)==operand_syntax(*e->Index_1),
        key is Bytes, 0<=k<pool.constants.len() && k<=usize::MAX, same_constant(pool.constants[k],Constant::Bytes(key->Bytes_0)),
        field_place(pool,b,from,k,p,low), !(p is Local), a.top<=lo<=low<=usize::MAX,
        pool_consumers::place_key(p).is_some() ==> pool_consumers::place_key(p)==Some(k),
        match from {
            TableSource::Register(reg) => placed(begin,read,*e->Index_0,reg as int,lo,low)
                && (p==Place::Field(reg,k as usize) || p==Place::Index(reg,low as usize))
                && (*e->Index_0 is Var && slot((*e->Index_0)->Var_0@,a.scope).is_none()
                    ==> !visible(b.outer,(*e->Index_0)->Var_0@)),
            TableSource::Upvalue(id) => low==lo && read==begin && *e->Index_0 is Var
                && slot((*e->Index_0)->Var_0@,a.scope).is_none() && captures(begin,(*e->Index_0)->Var_0@,id as int)
                && if k<=255 && key->Bytes_0@.len()<=MAX_SHORT_STRING { p==Place::Upfield(id,k as usize) }
                    else { lo<usize::MAX && p==Place::Index(lo as usize,(lo+1) as usize) },
        },
    ensures grows(a,b), locates(a.code.len() as int,b,target(e,a.scope),p,lo),
        statement::assignment_places::target_locates(a,b,e,p,lo), located_pool_key(b,e,p),
{
    grown(a,begin,read);
    grown(a,read,pool);
    grown(a,pool,b);
    grown(read,pool,b);
    grown(begin,read,b);
    match from {
        TableSource::Register(reg)=>statement::assignment_places::string_register_target(a,begin,read,pool,b,e,key,reg,k,p,lo,low),
        TableSource::Upvalue(id)=>{
            assert(extended(a,pool));
            captures_later(begin,b,(*e->Index_0)->Var_0@,id as int);
            statement::assignment_places::string_capture_target(a,pool,b,e,key,id,k,p,lo);
        },
    }
    assert(located_pool_key(b,e,p)) by {
        reveal(same_constant); reveal(constant_key); reveal(stands_for); reveal(stands_constant);
        if let Some(i)=pool_consumers::place_key(p) {
            assert(i==k && b.constants[i]==pool.constants[k]);
            literal_constant(key,b.constants[i]);
        }
    }
    let start = a.code.len() as int;
    let table = *e->Index_0;
    let n = target(e, a.scope);
    assert(pure_key(key));
    assert forall |x: Ctx, code: Seq<u32>, c: Snapshot| #[trigger] starts(start, b, x, code, c)
        && n(x, store(b, x, c)).is_some() implies
        exists |d: Snapshot| #[trigger] moved(x, code, c, d, b.code.len() as int, lo)
            && denotes(x, d.0, p, n(x, store(b, x, c)).unwrap().0)
            && reflects(b,x,d, n(x, store(b, x, c)).unwrap().1) by {
        let s = store(b, x, c);
        assert(target(e,a.scope)(x,s).is_some());
        index_target(e,key,a.scope,x,s);
        assert(eval(table,a.scope,x,s).is_some());
        let (v,t)=eval(table,a.scope,x,s).unwrap();
        let kv=constant_value(pool.constants[k],x.l);
        assert(eval(key,a.scope,x,t)==Some((kv,t)));
        match from {
            TableSource::Register(reg) => {
                earlier(start, read, b, x, code, c);
                let bound = if low == lo { 255 } else { lo };
                let d = run(start, read, meaning(table, a.scope), reg as int, bound, false, x, code, c);
                resume(start, read, b, x, code, c, (v, t), d, reg as int, bound);
                assert(starts(pool.code.len() as int, b, x, code, d));
                assert(source_ok(from,x,low));
                assert(d.0[reg as int]==v && store(b,x,d)==t);
                assert(operand_index(table,a.scope)==if low==lo {reg as int} else {-1});
                assert(operand_read(table,a.scope,t,v)==v);
                assert(field(v,kv)==Some(n(x,s).unwrap().0));
                let f = choose |f: Snapshot| #[trigger] moved(x, code, d, f, b.code.len() as int, low)
                    && denotes(x,f.0,p,field(v,kv).unwrap()) && store(b,x,f)==store(b,x,d);
                assert(moved(x, code, c, d, read.code.len() as int, bound));
                moved_down(x, code, c, d, read.code.len() as int, bound, lo);
                moved_on(x, code, c, d, f, read.code.len() as int, b.code.len() as int, lo, low, lo);
                assert(reflects(b,x,f,t));
            },
            TableSource::Upvalue(id) => {
                captures_later(begin, b, table->Var_0@, id as int);
                captured_value(b, table, id as int, x, c, start, code);
                served(x,b,table->Var_0@,id as int);
                assert(place_of(table,a.scope,x,s)==Some((Ref::Outside(x.l.up@[id as int]-x.l.regs.len()),s)));
                local_operand(table,a.scope);
                assert(t==s && operand_read(table,a.scope,t,v)==v);
                assert(field(v,kv)==Some(n(x,s).unwrap().0));
                assert(starts(pool.code.len() as int, b, x, code, c));
                assert(source_ok(from, x, low));
                let f = choose |f: Snapshot| #[trigger] moved(x, code, c, f, b.code.len() as int, low)
                    && denotes(x,f.0,p,field(v,kv).unwrap()) && store(b,x,f)==s;
                moved_down(x, code, c, f, b.code.len() as int, low, lo);
                assert(reflects(b,x,f,t));
            },
        }
    }
}

proof fn integer_place(a: Gen, begin: Gen, b: Gen, e: Expr, key: Expr, reg: int, index: int, lo: int, next: int)
    requires
        extended(a, begin), grows(begin, b), e is Index, stands_for(key, *e->Index_1), 0 <= index <= 255,
        operand_syntax(key)==operand_syntax(*e->Index_1), folding::unfolded_number(key)==Some(Value::Int(index as i64)),
        folds_to(key, Constant::Int(index as i64)), placed(begin, b, *e->Index_0, reg, lo, next), a.top <= lo, reg <= usize::MAX,
    ensures grows(a, b), locates(a.code.len() as int, b, target(e, a.scope), Place::Integer(reg as usize, index as usize), lo),
        statement::assignment_places::target_locates(a,b,e,Place::Integer(reg as usize,index as usize),lo),
{
    grown(a,begin,b);
    statement::assignment_places::integer_target(a,begin,b,e,key,reg,index,lo,next);
    let start = a.code.len() as int;
    let table = *e->Index_0;
    let n = target(e, a.scope);
    let p = Place::Integer(reg as usize, index as usize);
    assert(pure_key(key));
    assert forall |x: Ctx, code: Seq<u32>, c: Snapshot| #[trigger] starts(start, b, x, code, c)
        && n(x, store(b, x, c)).is_some() implies
        exists |d: Snapshot| #[trigger] moved(x, code, c, d, b.code.len() as int, lo)
            && denotes(x, d.0, p, n(x, store(b, x, c)).unwrap().0)
            && reflects(b,x,d, n(x, store(b, x, c)).unwrap().1) by {
        let s = store(b, x, c);
        index_target(e, key, a.scope, x, s);
        let d = run(start, b, meaning(table, a.scope), reg, if next == lo { 255 } else { lo }, false, x, code, c);
        moved_down(x, code, c, d, b.code.len() as int, if next == lo { 255 } else { lo }, lo);
    }
}

proof fn moved_down(x: Ctx, code: Seq<u32>, c: Snapshot, d: Snapshot, pc: int, hi: int, lo: int)
    requires moved(x, code, c, d, pc, hi), lo <= hi || x.l.regs.len() <= hi,
    ensures moved(x, code, c, d, pc, lo),
{
}

proof fn register_place(a: Gen, b: Gen, e: Expr, key: Expr, t: int, k: int, lo: int)
    requires
        e is Index, stands_for(key, *e->Index_1), 0 <= t <= usize::MAX, 0 <= k <= usize::MAX,
        paired(a.code.len() as int, b, meaning(*e->Index_0, a.scope), meaning(key, a.scope), t, k, lo),
        operand_index(*e->Index_0,a.scope)==if t<b.top {t} else {-1},
        pure_key(key) || !(*e->Index_0 is Var) || slot((*e->Index_0)->Var_0@,a.scope).is_some()
            || !visible(b.outer,(*e->Index_0)->Var_0@),
    ensures locates(a.code.len() as int, b, target(e, a.scope), Place::Index(t as usize, k as usize), lo),
{
    let start = a.code.len() as int;
    let n = target(e, a.scope);
    let p = Place::Index(t as usize, k as usize);
    let (m1, m2) = (meaning(*e->Index_0, a.scope), meaning(key, a.scope));
    assert forall |x: Ctx, code: Seq<u32>, c: Snapshot| #[trigger] starts(start, b, x, code, c)
        && n(x, store(b, x, c)).is_some() implies
        exists |d: Snapshot| #[trigger] moved(x, code, c, d, b.code.len() as int, lo)
            && denotes(x, d.0, p, n(x, store(b, x, c)).unwrap().0)
            && reflects(b,x,d, n(x, store(b, x, c)).unwrap().1) by {
        let s = store(b, x, c);
        if !pure_key(key) && *e->Index_0 is Var && slot((*e->Index_0)->Var_0@,a.scope).is_none() {
            let name=(*e->Index_0)->Var_0@;
            assert forall |i:int| 0<=i<x.cap.len() implies #[trigger] x.cap[i]@!=name by {
                assert(visible(b.outer,x.cap[i]@));
            }
            find_none(x.cap,name);
            assert(captured_receiver(*e->Index_0,a.scope,x).is_none());
        }
        index_target(e, key, a.scope, x, s);
        let (v, u) = m1(x, s).unwrap();
        assert(m2(x, u) == eval(key, a.scope, x, u));
        let out=m2(x,u).unwrap();
        let d=choose |d:Snapshot| #[trigger] lands(b,x,code,c,out,d,k,lo,false)
            && 0<=t<x.l.regs.len() && d.0[t]==operand_value(out.1,t,v);
        assert(out.1.locals.len()==b.top);
        assert(d.0[t]==operand_read(*e->Index_0,a.scope,out.1,v));
        assert(moved(x, code, c, d, b.code.len() as int, lo));
        assert(denotes(x, d.0, p, n(x, s).unwrap().0));
    }
}

proof fn index_place(a: Gen, begin: Gen, read: Gen, b: Gen, e: Expr, key: Expr, t: int, k: int, lo: int, low: int, next: int)
    requires
        extended(a, begin), grows(begin, read), grows(read, b), e is Index, stands_for(key, *e->Index_1),
        operand_syntax(key)==operand_syntax(*e->Index_1),
        placed(begin, read, *e->Index_0, t, lo, low), placed(read, b, key, k, low, next), a.top <= lo,
        t <= usize::MAX, k <= usize::MAX,
        *e->Index_0 is Var && slot((*e->Index_0)->Var_0@,a.scope).is_none() ==> !visible(a.outer,(*e->Index_0)->Var_0@),
    ensures grows(a, b), locates(a.code.len() as int, b, target(e, a.scope), Place::Index(t as usize, k as usize), lo),
        statement::assignment_places::target_locates(a,b,e,Place::Index(t as usize,k as usize),lo),
{
    grown(a, begin, read);
    grown(a, read, b);
    pair(a.code.len() as int, read, b, meaning(*e->Index_0, a.scope), meaning(key, a.scope), t, k,
        if low == lo { 255 } else { lo }, if next == low { 255 } else { low }, lo);
    register_place(a,b,e,key,t,k,lo);
    statement::assignment_places::paired_target(a,read,b,e,key,t,k,lo,low,next);
}

proof fn captured_first(a: Gen, mid: Gen, read: Gen, b: Gen, e: Expr, key: Expr, id: int, k: int, lo: int, next: int)
    requires
        extended(a,mid), e is Index, stands_for(key,*e->Index_1), *e->Index_0 is Var, grows(read,b),
        operand_syntax(key)==operand_syntax(*e->Index_1), operand_syntax(key).bytes.is_none(), operand_slot(key,a.scope).is_none(),
        slot((*e->Index_0)->Var_0@,a.scope).is_none(), captures(mid,(*e->Index_0)->Var_0@,id),
        emitted(mid,read,9,lo,id,0,false), placed(read,b,key,k,lo+1,next), a.top<=lo<read.stack, lo<255,
        k<=usize::MAX, pure_key(key),
    ensures grows(a,b), locates(a.code.len() as int,b,target(e,a.scope),Place::Index(lo as usize,k as usize),lo),
        statement::assignment_places::target_locates(a,b,e,Place::Index(lo as usize,k as usize),lo),
{
    upvalue_read(a, mid, read, *e->Index_0, id, lo);
    grown(a, read, b);
    pair(a.code.len() as int, read, b, meaning(*e->Index_0, a.scope), meaning(key, a.scope), lo, k,
        lo, if next == lo + 1 { 255 } else { lo + 1 }, lo);
    local_operand(*e->Index_0,a.scope);
    register_place(a,b,e,key,lo,k,lo);
    grown(mid,read,b);
    captures_later(mid,b,(*e->Index_0)->Var_0@,id);
    statement::assignment_places::pure_capture_paired(a,b,e,key,id,lo,k);
}

proof fn captured_last(a: Gen, mid: Gen, read: Gen, ready: Gen, b: Gen, e: Expr, key: Expr, id: int, t: int, k: int, lo: int, klo: int, next: int)
    requires
        extended(a,mid), grows(mid,read), extended(read,ready), e is Index, stands_for(key,*e->Index_1), *e->Index_0 is Var,
        operand_syntax(key)==operand_syntax(*e->Index_1), operand_syntax(key).bytes.is_none(),
        slot((*e->Index_0)->Var_0@,a.scope).is_none(), captures(mid,(*e->Index_0)->Var_0@,id),
        placed(mid,read,key,k,klo,next), emitted(ready,b,9,t,id,0,false), a.top<=lo<=klo<=255, lo<=t<b.stack,
        t!=k, k<=usize::MAX,
    ensures grows(a,b), locates(a.code.len() as int,b,target(e,a.scope),Place::Index(t as usize,k as usize),lo),
        statement::assignment_places::target_locates(a,b,e,Place::Index(t as usize,k as usize),lo),
{
    grown(a, mid, read);
    grown(read, ready, b);
    grown(a, read, b);
    grown(mid,read,b);
    captures_later(mid,b,(*e->Index_0)->Var_0@,id);
    statement::assignment_places::capture_last_target(a,mid,read,ready,b,e,key,id,t,k,lo,klo,next);
    let start = a.code.len() as int;
    let table = *e->Index_0;
    let n = target(e, a.scope);
    let p = Place::Index(t as usize, k as usize);
    let hi = if next == klo { 255 } else { klo };
    assert forall |x: Ctx, code: Seq<u32>, c: Snapshot| #[trigger] starts(start, b, x, code, c)
        && n(x, store(b, x, c)).is_some() implies
        exists |d: Snapshot| #[trigger] moved(x, code, c, d, b.code.len() as int, lo)
            && denotes(x, d.0, p, n(x, store(b, x, c)).unwrap().0)
            && reflects(b,x,d, n(x, store(b, x, c)).unwrap().1) by {
        let s = store(b, x, c);
        served(x, b, (*e->Index_0)->Var_0@, id);
        target_after_key(e,key,a.scope,x,s,id);
        earlier(start, read, b, x, code, c);
        let d = run(start, read, meaning(key, a.scope), k, hi, false, x, code, c);
        assert(code[d.3] == b.code[d.3]);
        upvalue_step(b, x, code, d, t, id);
        let v = d.0[x.l.up@[id] as int];
        let at = x.l.up@[id] - x.l.regs.len();
        assert(d.0.skip(x.l.regs.len() as int)[at] == v);
        let f: Snapshot = (d.0.update(t, v), d.1, d.2, d.3 + 1);
        let u=eval(key,a.scope,x,s).unwrap().1;
        join(x.l, code, c, d, f);
        assert(frame(x,d,f,t,0,false));
        compose_frame(x,c,d,f,hi,t,lo);
        assert(f.0.take(b.top) =~= d.0.take(b.top));
        assert(f.0.skip(x.l.regs.len() as int) =~= d.0.skip(x.l.regs.len() as int));
        assert(moved(x, code, c, f, b.code.len() as int, lo));
        assert(denotes(x, f.0, p, n(x, s).unwrap().0));
        assert(reflects(b,x,f,u));
    }
}

proof fn relocated_place(a:Gen,mid:Gen,read:Gen,ready:Gen,edit:Gen,b:Gen,e:Expr,key:Expr,id:int,lo:int)
    requires
        e is Index, stands_for(key,*e->Index_1), *e->Index_0 is Var, slot((*e->Index_0)->Var_0@,a.scope).is_none(),
        operand_syntax(key)==operand_syntax(*e->Index_1), operand_syntax(key).bytes.is_none(), operand_slot(key,a.scope).is_none(),
        captures(mid,(*e->Index_0)->Var_0@,id), extended(a,mid), grows(mid,read), grows(read,ready), ready.code==read.code,
        expression_emitted(mid,read,key,lo), tail_reached(mid,read,key,lo,relocation_pc(key,read.code.len() as int)),
        retargeted(ready,edit,mid.code.len() as int,lo,lo+1), emitted(edit,b,9,lo,id,0,false),
        later(0,Gen {code:ready.code.take(mid.code.len() as int),..ready},edit),
        a.top<=lo && lo+1<b.stack,
    ensures grows(a,b), locates(a.code.len() as int,b,target(e,a.scope),Place::Index(lo as usize,(lo+1) as usize),lo),
        statement::assignment_places::target_locates(a,b,e,Place::Index(lo as usize,(lo+1) as usize),lo),
{
    use statement::assignment_places as targets;
    grown(mid,read,ready);
    assert(sane(edit)) by { reveal(later); }
    moved_result(mid,ready,edit,lo,lo+1);
    grown(mid,edit,b);
    grown(a,mid,b);
    let name=(*e->Index_0)->Var_0@;
    captures_later(mid,b,name,id);
    let start=a.code.len() as int;
    let at=relocation_pc(key,read.code.len() as int);
    let n=target(e,a.scope);
    let p=Place::Index(lo as usize,(lo+1) as usize);
    assert forall |x:Ctx,code:Seq<u32>,c:Snapshot| #[trigger] starts(start,b,x,code,c)
        && n(x,store(b,x,c)).is_some() implies
        exists |f:Snapshot| #[trigger] moved(x,code,c,f,b.code.len() as int,lo)
            && denotes(x,f.0,p,n(x,store(b,x,c)).unwrap().0)
            && reflects(b,x,f,n(x,store(b,x,c)).unwrap().1) by {
        let s=store(b,x,c);
        served(x,b,name,id);
        target_after_key(e,key,a.scope,x,s,id);
        let f=retarget::read_captured_after_key(mid,read,ready,edit,b,key,lo,lo+1,id,at,x,code,c);
        assert(denotes(x,f.0,p,n(x,s).unwrap().0));
    }
    assert forall |x:Ctx,code:Seq<u32>,c:Snapshot| #[trigger] starts(start,b,x,code,c)
        && targets::target_place(e,a.scope,x,store(b,x,c)).is_some() implies
        targets::formed(x,p) && (exists |f:Snapshot| #[trigger] moved(x,code,c,f,b.code.len() as int,lo)
            && reflects(b,x,f,targets::target_place(e,a.scope,x,store(b,x,c)).unwrap().1)
            && targets::project_place(x,f.0,b.top,p)==targets::target_place(e,a.scope,x,store(b,x,c)).unwrap().0) by {
        let s=store(b,x,c);
        served(x,b,name,id);
        assert(captured_receiver(*e->Index_0,a.scope,x)==Some(id));
        targets::captured_key_exists(e,a.scope,x,s);
        let (v,u)=eval(*e->Index_1,a.scope,x,s).unwrap();
        assert(eval(key,a.scope,x,s)==Some((v,u)));
        let f=retarget::read_captured_after_key(mid,read,ready,edit,b,key,lo,lo+1,id,at,x,code,c);
        targets::relocated_projection(b,x,e,id,s,f,lo,lo+1,v,u);
        assert(targets::target_place(e,a.scope,x,s)==Some((targets::project_place(x,f.0,b.top,p),u)));
        assert(targets::formed(x,p) && moved(x,code,c,f,b.code.len() as int,lo) && reflects(b,x,f,u));
    }
    targets::record_placement(a,b,e,p,lo);
}
}

verus! {
proof fn test_pushed(a: Gen, m: Gen, t: Gen, src: int, dest: int, keep: bool)
    requires
        emitted(a, m, if src == dest { 66 } else { 67 }, dest, if src == dest { 0 } else { src }, 0, keep),
        pushed(m, t, t.code.last()), tag(t.code.last()) == 56,
    ensures tested(a, t, src, dest, keep),
{
    grown(a, m, t);
    assert(t.code[a.code.len() as int] == m.code[a.code.len() as int]);
}

proof fn literal_constant(e: Expr, k: Constant)
    requires
        folds_to(e, k) || match e {
            Expr::Nil => k is Nil,
            Expr::Bool(b) => k == Constant::Bool(b),
            Expr::Int(i) => k == Constant::Int(i),
            Expr::Float(f) => k is Float && k->Float_0.to_bits_spec() == f.to_bits_spec(),
            Expr::Bytes(s) => k is Bytes && k->Bytes_0@ == s@,
            _ => false,
        },
    ensures stands_constant(e, k),
{
}

proof fn literal_no_slot(e:Expr,g:Scope)
    requires folding::unfolded_number(e).is_some() || bare(e) is Nil || bare(e) is Bool || bare(e) is Bytes,
    ensures operand_slot(e,g).is_none(),
    decreases e,
{
    reveal(operand_slot);
    reveal_with_fuel(operand_syntax,2);
    reveal_with_fuel(operand_leaf_syntax,2);
    reveal_with_fuel(bare,2);
    if let Expr::Paren(inner)=e {
        folding::unfolded_atom(e);
        literal_no_slot(*inner,g);
    } else if e is Var {
        folding::variable_does_not_fold(e);
    } else if let Expr::Binary(op,_,_,_)=e {
        folding::folded_binary_has_event(e);
        assert(!logical(op@));
    } else if let Expr::Chain(_,steps)=e {
        if steps@.len()>0 {
            folding::folded_chain_has_last_event(e);
            reveal_with_fuel(operand_prefix,2);
            assert(!logical(steps@.last().0@));
            assert(!operand_prefix(e,steps@.len()));
        }
    }
}

proof fn indexed_literal_constant(e:Expr,k:Constant)
    requires folds_to(e,k) || match bare(e) {
        Expr::Nil => k is Nil,
        Expr::Bool(value) => k==Constant::Bool(value),
        Expr::Bytes(bytes) => k is Bytes && k->Bytes_0@==bytes@,
        _ => false,
    },
    ensures stands_constant(e,k),
{
    if !folds_to(e,k) {
        literal_constant(bare(e),k);
        bare_value(e);
        assert forall |g:Scope,x:Ctx,s:Store| #[trigger] eval(e,g,x,s).is_some()
            implies eval(e,g,x,s)==Some((constant_value(k,x.l),s)) by {
            assert(eval(e,g,x,s)==eval(bare(e),g,x,s));
        }
    }
}

proof fn closure_expression(a:Gen,begin:Gen,b:Gen,e:Expr,dest:int)
    requires grows(a,begin), a.code==begin.code, child_prototype::appended_closure(begin,b,dest),
        e is Function, 0<=dest<begin.stack,
    ensures grows(a,b), a.top<=dest ==> emits(a,b,e,dest,dest,false), emits(a,b,e,dest,255,true),
{
    grown(a,begin,b);
    let start=a.code.len() as int;
    let m=meaning(e,a.scope);
    assert forall |x:Ctx,code:Seq<u32>,c:Snapshot| #[trigger] starts(start,b,x,code,c)
        && m(x,store(b,x,c)).is_some() implies
            exists |d:Snapshot| #[trigger] lands(b,x,code,c,m(x,store(b,x,c)).unwrap(),d,dest,255,true) by {
        assert(code[c.3]==b.code.last());
        stay(x.l,code,c);
        let w=code[c.3];
        assert(valid(&x.l,c.0,c.1,c.2,c.3,code)
            && child_prototype::child_index(x,c.2)==bx_of(w)) by { reveal(starts); reveal(allocation_schedule); }
        let next=transition(&x.l,c.0,c.1,c.2,c.3,code);
        let v=Value::Closure(c.2,bx_of(w) as usize);
        let log=super::super::capture::opened(&x.l,c.1,w);
        let d:Snapshot=(c.0.update(dest,v),log,(c.2+1) as usize,c.3+1);
        super::capture::closure_write(c.0,c.2,w);
        assert(next==(d.0,c.1,d.2,d.3));
        assert(world_enabled(x.l,c,code) && world_step(x.l,c,code)==d);
        assert(world_trace(x.l,d,code,0)==Some(d));
        assert(world_trace(x.l,c,code,1)==Some(d));
        super::super::capture::opened_child_cells(&x.l,c.1,bx_of(w));
        let s=store(b,x,c);
        let out=m(x,s).unwrap();
        super::super::capture::admitted_child(&x.l,c.0,c.1,c.2,w);
        assert(m(x,s)==eval(e,a.scope,x,s));
        assert(child_prototype::make_source_closure(x,s)==Some(out));
        assert(out==(v,Store {log,id:(c.2+1) as usize,..s}));
        assert(super::super::capture::open_below(log,b.top as int));
        assert(d.0.skip(x.l.regs.len() as int) =~= s.outside);
        assert(d.0.take(b.top) =~= if dest<b.top {s.locals.update(dest,v)} else {s.locals});
        assert(frame(x,c,d,255,dest,true));
        assert(lands(b,x,code,c,out,d,dest,255,true));
    }
    if a.top<=dest { settle(a,b,e,dest,255,true); }
}

proof fn comparison(a: Gen, ready: Gen, read: Gen, b: Gen, e: Expr, op: Seq<char>, var: Expr, literal: Expr, swap: bool,
                    k: Constant, local: Option<usize>, reg: int, scratch: int, jump: bool, w: u32, carried: bool)
    requires
        sane(a), a.top <= scratch, carried || scratch <= 255, swapped(e, var, literal, swap), reorders(e->Binary_0@, op, swap),
        stands_constant(literal, k), operand_slot(literal,a.scope).is_none(), var is Var,
        statement::raised::quiet_literal(literal), statement::raised::faults(a,read,var,reg,scratch,false),
        extended(a, ready), grows(ready, read), pushed(read, b, w),
        0 <= reg <= 255, slot(var->Var_0@, a.scope) == local,
        match local {
            Some(r) => r == reg && (carried ==> read == ready),
            None => carried && reg == scratch && emits(a, read, var, scratch, scratch, false),
        },
        if carried { against_encoded(w,read,op,reg,k,jump) } else {
            emits(ready, read, literal, scratch, scratch, false) && scratch<b.stack
                && w == branch::relation_word(op, reg as u8, scratch as u8, jump)
        },
    ensures grows(a, b), tests(a.code.len() as int, b, meaning(e, a.scope), scratch, jump), b.code.len() > a.code.len(),
        comparison_source(b,e), statement::raised::comparison_faults(a,b,e,scratch),
{
    grown(a, ready, read);
    if carried {
        if local is Some {
            stands_bare(var);
            local_operand(var,read.scope);
            bare_local(read, var, var->Var_0@, reg, 0);
        }
        literal_test(a, read, b, e, op, var, literal, swap, k, reg, scratch, jump, w);
    } else {
        branch::relation_word_fields(op,reg as u8,scratch as u8,jump);
        register_test(a, ready, read, b, e, op, var, literal, swap, k, reg, scratch, jump, w);
    }
}
}

verus! {
proof fn still_unplaced(source: Expr, key: Expr)
    requires unplaced(key), !(bare(source) is Binary || bare(source) is Chain) ==> key == bare(source),
    ensures unplaced(source),
{
    bare_twice(source);
}

proof fn bare_twice(e: Expr)
    ensures bare(bare(e)) == bare(e), !(bare(e) is Paren),
    decreases e,
{
    if let Expr::Paren(inner) = e { bare_twice(*inner); }
}

// Moving the pending result keeps everything before it.
proof fn moved_result(a: Gen, b: Gen, c: Gen, from:int, to:int)
    requires grows(a,b), sane(c), retargeted(b,c,a.code.len() as int,from,to),
    ensures grows(a,c),
{
    emitter::retarget_keeps_children(b,c,a.code.len() as int,from,to);
    closure_lowering::kept_closures(a,b,c);
    assert forall |i:int| 0<=i<a.code.len() implies #[trigger] c.code[i]==a.code[i] by {
        assert(c.code[i]==b.code[i]);
    }
}
}

use folding::folded_number;

verus! {
pub(crate) closed spec fn emitted(a: Gen, b: Gen, op: u32, x: int, y: int, z: int, k: bool) -> bool {
    pushed(a, b, b.code.last()) && word(b.code.last(), op, x, y, z, k)
}

// Literals are equal when these are. Floats compare by their bits.
pub(crate) enum Key { Nil, Bool(bool), Int(i64), Float(u64), Bytes(Seq<u8>) }

pub(crate) type Pool = spec_fn(Key) -> Option<usize>;

pub(crate) closed spec fn constant_key(k: Constant) -> Key {
    match k {
        Constant::Nil => Key::Nil,
        Constant::Bool(b) => Key::Bool(b),
        Constant::Int(i) => Key::Int(i),
        Constant::Float(n) => Key::Float(n.to_bits_spec()),
        Constant::Bytes(b) => Key::Bytes(b@),
    }
}

pub(crate) closed spec fn same_constant(k: Constant, v: Constant) -> bool { constant_key(k) == constant_key(v) }

pub(crate) closed spec fn fresh(pool: Seq<Constant>, k: Key) -> bool {
    forall |i: int| 0 <= i < pool.len() ==> constant_key(#[trigger] pool[i]) != k
}

// One index per literal.
pub(crate) closed spec fn distinct(pool: Seq<Constant>) -> bool {
    forall |i: int, j: int| 0 <= i < j < pool.len() ==>
        constant_key(#[trigger] pool[i]) != constant_key(#[trigger] pool[j])
}

pub(crate) closed spec fn indexes(m: Pool, pool: Seq<Constant>) -> bool {
    &&& forall |i: int| 0 <= i < pool.len() ==> m(constant_key(#[trigger] pool[i])) == Some(i as usize)
    &&& forall |k: Key| (#[trigger] m(k)).is_some() ==>
        m(k).unwrap() < pool.len() && constant_key(pool[m(k).unwrap() as int]) == k
}

// The first entry with this name.
pub(crate) closed spec fn captures(g: Gen, name: Seq<char>, id: int) -> bool {
    0 <= id < g.captured.len() && g.captured[id]@ == name
        && forall |j: int| 0 <= j < id ==> #[trigger] g.captured[j]@ != name
}

pub(crate) closed spec fn extended(a: Gen, b: Gen) -> bool { grows(a, b) && a.code == b.code }

pub(crate) closed spec fn patched(a: Gen, b: Gen, pc: int) -> bool {
    &&& 0 <= pc < a.code.len() && sane(b)
    &&& b == Gen { code: a.code.update(pc, b.code[pc]), ..a }
    &&& tag(b.code[pc]) == 56 && pc + 1 + delta(b.code[pc]) == a.code.len()
}

pub(crate) closed spec fn boolean_tail(a: Gen, b: Gen, dest: int) -> bool {
    let n = a.code.len() as int;
    &&& grows(a, b) && b.code.len() == n + 3
    &&& tag(b.code[n]) == 56 && delta(b.code[n]) == 1
    &&& tag(b.code[n + 1]) == 6 && a_of(b.code[n + 1]) == dest
    &&& tag(b.code[n + 2]) == 7 && a_of(b.code[n + 2]) == dest
}

pub(crate) closed spec fn index_load(a: Gen, b: Gen, dest: int, index: int) -> bool {
    let n = a.code.len() as int;
    &&& grows(a, b) && a.constants == b.constants && 0 <= dest < 255 && a_of(b.code[n]) == dest
    &&& if b.code.len() == n + 1 { tag(b.code[n]) == 3 && bx_of(b.code[n]) == index } else {
        b.code.len() == n + 2 && tag(b.code[n]) == 4 && tag(b.code[n + 1]) == 84
            && delta(b.code[n + 1]) + 16777215 == index
    }
}

impl View for Generator<'_> {
    type V = Gen;

    closed spec fn view(&self) -> Gen {
        Gen {
            code: self.proto.code@, constants: self.proto.constants@, captured: self.captured@, outer: self.outer@,
            children: self.proto.protos@,
            goto_sites:self.goto_sites@,
            index: match self.literals { Some(m) => Some(m@), None => None },
            hashed: hash_set_inv(&self.outer),
            scope: Scope {
                locals: self.locals@,
                vararg: match self.indexed_vararg { Some(name) => Some(name@), None => None },
                fixed: self.proto.num_params as int, flags: self.proto.flags,
            },
            top: self.top as int, stack: self.proto.max_stack as int, exits: self.exits@,
        }
    }
}

}

#[path = "published_lines.rs"]
mod published_lines;

#[path = "binary_lines.rs"]
mod binary_lines;
use binary_lines::{binary_span_erasure, without_binary_span};

#[path = "emitter.rs"]
mod emitter;
pub(crate) use emitter::*;

#[path = "../../src/kernels/expression.rs"]
mod kernels;
pub(crate) use kernels::*;

#[path = "statement.rs"]
mod statement;

#[path = "exit_rewrite.rs"]
mod exit_rewrite;

#[path = "folding.rs"]
mod folding;

#[path = "primitive_witnesses.rs"]
mod primitive_witnesses;

#[path = "source_arithmetic.rs"]
mod source_arithmetic;
#[path = "pool_consumers.rs"]
mod pool_consumers;
#[path = "comparison.rs"]
mod comparison;

#[path = "lowered_frame.rs"]
mod lowered_frame;

#[path = "frame_pipeline.rs"]
mod frame_pipeline;
