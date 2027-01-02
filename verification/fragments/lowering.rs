//! Straight-line lowering of resolved integer local assignments.
use super::*;

#[path = "../../src/kernels/lowering.rs"]
mod kernels;
pub(crate) use kernels::*;

verus! {
pub(super) open spec fn packed(op:u32, a:u8, b:u8, c:u8) -> u32 {
    op | ((a as u32) << 7) | ((b as u32) << 16) | ((c as u32) << 24)
}

pub(super) proof fn fields(op:u32, a:u8, b:u8, c:u8)
    requires op < 128,
    ensures
        tag(packed(op,a,b,c)) == op,
        a_of(packed(op,a,b,c)) == a,
        b_of(packed(op,a,b,c)) == b,
        c_of(packed(op,a,b,c)) == c,
        packed(op,a,b,c) & 32768u32 == 0,
{
    let w = packed(op,a,b,c);
    assert(w & 127u32 == op && (w >> 7) & 255u32 == a as u32
        && (w >> 16) & 255u32 == b as u32 && (w >> 24) & 255u32 == c as u32
        && w & 32768u32 == 0u32) by(bit_vector)
        requires op < 128u32,
            w == op | ((a as u32) << 7) | ((b as u32) << 16) | ((c as u32) << 24);
}

#[derive(Clone, Copy)]
pub(crate) struct Assignment { pub(crate) event:usize, pub(crate) dest:u8, pub(crate) lhs:u8, pub(crate) rhs:u8 }

spec fn typed(s:Assignment, regs:Seq<Value>) -> bool {
    6 <= s.event <= 17 && s.event != 10 && s.event != 11
    && s.dest < regs.len() && s.lhs < regs.len() && s.rhs < regs.len()
    && regs[s.lhs as int] is Int && regs[s.rhs as int] is Int
    && ((s.event == 9 || s.event == 12) ==> regs[s.rhs as int]->Int_0 != 0)
}

pub(super) open spec fn integer_value(event:usize,x:i64,y:i64) -> i64 {
    match event {
        6 => x.wrapping_add(y),
        7 => x.wrapping_sub(y),
        8 => x.wrapping_mul(y),
        9 => floor::result(x,y).1,
        12 => floor::result(x,y).0,
        13 => x & y,
        14 => x | y,
        15 => x ^ y,
        16 => shifted(x,y),
        _ => shifted(x,0i64.wrapping_sub(y)),
    }
}

spec fn assign(s:Assignment, regs:Seq<Value>) -> Seq<Value> {
    regs.update(s.dest as int,Value::Int(integer_value(s.event,regs[s.lhs as int]->Int_0,regs[s.rhs as int]->Int_0)))
}

spec fn placed(s:Assignment,code:Seq<u32>,pc:int) -> bool {
    0 <= pc && pc+1 < code.len()
    && code[pc] == packed((s.event+28) as u32,s.dest,s.lhs,s.rhs)
    && code[pc+1] == packed(46,s.lhs,s.rhs,s.event as u8)
}

proof fn single(s:Assignment, regs:Seq<Value>, constants:Seq<Value>, code:Seq<u32>, pc:int)
    requires typed(s,regs), placed(s,code,pc),
    ensures
        valid(code[pc],regs,constants,pc,code),
        update(code[pc],regs,constants,code,pc) == assign(s,regs),
        next_pc(code[pc],pc,regs,constants,code) == pc+2,
        tag(code[pc+1]) == 46, a_of(code[pc+1]) == s.lhs,
        b_of(code[pc+1]) == s.rhs, c_of(code[pc+1]) == s.event,
{
    fields((s.event+28) as u32,s.dest,s.lhs,s.rhs);
    fields(46,s.lhs,s.rhs,s.event as u8);
    assert(tag(code[pc]) == s.event + 28);
}

spec fn eval(program:Seq<Assignment>, regs:Seq<Value>) -> Option<Seq<Value>>
    decreases program.len()
{
    if program.len() == 0 { Some(regs) }
    else if typed(program[0],regs) {
        eval(program.drop_first(),assign(program[0],regs))
    } else { None }
}

spec fn layout(program:Seq<Assignment>, code:Seq<u32>, pc:int) -> bool {
    forall |j:int| 0 <= j < program.len() ==> placed(#[trigger] program[j],code,pc+2*j)
}

proof fn simulation(program:Seq<Assignment>,regs:Seq<Value>,constants:Seq<Value>,
                    code:Seq<u32>,pc:int)
    requires eval(program,regs).is_some(), layout(program,code,pc),
    ensures trace(code,constants,regs,pc,program.len()) ==
                Some((eval(program,regs).unwrap(),pc+2*program.len())),
    decreases program.len(),
{
    if program.len() != 0 {
        let s = program[0];
        single(s,regs,constants,code,pc);
        let tail = program.drop_first();
        assert forall |j:int| 0 <= j < tail.len() implies
            placed(#[trigger] tail[j],code,pc+2+2*j) by {
            assert(tail[j] == program[j+1]);
        }
        simulation(tail,assign(s,regs),constants,code,pc+2);
    }
}

proof fn events(program:Seq<Assignment>,regs:Seq<Value>,j:int)
    requires eval(program,regs).is_some(), 0 <= j < program.len(),
    ensures 6 <= program[j].event <= 17,
    decreases program.len(),
{
    if j > 0 {
        assert(program.drop_first()[j-1] == program[j]);
        events(program.drop_first(),assign(program[0],regs),j-1);
    }
}

// Compile the entire program first. The machine then fetches the emitted
// words from its own code vector. It has no access to the assignments.
fn compile_and_run(r:&mut Frame, program:&Vec<Assignment>) -> (out:Result<()>)
    requires
        old(r).pc == old(r).code.len(),
        old(r).code.len()+2*program.len() <= usize::MAX,
        eval(program@,old(r).regs@).is_some(),
    ensures
        out.is_ok(), final(r).constants@ == old(r).constants@,
        final(r).code@.take(old(r).pc as int) == old(r).code@,
        final(r).pc == final(r).code.len() == old(r).pc+2*program.len(),
        layout(program@,final(r).code@,old(r).pc as int),
        final(r).regs@ == eval(program@,old(r).regs@).unwrap(),
{
    let mut i = 0;
    let ghost base = r.pc as int;
    while i < program.len()
        invariant
            i <= program.len(),
            r.pc == base == old(r).code.len(),
            r.code.len() == base+2*i, base+2*program.len() <= usize::MAX,
            r.regs@ == old(r).regs@, r.constants@ == old(r).constants@,
            eval(program@,r.regs@).is_some(),
            r.code@.take(base) == old(r).code@,
            forall |j:int| 0 <= j < i ==> placed(#[trigger] program@[j],r.code@,base+2*j),
        decreases program.len()-i,
    {
        let s = program[i];
        proof { events(program@,r.regs@,i as int); }
        let ghost prev = r.code@;
        if !emit_register(&mut r.code,s.event,s.dest,s.lhs,s.rhs) {
            return Err(());
        }
        assert(r.code@.take(base) =~= prev.take(base));
        assert forall |j:int| 0 <= j <= i implies
            placed(#[trigger] program@[j],r.code@,base+2*j) by {
            if j < i { assert(placed(program@[j],prev,base+2*j)); }
        }
        i += 1;
    }
    proof { simulation(program@,r.regs@,r.constants@,r.code@,base); }
    execute(r,i)
}
pub(crate) open spec fn lookup(bindings:Seq<(String,usize)>,name:Seq<char>, n:nat) -> Option<usize>
    decreases n,
{
    if n == 0 || n > bindings.len() { None }
    else if bindings[n-1].0@ == name { Some(bindings[n-1].1) }
    else { lookup(bindings, name, (n-1) as nat) }
}

// Resolve an identifier to the newest matching active declaration, even
// when an older declaration of the same name stores a different register.
pub(super) proof fn newest(env:Seq<(String,usize)>,name:Seq<char>,n:nat)
    requires n <= env.len(),
    ensures
        lookup(env,name,n).is_none() == (forall |j:int| 0 <= j < n ==> env[j].0@ != name),
        lookup(env,name,n).is_some() ==> (exists |i:int| 0 <= i < n
            && env[i].0@ == name && Some(env[i].1) == lookup(env,name,n)
            && (forall |j:int| i < j < n ==> env[j].0@ != name)),
    decreases n,
{
    if n > 0 {
        if env[n-1].0@ == name {
            assert(Some(env[n-1].1) == lookup(env,name,n));
        } else {
            newest(env,name,(n-1) as nat);
            if lookup(env,name,n).is_some() {
                let i = choose |i:int| 0 <= i < n-1
                    && env[i].0@ == name && Some(env[i].1) == lookup(env,name,(n-1) as nat)
                    && (forall |j:int| i < j < n-1 ==> env[j].0@ != name);
                assert(forall |j:int| i < j < n ==> env[j].0@ != name);
            }
        }
    }
}

spec fn present(env:Seq<(String,usize)>,name:Seq<char>) -> bool {
    let slot = lookup(env,name,env.len());
    slot.is_some() && slot.unwrap() <= 254
}

pub(crate) open spec fn resolved(env:Seq<(String,usize)>,dest:Seq<char>,a:Seq<char>,b:Seq<char>,event:usize)
    -> Assignment
{
    Assignment {
        event,
        dest:lookup(env,dest,env.len()).unwrap() as u8,
        lhs:lookup(env,a,env.len()).unwrap() as u8,
        rhs:lookup(env,b,env.len()).unwrap() as u8,
    }
}

fn named(r:&mut Frame, env:&[(String,usize)], dest:&str, a:&str, b:&str, event:usize)
    -> (out:Result<()>)
    requires
        old(r).pc == old(r).code.len(), old(r).code.len()+2 <= usize::MAX,
        present(env@,dest@), present(env@,a@), present(env@,b@),
        typed(resolved(env@,dest@,a@,b@,event),old(r).regs@),
    ensures
        out.is_ok(), final(r).pc == old(r).pc+2,
        final(r).regs@ == assign(resolved(env@,dest@,a@,b@,event),old(r).regs@),
{
    let d = local_slot(env,dest).unwrap() as u8;
    let x = local_slot(env,a).unwrap() as u8;
    let y = local_slot(env,b).unwrap() as u8;
    let stmt = Assignment {event, dest:d,lhs:x,rhs:y};
    let mut p = Vec::new();
    p.push(stmt);
    proof {
        reveal_with_fuel(eval,2);
        assert(p@[0] == resolved(env@,dest@,a@,b@,event));
    }
    compile_and_run(r,&p)
}

pub(super) open spec fn encodable(event:usize,flip:bool,v:i64) -> bool {
    -127 <= v <= 128 && match event {
        6 => true,
        7 => !flip && v != 128,
        16 => flip || v != 128,
        17 => !flip,
        _ => false,
    }
}

pub(super) closed spec fn correct(i:Immediate,event:usize,flip:bool,v:i64) -> bool {
    i.event == event && i.flip == flip && i.original == v+127
    && i.op == (if event <= 7 { 21u32 } else if flip { 32 } else { 33 })
    && i.fast == (if event == 7 || (event == 16 && !flip) { 127-v } else { v+127 })
}

pub(super) proof fn immediate_primary(i:Immediate,event:usize,flip:bool,v:i64)
    requires correct(i,event,flip,v),
    ensures i.op==21 || i.op==32 || i.op==33,
{}

pub(super) closed spec fn fallback(i:Immediate,reg:u8) -> u32 {
    packed(47,reg,i.original,i.event) | ((i.flip as u32) << 15)
}

pub(super) closed spec fn emitted(code:Seq<u32>,i:Immediate,dest:u8,reg:u8) -> Seq<u32> {
    code.push(packed(i.op,dest,reg,i.fast)).push(fallback(i,reg))
}

proof fn fallback_fields(reg:u8,value:u8,event:u8,flip:bool)
    ensures ({
        let w = packed(47,reg,value,event) | ((flip as u32) << 15);
        tag(w) == 47 && a_of(w) == reg && b_of(w) == value && c_of(w) == event
          && (w & 32768u32 != 0) == flip
    }),
{
    let w = packed(47,reg,value,event) | ((flip as u32) << 15);
    assert(w & 127u32 == 47u32 && (w >> 7) & 255u32 == reg as u32
        && (w >> 16) & 255u32 == value as u32 && (w >> 24) & 255u32 == event as u32
        && (w & 32768u32 != 0u32) == flip) by(bit_vector)
        requires w == 47u32 | ((reg as u32) << 7) | ((value as u32) << 16)
            | ((event as u32) << 24) | ((flip as u32) << 15);
}

proof fn negate(x:i64,v:i64)
    requires -127 <= v <= 127,
    ensures x.wrapping_add((-v) as i64) == x.wrapping_sub(v),
        0i64.wrapping_sub((-v) as i64) == v,
{
    assert(x.wrapping_add((-v) as i64) == x.wrapping_sub(v)) by(bit_vector);
    assert(0i64.wrapping_sub((-v) as i64) == v) by(bit_vector);
}

pub(super) open spec fn literal(event:usize,flip:bool,x:i64,v:i64) -> Value {
    Value::Int(match event {
        6 => x.wrapping_add(v),
        7 => x.wrapping_sub(v),
        16 => if flip { shifted(v,x) } else { shifted(x,v) },
        _ => shifted(x,0i64.wrapping_sub(v)),
    })
}

pub(super) fn compile_literal(r:&mut Frame,event:usize,flip:bool,v:i64,dest:u8,reg:u8) -> (out:Result<()>)
    requires
        old(r).pc == old(r).code.len(), old(r).pc+2 <= usize::MAX,
        dest < old(r).regs.len(), reg < old(r).regs.len(), old(r).regs@[reg as int] is Int,
        encodable(event,flip,v),
    ensures
        out.is_ok(), final(r).pc == old(r).pc+2, final(r).pc == final(r).code.len(),
        final(r).constants@ == old(r).constants@,
        final(r).regs@ == old(r).regs@.update(dest as int,
            literal(event,flip,old(r).regs@[reg as int]->Int_0,v)),
        final(r).code@.take(old(r).pc as int) =~= old(r).code@,
        ({
            let w = final(r).code@[old(r).pc as int];
            &&& tag(w) == if event <= 7 { 21u32 } else if flip { 32u32 } else { 33u32 }
            &&& a_of(w) == dest && b_of(w) == reg
            &&& c_of(w) == if event == 7 || (event == 16 && !flip) { 127-v } else { v+127 }
        }),
        ({
            let m = final(r).code@[old(r).pc+1];
            tag(m) == 47 && a_of(m) == reg && b_of(m)-127 == v && c_of(m) == event
            && (m & 32768u32 != 0) == flip
        }),
{
    let i = immediate(event,flip,v).unwrap();
    emit_immediate(&mut r.code,i,dest,reg);
    proof {
        fields(i.op,dest,reg,i.fast);
        fallback_fields(reg,i.original,i.event,i.flip);
        if event == 7 || (event == 16 && !flip) {
            negate(r.regs@[reg as int]->Int_0,v);
        }
        let w = r.code@[r.pc as int];
        assert(arithmetic_value(w,r.regs@,r.constants@)
            == literal(event,flip,r.regs@[reg as int]->Int_0,v));
    }
    step(r)
}
}

// Expose the opcode and destination of the primary and the decoded
// helper fields to the fallback proof.
verus! {
pub(super) proof fn immediate_fields(i:Immediate,event:usize,flip:bool,v:i64,dest:u8,reg:u8)
    requires correct(i,event,flip,v),
    ensures ({
        let words = emitted(Seq::empty(),i,dest,reg);
        let w = words[1];
        words.len() == 2 && a_of(words[0]) == dest && b_of(words[0]) == reg
            && c_of(words[0])-127 == (if event==7 || (event==16 && !flip) { -(v as int) } else { v as int })
            && tag(words[0]) == (if event <= 7 { 21u32 } else if flip { 32u32 } else { 33u32 })
            && tag(w) == 47 && a_of(w) == reg && b_of(w)-127 == v
            && c_of(w) == event && (w & (1u32 << 15) != 0) == flip
    }),
{
    fields(i.op,dest,reg,i.fast);
    fallback_fields(reg,i.original,i.event,i.flip);
    assert(1u32 << 15 == 32768u32) by(bit_vector);
}
}

verus! {
pub(super) open spec fn allowed(event:usize,flip:bool,integer:bool) -> bool {
    6 <= event <= 15 && (event <= 12 || integer)
        && (!flip || event == 6 || event == 8 || 13 <= event)
}

pub(super) closed spec fn binary(event:usize,x:Value,y:Value) -> Value {
    assign(Assignment{event,dest:0,lhs:0,rhs:1},seq![x,y])[0]
}

pub(super) proof fn binary_integer(event:usize,x:i64,y:i64)
    ensures binary(event,Value::Int(x),Value::Int(y))==Value::Int(integer_value(event,x,y)),
{
}

pub(super) proof fn immediate_registers(code:Seq<u32>,i:Immediate,dest:u8,reg:u8)
    requires i.op==21 || i.op==32 || i.op==33,
    ensures ({ let w=emitted(code,i,dest,reg)[code.len() as int];
        tag(w)==i.op && a_of(w)==dest && b_of(w)==reg }),
        ({ let h=emitted(code,i,dest,reg)[code.len() as int+1]; tag(h)==47 && a_of(h)==reg }),
{
    fields(i.op,dest,reg,i.fast);
    fallback_fields(reg,i.original,i.event,i.flip);
}

pub(super) proof fn emitted_words(code:Seq<u32>,i:Immediate,dest:u8,reg:u8)
    ensures emitted(code,i,dest,reg).len() == code.len()+2,
        forall |j:int| 0 <= j < code.len() ==> #[trigger] emitted(code,i,dest,reg)[j] == code[j],
        emitted(code,i,dest,reg)[code.len() as int] == emitted(Seq::empty(),i,dest,reg)[0],
        emitted(code,i,dest,reg)[code.len() as int + 1] == emitted(Seq::empty(),i,dest,reg)[1],
        i.op<=127 ==> tag(emitted(code,i,dest,reg)[code.len() as int])==i.op
            && a_of(emitted(code,i,dest,reg)[code.len() as int])==dest,
        tag(emitted(code,i,dest,reg)[code.len() as int+1])==47,
{
    if i.op<=127 { fields(i.op,dest,reg,i.fast); }
    fallback_fields(reg,i.original,i.event,i.flip);
}

// One dispatch of an emitted arithmetic pair, for any surrounding code.
pub(super) open spec fn computes(event:usize,regs:Seq<Value>,constants:Seq<Value>,code:Seq<u32>,pc:int,
                                 dest:u8,x:Value,y:Value) -> bool {
    &&& valid(code[pc],regs,constants,pc,code)
    &&& update(code[pc],regs,constants,code,pc) == regs.update(dest as int,binary(event,x,y))
    &&& next_pc(code[pc],pc,regs,constants,code) == pc+2
    &&& 21 <= tag(code[pc]) <= 45 && !(tag(code[pc]) == 26 || tag(code[pc]) == 27)
    &&& tag(code[pc]) != 38 && tag(code[pc]) != 39
}

pub(super) open spec fn integral(event:usize,x:Value,y:Value) -> bool {
    6 <= event <= 17 && event != 10 && event != 11 && x is Int && y is Int
        && ((event == 9 || event == 12) ==> y->Int_0 != 0)
}

pub(super) proof fn register_math(event:usize,dest:u8,lhs:u8,rhs:u8,regs:Seq<Value>,constants:Seq<Value>,
                                  code:Seq<u32>,pc:int)
    requires
        0 <= pc, pc+1 < code.len(), dest < regs.len(), lhs < regs.len(), rhs < regs.len(),
        integral(event,regs[lhs as int],regs[rhs as int]),
        code[pc] == packed((event+28) as u32,dest,lhs,rhs), code[pc+1] == packed(46,lhs,rhs,event as u8),
    ensures computes(event,regs,constants,code,pc,dest,regs[lhs as int],regs[rhs as int]),
{
    let s = Assignment{event,dest,lhs,rhs};
    single(s,regs,constants,code,pc);
    fields((event+28) as u32,dest,lhs,rhs);
}

pub(super) proof fn immediate_math(i:Immediate,event:usize,flip:bool,v:i64,dest:u8,reg:u8,prior:Seq<u32>,
                                   regs:Seq<Value>,constants:Seq<Value>,code:Seq<u32>,pc:int)
    requires
        0 <= pc, pc+1 < code.len(), dest < regs.len(), reg < regs.len(), regs[reg as int] is Int,
        encodable(event,flip,v), correct(i,event,flip,v), pc == prior.len(),
        code[pc] == emitted(prior,i,dest,reg)[pc], code[pc+1] == emitted(prior,i,dest,reg)[pc+1],
    ensures computes(event,regs,constants,code,pc,dest,
        if flip { Value::Int(v) } else { regs[reg as int] }, if flip { regs[reg as int] } else { Value::Int(v) }),
{
    fields(i.op,dest,reg,i.fast);
    fallback_fields(reg,i.original,i.event,i.flip);
    let x = regs[reg as int]->Int_0;
    if event == 7 || (event == 16 && !flip) { negate(x,v); }
    if event == 6 { commute(6,x,v); }
    assert(arithmetic_value(code[pc],regs,constants) == literal(event,flip,x,v));
}

pub(super) proof fn indexed_math(event:usize,flip:bool,dest:u8,reg:u8,index:u8,word:u32,helper:u32,
                                 regs:Seq<Value>,constants:Seq<Value>,code:Seq<u32>,pc:int)
    requires
        0 <= pc, pc+1 < code.len(), dest < regs.len(), reg < regs.len(), index < constants.len(),
        allowed(event,flip,true), code[pc] == word, code[pc+1] == helper,
        tag(word) == event+16, a_of(word) == dest, b_of(word) == reg, c_of(word) == index, tag(helper) == 48,
        integral(event,if flip { constants[index as int] } else { regs[reg as int] },
            if flip { regs[reg as int] } else { constants[index as int] }),
    ensures computes(event,regs,constants,code,pc,dest,
        if flip { constants[index as int] } else { regs[reg as int] },
        if flip { regs[reg as int] } else { constants[index as int] }),
{
    let x = regs[reg as int];
    let y = constants[index as int];
    if flip { commute(event,x->Int_0,y->Int_0); }
    assert(arithmetic_value(word,regs,constants) == binary(event,x,y));
}

pub(super) proof fn commute(event:usize,x:i64,y:i64)
    requires allowed(event,true,true),
    ensures binary(event,Value::Int(x),Value::Int(y)) == binary(event,Value::Int(y),Value::Int(x)),
{
    assert(x.wrapping_add(y) == y.wrapping_add(x)) by(bit_vector);
    assert(x.wrapping_mul(y) == y.wrapping_mul(x)) by(bit_vector);
    assert((x & y) == (y & x) && (x | y) == (y | x) && (x ^ y) == (y ^ x)) by(bit_vector);
}

fn compile_indexed(r:&mut Frame,event:usize,flip:bool,dest:u8,reg:u8,index:u8) -> (out:Result<()>)
    requires
        old(r).pc == old(r).code.len(), old(r).pc+2 <= usize::MAX,
        dest < old(r).regs.len(), reg < old(r).regs.len(), old(r).regs@[reg as int] is Int,
        index < old(r).constants.len(), old(r).constants@[index as int] is Int,
        allowed(event,flip,true), event != 10, event != 11,
        event == 9 || event == 12 ==> old(r).constants@[index as int]->Int_0 != 0,
    ensures
        out.is_ok(), final(r).pc == old(r).pc+2,
        final(r).constants@ == old(r).constants@,
        ({
            let x = old(r).regs@[reg as int];
            let y = old(r).constants@[index as int];
            let value = if flip { binary(event,y,x) } else { binary(event,x,y) };
            final(r).regs@ == old(r).regs@.update(dest as int,value)
        }),
{
    let e = indexed_event(event,flip,true).unwrap();
    let (word,helper) = indexed_pair(e,flip,dest,reg,index);
    r.code.push(word);
    r.code.push(helper);
    proof {
        let x = r.regs@[reg as int];
        let y = r.constants@[index as int];
        if flip { commute(event,x->Int_0,y->Int_0); }
        assert(arithmetic_value(word,r.regs@,r.constants@) == binary(event,x,y));
    }
    step(r)
}
}

#[path = "fixed.rs"]
pub(crate) mod fixed;
