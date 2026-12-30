//! Straight-line lowering of resolved integer local assignments.
use super::*;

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

    pub(super) fn emit_register(code: &mut Vec<u32>, event: usize, dest: u8, lhs: u8, rhs: u8) -> (ok: bool)
        requires old(code).len() <= usize::MAX - 2,
        ensures
            ok == (6 <= event <= 17),
            !ok ==> final(code)@ == old(code)@,
            ok ==> final(code)@ == old(code)@.push(packed((event+28) as u32,dest,lhs,rhs))
                                            .push(packed(46,lhs,rhs,event as u8)),
    {
        // START RUST
        let op = match event {
            6..=17 => 28 + event as u32,
            _ => return false,
        };
        code.push(op | ((dest as u32) << 7) | ((lhs as u32) << 16) | ((rhs as u32) << 24));
        code.push(46 | ((lhs as u32) << 7) | ((rhs as u32) << 16) | ((event as u32) << 24));
        true
        // END RUST
    }

#[derive(Clone, Copy)]
struct Assignment { event:usize, dest:u8, lhs:u8, rhs:u8 }

spec fn typed(s:Assignment, regs:Seq<Value>) -> bool {
    6 <= s.event <= 17 && s.event != 10 && s.event != 11
    && s.dest < regs.len() && s.lhs < regs.len() && s.rhs < regs.len()
    && regs[s.lhs as int] is Int && regs[s.rhs as int] is Int
    && ((s.event == 9 || s.event == 12) ==> regs[s.rhs as int]->Int_0 != 0)
}

spec fn assign(s:Assignment, regs:Seq<Value>) -> Seq<Value> {
    let x = regs[s.lhs as int]->Int_0;
    let y = regs[s.rhs as int]->Int_0;
    regs.update(s.dest as int, Value::Int(match s.event {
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
    }))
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
pub(super) open spec fn lookup(bindings:Seq<(String,usize)>,name:Seq<char>, n:nat) -> Option<usize>
    decreases n,
{
    if n == 0 || n > bindings.len() { None }
    else if bindings[n-1].0@ == name { Some(bindings[n-1].1) }
    else { lookup(bindings, name, (n-1) as nat) }
}

    // Lexical bindings have strictly increasing register numbers, with
    // gaps for hidden loop controls. Each descending debug slot removes
    // exactly its own binding and leaves all lower ones available.
    pub(super) fn ending_binding(locals: &[(String, usize)], n: usize, reg: usize) -> (next: usize)
        requires
            n <= locals.len(),
            n > 0 ==> locals@[n - 1].1 <= reg,
            forall |i:int| 0 <= i < n - 1 ==> #[trigger] locals@[i].1 < locals@[n - 1].1,
        ensures
            next <= n,
            next < n ==> next + 1 == n && locals@[next as int].1 == reg,
            forall |i:int| 0 <= i < next ==> #[trigger] locals@[i].1 < reg,
            forall |i:int| 0 <= i < n ==> (#[trigger] locals@[i].1 == reg <==> i == next),
    {
        // START RUST
        if n > 0 && locals[n - 1].1 == reg {
            n - 1
        } else {
            n
        }
        // END RUST
    }

    pub(super) fn local_slot(locals: &[(String, usize)], name: &str) -> (slot: Option<usize>)
        ensures slot == lookup(locals@, name@, locals@.len()),
    {
        // START RUST
        let mut n = locals.len();
        while n != 0
            invariant
                n <= locals.len(),
                lookup(locals@, name@, n as nat) == lookup(locals@, name@, locals@.len()),
            decreases n,
        {
            n -= 1;
            if locals[n].0.as_str() == name {
                return Some(locals[n].1);
            }
        }
        None
        // END RUST
    }
// Resolve an identifier to the newest matching active declaration, even
// when an older declaration of the same name stores a different register.
proof fn newest(env:Seq<(String,usize)>,name:Seq<char>,n:nat)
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

spec fn resolved(env:Seq<(String,usize)>,dest:Seq<char>,a:Seq<char>,b:Seq<char>,event:usize)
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
    fn immediate_pair(value: i64, negate: bool) -> (out: Option<(usize, usize)>)
        ensures
            out.is_some() == (-127 <= value <= 128 && (!negate || value <= 127)),
            out.is_some() ==> out.unwrap().1 == value+127
                 && out.unwrap().0 == if negate { 127-value } else { value+127 },
    {
        // START RUST
        let original = u8::try_from(value.checked_add(127)?).ok()?;
        let fast = if negate {
            254u8.checked_sub(original)?
        } else {
            original
        };
        Some((fast.into(), original.into()))
        // END RUST
    }

#[derive(Clone, Copy)]
pub(super) struct Immediate {
    op: u32,
    fast: u8,
    original: u8,
    event: u8,
    flip: bool,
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

    pub(super) fn immediate(event: usize, flip: bool, value: i64) -> (out: Option<Immediate>)
        ensures out.is_some() == encodable(event,flip,value),
            out.is_some() ==> correct(out.unwrap(),event,flip,value),
    {
        // START RUST
        let (op, negate) = match (event, flip) {
            (6, _) => (21, false),
            (7, false) => (21, true),
            (16, true) => (32, false),
            (16, false) => (33, true),
            (17, false) => (33, false),
            _ => return None,
        };
        let (fast, original) = immediate_pair(value, negate)?;
        Some(Immediate {
            op,
            fast: fast as u8,
            original: original as u8,
            event: event as u8,
            flip,
        })
        // END RUST
    }

pub(super) closed spec fn fallback(i:Immediate,reg:u8) -> u32 {
    packed(47,reg,i.original,i.event) | ((i.flip as u32) << 15)
}

pub(super) closed spec fn emitted(code:Seq<u32>,i:Immediate,dest:u8,reg:u8) -> Seq<u32> {
    code.push(packed(i.op,dest,reg,i.fast)).push(fallback(i,reg))
}

    pub(super) fn emit_immediate(code: &mut Vec<u32>, i: Immediate, dest: u8, reg: u8) -> (out: ())
        requires old(code).len() <= usize::MAX-2,
        ensures final(code)@ == emitted(old(code)@,i,dest,reg),
    {
        // START RUST
        code.push(i.op | ((dest as u32) << 7) | ((reg as u32) << 16) | ((i.fast as u32) << 24));
        let helper = 47 | ((reg as u32) << 7) | ((i.original as u32) << 16) | ((i.event as u32) << 24);
        code.push(helper | ((i.flip as u32) << 15));
        // END RUST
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
// Project a serialized closure's synthetic parent. It has one upvalue
// (_ENV), and each non-environment name occupies its ordinal register.
spec fn projected(names:Seq<&str>, bindings:Seq<(String,usize)>) -> bool {
    &&& names.len()==bindings.len()
    &&& forall |i:int| 0<=i<names.len() ==> #[trigger] bindings[i].0@ == names[i]@
        && bindings[i].1==i && names[i]@!="_ENV"@
}

    fn capture_position(names: &[&str], name: &str) -> (slot: Option<(bool, usize)>)
        ensures
            name@=="_ENV"@ ==> slot==Some((false,0usize)),
            name@!="_ENV"@ ==> forall |env:Seq<(String,usize)>| #[trigger] projected(names@,env)
                ==> slot==match lookup(env,name@,names@.len()) {
                    Some(reg)=>Some((true,reg)), None=>None,
                },
    {
        // START RUST
        if name == "_ENV" {
            return Some((false, 0));
        }
        let mut n = names.len();
        while n != 0
            invariant
                n <= names.len(),
                name@!="_ENV"@,
                forall |env:Seq<(String,usize)>| #[trigger] projected(names@,env)
                    ==> lookup(env,name@,n as nat)==lookup(env,name@,names@.len()),
            decreases n,
        {
            n -= 1;
            if names[n] == name {
                return Some((true, n));
            }
        }
        None
        // END RUST
    }
}

// Expose only the decoded helper fields to the fallback proof. The
// Immediate representation stays private to the lowering module.
verus! {
pub(super) proof fn immediate_fields(i:Immediate,event:usize,flip:bool,v:i64,dest:u8,reg:u8)
    requires correct(i,event,flip,v),
    ensures ({
        let words = emitted(Seq::empty(),i,dest,reg);
        let w = words[1];
        words.len() == 2 && tag(w) == 47 && a_of(w) == reg && b_of(w)-127 == v
            && c_of(w) == event && (w & (1u32 << 15) != 0) == flip
    }),
{
    fallback_fields(reg,i.original,i.event,i.flip);
    assert(1u32 << 15 == 32768u32) by(bit_vector);
}
}

verus! {
pub(super) open spec fn allowed(event:usize,flip:bool,integer:bool) -> bool {
    6 <= event <= 15 && (event <= 12 || integer)
        && (!flip || event == 6 || event == 8 || 13 <= event)
}

    pub(super) fn indexed_event(event: usize, flip: bool, integer: bool) -> (out: Option<u8>)
        ensures
            out.is_some() == allowed(event,flip,integer),
            out.is_some() ==> out.unwrap() == event,
    {
        // START RUST
        match (event, flip, integer) {
            (6, _, _) | (8, _, _) | (7, false, _) | (9..=12, false, _) | (13..=15, _, true) => {
                Some(event as u8)
            }
            _ => None,
        }
        // END RUST
    }

    pub(super) fn indexed_pair(event: u8, flip: bool, dest: u8, reg: u8, index: u8) -> (pair: (u32, u32))
        requires 6 <= event <= 15,
        ensures
            tag(pair.0) == event+16, a_of(pair.0) == dest, b_of(pair.0) == reg,
            c_of(pair.0) == index, pair.0 & 32768u32 == 0,
            tag(pair.1) == 48, a_of(pair.1) == reg, b_of(pair.1) == index,
            c_of(pair.1) == event, (pair.1 & (1u32 << 15) != 0) == flip,
    {
        proof {
            fields((event+16) as u32,dest,reg,index);
            let w = packed(48,reg,index,event) | ((flip as u32) << 15);
            assert(w & 127u32 == 48u32 && (w >> 7) & 255u32 == reg as u32
                && (w >> 16) & 255u32 == index as u32 && (w >> 24) & 255u32 == event as u32
                && (w & (1u32 << 15) != 0u32) == flip) by(bit_vector)
                requires w == 48u32 | ((reg as u32) << 7) | ((index as u32) << 16)
                    | ((event as u32) << 24) | ((flip as u32) << 15);
        }
        // START RUST
        let op = 16 + event as u32;
        let word = op | ((dest as u32) << 7) | ((reg as u32) << 16) | ((index as u32) << 24);
        let helper = 48 | ((reg as u32) << 7) | ((index as u32) << 16) | ((event as u32) << 24);
        (word, helper | ((flip as u32) << 15))
        // END RUST
    }

spec fn binary(event:usize,x:Value,y:Value) -> Value {
    assign(Assignment{event,dest:0,lhs:0,rhs:1},seq![x,y])[0]
}

proof fn commute(event:usize,x:i64,y:i64)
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
mod fixed;
