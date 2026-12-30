//! Straight-line lowering of resolved integer local assignments.
use super::*;

verus! {
pub(super) open spec fn packed(op:u32, a:u8, b:u8, c:u8) -> u32 {
    op | ((a as u32) << 7) | ((b as u32) << 16) | ((c as u32) << 24)
}

proof fn fields(op:u32, a:u8, b:u8, c:u8)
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
}
