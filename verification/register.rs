//! Forward simulation for a fragment of the Lua 5.5 register machine.
//! The representation gives each register its own cell. Opaque values
//! preserve identity across moves and constant loads.
use vstd::prelude::*;

verus! {
type Result<T> = core::result::Result<T, ()>;

#[derive(Clone,Copy,PartialEq,Eq,Structural)]
enum Value { Nil, Bool(bool), Int(i64), Opaque(u64) }

#[derive(Clone,Copy,PartialEq,Eq,Structural)]
enum Opcode { Move, Loadi, Loadk, Loadkx, Loadfalse, Lfalseskip, Loadtrue, Jmp, Test, Testset, Tforloop, Errnnil,
              Addi, Addk, Subk, Mulk, Add, Sub, Mul,
              Bandk, Bork, Bxork, Shli, Shri, Band, Bor, Bxor, Shl, Shr,
              Eq, Lt, Le, Eqk, Eqi, Lti, Lei, Gti, Gei }

#[derive(Clone,Copy)]
struct Instruction(u32);

spec fn a_of(w:u32) -> int { ((w >> 7) & 255u32) as int }
spec fn b_of(w:u32) -> int { ((w >> 16) & 255u32) as int }
spec fn c_of(w:u32) -> int { ((w >> 24) & 255u32) as int }
spec fn bx_of(w:u32) -> int { ((w >> 15) & 131071u32) as int }
spec fn delta(w:u32) -> int { (((w >> 7) & 33554431u32) as int) - 16777215 }
spec fn tag(w:u32) -> u32 { w & 127u32 }

impl Instruction {
    fn k(self) -> (flag:bool)
        ensures flag == (self.0 & (1u32 << 15) != 0),
    {
        self.0 & (1 << 15) != 0
    }

    fn a(self) -> (n:usize)
        ensures n == a_of(self.0),
    {
        ((self.0 >> 7) & 255) as usize
    }

    fn b(self) -> (n:usize)
        ensures n == b_of(self.0),
    {
        ((self.0 >> 16) & 255) as usize
    }

    fn c(self) -> (n:usize)
        ensures n == ((self.0 >> 24) & 255u32) as int,
    {
        ((self.0 >> 24) & 255) as usize
    }

    fn bx(self) -> (n:usize)
        ensures n == bx_of(self.0),
    {
        ((self.0 >> 15) & 131071) as usize
    }

    fn sb(self) -> (n:i64)
        ensures n == b_of(self.0) - 127,
    {
        self.b() as i64 - 127
    }

    fn sc(self) -> (n:i64)
        ensures n == c_of(self.0) - 127,
    {
        self.c() as i64 - 127
    }

    fn sbx(self) -> (n:i64)
        ensures n == bx_of(self.0) - 65535,
    {
        self.bx() as i64 - 65535
    }

    fn ax(self) -> (n:usize)
        ensures n == delta(self.0) + 16777215,
    {
        ((self.0 >> 7) & 33554431) as usize
    }

    fn sj(self) -> (n:i64)
        ensures n == delta(self.0),
    {
        self.ax() as i64 - 16777215
    }

    fn opcode(self) -> (op:Result<Opcode>)
        ensures op == match tag(self.0) {
            0 => Ok(Opcode::Move),
            1 => Ok(Opcode::Loadi),
            3 => Ok(Opcode::Loadk),
            4 => Ok(Opcode::Loadkx),
            5 => Ok(Opcode::Loadfalse),
            6 => Ok(Opcode::Lfalseskip),
            7 => Ok(Opcode::Loadtrue),
            21 => Ok(Opcode::Addi),
            22 => Ok(Opcode::Addk),
            23 => Ok(Opcode::Subk),
            24 => Ok(Opcode::Mulk),
            34 => Ok(Opcode::Add),
            35 => Ok(Opcode::Sub),
            36 => Ok(Opcode::Mul),
            29 => Ok(Opcode::Bandk),
            30 => Ok(Opcode::Bork),
            31 => Ok(Opcode::Bxork),
            32 => Ok(Opcode::Shli),
            33 => Ok(Opcode::Shri),
            41 => Ok(Opcode::Band),
            42 => Ok(Opcode::Bor),
            43 => Ok(Opcode::Bxor),
            44 => Ok(Opcode::Shl),
            45 => Ok(Opcode::Shr),
            57 => Ok(Opcode::Eq),
            58 => Ok(Opcode::Lt),
            59 => Ok(Opcode::Le),
            60 => Ok(Opcode::Eqk),
            61 => Ok(Opcode::Eqi),
            62 => Ok(Opcode::Lti),
            63 => Ok(Opcode::Lei),
            64 => Ok(Opcode::Gti),
            65 => Ok(Opcode::Gei),
            56 => Ok(Opcode::Jmp),
            66 => Ok(Opcode::Test),
            67 => Ok(Opcode::Testset),
            77 => Ok(Opcode::Tforloop),
            82 => Ok(Opcode::Errnnil),
            _ => Err(()),
        },
    {
        match self.0 & 127 {
            0 => Ok(Opcode::Move),
            1 => Ok(Opcode::Loadi),
            3 => Ok(Opcode::Loadk),
            4 => Ok(Opcode::Loadkx),
            5 => Ok(Opcode::Loadfalse),
            6 => Ok(Opcode::Lfalseskip),
            7 => Ok(Opcode::Loadtrue),
            21 => Ok(Opcode::Addi),
            22 => Ok(Opcode::Addk),
            23 => Ok(Opcode::Subk),
            24 => Ok(Opcode::Mulk),
            34 => Ok(Opcode::Add),
            35 => Ok(Opcode::Sub),
            36 => Ok(Opcode::Mul),
            29 => Ok(Opcode::Bandk),
            30 => Ok(Opcode::Bork),
            31 => Ok(Opcode::Bxork),
            32 => Ok(Opcode::Shli),
            33 => Ok(Opcode::Shri),
            41 => Ok(Opcode::Band),
            42 => Ok(Opcode::Bor),
            43 => Ok(Opcode::Bxor),
            44 => Ok(Opcode::Shl),
            45 => Ok(Opcode::Shr),
            57 => Ok(Opcode::Eq),
            58 => Ok(Opcode::Lt),
            59 => Ok(Opcode::Le),
            60 => Ok(Opcode::Eqk),
            61 => Ok(Opcode::Eqi),
            62 => Ok(Opcode::Lti),
            63 => Ok(Opcode::Lei),
            64 => Ok(Opcode::Gti),
            65 => Ok(Opcode::Gei),
            56 => Ok(Opcode::Jmp),
            66 => Ok(Opcode::Test),
            67 => Ok(Opcode::Testset),
            77 => Ok(Opcode::Tforloop),
            82 => Ok(Opcode::Errnnil),
            _ => Err(()),
        }
    }
}

    pub(crate) fn branch_target(next: usize, offset: i64, code_len: usize) -> (out: Option<usize>)
        ensures match out {
            Some(pc) => pc == next + offset && pc < code_len,
            None => next + offset < 0 || next + offset >= code_len,
        },
    {
        // START RUST
        let distance = usize::try_from(offset.abs_diff(0)).ok()?;
        let pc = if offset < 0 {
            next.checked_sub(distance)?
        } else {
            next.checked_add(distance)?
        };
        (pc < code_len).then_some(pc)
        // END RUST
    }

// The primitive takes the integer fast path only. Each signed result
// has the same residue as the mathematical operation.
spec fn modulus() -> int { 18446744073709551616 }

    fn primitive_integer(op: Opcode, x: i64, y: i64) -> (out: Option<i64>)
        ensures
            out == match op {
                Opcode::Add | Opcode::Addi | Opcode::Addk => Some(x.wrapping_add(y)),
                Opcode::Sub | Opcode::Subk => Some(x.wrapping_sub(y)),
                Opcode::Mul | Opcode::Mulk => Some(x.wrapping_mul(y)),
                _ => None,
            },
            match op {
                Opcode::Add | Opcode::Addi | Opcode::Addk =>
                    out.unwrap() as int % modulus() == (x+y)%modulus(),
                Opcode::Sub | Opcode::Subk =>
                    out.unwrap() as int % modulus() == (x-y)%modulus(),
                Opcode::Mul | Opcode::Mulk =>
                    out.unwrap() as int % modulus() == (x*y)%modulus(),
                _ => out.is_none(),
            },
    {
        // START RUST
        match op {
            Opcode::Add | Opcode::Addi | Opcode::Addk => Some(x.wrapping_add(y)),
            Opcode::Sub | Opcode::Subk => Some(x.wrapping_sub(y)),
            Opcode::Mul | Opcode::Mulk => Some(x.wrapping_mul(y)),
            _ => None,
        }
        // END RUST
    }

struct Frame { regs: Vec<Value>, constants: Vec<Value>, code: Vec<u32>, pc:usize }

impl Frame {
    fn fetch(&mut self) -> (out:Result<Instruction>)
        requires old(self).pc < old(self).code.len(),
        ensures
            final(self).regs@ == old(self).regs@,
            final(self).code@ == old(self).code@,
            final(self).constants@ == old(self).constants@,
            final(self).pc == old(self).pc + 1,
            out == Ok(Instruction(old(self).code@[old(self).pc as int])),
    {
        let word = self.code[self.pc];
        self.pc += 1;
        Ok(Instruction(word))
    }

    fn extra(&mut self) -> (out:Result<usize>)
        requires old(self).pc < old(self).code.len(),
                 tag(old(self).code@[old(self).pc as int]) == 84,
        ensures
            final(self).regs@ == old(self).regs@,
            final(self).code@ == old(self).code@,
            final(self).constants@ == old(self).constants@,
            final(self).pc == old(self).pc + 1,
            out.is_ok(), out.unwrap() == delta(old(self).code@[old(self).pc as int])+16777215,
    {
        let word = self.fetch()?;
        if word.0 & 127 != 84 { return Err(()); }
        Ok(word.ax())
    }

    fn read(&self, n:usize) -> (out:Result<Value>)
        ensures out == if n < self.regs.len() { Ok(self.regs@[n as int]) } else { Err(()) },
    {
        if n < self.regs.len() { Ok(self.regs[n]) } else { Err(()) }
    }

    fn constant(&self, n:usize) -> (out:Result<Value>)
        ensures out == if n < self.constants.len() { Ok(self.constants@[n as int]) } else { Err(()) },
    {
        if n < self.constants.len() { Ok(self.constants[n]) } else { Err(()) }
    }

    fn write(&mut self, n:usize, v:Value) -> (out:Result<()>)
        ensures
            final(self).code@ == old(self).code@, final(self).constants@ == old(self).constants@,
            final(self).pc == old(self).pc,
            out.is_ok() == (n < old(self).regs.len()),
            final(self).regs@ == if n < old(self).regs.len() {
                old(self).regs@.update(n as int,v)
            } else { old(self).regs@ },
    {
        if n >= self.regs.len() { return Err(()); }
        self.regs.set(n,v);
        Ok(())
    }

    fn next_jump(&mut self) -> (out:Result<()>)
        requires
            old(self).pc < old(self).code.len(),
            tag(old(self).code@[old(self).pc as int]) == 56,
            0 <= old(self).pc + 1 + delta(old(self).code@[old(self).pc as int]) < old(self).code.len(),
        ensures
            out.is_ok(), final(self).regs@ == old(self).regs@,
            final(self).code@ == old(self).code@, final(self).constants@ == old(self).constants@,
            final(self).pc == old(self).pc + 1 + delta(old(self).code@[old(self).pc as int]),
    {
        let branch = self.fetch()?;
        if branch.opcode()? != Opcode::Jmp {
            return Err(());
        }
        self.jump(branch.sj())
    }

    fn jump(&mut self, offset:i64) -> (out:Result<()>)
        requires 0 <= old(self).pc + offset < old(self).code.len(),
        ensures
            final(self).code@ == old(self).code@, final(self).constants@ == old(self).constants@,
            final(self).regs@ == old(self).regs@,
            final(self).pc == old(self).pc + offset, out.is_ok(),
    {
        self.pc = match branch_target(self.pc, offset, self.code.len()) {
            Some(dest) => dest,
            None => return Err(()),
        };
        Ok(())
    }
}

use Value::{Nil,Bool};

spec fn live(v:Value) -> bool { v != Nil && v != Bool(false) }

fn truth(v: &Value) -> (out: bool)
    ensures out == live(*v),
{
    !matches!(v, Nil | Bool(false))
}

spec fn taken(w:u32, regs:Seq<Value>) -> bool {
    let i = if tag(w)==66 {a_of(w)} else {b_of(w)};
    live(regs[i]) == (w & (1u32 << 15) != 0)
}

spec fn shifted(x:i64, n:i64) -> i64 {
    if 0 <= n <= 63 { x << n }
    else if -63 <= n <= -1 { ((x as u64) >> (-n)) as i64 }
    else { 0i64 }
}

    fn shift(x: i64, n: i64) -> (result: i64)
        ensures result == shifted(x,n),
    {
        // START RUST
        match n {
            0..=63 => x.wrapping_shl(n as u32),
            -63..=-1 => ((x as u64) >> (-n as u32)) as i64,
            _ => 0,
        }
        // END RUST
    }

spec fn compare(w:u32, regs:Seq<Value>, constants:Seq<Value>) -> bool {
    let x = regs[a_of(w)]->Int_0;
    let y = match tag(w) {
        57 | 58 | 59 => regs[b_of(w)]->Int_0,
        60 => constants[b_of(w)]->Int_0,
        _ => (b_of(w)-127) as i64,
    };
    match tag(w) {
        58 | 62 => x < y,
        59 | 63 => x <= y,
        64 => x > y,
        65 => x >= y,
        _ => x == y,
    }
}

spec fn arithmetic_value(w:u32, regs:Seq<Value>, constants:Seq<Value>) -> Value {
    let x = regs[b_of(w)]->Int_0;
    let y = match tag(w) {
        21 | 32 | 33 => (c_of(w)-127) as i64,
        22 | 23 | 24 | 29 | 30 | 31 => constants[c_of(w)]->Int_0,
        _ => regs[c_of(w)]->Int_0,
    };
    Value::Int(match tag(w) {
        21 | 22 | 34 => x.wrapping_add(y),
        23 | 35 => x.wrapping_sub(y),
        29 | 41 => x & y,
        30 | 42 => x | y,
        31 | 43 => x ^ y,
        32 => shifted(y,x),
        33 | 45 => shifted(x,0i64.wrapping_sub(y)),
        44 => shifted(x,y),
        _ => x.wrapping_mul(y),
    })
}

spec fn valid(w:u32, regs:Seq<Value>, constants:Seq<Value>, pc:int, code:Seq<u32>) -> bool {
    let k=constants.len();
    let len = regs.len();
    if tag(w)==56 {
        0 <= pc + 1 + delta(w) < code.len()
    } else {
        a_of(w) < len && match tag(w) {
            0 => b_of(w) < len,
            1 | 5 | 7 => true,
            3 => bx_of(w) < k,
            4 => 0 <= pc + 1 < code.len() && tag(code[pc+1])==84
                    && delta(code[pc+1])+16777215 < k,
            6 => pc + 2 < code.len(),
            21 | 22 | 23 | 24 | 29 | 30 | 31 | 32 | 33 | 34 | 35 | 36 | 41 | 42 | 43 | 44 | 45 =>
                0 <= pc+1 < code.len() && 46 <= tag(code[pc+1]) <= 48
                && b_of(w) < len && regs[b_of(w)] is Int
                && match tag(w) {
                    21 | 32 | 33 => true,
                    22 | 23 | 24 | 29 | 30 | 31 => c_of(w)<k && constants[c_of(w)] is Int,
                    _ => c_of(w)<len && regs[c_of(w)] is Int,
                },
            57 | 58 | 59 | 60 | 61 | 62 | 63 | 64 | 65 =>
                regs[a_of(w)] is Int && 0 <= pc+1 < code.len() && tag(code[pc+1]) == 56
                && pc+2 < code.len() && 0 <= pc+2+delta(code[pc+1]) < code.len()
                && match tag(w) {
                    57 | 58 | 59 => b_of(w)<len && regs[b_of(w)] is Int,
                    60 => b_of(w)<k && constants[b_of(w)] is Int,
                    _ => c_of(w)==0,
                },
            66 | 67 => (tag(w) == 66 || b_of(w) < len)
                && 0 <= pc+1 < code.len() && tag(code[pc+1]) == 56
                && pc+2 < code.len() && 0 <= pc+2+delta(code[pc+1]) < code.len(),
            77 => a_of(w)+3 < len && 0 <= pc+1-bx_of(w) < code.len(),
            82 => regs[a_of(w)] == Nil,
            _ => false,
        }
    }
}

spec fn update(w:u32, regs:Seq<Value>, constants:Seq<Value>, code:Seq<u32>, pc:int) -> Seq<Value> {
    let v = match tag(w) {
        0 | 67 => regs[b_of(w)],
        21 | 22 | 23 | 24 | 29 | 30 | 31 | 32 | 33 | 34 | 35 | 36 | 41 | 42 | 43 | 44 | 45 => arithmetic_value(w,regs,constants),
        1 => Value::Int((bx_of(w)-65535) as i64),
        3 => constants[bx_of(w)],
        4 => constants[delta(code[pc+1])+16777215],
        _ => Value::Bool(tag(w)==7),
    };
    match tag(w) {
        56 | 57 | 58 | 59 | 60 | 61 | 62 | 63 | 64 | 65 | 66 | 77 | 82 => regs,
        67 if !taken(w,regs) => regs,
        _ => regs.update(a_of(w),v),
    }
}

spec fn next_pc(w:u32, pc:int, regs:Seq<Value>, constants:Seq<Value>, code:Seq<u32>) -> int {
    match tag(w) {
        4 | 6 | 21 | 22 | 23 | 24 | 29 | 30 | 31 | 32 | 33 | 34 | 35 | 36 | 41 | 42 | 43 | 44 | 45 => pc+2,
        56 => pc+1+delta(w),
        57 | 58 | 59 | 60 | 61 | 62 | 63 | 64 | 65 =>
            if compare(w,regs,constants) == (w & (1u32 << 15) != 0) {
                pc+2+delta(code[pc+1])
            } else { pc+2 },
        66 | 67 => if taken(w,regs) { pc+2+delta(code[pc+1]) } else { pc+2 },
        77 if regs[a_of(w)+3] != Nil => pc+1-bx_of(w),
        _ => pc+1,
    }
}

fn step(r:&mut Frame) -> (out:Result<()>)
    requires
        old(r).pc < old(r).code.len(),
        valid(old(r).code@[old(r).pc as int],old(r).regs@,
              old(r).constants@,old(r).pc as int,old(r).code@),
    ensures
        out.is_ok(), final(r).code@ == old(r).code@, final(r).constants@ == old(r).constants@,
        final(r).regs@ == update(old(r).code@[old(r).pc as int],old(r).regs@,old(r).constants@,
                                 old(r).code@,old(r).pc as int),
        final(r).pc == next_pc(old(r).code@[old(r).pc as int],old(r).pc as int,old(r).regs@,old(r).constants@,old(r).code@),
{
    let ins = r.fetch()?;
    let name = ins.opcode()?;
    let (a, b, c) = (ins.a(), ins.b(), ins.c());
    assert((name == Opcode::Lfalseskip) == (tag(ins.0) == 6));
    assert((name == Opcode::Loadtrue) == (tag(ins.0) == 7));
    assert(tag(ins.0) == 6 ==> r.pc + 1 < r.code.len());
    match name {
        Opcode::Jmp => r.jump(ins.sj())?,
        Opcode::Eq | Opcode::Lt | Opcode::Le | Opcode::Eqk | Opcode::Eqi
        | Opcode::Lti | Opcode::Lei | Opcode::Gti | Opcode::Gei => {
            let rhs = match name {
                Opcode::Eqk => r.constant(b)?,
                Opcode::Eq | Opcode::Lt | Opcode::Le => r.read(b)?,
                _ => Value::Int(ins.sb()),
            };
            let (Value::Int(x),Value::Int(y)) = (r.read(a)?,rhs) else { return Err(()); };
            let answer = match name {
                Opcode::Lt | Opcode::Lti => x < y,
                Opcode::Le | Opcode::Lei => x <= y,
                Opcode::Gti => x > y,
                Opcode::Gei => x >= y,
                _ => x == y,
            };
            if answer != ins.k() { r.jump(1)?; } else { r.next_jump()?; }
        }
        Opcode::Test | Opcode::Testset => {
            let value = r.read(if name == Opcode::Test { a } else { b })?;
            if truth(&value) != ins.k() {
                r.jump(1)?;
            } else {
                if name == Opcode::Testset {
                    r.write(a, value)?;
                }
                r.next_jump()?;
            }
        }
        Opcode::Tforloop if r.read(a + 3)? != Value::Nil => r.jump(-(ins.bx() as i64))?,
        Opcode::Tforloop => {}
        Opcode::Errnnil if r.read(a)? != Value::Nil => { return Err(()); }
        Opcode::Errnnil => {}
        Opcode::Move => r.write(a, r.read(b)?)?,
        Opcode::Addi | Opcode::Addk | Opcode::Subk | Opcode::Mulk
        | Opcode::Add | Opcode::Sub | Opcode::Mul
        | Opcode::Bandk | Opcode::Bork | Opcode::Bxork | Opcode::Shli | Opcode::Shri
        | Opcode::Band | Opcode::Bor | Opcode::Bxor | Opcode::Shl | Opcode::Shr => {
            let lhs = r.read(b)?;
            let rhs = match name {
                Opcode::Addk | Opcode::Subk | Opcode::Mulk
                | Opcode::Bandk | Opcode::Bork | Opcode::Bxork => r.constant(c)?,
                Opcode::Addi | Opcode::Shli | Opcode::Shri => Value::Int(ins.sc()),
                _ => r.read(c)?,
            };
            let helper = r.fetch()?;
            if (helper.0 & 127) < 46 || (helper.0 & 127) > 48 { return Err(()); }
            let (Value::Int(x),Value::Int(y)) = (lhs,rhs) else { return Err(()); };
            let z = match name {
                Opcode::Band | Opcode::Bandk => x & y,
                Opcode::Bor | Opcode::Bork => x | y,
                Opcode::Bxor | Opcode::Bxork => x ^ y,
                Opcode::Shli => shift(y,x),
                Opcode::Shl => shift(x,y),
                Opcode::Shr | Opcode::Shri => shift(x,0i64.wrapping_sub(y)),
                _ => {
                    let Some(n) = primitive_integer(name,x,y) else { return Err(()); };
                    n
                }
            };
            r.write(a,Value::Int(z))?;
        }
        Opcode::Loadi => r.write(a, Value::Int(ins.sbx()))?,
        Opcode::Loadk => r.write(a, r.constant(ins.bx())?)?,
        Opcode::Loadkx => {
            let idx = r.extra()?;
            r.write(a, r.constant(idx)?)?;
        }
        Opcode::Loadfalse | Opcode::Loadtrue | Opcode::Lfalseskip => {
            r.write(a, Value::Bool(name == Opcode::Loadtrue))?;
            if name == Opcode::Lfalseskip {
                r.jump(1)?;
            }
        }
    }
    Ok(())
}

// Reference semantics consumes one unit per instruction actually executed.
// A skipped word consumes no fuel and need not be in the fragment.
spec fn trace(code:Seq<u32>, constants:Seq<Value>, regs:Seq<Value>, pc:int, fuel:nat)
    -> Option<(Seq<Value>,int)>
    decreases fuel
{
    if fuel == 0 { Some((regs,pc)) }
    else if pc < 0 || pc >= code.len() { None }
    else {
        let w = code[pc];
        if valid(w,regs,constants,pc,code) {
            trace(code,constants,update(w,regs,constants,code,pc),next_pc(w,pc,regs,constants,code),(fuel-1) as nat)
        } else { None }
    }
}

fn execute(r:&mut Frame, fuel:usize) -> (out:Result<()>)
    requires trace(old(r).code@,old(r).constants@,old(r).regs@,
                   old(r).pc as int,fuel as nat).is_some(),
    ensures
        out.is_ok(),
        final(r).code@ == old(r).code@,
        final(r).constants@ == old(r).constants@,
        trace(old(r).code@,old(r).constants@,old(r).regs@,old(r).pc as int,fuel as nat)
          == Some((final(r).regs@,final(r).pc as int)),
{
    let mut left = fuel;
    let ghost expected = trace(r.code@,r.constants@,r.regs@,r.pc as int,fuel as nat);
    while left != 0
        invariant
            r.code@ == old(r).code@, r.constants@ == old(r).constants@,
            expected.is_some(),
            trace(r.code@,r.constants@,r.regs@,r.pc as int,left as nat) == expected,
        decreases left,
    {
        step(r)?;
        left -= 1;
    }
    Ok(())
}
}
