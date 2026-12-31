//! Forward simulation for a fragment of the Lua 5.5 register machine.
//! The representation gives each register its own cell. Opaque values
//! preserve identity across moves and constant loads.
use vstd::prelude::*;

verus! {
type Result<T> = core::result::Result<T, ()>;

#[derive(Clone,Copy,PartialEq,Eq,Structural)]
enum Value { Nil, Bool(bool), Int(i64), Opaque(u64), Closure(usize,usize), Text(u64,usize), Table(usize), FloatImmediate(i64) }

#[derive(Clone,Copy,PartialEq,Eq,Structural)]
enum Opcode { Move, Loadi, Loadf, Loadk, Loadkx, Loadfalse, Lfalseskip, Loadtrue, Jmp, Test, Testset, Tforloop, Errnnil,
              Addi, Addk, Subk, Mulk, Modk, Idivk, Add, Sub, Mul, Mod, Idiv,
              Bandk, Bork, Bxork, Shli, Shri, Band, Bor, Bxor, Shl, Shr,
              Eq, Lt, Le, Eqk, Eqi, Lti, Lei, Gti, Gei,
              Loadnil, Unm, Bnot, Not, Len, Close, Tbc, Forloop, Forprep, Tforprep,
              Mmbin, Mmbini, Mmbink }

#[derive(Clone,Copy)]
struct Instruction(u32);

spec fn a_of(w:u32) -> int { ((w >> 7) & 255u32) as int }
spec fn b_of(w:u32) -> int { ((w >> 16) & 255u32) as int }
spec fn c_of(w:u32) -> int { ((w >> 24) & 255u32) as int }
spec fn bx_of(w:u32) -> int { ((w >> 15) & 131071u32) as int }
spec fn delta(w:u32) -> int { (((w >> 7) & 33554431u32) as int) - 16777215 }
spec fn tag(w:u32) -> u32 { w & 127u32 }

impl Instruction {
    fn vb(self) -> (n:usize)
        ensures n == ((self.0 >> 16) & 63u32) as int,
    {
        ((self.0 >> 16) & 63) as usize
    }

    fn vc(self) -> (n:usize)
        ensures n == ((self.0 >> 22) & 1023u32) as int,
    {
        ((self.0 >> 22) & 1023) as usize
    }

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
            2 => Ok(Opcode::Loadf),
            3 => Ok(Opcode::Loadk),
            4 => Ok(Opcode::Loadkx),
            5 => Ok(Opcode::Loadfalse),
            6 => Ok(Opcode::Lfalseskip),
            7 => Ok(Opcode::Loadtrue),
            21 => Ok(Opcode::Addi),
            22 => Ok(Opcode::Addk),
            23 => Ok(Opcode::Subk),
            24 => Ok(Opcode::Mulk),
            25 => Ok(Opcode::Modk),
            28 => Ok(Opcode::Idivk),
            34 => Ok(Opcode::Add),
            35 => Ok(Opcode::Sub),
            36 => Ok(Opcode::Mul),
            37 => Ok(Opcode::Mod),
            40 => Ok(Opcode::Idiv),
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
            46 => Ok(Opcode::Mmbin),
            47 => Ok(Opcode::Mmbini),
            48 => Ok(Opcode::Mmbink),
            8 => Ok(Opcode::Loadnil),
            49 => Ok(Opcode::Unm),
            50 => Ok(Opcode::Bnot),
            51 => Ok(Opcode::Not),
            52 => Ok(Opcode::Len),
            54 => Ok(Opcode::Close),
            55 => Ok(Opcode::Tbc),
            73 => Ok(Opcode::Forloop),
            74 => Ok(Opcode::Forprep),
            75 => Ok(Opcode::Tforprep),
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
            2 => Ok(Opcode::Loadf),
            3 => Ok(Opcode::Loadk),
            4 => Ok(Opcode::Loadkx),
            5 => Ok(Opcode::Loadfalse),
            6 => Ok(Opcode::Lfalseskip),
            7 => Ok(Opcode::Loadtrue),
            21 => Ok(Opcode::Addi),
            22 => Ok(Opcode::Addk),
            23 => Ok(Opcode::Subk),
            24 => Ok(Opcode::Mulk),
            25 => Ok(Opcode::Modk),
            28 => Ok(Opcode::Idivk),
            34 => Ok(Opcode::Add),
            35 => Ok(Opcode::Sub),
            36 => Ok(Opcode::Mul),
            37 => Ok(Opcode::Mod),
            40 => Ok(Opcode::Idiv),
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
            46 => Ok(Opcode::Mmbin),
            47 => Ok(Opcode::Mmbini),
            48 => Ok(Opcode::Mmbink),
            8 => Ok(Opcode::Loadnil),
            49 => Ok(Opcode::Unm),
            50 => Ok(Opcode::Bnot),
            51 => Ok(Opcode::Not),
            52 => Ok(Opcode::Len),
            54 => Ok(Opcode::Close),
            55 => Ok(Opcode::Tbc),
            73 => Ok(Opcode::Forloop),
            74 => Ok(Opcode::Forprep),
            75 => Ok(Opcode::Tforprep),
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
        22 | 23 | 24 | 25 | 28 | 29 | 30 | 31 => constants[c_of(w)]->Int_0,
        _ => regs[c_of(w)]->Int_0,
    };
    Value::Int(match tag(w) {
        21 | 22 | 34 => x.wrapping_add(y),
        23 | 35 => x.wrapping_sub(y),
        25 | 37 => floor::result(x,y).1,
        28 | 40 => floor::result(x,y).0,
        29 | 41 => x & y,
        30 | 42 => x | y,
        31 | 43 => x ^ y,
        32 => shifted(y,x),
        33 | 45 => shifted(x,0i64.wrapping_sub(y)),
        44 => shifted(x,y),
        _ => x.wrapping_mul(y),
    })
}

// Iterated writes to the inclusive LOADNIL range.
spec fn cleared(regs:Seq<Value>, base:int, n:nat) -> Seq<Value>
    decreases n
{
    if n == 0 { regs }
    else { cleared(regs,base,(n-1) as nat).update(base+n-1,Nil) }
}

proof fn cleared_cell(regs:Seq<Value>, base:int, n:nat, i:int)
    requires 0 <= base, base+n <= regs.len(), 0 <= i < regs.len(),
    ensures
        cleared(regs,base,n).len() == regs.len(),
        cleared(regs,base,n)[i] == if base <= i < base+n { Nil } else { regs[i] },
    decreases n,
{
    if n > 0 {
        cleared_cell(regs,base,(n-1) as nat,i);
    }
}

fn clear(r:&mut Frame, a:usize, b:usize) -> (result:Result<()>)
    requires a+b < old(r).regs.len(),
    ensures
        result.is_ok(), final(r).code@ == old(r).code@,
        final(r).constants@ == old(r).constants@, final(r).pc == old(r).pc,
        final(r).regs@ == cleared(old(r).regs@,a as int,(b+1) as nat),
{
    let mut n=0usize;
    while n <= b
        invariant
            n <= b + 1, a+b < r.regs.len(),
            r.code@ == old(r).code@, r.pc == old(r).pc,
            r.constants@ == old(r).constants@, r.regs.len() == old(r).regs.len(),
            r.regs@ == cleared(old(r).regs@,a as int,n as nat),
        decreases b+1-n,
    {
        r.write(a+n,Nil)?;
        n += 1;
    }
    Ok(())
}

spec fn countdown(x:i64, limit:i64, d:i64) -> Option<u64> {
    if (d > 0 && x > limit) || (d < 0 && x < limit) { None }
    else { Some((x.abs_diff(limit) as int / d.abs_diff(0) as int) as u64) }
}

    fn integer_remaining(start: i64, end: i64, delta: i64) -> (result: Option<u64>)
        requires delta != 0,
        ensures result == countdown(start,end,delta),
    {
        // START RUST
        if (delta > 0 && start > end) || (delta < 0 && start < end) {
            return None;
        }
        Some(start.abs_diff(end) / delta.abs_diff(0))
        // END RUST
    }

    fn integer_next(count: u64, x: i64, delta: i64) -> (result: Option<(u64, i64)>)
        ensures result == if count == 0 { None } else {
            Some(((count-1) as u64,x.wrapping_add(delta)))
        },
    {
        // START RUST
        if count == 0 {
            return None;
        }
        Some((count - 1, x.wrapping_add(delta)))
        // END RUST
    }

// The residual counter in a register is a bit pattern, even when the
// register viewed as an i64 is negative.
proof fn counter_roundtrip(count:u64)
    ensures (count as i64) as u64 == count,
{
    assert((count as i64) as u64 == count) by(bit_vector);
}

spec fn prepared(regs:Seq<Value>, a:int) -> Option<u64> {
    countdown(regs[a]->Int_0,regs[a+1]->Int_0,regs[a+2]->Int_0)
}

spec fn prepare_regs(regs:Seq<Value>, a:int) -> Seq<Value> {
    match prepared(regs,a) {
        None => regs,
        Some(n) => regs.update(a,Value::Int(n as i64))
                       .update(a+1,regs[a+2]).update(a+2,regs[a]),
    }
}

spec fn advance_regs(regs:Seq<Value>, a:int) -> Seq<Value> {
    let n=regs[a]->Int_0 as u64;
    if n==0 { regs }
    else {
        let x=regs[a+2]->Int_0;
        regs.update(a,Value::Int(((n-1) as u64) as i64))
            .update(a+2,Value::Int(x.wrapping_add(regs[a+1]->Int_0)))
    }
}

spec fn valid(w:u32, regs:Seq<Value>, constants:Seq<Value>, pc:int, code:Seq<u32>) -> bool {
    let k=constants.len();
    let len = regs.len();
    if tag(w)==54 {
        a_of(w) <= len
    } else if tag(w)==56 {
        0 <= pc + 1 + delta(w) < code.len()
    } else {
        a_of(w) < len && match tag(w) {
            0 => b_of(w) < len,
            1 | 2 | 5 | 7 => true,
            3 => bx_of(w) < k,
            4 => 0 <= pc + 1 < code.len() && tag(code[pc+1])==84
                    && delta(code[pc+1])+16777215 < k,
            6 => pc + 2 < code.len(),
            8 => a_of(w) + b_of(w) < len,
            49 | 50 => b_of(w) < len && regs[b_of(w)] is Int,
            51 => b_of(w) < len,
            55 => !live(regs[a_of(w)]),
            52 => b_of(w) < len && regs[b_of(w)] is Text && regs[b_of(w)]->Text_1 <= i64::MAX,
            75 => a_of(w)+3 < len && !live(regs[a_of(w)+3])
                && 0 <= pc+1+bx_of(w) < code.len() && tag(code[pc+1+bx_of(w)]) == 76,
            73 | 74 => {
                let a = a_of(w);
                a+2 < len && regs[a] is Int && regs[a+1] is Int && regs[a+2] is Int
                && if tag(w)==73 {
                    0 <= pc+1-bx_of(w) < code.len()
                } else {
                    regs[a+2]->Int_0 != 0 && 0 <= pc+2+bx_of(w) < code.len()
                }
            },
            21 | 22 | 23 | 24 | 25 | 28 | 29 | 30 | 31 | 32 | 33 | 34 | 35 | 36 | 37 | 40 | 41 | 42 | 43 | 44 | 45 =>
                0 <= pc+1 < code.len() && 46 <= tag(code[pc+1]) <= 48
                && b_of(w) < len && regs[b_of(w)] is Int
                && match tag(w) {
                    21 | 32 | 33 => true,
                    22 | 23 | 24 | 25 | 28 | 29 | 30 | 31 =>
                            c_of(w)<k && constants[c_of(w)] is Int
                            && ((tag(w)==25 || tag(w)==28) ==> constants[c_of(w)]->Int_0 != 0),
                    37 | 40 => c_of(w)<len && regs[c_of(w)] is Int && regs[c_of(w)]->Int_0 != 0,
                    _ => c_of(w)<len && regs[c_of(w)] is Int,
                },
            57 | 58 | 59 | 60 | 61 | 62 | 63 | 64 | 65 =>
                regs[a_of(w)] is Int && 0 <= pc+1 < code.len() && tag(code[pc+1]) == 56
                && pc+2 < code.len() && 0 <= pc+2+delta(code[pc+1]) < code.len()
                && match tag(w) {
                    57 | 58 | 59 => b_of(w)<len && regs[b_of(w)] is Int,
                    60 => b_of(w)<k && constants[b_of(w)] is Int,
                    _ => 0 <= c_of(w) <= 1,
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
        49 => Value::Int(0i64.wrapping_sub(regs[b_of(w)]->Int_0)),
        50 => Value::Int(!regs[b_of(w)]->Int_0),
        51 => Bool(!live(regs[b_of(w)])),
        52 => Value::Int(regs[b_of(w)]->Text_1 as i64),
        21 | 22 | 23 | 24 | 25 | 28 | 29 | 30 | 31 | 32 | 33 | 34 | 35 | 36 | 37 | 40 | 41 | 42 | 43 | 44 | 45 => arithmetic_value(w,regs,constants),
        1 => Value::Int((bx_of(w)-65535) as i64),
        2 => Value::FloatImmediate((bx_of(w)-65535) as i64),
        3 => constants[bx_of(w)],
        4 => constants[delta(code[pc+1])+16777215],
        _ => Value::Bool(tag(w)==7),
    };
    match tag(w) {
        54 | 55 | 56 | 57 | 58 | 59 | 60 | 61 | 62 | 63 | 64 | 65 | 66 | 77 | 82 => regs,
        8 => cleared(regs,a_of(w),(b_of(w)+1) as nat),
        73 => advance_regs(regs,a_of(w)),
        74 => prepare_regs(regs,a_of(w)),
        75 => {
            let a = a_of(w);
            regs.update(a+3,regs[a+2]).update(a+2,regs[a+3])
        },
        67 if !taken(w,regs) => regs,
        _ => regs.update(a_of(w),v),
    }
}

spec fn next_pc(w:u32, pc:int, regs:Seq<Value>, constants:Seq<Value>, code:Seq<u32>) -> int {
    match tag(w) {
        4 | 6 | 21 | 22 | 23 | 24 | 25 | 28 | 29 | 30 | 31 | 32 | 33 | 34 | 35 | 36 | 37 | 40 | 41 | 42 | 43 | 44 | 45 => pc+2,
        56 => pc+1+delta(w),
        57 | 58 | 59 | 60 | 61 | 62 | 63 | 64 | 65 =>
            if compare(w,regs,constants) == (w & (1u32 << 15) != 0) {
                pc+2+delta(code[pc+1])
            } else { pc+2 },
        66 | 67 => if taken(w,regs) { pc+2+delta(code[pc+1]) } else { pc+2 },
        73 if regs[a_of(w)]->Int_0 as u64 != 0 => pc+1-bx_of(w),
        74 if prepared(regs,a_of(w)).is_none() => pc+2+bx_of(w),
        75 => pc+1+bx_of(w),
        77 if regs[a_of(w)+3] != Nil => pc+1-bx_of(w),
        _ => pc+1,
    }
}

// NOT consumes one instruction and reads B before writing A, even
// when the two operands designate the same register.
fn execute_not(r: &mut Frame) -> (out: Result<()>)
    requires
        old(r).pc < old(r).code.len(),
        tag(old(r).code@[old(r).pc as int]) == 51,
        valid(old(r).code@[old(r).pc as int], old(r).regs@,
            old(r).constants@, old(r).pc as int, old(r).code@),
    ensures
        out.is_ok(),
        final(r).code@ == old(r).code@,
        final(r).constants@ == old(r).constants@,
        final(r).pc == old(r).pc + 1,
        ({
            let word = old(r).code@[old(r).pc as int];
            final(r).regs@ == old(r).regs@.update(
                a_of(word), Bool(!live(old(r).regs@[b_of(word)])),
            )
        }),
{
    step(r)
}

// The model spells wrapping negation as subtraction from zero.
proof fn wrapping_negation_bits(value: i64)
    ensures 0i64.wrapping_sub(value) == (!value).wrapping_add(1),
{
    assert(0i64.wrapping_sub(value) == (!value).wrapping_add(1)) by(bit_vector);
}

// The ready integer negation, integer complement and byte-string
// length domains all read the pre-write B and advance one word.
fn execute_primitive_unary(r: &mut Frame) -> (out: Result<()>)
    requires
        old(r).pc < old(r).code.len(),
        match tag(old(r).code@[old(r).pc as int]) { 49 | 50 | 52 => true, _ => false },
        valid(old(r).code@[old(r).pc as int], old(r).regs@,
            old(r).constants@, old(r).pc as int, old(r).code@),
    ensures
        out.is_ok(),
        final(r).code@ == old(r).code@,
        final(r).constants@ == old(r).constants@,
        final(r).pc == old(r).pc + 1,
        ({
            let word = old(r).code@[old(r).pc as int];
            let source = old(r).regs@[b_of(word)];
            let result = match tag(word) {
                49 => Value::Int(0i64.wrapping_sub(source->Int_0)),
                50 => Value::Int(!source->Int_0),
                _ => Value::Int(source->Text_1 as i64),
            };
            final(r).regs@ == old(r).regs@.update(a_of(word), result)
        }),
{
    step(r)
}

spec fn integer_arithmetic_word(w: u32) -> bool {
    match tag(w) {
        21 | 22 | 23 | 24 | 25 | 28 | 29 | 30 | 31 | 32 | 33 | 34 | 35 | 36 | 37 | 40
        | 41 | 42 | 43 | 44 | 45 => true,
        _ => false,
    }
}

// Both operands precede the destination write. The paired MMBIN word
// is consumed without dispatch on this successful primitive path.
fn execute_integer_arithmetic(r: &mut Frame) -> (out: Result<()>)
    requires
        old(r).pc < old(r).code.len(),
        integer_arithmetic_word(old(r).code@[old(r).pc as int]),
        valid(old(r).code@[old(r).pc as int], old(r).regs@,
            old(r).constants@, old(r).pc as int, old(r).code@),
    ensures
        out.is_ok(),
        final(r).code@ == old(r).code@,
        final(r).constants@ == old(r).constants@,
        final(r).pc == old(r).pc + 2,
        ({
            let word = old(r).code@[old(r).pc as int];
            final(r).regs@ == old(r).regs@.update(
                a_of(word), arithmetic_value(word, old(r).regs@, old(r).constants@),
            )
        }),
{
    step(r)
}

spec fn register_condition(w: u32, regs: Seq<Value>, constants: Seq<Value>) -> bool {
    if tag(w) == 66 || tag(w) == 67 {
        taken(w, regs)
    } else {
        compare(w, regs, constants) == (w & (1u32 << 15) != 0)
    }
}

// On ready comparisons and truth tests the following JMP has no
// separate dispatch. TESTSET alone copies B, on the taken edge.
fn execute_register_condition(r: &mut Frame) -> (out: Result<()>)
    requires
        old(r).pc < old(r).code.len(),
        57 <= tag(old(r).code@[old(r).pc as int]) <= 67,
        valid(old(r).code@[old(r).pc as int], old(r).regs@,
            old(r).constants@, old(r).pc as int, old(r).code@),
    ensures
        out.is_ok(),
        final(r).code@ == old(r).code@,
        final(r).constants@ == old(r).constants@,
        ({
            let w = old(r).code@[old(r).pc as int];
            let branch = old(r).code@[old(r).pc + 1];
            let take = register_condition(w, old(r).regs@, old(r).constants@);
            &&& final(r).pc == old(r).pc + 2 + if take { delta(branch) } else { 0 }
            &&& final(r).regs@ == if tag(w) == 67 && take {
                old(r).regs@.update(a_of(w), old(r).regs@[b_of(w)])
            } else {
                old(r).regs@
            }
        }),
{
    step(r)
}

// Loads consume the current word and either consume LOADKX's EXTRAARG
// or skip LFALSESKIP's paired LOADTRUE. Only LOADNIL spans a range.
fn execute_register_load(r: &mut Frame) -> (out: Result<()>)
    requires
        old(r).pc < old(r).code.len(),
        1 <= tag(old(r).code@[old(r).pc as int]) <= 8,
        valid(old(r).code@[old(r).pc as int], old(r).regs@,
            old(r).constants@, old(r).pc as int, old(r).code@),
    ensures
        out.is_ok(),
        final(r).code@ == old(r).code@,
        final(r).constants@ == old(r).constants@,
        ({
            let w = old(r).code@[old(r).pc as int];
            let a = a_of(w);
            let pc = old(r).pc as int;
            let regs = old(r).regs@;
            let constants = old(r).constants@;
            let code = old(r).code@;
            &&& final(r).pc == pc + if tag(w) == 4 || tag(w) == 6 { 2int } else { 1int }
            &&& final(r).regs@ == match tag(w) {
                1 => regs.update(a, Value::Int((bx_of(w) - 65535) as i64)),
                2 => regs.update(a, Value::FloatImmediate((bx_of(w) - 65535) as i64)),
                3 => regs.update(a, constants[bx_of(w)]),
                4 => regs.update(a, constants[delta(code[pc + 1]) + 16777215]),
                8 => cleared(regs, a, (b_of(w) + 1) as nat),
                _ => regs.update(a, Bool(tag(w) == 7)),
            }
        }),
{
    step(r)
}

// The scalar path assumes FORPREP did not enter the accelerator.
// FORLOOP reads the live control registers, including an edited step.
fn execute_integer_for(r: &mut Frame) -> (out: Result<()>)
    requires
        old(r).pc < old(r).code.len(),
        tag(old(r).code@[old(r).pc as int]) == 73 || tag(old(r).code@[old(r).pc as int]) == 74,
        valid(old(r).code@[old(r).pc as int], old(r).regs@,
            old(r).constants@, old(r).pc as int, old(r).code@),
    ensures
        out.is_ok(),
        final(r).code@ == old(r).code@,
        final(r).constants@ == old(r).constants@,
        ({
            let w = old(r).code@[old(r).pc as int];
            let a = a_of(w);
            let pc = old(r).pc as int;
            let regs = old(r).regs@;
            if tag(w) == 74 {
                &&& final(r).regs@ == prepare_regs(regs, a)
                &&& final(r).pc == if prepared(regs, a).is_none() {
                    pc + 2 + bx_of(w)
                } else { pc + 1 }
            } else {
                &&& final(r).regs@ == advance_regs(regs, a)
                &&& final(r).pc == if regs[a]->Int_0 as u64 == 0 {
                    pc + 1
                } else { pc + 1 - bx_of(w) }
            }
        }),
{
    step(r)
}

// ERRNNIL also admits a non-nil operand on the wire. That operand
// fails after fetching the instruction, without overwriting registers.
fn execute_errnnil(r: &mut Frame) -> (out: Result<()>)
    requires
        old(r).pc < old(r).code.len(),
        tag(old(r).code@[old(r).pc as int]) == 82,
        0 <= a_of(old(r).code@[old(r).pc as int]) < old(r).regs@.len(),
    ensures
        final(r).code@ == old(r).code@,
        final(r).constants@ == old(r).constants@,
        final(r).regs@ == old(r).regs@,
        final(r).pc == old(r).pc + 1,
        out.is_ok() == (old(r).regs@[a_of(old(r).code@[old(r).pc as int])] == Nil),
{
    let ins = r.fetch()?;
    if r.read(ins.a())? != Nil {
        return Err(());
    }
    Ok(())
}

#[derive(Clone, Copy)]
enum ScalarLowering {
    Nil,
    Boolean(bool),
    NotLiteral(Value),
    NotLocal(u8),
}

spec fn scalar_source_value(expr: ScalarLowering, regs: Seq<Value>) -> Value {
    match expr {
        ScalarLowering::Nil => Nil,
        ScalarLowering::Boolean(value) => Bool(value),
        ScalarLowering::NotLiteral(value) => Bool(!live(value)),
        ScalarLowering::NotLocal(source) => Bool(!live(regs[source as int])),
    }
}

spec fn scalar_emission(expr: ScalarLowering) -> (u8, u8) {
    match expr {
        ScalarLowering::Nil => (8, 0),
        ScalarLowering::Boolean(value) => (if value { 7 } else { 5 }, 0),
        ScalarLowering::NotLiteral(value) => (if live(value) { 5 } else { 7 }, 0),
        ScalarLowering::NotLocal(source) => (51, source),
    }
}

// This models one emitted word at the next instruction position.
// Literal NOT lowers to a load; resolved local NOT reads B directly.
fn lower_and_execute_scalar(r: &mut Frame, expr: ScalarLowering, dest: u8)
    -> (out: Result<()>)
    requires
        old(r).pc < old(r).code.len(),
        dest < old(r).regs@.len(),
        match expr {
            ScalarLowering::NotLocal(source) => source < old(r).regs@.len(),
            ScalarLowering::NotLiteral(value) => matches!(
                value, Value::Nil | Value::Bool(_) | Value::Int(_)
                    | Value::FloatImmediate(_) | Value::Text(..)
            ),
            _ => true,
        },
    ensures
        out.is_ok(),
        final(r).pc == old(r).pc + 1,
        final(r).constants@ == old(r).constants@,
        final(r).regs@ == old(r).regs@.update(dest as int, scalar_source_value(expr, old(r).regs@)),
        final(r).code@.len() == old(r).code@.len(),
        ({
            let w = final(r).code@[old(r).pc as int];
            let (op, source) = scalar_emission(expr);
            &&& tag(w) == op
            &&& a_of(w) == dest
            &&& b_of(w) == source
            &&& c_of(w) == 0
            &&& final(r).code@ == old(r).code@.update(old(r).pc as int, w)
        }),
{
    let (op, source) = match expr {
        ScalarLowering::Nil => (8, 0),
        ScalarLowering::Boolean(value) => (if value { 7 } else { 5 }, 0),
        ScalarLowering::NotLiteral(value) => (if truth(&value) { 5 } else { 7 }, 0),
        ScalarLowering::NotLocal(source) => (51, source),
    };
    let word = abc::encode(op, dest, source, 0, false);
    r.code.set(r.pc, word);
    if op == 8 {
        reveal_with_fuel(cleared, 2);
        assert(cleared(r.regs@, dest as int, 1) =~= r.regs@.update(dest as int, Nil));
    }
    step(r)
}

// Two classified compiler expressions: initialize an integer local,
// then add an encodable literal to that resolved local. A pool slot is
// supplied by interning for an initializer outside the LOADI range.
fn execute_integer_init_and_add(
    r: &mut Frame, initial: i64, pool_index: usize, local: u8, dest: u8,
    immediate: i64, flip: bool,
) -> (out: Result<()>)
    requires
        old(r).pc == old(r).code.len(), old(r).pc + 4 <= usize::MAX,
        local < 255, local < old(r).regs@.len(), dest < 255, dest < old(r).regs@.len(),
        -127 <= immediate <= 128,
        !(-65535 <= initial <= 65536) ==> pool_index < 33554432
            && pool_index < old(r).constants@.len()
            && old(r).constants@[pool_index as int] == Value::Int(initial),
    ensures
        out.is_ok(), final(r).constants@ == old(r).constants@,
        final(r).pc == old(r).pc + constants::integer_load_words(initial, pool_index) + 2,
        final(r).pc == final(r).code.len(),
        final(r).regs@ == old(r).regs@.update(local as int, Value::Int(initial))
            .update(dest as int, Value::Int(initial.wrapping_add(immediate))),
        ({
            let add = final(r).code@[final(r).pc - 2];
            let helper = final(r).code@[final(r).pc - 1];
            &&& tag(add) == 21 && a_of(add) == dest && b_of(add) == local && c_of(add) == immediate + 127
            &&& tag(helper) == 47 && a_of(helper) == local && b_of(helper) - 127 == immediate
                && c_of(helper) == 6 && (helper & 32768u32 != 0) == flip
        }),
{
    constants::lower_integer_literal(r, local, initial, pool_index)?;
    lowering::compile_literal(r, 6, flip, immediate, dest, local)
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
        Opcode::Mmbin | Opcode::Mmbini | Opcode::Mmbink => return Err(()),
        Opcode::Jmp => r.jump(ins.sj())?,
        Opcode::Loadnil => clear(r,a,b)?,
        Opcode::Tbc => {
            if truth(&r.read(a)?) { return Err(()); }
        }
        // The scalar model projects away the slot identity change.
        // The mixed trace separately checks the alias restriction.
        Opcode::Close => {}
        Opcode::Len => {
            let Value::Text(_,n) = r.read(b)? else { return Err(()); };
            r.write(a,Value::Int(n as i64))?;
        }
        Opcode::Not => r.write(a,Bool(!truth(&r.read(b)?)))?,
        Opcode::Unm | Opcode::Bnot => {
            let Value::Int(x) = r.read(b)? else { return Err(()); };
            let y = if name==Opcode::Unm { 0i64.wrapping_sub(x) } else { !x };
            r.write(a,Value::Int(y))?;
        }
        Opcode::Forprep => {
            let Value::Int(x) = r.read(a)? else { return Err(()); };
            let Value::Int(bound) = r.read(a+1)? else { return Err(()); };
            let Value::Int(d) = r.read(a+2)? else { return Err(()); };
            if let Some(n) = integer_remaining(x,bound,d) {
                r.write(a,Value::Int(n as i64))?;
                r.write(a+1,Value::Int(d))?;
                r.write(a+2,Value::Int(x))?;
            } else {
                r.jump(ins.bx() as i64 + 1)?;
            }
        }
        Opcode::Forloop => {
            let Value::Int(n) = r.read(a)? else { return Err(()); };
            let Value::Int(d) = r.read(a+1)? else { return Err(()); };
            let Value::Int(x) = r.read(a+2)? else { return Err(()); };
            if let Some((remaining,next)) = integer_next(n as u64,x,d) {
                r.write(a,Value::Int(remaining as i64))?;
                r.write(a+2,Value::Int(next))?;
                r.jump(-(ins.bx() as i64))?;
            }
        }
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
        Opcode::Tforprep => {
            let close = r.read(a+3)?;
            if truth(&close) { return Err(()); }
            r.write(a+3,r.read(a+2)?)?;
            r.write(a+2,close)?;
            r.jump(ins.bx() as i64)?;
        }
        Opcode::Tforloop if r.read(a + 3)? != Value::Nil => r.jump(-(ins.bx() as i64))?,
        Opcode::Tforloop => {}
        Opcode::Errnnil if r.read(a)? != Value::Nil => { return Err(()); }
        Opcode::Errnnil => {}
        Opcode::Move => r.write(a, r.read(b)?)?,
        Opcode::Addi | Opcode::Addk | Opcode::Subk | Opcode::Mulk | Opcode::Modk | Opcode::Idivk
        | Opcode::Add | Opcode::Sub | Opcode::Mul | Opcode::Mod | Opcode::Idiv
        | Opcode::Bandk | Opcode::Bork | Opcode::Bxork | Opcode::Shli | Opcode::Shri
        | Opcode::Band | Opcode::Bor | Opcode::Bxor | Opcode::Shl | Opcode::Shr => {
            let lhs = r.read(b)?;
            let rhs = match name {
                Opcode::Addk | Opcode::Subk | Opcode::Mulk | Opcode::Modk | Opcode::Idivk
                | Opcode::Bandk | Opcode::Bork | Opcode::Bxork => r.constant(c)?,
                Opcode::Addi | Opcode::Shli | Opcode::Shri => Value::Int(ins.sc()),
                _ => r.read(c)?,
            };
            let helper = r.fetch()?;
            if (helper.0 & 127) < 46 || (helper.0 & 127) > 48 { return Err(()); }
            let (Value::Int(x),Value::Int(y)) = (lhs,rhs) else { return Err(()); };
            let z = match name {
                Opcode::Mod | Opcode::Modk => floor::nonzero_pair(x,y).1,
                Opcode::Idiv | Opcode::Idivk => floor::nonzero_pair(x,y).0,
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
        Opcode::Loadf => r.write(a,Value::FloatImmediate(ins.sbx()))?,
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

// Fixed-result composition. The callee is already resolved and receives
// exactly its fixed parameters. It shares no mutable state with the caller.
    fn result_end(top: &mut Option<usize>, start: usize, count: usize) -> (out: Option<usize>)
        ensures
            count == 0 ==> out == *old(top) && final(top).is_none(),
            count != 0 ==> *final(top) == *old(top) && match out {
                Some(end) => end == start + count - 1,
                None => start + count - 1 > usize::MAX,
            },
    {
        // START RUST
        if count == 0 {
            top.take()
        } else {
            start.checked_add(count - 1)
        }
        // END RUST
    }

    fn split_range(end: usize, registers: usize) -> (out: (usize, usize))
        ensures
            out.0 <= registers, out.0 + out.1 == end,
            end <= registers ==> out.1 == 0,
            end > registers ==> out.0 == registers,
    {
        // START RUST
        (end.min(registers), end.saturating_sub(registers))
        // END RUST
    }

// A hidden-vararg frame relocates the callee and its live registers.
// Its old fixed argument positions become nil, and the extras stay
// between those positions and the relocated callee.
spec fn bridge_slot(hidden: bool, fixed: nat, extra: Seq<Value>,
                    owner: Value, child: Seq<Value>, i: int) -> Option<Value>
    recommends 0 <= i,
{
    if !hidden {
        if i < child.len() { Some(child[i]) } else { None }
    } else if i < fixed {
        Some(Nil)
    } else if i < fixed + extra.len() {
        Some(extra[i - fixed])
    } else if i == fixed + extra.len() {
        Some(owner)
    } else if i - fixed - extra.len() - 1 < child.len() {
        Some(child[i - fixed - extra.len() - 1])
    } else {
        None
    }
}

// Reproject the exposed part of a successful return hook. Slots after
// the exposed register limit belong to the hook dispatcher.
proof fn bridge_hook_edit(hidden: bool, fixed: nat, extra: Seq<Value>,
    owner: Value, cells: Seq<Value>, limit: int, edit: int, value: Value)
    requires 0 <= edit < limit <= cells.len(),
    ensures ({
        let offset = if hidden { fixed + extra.len() + 1 } else { 0 };
        let visible = cells.update(edit, value).take(limit);
        &&& bridge_slot(hidden, fixed, extra, owner, visible, offset + edit) == Some(value)
        &&& bridge_slot(hidden, fixed, extra, owner, visible, offset + limit) == None
        &&& forall |j:int| 0 <= j < limit && j != edit ==>
            #[trigger] bridge_slot(hidden, fixed, extra, owner, visible, offset + j)
                == Some(cells[j])
    }),
{}

// Consume the modeled iterator only while a caller cell is available.
// The owner represents the function value found in the guarded CALL slot.
fn restore_bridge_window(parent: &mut Vec<Value>, child: &Vec<Value>, a: usize,
                         hidden: bool, fixed: usize, extra: &Vec<Value>, owner: Value)
    requires a < old(parent).len(), old(parent)@[a as int] == owner,
    ensures
        final(parent).len() == old(parent).len(),
        forall |j:int| 0 <= j < old(parent).len() ==>
            #[trigger] final(parent)@[j] == if j <= a {
                old(parent)@[j]
            } else {
                match bridge_slot(hidden, fixed as nat, extra@, owner, child@, j - a - 1) {
                    Some(value) => value,
                    None => old(parent)@[j],
                }
            },
{
    let mut dst = a + 1;
    while dst < parent.len()
        invariant
            a < dst <= parent.len(),
            parent.len() == old(parent).len(),
            forall |j:int| 0 <= j < parent.len() ==>
                #[trigger] parent@[j] == if a < j < dst {
                    match bridge_slot(hidden, fixed as nat, extra@, owner, child@, j - a - 1) {
                        Some(value) => value,
                        None => old(parent)@[j],
                    }
                } else { old(parent)@[j] },
        decreases parent.len() - dst,
    {
        let offset = dst - a - 1;
        let value = if hidden && offset < fixed {
            Some(Nil)
        } else if hidden {
            let rest = offset - fixed;
            if rest < extra.len() {
                Some(extra[rest])
            } else if rest == extra.len() {
                Some(owner)
            } else {
                let register = rest - extra.len() - 1;
                if register < child.len() { Some(child[register]) } else { None }
            }
        } else if offset < child.len() {
            Some(child[offset])
        } else {
            None
        };
        assert(value == bridge_slot(hidden, fixed as nat, extra@, owner, child@, offset as int));
        if let Some(value) = value {
            parent.set(dst, value);
        } else {
            assert forall |j:int| dst <= j < parent.len() implies
                #[trigger] bridge_slot(hidden, fixed as nat, extra@, owner, child@, j - a - 1)
                    == None by {};
            return;
        }
        dst += 1;
    }
}

spec fn fixed_return(w:u32,n:int) -> bool {
    match tag(w) {
        70 => c_of(w)==0 && b_of(w)>0 && a_of(w)+b_of(w)-1 <= n,
        71 => true,
        72 => a_of(w)<n,
        _ => false,
    }
}

spec fn result_at(regs:Seq<Value>, w:u32, i:int) -> Value {
    if (tag(w)==70 && i < b_of(w)-1) || (tag(w)==72 && i==0) {
        regs[a_of(w)+i]
    } else { Nil }
}

spec fn placed(caller:Seq<Value>, call:u32, body:Seq<Value>, ret:u32, i:int) -> Value {
    let a=a_of(call);
    if a<=i<a+c_of(call)-1 { result_at(body,ret,i-a) }
    else if i>=a+b_of(call) { Nil }
    else { caller[i] }
}

fn return_to(caller:&mut Frame, call:Instruction, body:&Frame, ret:Instruction)
    -> (out:Result<()>)
    requires
        tag(call.0)==68, b_of(call.0)>0, c_of(call.0)>0,
        a_of(call.0)+b_of(call.0)<=old(caller).regs.len(),
        a_of(call.0)+c_of(call.0)-1<=old(caller).regs.len(),
        fixed_return(ret.0,body.regs.len() as int),
    ensures
        out.is_ok(),
        final(caller).pc==old(caller).pc,
        final(caller).constants@==old(caller).constants@,
        final(caller).code@==old(caller).code@,
        final(caller).regs.len()==old(caller).regs.len(),
        forall |i:int| 0<=i<old(caller).regs.len() ==>
            #[trigger] final(caller).regs@[i] ==
            placed(old(caller).regs@,call.0,body.regs@,ret.0,i),
{
    let a=call.a();
    let mut top=None;
    let Some(end)=result_end(&mut top,a+1,call.b()) else { return Err(()); };
    let (fixed,spill)=split_range(end,caller.regs.len());
    let limit=a+(call.c()-1);
    let mut i=0usize;
    while i<caller.regs.len()
        invariant
            fixed_return(ret.0,body.regs.len() as int),
            a==a_of(call.0),fixed==a+b_of(call.0),limit==a+c_of(call.0)-1,
            caller.pc==old(caller).pc,
            caller.constants@==old(caller).constants@,
            caller.code@==old(caller).code@,
            caller.regs.len()==old(caller).regs.len(),
            i<=caller.regs.len(),
            forall |j:int| 0<=j<i ==> #[trigger] caller.regs@[j] ==
                placed(old(caller).regs@,call.0,body.regs@,ret.0,j),
            forall |j:int| i<=j<caller.regs.len() ==>
                #[trigger] caller.regs@[j] == old(caller).regs@[j],
        decreases caller.regs.len()-i,
    {
        if i>=a && i<limit {
            let offset=i-a;
            let v=match ret.0 & 127 {
                70 if offset+1 < ret.b() => body.read(ret.a()+offset)?,
                72 if offset==0 => body.read(ret.a())?,
                _ => Nil,
            };
            caller.write(i,v)?;
        } else if i>=fixed {
            caller.write(i,Nil)?;
        }
        i+=1;
    }
    Ok(())
}

spec fn arguments(caller:Seq<Value>, call:u32, size:nat) -> Seq<Value> {
    Seq::new(size, |i:int|
        if i < b_of(call)-1 { caller[a_of(call)+1+i] } else { Nil })
}

spec fn after_body(caller:Seq<Value>, call:u32, body:&Frame, fuel:nat) -> Option<(Seq<Value>,int)> {
    trace(body.code@,body.constants@,arguments(caller,call,body.regs@.len()),0,fuel)
}

fn invoke_fixed(caller:&mut Frame, body:&mut Frame, fuel:usize) -> (out:Result<()>)
    requires
        old(caller).pc < old(caller).code.len(),
        ({
            let call=old(caller).code@[old(caller).pc as int];
            let input=old(caller).regs@;
            let run=after_body(input,call,old(body),fuel as nat);
            tag(call)==68 && b_of(call)>0 && c_of(call)>0
            && a_of(call)+b_of(call)<=input.len()
            && a_of(call)+c_of(call)-1<=input.len()
            && b_of(call)-1<=old(body).regs.len() && old(body).pc==0
            && run.is_some() && 0<=run.unwrap().1<old(body).code.len()
            && fixed_return(old(body).code@[run.unwrap().1],run.unwrap().0.len() as int)
        }),
    ensures
        out.is_ok(),
        final(caller).pc==old(caller).pc+1,
        final(caller).code@==old(caller).code@,
        final(caller).constants@==old(caller).constants@,
        final(caller).regs.len()==old(caller).regs.len(),
        ({
            let call=old(caller).code@[old(caller).pc as int];
            let input=old(caller).regs@;
            let run=after_body(input,call,old(body),fuel as nat).unwrap();
            let ret=old(body).code@[run.1];
            forall |i:int| 0<=i<input.len() ==> #[trigger] final(caller).regs@[i]
                == placed(input,call,run.0,ret,i)
        }),
{
    let call=caller.fetch()?;
    let a=call.a();
    let count=call.b()-1;
    let mut i=0usize;
    while i<body.regs.len()
        invariant
            a==a_of(call.0), count+1==b_of(call.0),
            a+count+1<=caller.regs.len(),
            i<=body.regs.len(),
            body.pc==old(body).pc,
            body.code@==old(body).code@,
            body.constants@==old(body).constants@,
            body.regs.len()==old(body).regs.len(),
            forall |j:int| 0<=j<i ==> #[trigger] body.regs@[j]
                == arguments(caller.regs@,call.0,body.regs@.len())[j],
        decreases body.regs.len()-i,
    {
        let v=if i<count { caller.read(a+1+i)? } else { Nil };
        body.write(i,v)?;
        i+=1;
    }
    assert(body.regs@ =~= arguments(caller.regs@,call.0,body.regs@.len()));
    execute(body,fuel)?;
    let ret=body.fetch()?;
    return_to(caller,call,body,ret)
}
}

#[path = "fragments/metamethod_site.rs"]
mod metamethod_site;

#[path = "fragments/bindings.rs"]
mod bindings;

mod floor;

#[path = "fragments/lowering.rs"]
mod lowering;

#[path = "fragments/constants.rs"]
mod constants;

mod opcode {
    pub(crate) use super::constants::Wire as Opcode;
}

#[path = "fragments/branch.rs"]
mod branch;

#[path = "fragments/loop_words.rs"]
mod loop_words;

#[path = "fragments/abc.rs"]
mod abc;
