//! Jump patching, register comparisons and Boolean materialization.
use super::*;

verus! {
proof fn displacement(b:u32)
    requires b <= 33554431,
    ensures tag(56u32 | (b << 7)) == 56, delta(56u32 | (b << 7)) == b-16777215,
{
    assert((56u32 | (b << 7)) & 127u32 == 56u32
        && ((56u32 | (b << 7)) >> 7) & 33554431u32 == b) by(bit_vector)
        requires b <= 33554431u32;
}

    pub(super) fn jump_word(from: usize, to: usize) -> (out: Option<u32>)
        ensures
            out.is_some() == (-16777215 <= to-from-1 <= 16777216),
            out.is_some() ==> tag(out.unwrap()) == 56 && from+1+delta(out.unwrap()) == to,
    {
        proof {
            let b = to as int - from as int - 1 + 16777215;
            if 0 <= b <= 33554431 { displacement(b as u32); }
        }
        // START RUST
        let biased = to as i128 - from as i128 - 1 + 16_777_215;
        match biased {
            0..=33_554_431 => Some(56 | ((biased as u32) << 7)),
            _ => None,
        }
        // END RUST
    }

// Also cover encodable offsets outside the stream. The validator must
// reject those even when the emitter can represent the displacement.
fn target(from:usize,to:usize,len:usize) -> (out:Option<usize>)
    requires from < len,
    ensures out == if -16777215 <= to-from-1 <= 16777216 && to < len { Some(to) } else { None },
{
    let word = jump_word(from,to)?;
    branch_target(from+1,Instruction(word).sj(),len)
}

fn patch(r:&mut Frame,to:usize) -> (out:Result<()>)
    requires
        old(r).pc < old(r).code.len(), to < old(r).code.len(),
        -16777215 <= to-old(r).pc-1 <= 16777216,
    ensures
        out.is_ok(), final(r).pc == to,
        final(r).regs@ == old(r).regs@, final(r).constants@ == old(r).constants@,
        final(r).code@ == old(r).code@.update(old(r).pc as int,final(r).code@[old(r).pc as int]),
{
    let pc = r.pc;
    let word = jump_word(pc,to).unwrap();
    r.code[pc] = word;
    step(r)
}

pub(super) open spec fn known(op:Seq<char>) -> bool {
    op=="=="@ || op=="~="@ || op=="<"@ || op=="<="@ || op==">"@ || op==">="@
}

pub(super) open spec fn holds(op:Seq<char>,x:i64,y:i64) -> bool {
    if op=="=="@ { x==y }
    else if op=="~="@ { x!=y }
    else if op=="<"@ { x<y }
    else if op=="<="@ { x<=y }
    else if op==">"@ { x>y }
    else { x>=y }
}

spec fn form(t:u32,x:u8,y:u8,k:bool) -> u32 {
    t | ((x as u32) << 7) | ((k as u32) << 15) | ((y as u32) << 16)
}

pub(super) closed spec fn relation_word(op:Seq<char>,a:u8,b:u8,jump:bool) -> u32 {
    let k = (op == "~="@) != jump;
    if op=="=="@ || op=="~="@ { form(57,a,b,k) }
    else if op=="<"@ { form(58,a,b,k) }
    else if op=="<="@ { form(59,a,b,k) }
    else if op==">"@ { form(58,b,a,k) }
    else { form(59,b,a,k) }
}

    pub(super) fn relation(op: &str, a: u8, b: u8, jump_on_true: bool) -> (out: Option<u32>)
        ensures out.is_some() == known(op@),
            out.is_some() ==> out.unwrap() == relation_word(op@,a,b,jump_on_true),
    {
        // START RUST
        let (tag, x, y) = if op == "==" || op == "~=" {
            (57, a, b)
        } else if op == "<" {
            (58, a, b)
        } else if op == "<=" {
            (59, a, b)
        } else if op == ">" {
            (58, b, a)
        } else if op == ">=" {
            (59, b, a)
        } else {
            return None;
        };
        let k = (op == "~=") ^ jump_on_true;
        Some(tag | ((x as u32) << 7) | ((k as u32) << 15) | ((y as u32) << 16))
        // END RUST
    }

    pub(super) fn boolean_words(dest: u8) -> (out: [u32; 3])
        ensures tag(out[0]) == 56, delta(out[0]) == 1,
            tag(out[1]) == 6, a_of(out[1]) == dest,
            tag(out[2]) == 7, a_of(out[2]) == dest,
    {
        proof {
            assert(56u32 | (1u32 << 31) == 56u32 | (16777216u32 << 7)) by(bit_vector);
            displacement(16777216);
            let f = 6u32 | ((dest as u32) << 7);
            let t = 7u32 | ((dest as u32) << 7);
            assert(f & 127u32 == 6u32 && t & 127u32 == 7u32 &&
                (f >> 7) & 255u32 == dest as u32 && (t >> 7) & 255u32 == dest as u32)
                by(bit_vector)
                requires f == 6u32 | ((dest as u32) << 7), t == 7u32 | ((dest as u32) << 7);
        }
        // START RUST
        let a = (dest as u32) << 7;
        [56 | (1 << 31), 6 | a, 7 | a]
        // END RUST
    }

proof fn form_fields(t:u32,x:u8,y:u8,k:bool)
    requires t < 128,
    ensures
        tag(form(t,x,y,k)) == t, a_of(form(t,x,y,k)) == x, b_of(form(t,x,y,k)) == y, c_of(form(t,x,y,k)) == 0,
        (form(t,x,y,k) & (1u32 << 15) != 0) == k,
{
    let w = form(t,x,y,k);
    assert(w & 127u32 == t && (w >> 7) & 255u32 == x as u32
        && (w >> 16) & 255u32 == y as u32 && (w >> 24) & 255u32 == 0u32 && (w & (1u32 << 15) != 0u32) == k) by(bit_vector)
        requires t < 128u32,
            w == t | ((x as u32) << 7) | ((k as u32) << 15) | ((y as u32) << 16);
}

proof fn conditional(op:Seq<char>,a:u8,b:u8,on:bool,
                     regs:Seq<Value>,constants:Seq<Value>,code:Seq<u32>,pc:int)
    requires
        known(op), a < regs.len(), b < regs.len(), regs[a as int] is Int, regs[b as int] is Int,
        0 <= pc, pc+2 < code.len(), tag(code[pc+1]) == 56,
        0 <= pc+2+delta(code[pc+1]) < code.len(),
    ensures ({
        let word = relation_word(op,a,b,on);
        let take = holds(op,regs[a as int]->Int_0,regs[b as int]->Int_0) == on;
        valid(word,regs,constants,pc,code)
        && update(word,regs,constants,code,pc) == regs
        && next_pc(word,pc,regs,constants,code) == if take { pc+2+delta(code[pc+1]) } else { pc+2 }
    }),
{
    reveal_strlit("==");
    reveal_strlit("~=");
    assert("=="@ != "~="@) by { assert("=="@[0] != "~="@[0]); }
    let k = (op == "~="@) != on;
    form_fields(57,a,b,k);
    form_fields(58,a,b,k);
    form_fields(59,a,b,k);
    form_fields(58,b,a,k);
    form_fields(59,b,a,k);
}

// Run the generated condition through both dispatches. The destination
// may alias either source. No branch decision is supplied by the caller.
fn boolean_expression(r:&mut Frame,op:&str,a:u8,b:u8,dest:u8,continuation:u32) -> (out:Result<()>)
    requires
        known(op@), old(r).pc == old(r).code.len(), old(r).pc+5 <= usize::MAX,
        a < old(r).regs.len(), b < old(r).regs.len(), dest < old(r).regs.len(),
        old(r).regs@[a as int] is Int, old(r).regs@[b as int] is Int,
    ensures
        out.is_ok(), final(r).pc == old(r).pc+4, final(r).pc+1 == final(r).code.len(),
        final(r).code@[final(r).pc as int] == continuation,
        forall |i:int| 0 <= i < old(r).code.len() ==>
            #[trigger] final(r).code@[i] == old(r).code@[i],
        final(r).constants@ == old(r).constants@,
        final(r).regs@ == old(r).regs@.update(dest as int,
            Bool(holds(op@,old(r).regs@[a as int]->Int_0,old(r).regs@[b as int]->Int_0))),
{
    let word = relation(op,a,b,true).unwrap();
    let tail = boolean_words(dest);
    r.code.push(word);
    r.code.push(tail[0]);
    r.code.push(tail[1]);
    r.code.push(tail[2]);
    r.code.push(continuation);
    proof {
        conditional(op@,a,b,true,r.regs@,r.constants@,r.code@,r.pc as int);
    }
    step(r)?;
    step(r)
}

// For NOT of a ready integer comparison, the compiler first materializes
// the Boolean after moving the right operand into the destination,
// then negates it there. For a pair of
// NOTs around a comparison it uses the original Boolean and emits no NOT.
fn negated_comparison(
    r: &mut Frame, op: &str, a: u8, b: u8, dest: u8, double: bool, continuation: u32,
) -> (out: Result<()>)
    requires
        known(op@), old(r).pc == old(r).code.len(), old(r).pc + 7 <= usize::MAX,
        a < old(r).regs.len(), b < old(r).regs.len(), dest < old(r).regs.len(),
        old(r).regs@[a as int] is Int, old(r).regs@[b as int] is Int,
        a != dest || a == b,
    ensures
        out.is_ok(),
        final(r).pc == old(r).pc + if double { 5int } else { 6int },
        final(r).pc + 1 == final(r).code.len(),
        final(r).code@[final(r).pc as int] == continuation,
        final(r).constants@ == old(r).constants@,
        ({
            let before = old(r).regs@;
            let pred = holds(op@, before[a as int]->Int_0, before[b as int]->Int_0);
            &&& ({
                let load = final(r).code@[old(r).pc as int];
                tag(load) == 0 && a_of(load) == dest && b_of(load) == b
            })
            &&& final(r).regs@ == before.update(dest as int, Bool(if double { pred } else { !pred }))
            &&& (!double ==> ({
                let instruction = final(r).code@[old(r).pc + 5];
                tag(instruction) == 51 && a_of(instruction) == dest && b_of(instruction) == dest
            }))
        }),
{
    let pc = r.pc;
    let ghost before = r.regs@;
    let ghost pred = holds(op@, before[a as int]->Int_0, before[b as int]->Int_0);
    let copy = abc::encode(0, dest, b, 0, false);
    r.code.push(copy);
    step(r)?;
    assert(r.regs@[a as int] == before[a as int]);
    assert(r.regs@[dest as int] == before[b as int]);
    if double {
        boolean_expression(r, op, a, dest, dest, continuation)?;
    } else {
        let not_word = abc::encode(51, dest, dest, 0, false);
        boolean_expression(r, op, a, dest, dest, not_word)?;
        r.code.push(continuation);
        step(r)?;
        assert(r.code@[pc + 5] == not_word);
    }
    assert(r.code@[pc as int] == copy);
    assert(r.regs@ =~= before.update(dest as int, Bool(if double { pred } else { !pred })));
    Ok(())
}

}

verus! {
pub(super) open spec fn ordered_op(op: Seq<char>, swap: bool) -> Seq<char> {
    if !swap { op } else if op == "<"@ { ">"@ } else if op == "<="@ { ">="@ }
    else if op == ">"@ { "<"@ } else if op == ">="@ { "<="@ } else { op }
}

proof fn ordered(op:Seq<char>,out:Seq<char>,swap:bool,x:i64,y:i64)
    requires known(op),
        out == if !swap { op } else if op=="<"@ { ">"@ } else if op=="<="@ { ">="@ }
            else if op==">"@ { "<"@ } else if op==">="@ { "<="@ } else { op },
    ensures known(out), holds(out,x,y) == if swap { holds(op,y,x) } else { holds(op,x,y) },
{
    reveal_strlit("==");
    reveal_strlit("~=");
    reveal_strlit("<");
    reveal_strlit(">");
    reveal_strlit("<=");
    reveal_strlit(">=");
    assert("=="@[0] != "<="@[0]);
    assert("=="@[0] != ">="@[0]);
    assert("~="@[0] != "<="@[0]);
    assert("~="@[0] != ">="@[0]);
    assert("<="@[0] != ">="@[0]);
    assert("<"@[0] != ">"@[0]);
}

    pub(super) fn comparison_order(op: &str, swap: bool) -> (out: &str)
        requires known(op@),
        ensures known(out@), out@ == ordered_op(op@, swap),
            (op@=="=="@ || op@=="~="@) ==> out@ == op@,
            forall |x:i64,y:i64| #[trigger] holds(out@,x,y) ==
                if swap { holds(op@,y,x) } else { holds(op@,x,y) },
    {
        proof {
            let result = if !swap { op@ } else if op@=="<"@ { ">"@ } else if op@=="<="@ { ">="@ }
                else if op@==">"@ { "<"@ } else if op@==">="@ { "<="@ } else { op@ };
            assert forall |x:i64,y:i64| #[trigger] holds(result,x,y) ==
                if swap { holds(op@,y,x) } else { holds(op@,x,y) } by {
                ordered(op@,result,swap,x,y);
            }
            ordered(op@,result,swap,0,0);
        }
        // START RUST
        if !swap {
            op
        } else if op == "<" {
            ">"
        } else if op == "<=" {
            ">="
        } else if op == ">" {
            "<"
        } else if op == ">=" {
            "<="
        } else {
            op
        }
        // END RUST
    }

pub(super) open spec fn small_tag(op:Seq<char>) -> u32 {
    if op=="=="@ || op=="~="@ { 61 }
    else if op=="<"@ { 62 }
    else if op=="<="@ { 63 }
    else if op==">"@ { 64 }
    else { 65 }
}

spec fn encoded(t:u32,a:u8,b:u32,k:bool,f:bool) -> u32 {
    t | ((a as u32) << 7) | ((k as u32) << 15) | (b << 16) | ((f as u32) << 24)
}

proof fn decoded(t:u32,a:u8,b:u32,k:bool,f:bool)
    requires 60 <= t <= 65, b <= 255,
    ensures ({
        let w = encoded(t,a,b,k,f);
        tag(w)==t && a_of(w)==a && b_of(w)==b && c_of(w)==f as int
        && (w & (1u32 << 15) != 0) == k
    }),
{
    let w = encoded(t,a,b,k,f);
    assert(w & 127u32 == t && (w >> 7) & 255u32 == a as u32
        && (w >> 16) & 255u32 == b && (w >> 24) & 255u32 == f as u32
        && (w & (1u32 << 15) != 0u32) == k) by(bit_vector)
        requires t < 128u32, b <= 255u32,
            w == t | ((a as u32) << 7) | ((k as u32) << 15) | (b << 16) | ((f as u32) << 24);
}

    pub(super) fn compare_small(op: &str, reg: u8, n: i64, float: bool, jump: bool) -> (out: Option<u32>)
        ensures out.is_some() == (known(op@) && -127 <= n <= 128),
            out.is_some() ==> ({
                let w = out.unwrap();
                tag(w)==small_tag(op@) && a_of(w)==reg && b_of(w)-127==n && c_of(w)==float as int
                && (w & (1u32 << 15) != 0) == ((op@=="~="@) != jump)
            }),
    {
        proof {
            if -127 <= n <= 128 {
                decoded(small_tag(op@),reg,(n+127) as u32,(op@=="~="@) != jump,float);
            }
        }
        // START RUST
        let tag = if op == "==" || op == "~=" {
            61
        } else if op == "<" {
            62
        } else if op == "<=" {
            63
        } else if op == ">" {
            64
        } else if op == ">=" {
            65
        } else {
            return None;
        };
        let b = match n {
            -127..=128 => (n + 127) as u32,
            _ => return None,
        };
        let k = (op == "~=") ^ jump;
        let base = tag | ((reg as u32) << 7) | ((k as u32) << 15);
        Some(base | (b << 16) | ((float as u32) << 24))
        // END RUST
    }

    pub(super) fn compare_pool(op: &str, reg: u8, index: u8, jump: bool) -> (out: Option<u32>)
        ensures out.is_some() == (op@=="=="@ || op@=="~="@),
            out.is_some() ==> ({
                let w = out.unwrap();
                tag(w)==60 && a_of(w)==reg && b_of(w)==index && c_of(w)==0
                && (w & (1u32 << 15) != 0) == ((op@=="~="@) != jump)
            }),
    {
        proof {
            form_fields(60,reg,index,(op@=="~="@) != jump);
        }
        // START RUST
        if op != "==" && op != "~=" {
            return None;
        }
        let k = (op == "~=") ^ jump;
        Some(60 | ((reg as u32) << 7) | ((k as u32) << 15) | ((index as u32) << 16))
        // END RUST
    }

// Execute either an immediate test or a constant equality against a
// patched forward or backward target. Fallthrough remains in bounds.
fn compare_branch(r:&mut Frame,op:&str,swap:bool,reg:u8,n:i64,index:Option<u8>,float:bool,jump:bool,target:usize)
    -> (out:Result<()>)
    requires
        known(op@), old(r).pc+2 < old(r).code.len(), target < old(r).code.len(),
        -16777215 <= target-old(r).pc-2 <= 16777216,
        reg < old(r).regs.len(), old(r).regs@[reg as int] is Int,
        match index {
            None => -127 <= n <= 128,
            Some(i) => !float && (op@=="=="@ || op@=="~="@) && i < old(r).constants.len()
                && old(r).constants@[i as int] == Value::Int(n),
        },
    ensures
        out.is_ok(), final(r).regs@ == old(r).regs@,
        final(r).constants@ == old(r).constants@,
        ({
            let pc = old(r).pc as int;
            let w = final(r).code@[pc];
            let branch = final(r).code@[pc + 1];
            &&& final(r).code@ == old(r).code@.update(pc, w).update(pc + 1, branch)
            &&& tag(branch) == 56 && pc + 2 + delta(branch) == target
            &&& a_of(w) == reg && c_of(w) == float as int
            &&& (w & (1u32 << 15) != 0) == ((op@ == "~="@) != jump)
            &&& match index {
                None => tag(w) == small_tag(ordered_op(op@, swap)) && b_of(w) - 127 == n,
                Some(i) => tag(w) == 60 && b_of(w) == i,
            }
        }),
        ({
            let x = old(r).regs@[reg as int]->Int_0;
            let value = if swap { holds(op@,n,x) } else { holds(op@,x,n) };
            final(r).pc == if value == jump { target as int } else { old(r).pc+2 }
        }),
{
    let ordered = comparison_order(op,swap);
    let word = match index {
        None => compare_small(ordered,reg,n,float,jump).unwrap(),
        Some(i) => compare_pool(ordered,reg,i,jump).unwrap(),
    };
    let pc = r.pc;
    r.code[pc] = word;
    r.code[pc+1] = jump_word(pc+1,target).unwrap();
    proof {
        reveal_strlit("==");
        reveal_strlit("~=");
        assert("=="@ != "~="@) by { assert("=="@[0] != "~="@[0]); }
        let x = r.regs@[reg as int]->Int_0;
        assert((compare(word,r.regs@,r.constants@) == (word & (1u32 << 15) != 0))
            == (holds(ordered@,x,n) == jump));
    }
    step(r)
}

// A source if-condition branches on false. The immediate path wins
// even when the same integer has an existing short pool entry.
fn lower_local_integer_condition(
    r: &mut Frame, op: &str, swap: bool, reg: u8, n: i64, pool_index: u8, skip: usize,
) -> (out: Result<()>)
    requires
        known(op@), old(r).pc + 2 < old(r).code.len(), skip < old(r).code.len(),
        -16777215 <= skip - old(r).pc - 2 <= 16777216,
        reg < old(r).regs@.len(), old(r).regs@[reg as int] is Int,
        !(-127 <= n <= 128) ==> (op@ == "=="@ || op@ == "~="@)
            && pool_index < old(r).constants@.len()
            && old(r).constants@[pool_index as int] == Value::Int(n),
    ensures
        out.is_ok(), final(r).regs@ == old(r).regs@,
        final(r).constants@ == old(r).constants@,
        ({
            let pc = old(r).pc as int;
            let w = final(r).code@[pc];
            let branch = final(r).code@[pc + 1];
            let x = old(r).regs@[reg as int]->Int_0;
            let value = if swap { holds(op@, n, x) } else { holds(op@, x, n) };
            &&& final(r).pc == if value { pc + 2 } else { skip as int }
            &&& final(r).code@ == old(r).code@.update(pc, w).update(pc + 1, branch)
            &&& tag(branch) == 56 && pc + 2 + delta(branch) == skip
            &&& a_of(w) == reg && c_of(w) == 0
            &&& (w & (1u32 << 15) != 0) == (op@ == "~="@)
            &&& if -127 <= n <= 128 {
                tag(w) == small_tag(ordered_op(op@, swap)) && b_of(w) - 127 == n
            } else {
                tag(w) == 60 && b_of(w) == pool_index
            }
        }),
{
    let index = if -127 <= n && n <= 128 { None } else { Some(pool_index) };
    compare_branch(r, op, swap, reg, n, index, false, false, skip)
}

// GETUPVAL loads the current captured value into scratch. EQK reads
// the literal directly from the pool, so no second temporary is written.
fn upvalue_scalar_pool_branch(
    r: &mut Frame, upvalues: &[Value], id: u8, scratch: u8, key: u8,
    op: &str, jump_on_true: bool, target: usize,
) -> (out: Result<()>)
    requires
        op@ == "=="@ || op@ == "~="@,
        id < upvalues@.len(), scratch < old(r).regs@.len(), key < old(r).constants@.len(),
        match old(r).constants@[key as int] {
            Value::Text(..) | Value::Nil | Value::Bool(_) | Value::Int(_) => true,
            _ => false,
        },
        old(r).pc + 3 < old(r).code.len(), target < old(r).code.len(),
        -16777215 <= target - old(r).pc - 3 <= 16777216,
    ensures
        out.is_ok(),
        final(r).regs@ == old(r).regs@.update(scratch as int, upvalues@[id as int]),
        final(r).constants@ == old(r).constants@,
        ({
            let pc = old(r).pc as int;
            let load = final(r).code@[pc];
            let test = final(r).code@[pc + 1];
            let jump = final(r).code@[pc + 2];
            let equal = upvalues@[id as int] == old(r).constants@[key as int];
            let value = if op@ == "~="@ { !equal } else { equal };
            &&& tag(load) == 9 && a_of(load) == scratch && b_of(load) == id
            &&& tag(test) == 60 && a_of(test) == scratch && b_of(test) == key
            &&& (test & (1u32 << 15) != 0) == ((op@ == "~="@) != jump_on_true)
            &&& tag(jump) == 56 && pc + 3 + delta(jump) == target
            &&& final(r).pc == if value == jump_on_true { target as int } else { pc + 3 }
        }),
{
    let pc = r.pc;
    r.code[pc] = abc::encode(9, scratch, id, 0, false);
    r.code[pc + 1] = compare_pool(op, scratch, key, jump_on_true).unwrap();
    r.code[pc + 2] = jump_word(pc + 2, target).unwrap();
    let load = r.fetch()?;
    r.write(load.a(), upvalues[load.b()])?;
    let compare = r.fetch()?;
    if (r.read(compare.a())? == r.constant(compare.b())?) == compare.k() {
        r.next_jump()
    } else {
        r.jump(1)
    }
}

// The EQK decoder passes the pool operand directly to prepare_binary.
// Abstract its ready numeric equality as an input so the same branch
// and scratch guarantees apply to fractional and out-of-range floats.
fn upvalue_numeric_pool_branch(
    r: &mut Frame, upvalues: &[Value], id: u8, scratch: u8, key: u8,
    op: &str, equal: bool, target: usize,
) -> (out: Result<()>)
    requires
        op@ == "=="@ || op@ == "~="@,
        id < upvalues@.len(), scratch < old(r).regs@.len(), key < old(r).constants@.len(),
        old(r).pc + 3 < old(r).code.len(), target < old(r).code.len(),
        -16777215 <= target - old(r).pc - 3 <= 16777216,
    ensures
        out.is_ok(),
        final(r).regs@ == old(r).regs@.update(scratch as int, upvalues@[id as int]),
        final(r).constants@ == old(r).constants@,
        ({
            let pc = old(r).pc as int;
            let load = final(r).code@[pc];
            let test = final(r).code@[pc + 1];
            let jump = final(r).code@[pc + 2];
            let value = if op@ == "~="@ { !equal } else { equal };
            &&& tag(load) == 9 && a_of(load) == scratch && b_of(load) == id
            &&& tag(test) == 60 && a_of(test) == scratch && b_of(test) == key && c_of(test) == 0
            &&& (test & (1u32 << 15) != 0) == (op@ == "~="@)
            &&& tag(jump) == 56 && pc + 3 + delta(jump) == target
            &&& final(r).pc == if value { pc + 3 } else { target as int }
        }),
{
    let pc = r.pc;
    r.code[pc] = abc::encode(9, scratch, id, 0, false);
    r.code[pc + 1] = compare_pool(op, scratch, key, false).unwrap();
    r.code[pc + 2] = jump_word(pc + 2, target).unwrap();
    let load = r.fetch()?;
    r.write(load.a(), upvalues[load.b()])?;
    let compare = r.fetch()?;
    if equal == compare.k() {
        r.next_jump()
    } else {
        r.jump(1)
    }
}

// Both numeric immediate types use one capture scratch slot.
// Within the signed-byte range, an integral float has the same exact
// mathematical value as the encoded signed integer.
fn upvalue_numeric_immediate_branch(
    r: &mut Frame, upvalues: &[Value], id: u8, scratch: u8, literal: i64,
    op: &str, swap: bool, float: bool, target: usize,
) -> (out: Result<()>)
    requires
        known(op@), id < upvalues@.len(), scratch < old(r).regs@.len(),
        upvalues@[id as int] is Int, -127 <= literal <= 128,
        old(r).pc + 3 < old(r).code.len(), target < old(r).code.len(),
        -16777215 <= target - old(r).pc - 3 <= 16777216,
    ensures
        out.is_ok(), final(r).constants@ == old(r).constants@,
        final(r).regs@ == old(r).regs@.update(scratch as int, upvalues@[id as int]),
        ({
            let pc = old(r).pc as int;
            let load = final(r).code@[pc];
            let cmp = final(r).code@[pc + 1];
            let branch = final(r).code@[pc + 2];
            let x = upvalues@[id as int]->Int_0;
            let predicate = if swap { holds(op@, literal, x) } else { holds(op@, x, literal) };
            &&& tag(load) == 9 && a_of(load) == scratch && b_of(load) == id
            &&& tag(cmp) == small_tag(ordered_op(op@, swap))
            &&& a_of(cmp) == scratch && b_of(cmp) - 127 == literal && c_of(cmp) == float as int
            &&& tag(branch) == 56 && pc + 3 + delta(branch) == target
            &&& final(r).pc == if predicate { pc + 3 } else { target as int }
        }),
{
    let pc = r.pc;
    r.code.set(pc, abc::encode(9, scratch, id, 0, false));
    let load = r.fetch()?;
    r.write(load.a(), upvalues[load.b()])?;
    compare_branch(r, op, swap, scratch, literal, None, float, false, target)
}

// Pool ordinal 255 remains eligible; 256 and above must use the
// ordinary register lowering unless the literal uses an immediate.
fn captured_comparison_form(immediate: Option<i64>, equality: bool, index: usize)
    -> (form: u8)
    requires immediate.is_some() ==> -127 <= immediate.unwrap() <= 128,
    ensures form == if immediate.is_some() { 1u8 }
        else if equality && index <= 255 { 2u8 } else { 0u8 },
{
    if immediate.is_some() { 1 } else if equality && index <= 255 { 2 } else { 0 }
}

}

verus! {
// For a local left operand the compiler selects TEST when the result
// already lives there, TESTSET otherwise. The fallback MOVE may read
// either input, including the destination, which must still be untouched.
fn short_circuit(r:&mut Frame,left:u8,right:u8,dest:u8,is_or:bool,
                 test:u32,copy:u32,continuation:u32) -> (out:Result<()>)
    requires
        old(r).pc==old(r).code.len(), old(r).pc+4<=usize::MAX,
        left<old(r).regs.len(),right<old(r).regs.len(),dest<old(r).regs.len(),
        tag(test) == if left == dest { 66u32 } else { 67u32 },
        a_of(test) == dest, b_of(test) == if left == dest { 0 } else { left as int },
        (test & 32768u32 != 0) == is_or,
        tag(copy) == 0, a_of(copy) == dest, b_of(copy) == right,
    ensures
        out.is_ok(), final(r).pc==old(r).pc+3, final(r).pc+1==final(r).code.len(),
        final(r).code@[final(r).pc as int]==continuation,
        final(r).constants@==old(r).constants@,
        final(r).regs@==old(r).regs@.update(dest as int,
            if live(old(r).regs@[left as int])==is_or {old(r).regs@[left as int]}
            else {old(r).regs@[right as int]}),
{
    let pc=r.pc;
    let skip=jump_word(pc+1,pc+3).unwrap();
    r.code.push(test);
    r.code.push(skip);
    r.code.push(copy);
    r.code.push(continuation);
    let ghost before=r.regs@;
    proof {
        assert((1u32 << 15) == 32768u32) by (bit_vector);
        assert(taken(test,before)==(live(before[left as int])==is_or));
    }
    step(r)?;
    if r.pc==pc+2 {
        assert(r.regs@==before);
        step(r)?;
    } else if left==dest {
        assert(before.update(dest as int,before[left as int]) =~= before);
    }
    Ok(())
}

// Lua's logical operators select an operand value. Their
// condition tests truth separately and preserves that value.
spec fn logical_value(left: Value, right: Value, is_or: bool) -> Value {
    if live(left) == is_or { left } else { right }
}

spec fn logical_truth(left: Value, right: Value, is_or: bool) -> bool {
    if is_or { live(left) || live(right) } else { live(left) && live(right) }
}

// Compose the logical value with condition's non-comparison TEST and
// a fixed single-result return in either arm. The true arm returns the
// computed value (already in a local); the false arm returns a local.
fn logical_condition_return(
    r: &mut Frame, left: u8, right: u8, dest: u8, fallback: u8, is_or: bool,
) -> (out: Result<Value>)
    requires
        old(r).pc == old(r).code.len(), old(r).pc + 7 <= usize::MAX,
        left < old(r).regs.len(), right < old(r).regs.len(),
        dest < old(r).regs.len(), fallback < old(r).regs.len(), fallback != dest,
    ensures
        out.is_ok(),
        ({
            let before = old(r).regs@;
            let selected = logical_value(before[left as int], before[right as int], is_or);
            let truth = logical_truth(before[left as int], before[right as int], is_or);
            let pc = old(r).pc as int;
            &&& live(selected) == truth
            &&& final(r).regs@ == before.update(dest as int, selected)
            &&& final(r).constants@ == old(r).constants@
            &&& final(r).pc == if truth { pc + 6 } else { pc + 7 }
            &&& out == Ok(if truth { selected } else { before[fallback as int] })
            &&& tag(final(r).code@[pc + 5]) == 72 && a_of(final(r).code@[pc + 5]) == dest
            &&& b_of(final(r).code@[pc + 5]) == 2
            &&& tag(final(r).code@[pc + 6]) == 72 && a_of(final(r).code@[pc + 6]) == fallback
            &&& b_of(final(r).code@[pc + 6]) == 2
        }),
{
    let pc = r.pc;
    let test = if left == dest { abc::encode(66, dest, 0, 0, is_or) }
        else { abc::encode(67, dest, left, 0, is_or) };
    let copy = abc::encode(0, dest, right, 0, false);
    let condition = abc::encode(66, dest, 0, 0, false);
    let ghost before = r.regs@;
    short_circuit(r, left, right, dest, is_or, test, copy, condition)?;
    r.code.push(jump_word(pc + 4, pc + 6).unwrap());
    r.code.push(abc::encode(72, dest, 2, 0, false));
    r.code.push(abc::encode(72, fallback, 2, 0, false));
    proof {
        assert((1u32 << 15) == 32768u32) by (bit_vector);
        assert(taken(condition, r.regs@) == !live(r.regs@[dest as int]));
        assert(r.regs@[dest as int] == logical_value(before[left as int], before[right as int], is_or));
    }
    step(r)?;
    let ret = r.fetch()?;
    r.read(ret.a())
}

}
