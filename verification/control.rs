//! Mathematical PC transitions for Lua 5.5 jumps and paired loops.
//! The separate opcode checks for forbidden destinations still apply.
use vstd::prelude::*;

verus! {
    // A forward branch may not land at len. A backward branch may reach 0.
    // This model takes the absolute distance after decoding the offset.
    fn branch(next: usize, backward: bool, distance: usize, len: usize) -> (result: Option<usize>)
        ensures ({
            let pc = if backward {
                next as int - distance as int
            } else {
                next as int + distance as int
            };
            match result {
                Some(target) => 0 <= pc < len && target as int == pc,
                None => pc < 0 || pc >= len,
            }
        }),
    {
        if backward {
            if distance <= next && next - distance < len {
                Some(next - distance)
            } else {
                None
            }
        } else if next < len && distance < len - next {
            Some(next + distance)
        } else {
            None
        }
    }

    proof fn signed_jump(pc: int, ax: int, len: int)
        requires 0 <= pc < len, 0 <= ax < 33554432,
        ensures
            -16777215 <= ax - 16777215 <= 16777216,
            (0 <= pc + 1 + (ax - 16777215) < len)
                <==> (16777214 - pc <= ax < len + 16777214 - pc),
    {}

    // The empty-body case has bx=0; its first executed instruction is
    // FORLOOP itself, or TFORCALL in a generic loop.
    proof fn loop_edges(head: int, bx: int, tail: int, back: int, generic: bool, len: int)
        requires
            0 <= head, 0 <= bx,
            back == bx + (if generic { 2int } else { 1int }),
            tail - back == head,
            tail + 1 < len,
        ensures
            head < tail < len,
            tail + 1 - back == head + 1,
            head < tail + 1 - back <= tail,
            generic ==> head < head + 1 + bx == tail - 1,
            !generic ==> head + 1 + bx + 1 == tail + 1,
    {}
}
