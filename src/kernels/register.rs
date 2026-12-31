//! Kernels proved by verification/register.rs.
#[cfg(verus_keep_ghost)]
use super::*;
#[cfg(not(verus_keep_ghost))]
use crate::opcode::Opcode;

#[cfg_attr(verus_keep_ghost, verus_spec(out =>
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
))]
pub(crate) fn primitive_integer(op: Opcode, x: i64, y: i64) -> Option<i64> {
    match op {
        Opcode::Add | Opcode::Addi | Opcode::Addk => Some(x.wrapping_add(y)),
        Opcode::Sub | Opcode::Subk => Some(x.wrapping_sub(y)),
        Opcode::Mul | Opcode::Mulk => Some(x.wrapping_mul(y)),
        _ => None,
    }
}
