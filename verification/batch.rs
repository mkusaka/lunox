//! Register update arithmetic for every legal batch length.
//! Each visit computes the next iteration's index modulo 2^64 and updates
//! the accumulator in the same ring. Only the last accumulator is observed.
//! This assumes the optimizer has already selected a valid update and no
//! hooks or aliases can change the operands or observe intermediate writes.
use vstd::prelude::*;

verus! {
enum Update {
    AddIndex,
    Add(i64),
    Index(i64),
    Constant(i64),
}

spec fn modulus() -> int { 18446744073709551616 }

#[verifier::opaque]
spec fn visit(op: &Update, value:int, index:int, step:int, n:int) -> int
    decreases n
{
    if n <= 0 { value % modulus() }
    else {
        let old = visit(op,value,index,step,n-1);
        let i = (index + (n-1)*step) % modulus();
        match *op {
            Update::AddIndex => (old + i) % modulus(),
            Update::Add(d) => (old + d) % modulus(),
            Update::Index(d) => (i + d) % modulus(),
            Update::Constant(c) => c as int % modulus(),
        }
    }
}

spec fn closed(op:&Update, value:int, index:int, step:int, n:int) -> int {
    match *op {
        Update::AddIndex => value + index*n + step*(n*(n-1)/2),
        Update::Add(d) => value + n*d,
        Update::Index(d) => index + step*(n-1) + d,
        Update::Constant(c) => c as int,
    }
}

proof fn triangular(n:int)
    ensures (n-1)*(n-2)/2 + (n-1) == n*(n-1)/2,
{
    assert(n*(n-1)==(n-1)*(n-2)+2*(n-1)) by(nonlinear_arith);
}

proof fn mod_add(x:int,y:int)
    ensures (x%modulus() + y%modulus())%modulus() == (x+y)%modulus(),
            (x%modulus() + y)%modulus() == (x+y)%modulus(),
{}

proof fn mul_add(x:i64,y:i64,z:i64)
    ensures x.wrapping_add(y.wrapping_mul(z)) as int % modulus()
            == (x as int + y as int * z as int) % modulus(),
{
    mod_add(x as int,y as int*z as int);
    mod_add(x as int,y.wrapping_mul(z) as int);
    assert(y.wrapping_mul(z) as int % modulus() == (y as int*z as int) % modulus());
    assert(x.wrapping_add(y.wrapping_mul(z)) as int % modulus()
            == (x as int + y.wrapping_mul(z) as int) % modulus());
}

// Induct on visits, separately from the concrete width bound on n.
proof fn fold(op:&Update, value:int, index:int, step:int, n:int)
    requires n >= 1,
    ensures visit(op,value,index,step,n)==closed(op,value,index,step,n)%modulus(),
    decreases n,
{
    if n == 1 {
        reveal_with_fuel(visit,2);
        mod_add(value,index);
        match *op {
            Update::Add(d) => { mod_add(value,d as int); }
            Update::Index(d) => { mod_add(index,d as int); }
            _ => {}
        }
        return;
    }
    fold(op,value,index,step,n-1);
    reveal_with_fuel(visit,1);
    match *op {
        Update::AddIndex => {
            mod_add(closed(op,value,index,step,n-1),index+(n-1)*step);
            triangular(n);
            assert(value + index*(n-1) + step*((n-1)*(n-2)/2) + index + (n-1)*step
                  == value + index*n + step*(n*(n-1)/2)) by(nonlinear_arith)
                requires (n-1)*(n-2)/2 + (n-1) == n*(n-1)/2;
        }
        Update::Add(d) => {
            mod_add(value+(n-1)*d,d as int);
            assert(value+(n-1)*d+d==value+n*d) by(nonlinear_arith);
        }
        Update::Index(d) => {
            mod_add(index+(n-1)*step,d as int);
            assert((n-1)*step==step*(n-1)) by(nonlinear_arith);
        }
        Update::Constant(_) => {}
    }
}

// Relate each sequence of wrapping operations to its closed form.
proof fn equivalence(op:&Update, value:i64, index:i64, step:i64, n:i64)
    requires 1 <= n <= 1024, 0 <= n*(n-1) <= 1047552,
    ensures
        ({
            let k=(n-1) as i64;
            let t=(n*(n-1)/2) as i64;
            match *op {
                Update::AddIndex => value.wrapping_add(index.wrapping_mul(n)).wrapping_add(step.wrapping_mul(t)),
                Update::Add(d) => value.wrapping_add(n.wrapping_mul(d)),
                Update::Index(d) => index.wrapping_add(step.wrapping_mul(k)).wrapping_add(d),
                Update::Constant(c) => c,
            }
        }) as int % modulus() == closed(op,value as int,index as int,step as int,n as int)%modulus(),
{
    match *op {
        Update::AddIndex => {
            let t=(n*(n-1)/2) as i64;
            let subtotal=value.wrapping_add(index.wrapping_mul(n));
            mul_add(value,index,n);
            mul_add(subtotal,step,t);
            mod_add(subtotal as int,step*t);
            mod_add(value+index*n,step*t);
        }
        Update::Add(d) => { mul_add(value,n,d); }
        Update::Index(d) => {
            let k=(n-1) as i64;
            let last=index.wrapping_add(step.wrapping_mul(k));
            mul_add(index,step,k);
            mod_add(last as int,d as int);
            mod_add(index+step*k,d as int);
            assert(last.wrapping_add(d) as int % modulus() == (last+d)%modulus());
        }
        Update::Constant(_) => {}
    }
}

impl Update {
    fn batch(&self, value: i64, index: i64, step: i64, n: i64) -> (result: i64)
        requires 1 <= n <= 1024,
        ensures result as int % modulus() == visit(self,value as int,index as int,step as int,n as int),
    {
        proof {
            fold(self,value as int,index as int,step as int,n as int);
            assert(0 <= n*(n-1) <= 1047552) by(nonlinear_arith) requires 1 <= n <= 1024;
            equivalence(self,value,index,step,n);
        }
        // START RUST
        match *self {
            Self::AddIndex => {
                // The triangle fits in i64 since batches contain at most
                // 1024 steps. Reduce modulo 2^64 after dividing by two.
                let triangle = n * (n - 1) / 2;
                value
                    .wrapping_add(index.wrapping_mul(n))
                    .wrapping_add(step.wrapping_mul(triangle))
            }
            Self::Add(delta) => value.wrapping_add(n.wrapping_mul(delta)),
            Self::Index(delta) => index
                .wrapping_add(step.wrapping_mul(n - 1))
                .wrapping_add(delta),
            Self::Constant(c) => c,
        }
        // END RUST
    }
}

// A successful in-place update mutates one payload, just as replacing
// that cell with the updated integer did. Apply this equality at each
// sequential read, including when both reads are of the same cell.
proof fn integer_update_representation(
    cells: Seq<Option<i64>>, dst: int, second: int,
    first_update: spec_fn(i64) -> i64, second_update: spec_fn(i64) -> i64,
)
    requires 0 <= dst < cells.len(), 0 <= second < cells.len(), cells[dst].is_some(),
    ensures ({
        let before = cells[dst].unwrap();
        let changed = cells.update(dst, Some(first_update(before)));
        let after = if second == dst { changed[dst] } else { cells[second] };
        &&& changed[second] == after
        &&& (if changed[second].is_some() {
            changed.update(second, Some(second_update(changed[second].unwrap())))
        } else { changed }) =~= (if after.is_some() {
            changed.update(second, Some(second_update(after.unwrap())))
        } else { changed })
    }),
{}

// None represents a noninteger cell whose payload is left opaque.
// Execute the in-place projection and compare it to the previous
// read-then-replace model. The second read must observe the first write.
fn inplace_batch_cells(
    cells: &mut Vec<Option<i64>>, dst: usize, effect: Option<usize>, op: &Update,
    x: i64, step: i64, n: i64, delta: i64,
) -> (status: u8)
    requires
        dst < old(cells)@.len(), 1 <= n <= 1024,
        effect.is_some() ==> effect.unwrap() < old(cells)@.len(),
    ensures ({
        let old_dst = old(cells)@[dst as int];
        let end = final(cells)@;
        &&& end.len() == old(cells)@.len()
        &&& (status == 1) == old_dst.is_none()
        &&& status == 1 ==> end =~= old(cells)@
        &&& status == 2 ==> effect.is_some() && effect.unwrap() != dst
            && old(cells)@[effect.unwrap() as int].is_none()
        &&& old_dst.is_some() ==> (status == 2
            <==> effect.is_some() && effect.unwrap() != dst
                && old(cells)@[effect.unwrap() as int].is_none())
        &&& status == 2 ==> end[dst as int].unwrap() as int % modulus()
            == visit(op, old_dst.unwrap() as int, x as int, step as int, n as int)
        &&& effect == Some(dst) && old_dst.is_some() ==> status == 0
        &&& status == 0 || status == 1 || status == 2
        &&& forall|i:int| 0 <= i < end.len() && i != dst
            && (status != 0 || effect != Some(i as usize))
            ==> (#[trigger] end[i]) == old(cells)@[i]
    }),
{
    let Some(old) = cells[dst] else {
        return 1;
    };
    let updated = op.batch(old, x, step, n);
    cells.set(dst, Some(updated));
    if let Some(i) = effect {
        let Some(old_effect) = cells[i] else {
            return 2;
        };
        cells.set(i, Some(old_effect.wrapping_add(n.wrapping_mul(delta))));
    }
    0
}

// Publication is unconditional even if an earlier plan replaced a
// control cell. When both control positions alias, the index wins.
proof fn publish_control_cells(cells: Seq<Option<i64>>, counter: int, index: int, count: i64, x: i64)
    requires 0 <= counter < cells.len(), 0 <= index < cells.len(),
    ensures ({
        let end = cells.update(counter, Some(count)).update(index, Some(x));
        &&& end[index] == Some(x)
        &&& end[counter] == if counter == index { Some(x) } else { Some(count) }
    }),
{}

}
