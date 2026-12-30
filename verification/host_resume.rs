//! Reconstruction at a partial integer-loop exit. The residual count
//! excludes the current visit, even if the initial trip count was 2^64.
use vstd::prelude::*;

verus! {
    spec fn modulus() -> int { 18446744073709551616 }

    #[verifier::opaque]
    spec fn advance(initial: int, step: int, n: int) -> int
        decreases n
    {
        if n <= 0 { initial % modulus() }
        else { (advance(initial, step, n-1) + step) % modulus() }
    }

    proof fn mod_add(x:int,y:int)
        ensures (x%modulus() + y)%modulus() == (x+y)%modulus(),
    {}

    proof fn closed(initial: int, step: int, n: int)
        requires n >= 0,
        ensures advance(initial,step,n) == (initial + step*n) % modulus(),
        decreases n,
    {
        reveal_with_fuel(advance,1);
        if n > 0 {
            assert(advance(initial,step,n)==(advance(initial,step,n-1)+step)%modulus());
            closed(initial,step,n-1);
            mod_add(initial+step*(n-1),step);
            assert(initial + step*(n-1) + step == initial + step*n) by(nonlinear_arith);
            assert(advance(initial,step,n)==(initial+step*n)%modulus());
        } else {
            assert(step*n==0) by(nonlinear_arith) requires n==0;
            assert(advance(initial,step,n)==initial%modulus());
        }
    }

    // Once the mathematical visit fits in the signed interval, the
    // modular reconstruction from any residual counter is unique.
    proof fn exact_resume(initial:i64, step:i64, total:u64, left:u64, result:i64)
        requires left<=total,
            result as int % modulus()==advance(initial as int,step as int,total-left),
            i64::MIN<=initial as int + step as int*(total-left)<=i64::MAX,
        ensures result as int==initial as int + step as int*(total-left),
    {
        closed(initial as int,step as int,total-left);
        let y=initial as int + step as int*(total-left);
        assert(result as int % modulus()==y%modulus());
        assert(y%modulus() == (if y<0 { y+modulus() } else { y }));
        assert(result as int % modulus() == (if result<0 { result as int+modulus() } else { result as int }));
    }

    proof fn project(step: i64, distance: u64)
        ensures (step as int * (distance as i64) as int) % modulus()
            == (step as int * distance as int) % modulus(),
    {
        if distance > i64::MAX as u64 {
            assert((!distance) == u64::MAX - distance) by(bit_vector);
            assert((distance as i64) == -1i64 - ((!distance) as i64)) by(bit_vector)
                requires distance > i64::MAX as u64;
            assert((distance as i64) as int == distance as int - modulus());
            assert(step as int * (distance as int - 18446744073709551616)
                == step as int * distance as int - step as int * 18446744073709551616)
                by(nonlinear_arith);
        }
    }

    // The one-step batch harness supplies both products independently.
    fn batch_products(x: i64, y: i64, forward: i64, reverse: i64) -> (ok: bool)
        ensures
            ok == (forward == x.wrapping_mul(y) && reverse == y.wrapping_mul(x)),
            ok ==> forward == reverse,
    {
        assert(x.wrapping_mul(y) == y.wrapping_mul(x)) by(bit_vector);
        // START RUST
        forward == x.wrapping_mul(y) && reverse == y.wrapping_mul(x)
        // END RUST
    }

    fn resume_index(initial: i64, step: i64, total: u64, left: u64) -> (result: i64)
        requires left <= total,
        ensures result as int % modulus() == advance(initial as int, step as int, total-left),
    {
        proof {
            closed(initial as int, step as int, total-left);
            project(step,(total-left) as u64);
            let offset = ((total-left) as u64) as i64;
            assert(step.wrapping_mul(offset) as int % modulus()
                == (step as int * offset as int) % modulus());
            assert(initial.wrapping_add(step.wrapping_mul(offset)) as int % modulus()
                == (initial as int + step.wrapping_mul(offset) as int) % modulus());
        }
        // START RUST
        initial.wrapping_add(step.wrapping_mul((total - left) as i64))
        // END RUST
    }
}
