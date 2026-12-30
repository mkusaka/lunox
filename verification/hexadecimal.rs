//! Lua hexadecimal conversion. Digits in the mantissa model are decoded
//! nibbles. The exponent scanner below takes the original unsigned bytes.
use vstd::prelude::*;

verus! {
    spec fn decimal(digits: Seq<u8>, n:nat) -> int
        decreases n,
    {
        if n==0 || n>digits.len() {0}
        else {10*decimal(digits,(n-1) as nat)+digits[n-1] as int-48}
    }

    spec fn valid(digits:Seq<u8>, n:nat) -> bool {
        forall |i:int| 0<=i<n ==> 48<=#[trigger] digits[i]<=57
    }

    spec fn clip(n:int) -> int {
        if n>i64::MAX {i64::MAX as int} else {n}
    }

    fn exponent_digits(digits: &[u8], negative: bool) -> (out: Option<i64>)
        ensures
            out.is_some() == (digits.len()>0 && valid(digits@,digits@.len())),
            out.is_some() ==> out.unwrap() == (if negative {
                -clip(decimal(digits@,digits@.len()))
            } else {clip(decimal(digits@,digits@.len()))}),
    {
        // START RUST
        if digits.is_empty() {
            return None;
        }
        let mut n = 0_i64;
        let mut i = 0;
        while i < digits.len()
            invariant
                0<digits.len(), i<=digits.len(), valid(digits@,i as nat),
                0<=n, n==clip(decimal(digits@,i as nat)),
            decreases digits.len()-i,
        {
            let byte = digits[i];
            if byte < b'0' {
                proof { assert(!valid(digits@,digits@.len())); }
                return None;
            }
            let digit = (byte - b'0') as i64;
            if digit > 9 {
                proof { assert(!valid(digits@,digits@.len())); }
                return None;
            }
            proof {
                assert(decimal(digits@,(i+1) as nat)==10*decimal(digits@,i as nat)+digit);
                assert forall |j:int| 0<=j<=i implies 48<=#[trigger] digits@[j]<=57 by {
                    if j<i { assert(48<=digits@[j]<=57); }
                }
            }
            if n > i64::MAX / 10 || (n == i64::MAX / 10 && digit > i64::MAX % 10) {
                n = i64::MAX;
            } else {
                n = n * 10 + digit;
            }
            i += 1;
        }
        Some(if negative { -n } else { n })
        // END RUST
    }

    // exact is the full base-16 integer, including all discarded nibbles.
    spec fn exact(s:Seq<u8>,n:nat) -> int
        decreases n,
    {
        if n==0 || n>s.len() {0} else {16*exact(s,(n-1) as nat)+s[n-1] as int}
    }

    spec fn radix(n:nat) -> int
        decreases n,
    {
        if n==0 {1} else {16*radix((n-1) as nat)}
    }

    struct Prefix {
        head:int,
        lost:nat,
        tail:int,
        sticky:bool,
    }

    spec fn full(head:int) -> bool {
        head>=1152921504606846976
    }

    // lost and tail are ghost history. Only head and sticky are stored.
    spec fn prefix(s:Seq<u8>,n:nat) -> Prefix
        decreases n,
    {
        if n==0 || n>s.len() {
            Prefix {head:0,lost:0,tail:0,sticky:false}
        } else {
            let p=prefix(s,(n-1) as nat);
            let d=s[n-1] as int;
            if full(p.head) {
                Prefix {head:p.head,lost:p.lost+1,tail:16*p.tail+d,sticky:p.sticky || d!=0}
            } else {
                Prefix {head:16*p.head+d,lost:p.lost,tail:p.tail,sticky:p.sticky}
            }
        }
    }

    proof fn decomposition(s:Seq<u8>,n:nat)
        requires n<=s.len(), forall |j:int| 0<=j<n ==> #[trigger] s[j]<16,
        ensures ({
            let p=prefix(s,n);
            &&& 0<=p.head<=u64::MAX
            &&& p.lost<=n
            &&& p.lost>0 ==> full(p.head)
            &&& 0<=p.tail<radix(p.lost)
            &&& p.sticky==(p.tail!=0)
            &&& p.sticky ==> full(p.head)
            &&& exact(s,n)==p.head*radix(p.lost)+p.tail
        }),
        decreases n,
    {
        if n==0 {return;}
        let k=(n-1) as nat;
        decomposition(s,k);
        let prev=prefix(s,k);
        let p=prefix(s,n);
        assert(s[n-1]<16);
        assert(exact(s,n)==16*exact(s,k)+s[n-1] as int);
        if full(prev.head) {
            assert(radix(p.lost)==16*radix(prev.lost));
            assert(prev.head*(16*radix(prev.lost))==16*(prev.head*radix(prev.lost)))
                by(nonlinear_arith);
        } else {
            assert(prev.lost==0);
            assert(radix(prev.lost)==1);
            assert(prev.tail==0);
        }
    }

    // A nonzero tail is strictly less than one retained unit. Because
    // the half-spacing is integral, it can break a tie only upwards.
    proof fn midpoint(down:int,half:int,unit:int,tail:int)
        requires half>0, 0<=down<2*half, 0<=tail<unit,
        ensures ({
            let d=down*unit+tail;
            let u=(2*half-down)*unit-tail;
            &&& 0<=d && 0<u
            &&& (d>u)==(down>half || (down==half && tail!=0))
            &&& (d==u)==(down==half && tail==0)
        }),
    {
        assert(down*unit>=0) by(nonlinear_arith) requires down>=0,unit>0;
        assert((2*half-down)*unit>=unit) by(nonlinear_arith) requires down<2*half,unit>0;
        assert((2*half-down)*unit==2*(half*unit)-down*unit) by(nonlinear_arith);
        if down<half {
            assert(down*unit+unit<=half*unit) by(nonlinear_arith) requires down<half,unit>0;
        } else if down>half {
            assert(down*unit>half*unit) by(nonlinear_arith) requires down>half,unit>0;
        }
    }

    proof fn nearest(s:Seq<u8>,n:nat,lower:int,half:int,down:int)
        requires
            n<=s.len(), forall |j:int| 0<=j<n ==> #[trigger] s[j]<16,
            lower>=0, half>0, 0<=down<2*half,
            prefix(s,n).head==lower*(2*half)+down,
        ensures ({
            let p=prefix(s,n);
            let step=2*half*radix(p.lost);
            let d=exact(s,n)-lower*step;
            let u=(lower+1)*step-exact(s,n);
            let up=2*half-down;
            &&& 0<=d && 0<u
            &&& (down>up || (down==up && (p.sticky || lower%2==1)))
                == (d>u || (d==u && lower%2==1))
        }),
    {
        decomposition(s,n);
        let p=prefix(s,n);
        let unit=radix(p.lost);
        midpoint(down,half,unit,p.tail);
        assert((lower*(2*half)+down)*unit==lower*(2*half*unit)+down*unit)
            by(nonlinear_arith);
        assert((lower+1)*(2*half*unit)==lower*(2*half*unit)+2*half*unit)
            by(nonlinear_arith);
        assert((2*half-down)*unit==2*half*unit-down*unit) by(nonlinear_arith);
    }

    // The integer fast path wraps after each multiply and add.
    spec fn modulus() -> int {18446744073709551616}

    spec fn word(s:Seq<u8>,n:nat) -> int
        decreases n,
    {
        if n==0 || n>s.len() {0}
        else {(16*word(s,(n-1) as nat)+s[n-1] as int)%modulus()}
    }

    proof fn double_residue(x:int,y:int)
        requires x%modulus()==y%modulus(),
        ensures (2*x)%modulus()==(2*y)%modulus(),
    {
        vstd::arithmetic::div_mod::lemma_add_mod_noop(x,x,modulus());
        vstd::arithmetic::div_mod::lemma_add_mod_noop(y,y,modulus());
    }

    proof fn integer_fold(s:Seq<u8>,n:nat)
        requires n<=s.len(),
        ensures word(s,n)==exact(s,n)%modulus(), 0<=word(s,n)<modulus(),
        decreases n,
    {
        if n==0 {return;}
        let k=(n-1) as nat;
        integer_fold(s,k);
        let x=word(s,k);
        let y=exact(s,k);
        let d=s[n-1] as int;
        vstd::arithmetic::div_mod::lemma_small_mod(x as nat,modulus() as nat);
        double_residue(x,y);
        double_residue(2*x,2*y);
        double_residue(4*x,4*y);
        double_residue(8*x,8*y);
        vstd::arithmetic::div_mod::lemma_add_mod_noop(16*x,d,modulus());
        vstd::arithmetic::div_mod::lemma_add_mod_noop(16*y,d,modulus());
    }

    // Saturated scales may differ from the exact exponent. The envelope
    // shrinks by four per remaining nibble. Outside it, even a 64-bit
    // significand cannot bring the value back into rounding range.
    spec fn related(x:int,stored:int,left:nat) -> bool {
        x==stored
        || (x< -1138-4*left && stored< -1138-4*left)
        || (x>1023+4*left && stored>1023+4*left)
    }

    spec fn adjust(scale:int,point:bool,lost:bool) -> int {
        let sub=if point {scale-4} else {scale};
        let low=if sub<i64::MIN {i64::MIN as int} else {sub};
        if lost {clip(low+4)} else {low}
    }

    spec fn scales(s:Seq<u8>,n:nat,point:nat,x:int) -> int
        decreases n,
    {
        if n==0 || n>s.len() {
            if x<0 {-clip(-x)} else {clip(x)}
        } else {
            let k=(n-1) as nat;
            adjust(scales(s,k,point,x),n>point,full(prefix(s,k).head))
        }
    }

    spec fn fractional(n:nat,point:nat) -> int {
        if n>point {n as int-point as int} else {0}
    }

    proof fn scale_step(x:int,stored:int,left:nat,point:bool,lost:bool)
        requires
            4*left+1144<i64::MAX,
            i64::MIN<=stored<=i64::MAX,
            related(x,stored,left+1),
        ensures
            i64::MIN<=adjust(stored,point,lost)<=i64::MAX,
            related(x-(if point {4int} else {0int})+(if lost {4int} else {0int}),
                    adjust(stored,point,lost),left),
    {
    }

    proof fn scale_fold(s:Seq<u8>,n:nat,point:nat,x:int)
        requires n<=s.len(), 4*s.len()+1144<i64::MAX,
        ensures
            i64::MIN<=scales(s,n,point,x)<=i64::MAX,
            related(x+4*prefix(s,n).lost-4*fractional(n,point),
                    scales(s,n,point,x),(s.len()-n) as nat),
        decreases n,
    {
        if n==0 {return;}
        let k=(n-1) as nat;
        scale_fold(s,k,point,x);
        let p=prefix(s,k);
        assert(prefix(s,n).lost==p.lost+(if full(p.head) {1nat} else {0nat}));
        assert(fractional(n,point)==fractional(k,point)+(if n>point {1int} else {0int}));
        scale_step(x+4*p.lost-4*fractional(k,point),scales(s,k,point,x),
                   (s.len()-n) as nat,n>point,full(p.head));
    }

    proof fn classification(s:Seq<u8>,point:nat,x:int,top:int)
        requires 4*s.len()+1144<i64::MAX, 0<=top<=63,
        ensures ({
            let n=s.len();
            let mathematical=x+4*prefix(s,n).lost-4*fractional(n,point)+top;
            let actual=clip(scales(s,n,point,x)+top);
            &&& (mathematical< -1075)==(actual< -1075)
            &&& (mathematical>1023)==(actual>1023)
            &&& -1075<=mathematical<=1023 ==> actual==mathematical
        }),
    {
        scale_fold(s,s.len(),point,x);
    }

    spec fn shift(scale:int,top:int) -> int {
        let exponent=scale+top;
        (if exponent< -1022 {-1074int} else {exponent-52})-scale
    }

    // top is the index of the highest set bit of a nonzero head.
    // A nonpositive shift cannot hide a discarded sticky tail.
    proof fn spacing(s:Seq<u8>,n:nat,scale:int,top:int)
        requires
            n<=s.len(), forall |j:int| 0<=j<n ==> #[trigger] s[j]<16,
            0<=top<=63, full(prefix(s,n).head)==(top>=60),
            -1075<=scale+top<=1023,
        ensures
            -52<=shift(scale,top)<=64,
            shift(scale,top)<=0 ==> (!prefix(s,n).sticky && prefix(s,n).lost==0
                && prefix(s,n).head==exact(s,n)),
    {
        decomposition(s,n);
        if shift(scale,top)<=0 {
            let p=prefix(s,n);
            assert(top<=52);
            assert(p.lost==0);
            assert(radix(p.lost)==1);
        }
    }
}
