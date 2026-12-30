; Mixed Lua comparison: binary64 rounding of a signed 64-bit integer.
; The unit is 1 through magnitude 2^53. In binade [2^e,2^(e+1)]
; for e=53..62 it is 2^(e-52). The last endpoint is 2^63.
; Work over mathematical integers, with Euclidean quotient q and
; remainder r. This handles negative numbers without negating i64::MIN.
(set-logic QF_NIA)
(define-fun m () Int 4503599627370496) ; 2^52
(define-fun h () Int (* 2 m))
(define-fun limit () Int (* 1024 h))
(define-fun up ((q Int) (r Int) (s Int)) Bool
  (or (> (* 2 r) s) (and (= (* 2 r) s) (= (mod q 2) 1))))
(define-fun rounded ((q Int) (r Int) (s Int)) Int
  (* s (ite (up q r s) (+ q 1) q)))
(declare-const s Int)
(declare-const q Int)
(declare-const r Int)
(declare-const p Int)
(declare-const t Int)
(define-fun x () Int (+ (* q s) r))
(define-fun y () Int (+ (* p s) t))
(define-fun rx () Int (rounded q r s))
(define-fun ry () Int (rounded p t s))
(push)
(assert (and (> s 0) (<= 0 r) (< r s) (<= 0 t) (< t s)))

; Nearest grid point, even quotient at exact midpoints, exact on grid.
(push)
(assert (not (and (<= (* q s) rx) (<= rx (* (+ q 1) s))
                  (<= (* 2 (- rx x)) s) (<= (* 2 (- x rx)) s)
                  (=> (= (* 2 r) s) (= (mod (ite (up q r s) (+ q 1) q) 2) 0))
                  (=> (= r 0) (= rx x)))))
(check-sat)
(pop)

; Arbitrary signed inputs in a common spacing interval.
(push)
(assert (and (<= x y) (> rx ry)))
(check-sat)
(pop)

; Each interval's endpoints lie exactly on its grid. By the preceding
; monotonicity result, intermediate rounded values cannot escape it.
(define-fun inside ((v Int) (unit Int)) Bool
  (or (= unit 1) (<= (* m unit) v (* h unit))
      (<= (- (* h unit)) v (- (* m unit)))))
(define-fun bounded ((v Int) (unit Int) (w Int)) Bool
  (and (=> (= unit 1) (= w v))
       (=> (> unit 1) (and (inside w unit) (= (< v 0) (< w 0))))
       (=> (or (= v (* h unit)) (= v (* m unit))
               (= v (- (* h unit))) (= v (- (* m unit)))) (= v w))))
(push)
(assert (and (inside x s) (not (bounded x s rx))))
(check-sat)
(pop)



; Cross-binade composition. Reuse the same-unit theorem and the range
; theorem above. The powers below enumerate every possible spacing.
(define-fun valid ((v Int) (u Int)) Bool
  (and (or (= u 1) (= u 2) (= u 4) (= u 8) (= u 16) (= u 32)
           (= u 64) (= u 128) (= u 256) (= u 512) (= u 1024))
       (inside v u) (<= (- (* h u)) v (* h u))))
(declare-const a Int)
(declare-const b Int)
(declare-const ra Int)
(declare-const rb Int)
(declare-const u Int)
(declare-const v Int)
(push)
(assert (and (valid a u) (valid b v) (bounded a u ra) (bounded b v rb)))
(assert (=> (and (= u v) (<= a b)) (<= ra rb)))
(assert (or (and (<= a b) (> ra rb))
            (and (<= (- h) a h) (not (= a ra)))
            (< ra (- limit)) (> ra limit)))
(check-sat)
(pop)

; No missing interval. The largest signed input rounds up to 2^63;
; the least signed input is represented exactly.
(push)
(assert (<= (- limit) a limit))
(assert (not (or (valid a 1) (valid a 2) (valid a 4) (valid a 8)
                 (valid a 16) (valid a 32) (valid a 64) (valid a 128)
                 (valid a 256) (valid a 512) (valid a 1024))))
(check-sat)
(pop)
(push)
(assert (or (not (= (rounded (- h) 0 1024) (- limit)))
            (not (= (rounded (- h 1) 1023 1024) limit))))
(check-sat)
(pop)

; Fractional finite binary64 values have magnitude (2^52+fraction)
; divided by 2^(1075-E) for biased exponent E in 1..1074. For E=0 use
; numerator fraction and denominator 2^1074. Use every denominator s>=2
; and numerator x below 2^53, a superset including every subnormal.
; The encoded fraction is 52 bits. For every exponent with a
; potential fractional part the denominator contains at least one
; factor of two and the significand is strictly less than 2^53.
(declare-const exponent Int)
(declare-const fraction Int)
(push)
(assert (and (<= 0 exponent) (< exponent 1075) (<= 0 fraction) (< fraction m)))
(assert (or (< (ite (= exponent 0) 1074 (- 1075 exponent)) 1)
            (>= (+ fraction (ite (= exponent 0) 0 m)) h)))
(check-sat)
(pop)
(declare-const neg Bool)
(define-fun z () Int (ite neg (- x) x))
(define-fun lo () Int (ite neg (- (- q) 1) q))
(define-fun hi () Int (+ lo 1))
(push)
(assert (and (>= s 2) (>= q 0) (> r 0) (< x h)))
(assert (not (and (<= (- m) lo) (<= hi m)
                  (< (* lo s) z) (< z (* hi s)))))
(check-sat)
(pop)

; For an arbitrary rational strictly between consecutive integers b and
; b+1, reduce both strict comparisons to integer comparisons.
(declare-const num Int)
(push)
(assert (and (> s 0) (= rb (+ b 1)) (< (* b s) num) (< num (* rb s))))
(assert (or (distinct (< (* a s) num) (<= a b))
            (distinct (> (* a s) num) (>= a rb))))
(check-sat)
(pop)

; The adjacent endpoints fit strictly inside the exactly represented
; region. Thus casting either operand order cannot introduce a false tie
; or reverse the order. The prior obligation applies both to a and ra.
(push)
(assert (and (valid a u) (bounded a u ra)
             (<= (- m) b) (= rb (+ b 1)) (<= rb m)))
(assert (or (distinct (<= a b) (<= ra b))
            (distinct (>= a rb) (>= ra rb))))
(check-sat)
(pop)

; Outside the signed range, the lower comparison is safe after rounding.
; The upper comparison is decided before the cast. A counterexample to
; casting first there is the maximum integer, checked above.
(push)
(assert (and (valid a u) (bounded a u ra) (<= (- limit) a) (< a limit)))
(assert (or (and (< b (- limit)) (<= ra b))
            (and (>= b limit) (>= a b))))
(check-sat)
(pop)
(pop)

; Reviewed source correspondence, checked by check_proof_bodies.py.
; The primitive dispatch and strict comparison branches preserve operand
; order. The equality branches use the same exact conversion for <=, >=.
; BEGIN meta::numeric_primitive
; pub(super) fn numeric_primitive(op: &str, a: &Value, b: &Value) -> bool {
;     if matches!(op, "&" | "|" | "~" | "<<" | ">>") {
;         integer_operand(a) && integer_operand(b)
;     } else {
;         matches!(a, Value::Int(_) | Value::Float(_)) && matches!(b, Value::Int(_) | Value::Float(_))
;     }
; }
; END meta::numeric_primitive
; BEGIN ops::equal
; fn equal(a: &Value, b: &Value) -> bool {
;     match (a, b) {
;         (Int(n), Float(x)) | (Float(x), Int(n)) => exact_int(*x) == Some(*n),
;         _ => a == b,
;     }
; }
; END ops::equal
; BEGIN stdlib::less
; pub(crate) fn less(a: &Value, b: &Value) -> Result<bool, String> {
;     Ok(match (a, b) {
;         (Bytes(a), Bytes(b)) => a < b,
;         (Int(a), Int(b)) => a < b,
;         (Float(a), Float(b)) => a < b,
;         (Int(a), Float(b)) => integer_float_order(*a, *b) == Some(Ordering::Less),
;         (Float(a), Int(b)) => integer_float_order(*b, *a) == Some(Ordering::Greater),
;         _ => {
;             let (left, right) = (type_name(a), type_name(b));
;             return Err(if left == right {
;                 format!("attempt to compare two {left} values")
;             } else {
;                 format!("attempt to compare {left} with {right}")
;             });
;         }
;     })
; }
; END stdlib::less

; The in-range integral branch compares signed integers exactly.
; For the fallback cast, checks 1-6 cover rounding and the upper endpoint,
; 7-10 cover both orientations for fractions, and 11 covers range guards.
; BEGIN stdlib::exact_int
; pub(crate) fn exact_int(n: f64) -> Option<i64> {
;     ((i64::MIN as f64..-(i64::MIN as f64)).contains(&n) && n.fract() == 0.0).then_some(n as i64)
; }
; END stdlib::exact_int
; BEGIN stdlib::integer_float_order
; fn integer_float_order(i: i64, f: f64) -> Option<Ordering> {
;     // i64::MAX rounds up to 2^63 as a float, so casting i first would
;     // incorrectly compare these unequal values as equal.
;     if f >= -(i64::MIN as f64) {
;         Some(Ordering::Less)
;     } else if let Some(n) = exact_int(f) {
;         Some(i.cmp(&n))
;     } else {
;         (i as f64).partial_cmp(&f)
;     }
; }
; END stdlib::integer_float_order

; The separate Kani oracle splits on the encoded exponent. Its integer
; shifts implement the whole part and its remainder flag identifies
; the strict fractional case. Non-finite encodings are handled by Kani.
; BEGIN stdlib::binary64_rank
; fn binary64_rank(i: i64, raw: u64) -> Option<Ordering> {
;     let exp = (raw >> 52) & 0x7ff;
;     let fraction = raw & ((1u64 << 52) - 1);
;     if exp == 0x7ff && fraction != 0 {
;         return None;
;     }
;     let negative = raw >> 63 != 0 && raw << 1 != 0;
;     if (i < 0) != negative {
;         return Some(if negative {
;             Ordering::Greater
;         } else {
;             Ordering::Less
;         });
;     }
;     // The remaining exponents >= 1087 represent at least 2^64 or infinity.
;     let magnitude = if exp >= 1087 {
;         Ordering::Less
;     } else {
;         let significand = fraction | (1u64 << 52);
;         let (whole, remainder) = if exp < 1023 {
;             (0, raw << 1 != 0)
;         } else if exp < 1075 {
;             let shift = 1075 - exp;
;             (
;                 significand >> shift,
;                 significand & ((1u64 << shift) - 1) != 0,
;             )
;         } else {
;             (significand << (exp - 1075), false)
;         };
;         match i.unsigned_abs().cmp(&whole) {
;             Ordering::Equal if remainder => Ordering::Less,
;             order => order,
;         }
;     };
;     Some(if negative {
;         magnitude.reverse()
;     } else {
;         magnitude
;     })
; }
; END stdlib::binary64_rank
