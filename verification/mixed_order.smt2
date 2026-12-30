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
