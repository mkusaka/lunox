; The source integer cast in integer_float_order. Check its complete
; signed domain against binary64 fields and nearest-even rounding.
; Work with absolute magnitude in unsigned bits, including i64::MIN.
(set-logic QF_FPBV)
(define-sort I () (_ BitVec 64))
(define-sort F () (_ FloatingPoint 11 53))
(declare-const i I)
(define-fun y () F ((_ to_fp 11 53) RNE i))
(define-fun mag () I (ite (bvslt i (_ bv0 64)) (bvneg i) i))
(define-fun sign () I (bvand i #x8000000000000000))
(define-fun m () I #x0010000000000000)
(define-fun h () I #x0020000000000000)
(define-fun unit ((k I)) I (bvshl (_ bv1 64) k))
(define-fun q ((k I)) I (bvlshr mag k))
(define-fun r ((k I)) I (bvand mag (bvsub (unit k) (_ bv1 64))))
(define-fun up ((k I)) Bool
  (or (bvugt (bvadd (r k) (r k)) (unit k))
      (and (= (bvadd (r k) (r k)) (unit k))
           (= (bvand (q k) (_ bv1 64)) (_ bv1 64)))))
; Add the rounded quotient above the implicit leading 1. A carry at the
; top of a binade increments the exponent and clears the significand.
(define-fun packed ((k I)) I
  (bvor sign (bvadd (bvshl (bvadd (_ bv1075 64) k) (_ bv52 64))
                    (bvadd (bvsub (q k) m) (ite (up k) (_ bv1 64) (_ bv0 64))))))
(define-fun bin ((k I)) Bool
  (and (bvuge mag (bvshl m k)) (bvult mag (bvshl h k))))
(define-fun failure ((k I)) Bool
  (and (bin k) (not (fp.eq y ((_ to_fp 11 53) (packed k))))))
; All inputs are covered. The most negative integer lies precisely
; on the next binade's boundary and is exactly representable.
(push)
(assert (or (not (or (bvult mag h)
                    (bin (_ bv1 64))
                    (bin (_ bv2 64))
                    (bin (_ bv3 64))
                    (bin (_ bv4 64))
                    (bin (_ bv5 64))
                    (bin (_ bv6 64))
                    (bin (_ bv7 64))
                    (bin (_ bv8 64))
                    (bin (_ bv9 64))
                    (bin (_ bv10 64))
                    (= i #x8000000000000000)))
            (and (= i #x8000000000000000)
                 (not (fp.eq y ((_ to_fp 11 53) #xc3e0000000000000))))))
(check-sat-using (then simplify fpa2bv simplify solve-eqs bit-blast sat))
(pop)
; For magnitudes up to 2^53, the result is integral and an exact
; round trip through a signed 64-bit integer returns the input.
(push)
(assert (bvule mag h))
(assert (or (not (fp.eq y (fp.roundToIntegral RTZ y))) (distinct i ((_ fp.to_sbv 64) RTZ y))))
(check-sat-using (then simplify fpa2bv simplify solve-eqs bit-blast sat))
(pop)
; For larger magnitudes the leading bit index exceeds 52 by k.
; Every resulting binade uses spacing 2^k and shares the same
; nearest-even test. The sign is applied after rounding.
(declare-const k I)
(assert (and (bvuge k (_ bv1 64)) (bvule k (_ bv10 64))))
(push)
(assert (failure k))
(check-sat-using (then simplify fpa2bv simplify solve-eqs bit-blast sat))
(pop)
