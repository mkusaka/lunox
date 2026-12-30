; Link the exact-integer predicate to IEEE binary64. RTZ rounds toward
; zero. RNE rounds to nearest, breaking exact ties toward even. Inputs
; cover both signs, all exponent fields and all significand bits.
(set-logic QF_FPBV)
(define-sort I () (_ BitVec 64))
(define-sort F () (_ FloatingPoint 11 53))
(declare-const y F)
(declare-const raw I)
(define-fun cast ((n I)) F ((_ to_fp 11 53) RNE n))
(define-fun x () F ((_ to_fp 11 53) raw))
(define-fun e () I (bvand (bvlshr raw (_ bv52 64)) (_ bv2047 64)))
(define-fun fraction () I (bvand raw #x000fffffffffffff))
(define-fun neg () Bool (= ((_ extract 63 63) raw) #b1))
(define-fun finite () Bool (not (= e (_ bv2047 64))))
(define-fun significand () I (bvor fraction #x0010000000000000))
(define-fun k () I (bvsub (_ bv1075 64) e))
(define-fun q () I (bvlshr significand k))
(define-fun r () I (bvand significand (bvsub (bvshl (_ bv1 64) k) (_ bv1 64))))
(define-fun whole () Bool (fp.eq x (fp.roundToIntegral RTZ x)))
(define-fun lower () F (cast #x8000000000000000))
(define-fun upper () F (fp.neg lower))
(define-fun inside () Bool (and (fp.geq x lower) (fp.lt x upper)))
(define-fun integral () Bool
  (ite (bvult e (_ bv1023 64)) (= ((_ extract 62 0) raw) (_ bv0 63))
       (or (bvuge e (_ bv1075 64)) (= r (_ bv0 64)))))
(define-fun trunc () I ((_ fp.to_sbv 64) RTZ x))
(define-fun magnitude () I
  (ite (bvult e (_ bv1023 64)) (_ bv0 64)
       (ite (bvult e (_ bv1075 64)) q (bvshl significand (bvsub e (_ bv1075 64))))))

; The largest integer rounds up to 2^63. The smallest integer is exact.
(push)
(assert (or (not (fp.eq upper (cast #x7fffffffffffffff)))
            (not (fp.eq upper ((_ to_fp 11 53) #x43e0000000000000)))
            (not (fp.eq lower ((_ to_fp 11 53) #xc3e0000000000000)))))
(check-sat-using (then simplify fpa2bv simplify solve-eqs bit-blast sat))
(pop)

; Check both guards at the signed range boundaries, including NaNs.
(push)
(assert (or
    (distinct (fp.geq x upper) (and (not neg) (not (fp.isNaN x)) (bvuge e (_ bv1086 64))))
    (distinct (fp.lt x lower) (and neg (not (fp.isNaN x))
            (bvugt (bvand raw #x7fffffffffffffff) #x43e0000000000000)))))
(check-sat-using (then simplify fpa2bv simplify solve-eqs bit-blast sat))
(pop)

; Every rounded integer lies in this closed interval (mixed_order.smt2).
; For any such y, infinities must order strictly and NaNs are unordered.
(push)
(assert (not finite))
(assert (and (fp.geq y lower) (fp.leq y upper)))
(assert (or (distinct (fp.isNaN x) (distinct fraction (_ bv0 64)))
            (distinct (fp.lt y x) (and (not neg) (= fraction (_ bv0 64))))
            (distinct (fp.gt y x) (and neg (= fraction (_ bv0 64))))
            inside
            (fp.eq y x)))
(check-sat-using (then simplify fpa2bv simplify solve-eqs bit-blast sat))
(pop)

; Finite values survive truncation precisely when the bit oracle
; reports no fractional part, including both signed zeros.
(push)
(assert finite)
(assert (distinct whole integral))
(check-sat-using (then simplify fpa2bv simplify solve-eqs bit-blast sat))
(pop)

; The source predicate uses n.fract() == 0.0. No nonzero remainder
; disappears when the binary64 subtraction is rounded.
(push)
(assert finite)
(assert (distinct whole (fp.isZero (fp.sub RNE x (fp.roundToIntegral RTZ x)))))
(check-sat-using (then simplify fpa2bv simplify solve-eqs bit-blast sat))
(pop)

; In the half-open signed range, the Rust float-to-integer cast is
; in bounds. Its magnitude comes from the same shifts as the oracle.
(push)
(assert inside)
(assert (distinct trunc (ite neg (bvneg magnitude) magnitude)))
(check-sat-using (then simplify fpa2bv simplify solve-eqs bit-blast sat))
(pop)
