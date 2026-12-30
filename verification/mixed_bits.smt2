; Bit-level link between stdlib::binary64_rank and mixed_order.smt2.
; The runtime expressions below use u64 widths, the specifications use
; independent field slices and widening before potentially lossy shifts.
(set-logic QF_BV)
(declare-const raw (_ BitVec 64))
(declare-const i (_ BitVec 64))
(define-fun exp () (_ BitVec 64)
  (bvand (bvlshr raw (_ bv52 64)) #x00000000000007ff))
(define-fun fraction () (_ BitVec 64)
  (bvand raw (bvsub (bvshl (_ bv1 64) (_ bv52 64)) (_ bv1 64))))
(define-fun negative () Bool
  (and (distinct (bvlshr raw (_ bv63 64)) (_ bv0 64))
       (distinct (bvshl raw (_ bv1 64)) (_ bv0 64))))
(define-fun significand () (_ BitVec 64)
  (bvor fraction (bvshl (_ bv1 64) (_ bv52 64))))
(define-fun encoded-zero () Bool (= ((_ extract 62 0) raw) (_ bv0 63)))
(define-fun nan () Bool
  (and (= exp (_ bv2047 64)) (distinct fraction (_ bv0 64))))
(define-fun infinity () Bool (= ((_ extract 62 0) raw) (_ bv9218868437227405312 63)))

; Exact fields, signed zeros and non-finite classification.
(push)
(assert (not (and
  (= exp ((_ zero_extend 53) ((_ extract 62 52) raw)))
  (= fraction ((_ zero_extend 12) ((_ extract 51 0) raw)))
  (= negative (and (= ((_ extract 63 63) raw) #b1) (not encoded-zero)))
  (= nan (and (= ((_ extract 62 52) raw) (_ bv2047 11))
              (distinct ((_ extract 51 0) raw) (_ bv0 52))))
  (= infinity (and (= exp (_ bv2047 64)) (not nan))))))
(check-sat)
(pop)

; Integer absolute value in 64 unsigned bits, including i64::MIN.
(define-fun mag () (_ BitVec 64)
  (ite (bvslt i (_ bv0 64)) (bvneg i) i))
(define-fun wide-i () (_ BitVec 65) ((_ sign_extend 1) i))
(push)
(assert (or (bvugt mag #x8000000000000000)
            (distinct ((_ zero_extend 1) mag)
                      (ite (bvslt wide-i (_ bv0 65)) (bvneg wide-i) wide-i))))
(check-sat)
(pop)

; Below one, the fraction flag is precisely nonzero magnitude.
; At normal exponents materialize the hidden bit with no carry.
(push)
(assert (or
  (and (bvult exp (_ bv1023 64))
       (distinct (distinct (bvshl raw (_ bv1 64)) (_ bv0 64))
                 (or (distinct exp (_ bv0 64)) (distinct fraction (_ bv0 64)))))
  (distinct significand ((_ zero_extend 11) (concat #b1 ((_ extract 51 0) raw))))))
(check-sat)
(pop)

; For every shift k=1..52 the mask computes a Euclidean remainder.
; Widening the reconstruction by 52 bits prevents modular wraparound.
(define-fun k () (_ BitVec 64) (bvsub (_ bv1075 64) exp))
(define-fun q () (_ BitVec 64) (bvlshr significand k))
(define-fun d () (_ BitVec 64) (bvshl (_ bv1 64) k))
(define-fun r () (_ BitVec 64) (bvand significand (bvsub d (_ bv1 64))))
(define-fun wide ((x (_ BitVec 64))) (_ BitVec 116) ((_ zero_extend 52) x))
(push)
(assert (and (bvuge exp (_ bv1023 64)) (bvult exp (_ bv1075 64))))
(assert (or (bvult k (_ bv1 64)) (bvugt k (_ bv52 64))
            (bvuge r d)
            (distinct (wide significand) (bvadd (bvshl (wide q) (wide k)) (wide r)))))
(check-sat)
(pop)

; All integral significands below the overflow cutoff can be shifted
; in u64 without discarding a high bit. Larger exponents are never
; shifted, including both infinities and all NaN representations.
(define-fun j () (_ BitVec 64) (bvsub exp (_ bv1075 64)))
(define-fun whole () (_ BitVec 64) (bvshl significand j))
(push)
(assert (and (bvuge exp (_ bv1075 64)) (bvult exp (_ bv1087 64))))
(assert (or (bvugt j (_ bv11 64))
            (distinct (wide whole) (bvshl (wide significand) (wide j)))
            nan infinity))
(check-sat)
(pop)
