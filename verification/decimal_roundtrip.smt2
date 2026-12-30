; Numerical contract for %.16e and %#.17g on nonzero finite binary64.
; Measure every magnitude and spacing in units of the input binade:
; B = 2^(max(field,1)-1075). Thus X/B is the integer significand m,
; including the implicit leading bit for a normal. A real relaxation
; of the fields and significand suffices for the universal bounds.
(set-logic QF_LRA)
(define-fun lead () Real 4503599627370496)
(define-fun limit () Real 9007199254740992)
(declare-const field Real)
(declare-const m Real)
(define-fun finite () Bool
  (or (and (= field 0) (<= 1 m) (< m lead))
      (and (<= 1 field) (<= field 2046) (<= lead m) (< m limit))))
; At a normal binade boundary the spacing below halves, except at
; minimum normal where subnormals use the same quantum. Above the
; maximum finite value use the virtual endpoint 2^1024. Its midpoint
; with the last finite value is the round-to-nearest overflow threshold.
(define-fun down () Real (ite (and (> field 1) (= m lead)) (/ 1 2) 1))
(define-fun up () Real 1)
(define-fun relative-bound () Bool
  (and (> m 0) (<= m (* limit down)) (<= m (* limit up))))
(push)
(assert finite)
(assert (not relative-bound))
(check-sat)
(pop)

; The decimal grid is chosen before rounding. With
; k = floor(log10(X)) - 16 and q = 10^k/B, the normalization
; inequality below holds even if rounding carries to a new decade.
; The supplied y is the exact magnitude of the emitted decimal / B.
; This assumes nearest rounding; either direction at a tie works.
(declare-const q Real)
(declare-const y Real)
(define-fun decimal17 () Bool
  (and (> q 0) (<= (* 10000000000000000 q) m) (< m (* 100000000000000000 q))
       (<= (* 2 (- m y)) q) (<= (* 2 (- y m)) q)))
(define-fun recovers ((v Real)) Bool
  (and (< (* 2 (- m v)) down) (< (* 2 (- v m)) up)))
(push)
(assert finite)
(assert decimal17)
(assert (not (recovers y)))
(check-sat)
(pop)

; The 16-digit bound fails at X = 1 + 2^-52. In these units 1 is
; an exact grid point (10^15 * q16), strictly nearest to m but outside
; m's binary rounding interval. At 17 digits the nearest decimal
; grid point is (10^16 + 2) * q17 and is strictly inside that interval.
(define-fun q16 () Real (/ lead 1000000000000000))
(define-fun q17 () Real (/ lead 10000000000000000))
(push)
(assert (= field 1023))
(assert (= m (+ lead 1)))
(assert (= q q17))
(assert (= y (* 10000000000000002 q17)))
(assert (not (and finite decimal17 (recovers y)
                  (= lead (* 1000000000000000 q16))
                  (<= (* 1000000000000000 q16) m)
                  (< m (* 10000000000000000 q16))
                  (< (* 2 (- m lead)) q16)
                  (not (recovers lead)))))
(check-sat)
(pop)

; A carry to the next decade can make %g choose fixed notation
; with a coarser quantum 10*q. The carried value y = 10^17*q is
; itself on that grid. A second nearest result z on the coarser
; grid must equal y; distinct grid points are at least 10*q apart.
(declare-const z Real)
(push)
(assert finite)
(assert decimal17)
(assert (= y (* 100000000000000000 q)))
(assert (and (<= (* 2 (- m z)) (* 10 q)) (<= (* 2 (- z m)) (* 10 q))))
(assert (or (= y z) (>= (- y z) (* 10 q)) (>= (- z y) (* 10 q))))
(assert (not (and (= y z) (recovers z))))
(check-sat)
(pop)
