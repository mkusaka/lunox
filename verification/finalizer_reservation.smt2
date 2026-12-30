; One explicit collection followed by an optional retry. Use mathematical
; integers for the projected counts. The ABI is LP64. Acyclic list shape
; and successful realloc preserving the prefix are separate obligations.
(set-logic QF_LIA)
(declare-const active Int)
(declare-const total Int)
(declare-const top Int)
(declare-const slots Int)
(declare-const limit Int)
(declare-const canShrink Bool)
(declare-const shrinkOK Bool)
(declare-const firstOK Bool)
(declare-const secondOK Bool)
(declare-const growOK Bool)
(assert (and (<= 0 active) (<= active total) (<= (* total 64) 9223372036854775807)
             (<= 1 top) (<= top slots) (<= slots 1000000)
             (<= 0 limit) (<= limit slots) (<= 21 slots)))
(define-fun larger ((a Int) (b Int)) Int (ite (< a b) b a))
(define-fun sweep ((n Int)) Int (+ active (div (+ (- n active) 1) 2)))
(define-fun kept () Int (sweep total))
(define-fun depthOK () Bool (< active 198))
(define-fun needsFirst () Bool (and depthOK (= kept active)))
(define-fun n1 () Int (+ kept (ite (and needsFirst firstOK) 1 0)))
(define-fun needsSecond () Bool (and depthOK (= n1 (+ active 1))))
(define-fun n2 () Int (+ n1 (ite (and needsSecond secondOK) 1 0)))
(define-fun pairOK () Bool (and depthOK (>= n2 (+ active 2))))
(define-fun high () Int (+ 1 (larger 21 (larger top limit))))
(define-fun afterShrink () Int
  (ite (and canShrink shrinkOK (> slots (* 3 high))) (* 2 high) slots))
(define-fun tentative ((s Int)) Int (+ s (div s 2)))
(define-fun room ((s Int)) Int
  (ite (> top 999960) 0
    (ite (<= (+ top 40) s) s
      (larger (+ top 40) (ite (> (tentative s) 1000000) 1000000 (tentative s))))))
(define-fun target () Int (room afterShrink))
(define-fun ready () Bool
  (and pairOK (> target 0) (or (= target afterShrink) growOK)))
(define-fun finalSlots () Int (ite ready target afterShrink))
; Closure under arbitrary allocator outcomes gives an induction step
; for any finite retry sequence at the same depth, top and limit.
(define-fun validNext () Bool
  (and (<= active n2) (<= (* n2 64) 9223372036854775807)
       (<= 21 finalSlots) (<= top finalSlots) (<= limit finalSlots)
       (<= finalSlots 1000000)))
; Nonempty spare lists stay nonempty. With three or more spares, the
; excess above two strictly decreases even on repeated allocation refusal.
(push)
(assert (not (and validNext
                  (=> (> total active) (> n2 active))
                  (=> (> total (+ active 2)) (< n2 total))
                  (<= active kept) (<= kept total)
                  (<= kept n2) (<= n2 (larger kept (+ active 2)))
                  (= pairOK (and depthOK (or (not needsFirst) firstOK)
                                 (or (not needsSecond) secondOK))))))
(check-sat)
(pop)
; No shrink destroys the live prefix or the inline callback array.
(push)
(assert (not (and (<= (larger top limit) afterShrink) (<= 21 afterShrink)
                  (<= afterShrink slots) (<= afterShrink finalSlots)
                  (<= finalSlots 1000000)
                  (<= 320 (* 16 (+ 5 finalSlots)))
                  (<= (* 16 (+ 5 finalSlots)) 4294967295))))
(check-sat)
(pop)
; A refusal does not commit growth. Equality at the Lua minimum needs no grow.
(push)
(assert (or (and (not ready) (not (= finalSlots afterShrink)))
            (and ready (or (< finalSlots (+ top 40)) (< n2 (+ active 2))))
            (and pairOK (= afterShrink (+ top 40)) (not ready))))
(check-sat)
(pop)
; Same active prefix and top on retry. A new sweep can discard a spare,
; but no more than two successful allocations are necessary to run.
(define-fun retryKept () Int (sweep n2))
(define-fun retryOne () Int (ite (= retryKept active) (+ retryKept 1) retryKept))
(define-fun retryCount () Int (ite (= retryOne (+ active 1)) (+ retryOne 1) retryOne))
(define-fun retrySlots () Int
  (ite (and canShrink (> finalSlots (* 3 high))) (* 2 high) finalSlots))
(push)
(assert (and depthOK (<= top 999960)
             (or (and (> n2 active) (> (- retryCount retryKept) 1))
                 (> (- retryCount retryKept) 2)
                 (< retryCount (+ active 2))
                 (< (room retrySlots) (+ top 40))
                 (> (room retrySlots) 1000000)
                 (> (+ (* 64 retryCount) (* 16 (+ (room retrySlots) 5)))
                    9223372036854775807))))
(check-sat)
(pop)
