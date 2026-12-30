; src/format.rs hex_float. Nonnegative finite binary64 bit pattern.
; The sign is printed separately. A precision of 13 stands for all
; formats that keep the 13 hexadecimal fraction digits numerically intact.
; BEGIN float
;     fn float(&self, n: f64) -> Vec<u8> {
;         let mut prefix = self.sign(n.is_sign_negative()).to_owned();
;         let absolute = n.abs();
;         let alt = self.flags.contains(&b'#');
;         let mut body = if !n.is_finite() {
;             String::from(if n.is_nan() { "nan" } else { "inf" })
;         } else if matches!(self.kind, b'a' | b'A') {
;             prefix.push_str("0x");
;             hex_float(absolute, self.precision, alt)
;         } else {
;             decimal(absolute, self.kind, self.precision.unwrap_or(6), alt)
;         };
;         if self.kind.is_ascii_uppercase() {
;             body.make_ascii_uppercase();
;             prefix.make_ascii_uppercase();
;         }
;         self.padded(&prefix, body.as_bytes(), n.is_finite())
;     }
; END float

; BEGIN hex_float
; fn hex_float(n: f64, precision: Option<usize>, alternate: bool) -> String {
;     let bits = n.to_bits();
;     let raw = (bits >> 52) as i32;
;     let power = if n == 0.0 { 0 } else { raw.max(1) - 1023 };
;     let mut mantissa = bits & ((1_u64 << 52) - 1);
;     if raw != 0 {
;         mantissa |= 1_u64 << 52;
;     }
;     if let Some(p @ 0..=12) = precision {
;         let unit = 1_u64 << (52 - 4 * p);
;         let low = mantissa % unit;
;         if low > unit / 2 || (low == unit / 2 && mantissa & unit != 0) {
;             mantissa += unit;
;         }
;     }
;     let high = mantissa >> 52;
;     let mut fraction = format!("{:013x}", mantissa & ((1_u64 << 52) - 1));
;     if let Some(places) = precision {
;         fraction.truncate(places);
;         fraction.extend(std::iter::repeat_n('0', places.saturating_sub(13)));
;     } else {
;         fraction.truncate(fraction.trim_end_matches('0').len());
;     }
;     let dot = if !fraction.is_empty() || alternate {
;         "."
;     } else {
;         ""
;     };
;     format!("{high}{dot}{fraction}p{power:+}")
; }
; END hex_float

(set-logic QF_BV)
(define-sort U () (_ BitVec 64))
(define-fun zero () U (_ bv0 64))
(define-fun one () U (_ bv1 64))
(define-fun lead () U #x0010000000000000)
(define-fun mask () U #x000fffffffffffff)
(declare-const bits U)
(assert (bvult bits #x7ff0000000000000))
(define-fun raw () U (bvlshr bits (_ bv52 64)))
(define-fun power () U
  (ite (= bits zero) zero (bvsub (ite (= raw zero) one raw) (_ bv1023 64))))
(define-fun mantissa () U
  (bvor (bvand bits mask) (ite (= raw zero) zero lead)))
(define-fun places ((p U)) U (bvsub (_ bv52 64) (bvmul (_ bv4 64) p)))
(define-fun unit ((p U)) U (bvshl one (places p)))
(define-fun adjusted ((p U)) U
  (let ((u (unit p)))
    (let ((low (bvurem mantissa u)) (half (bvudiv u (_ bv2 64))))
      (ite (and (bvule p (_ bv12 64))
                (or (bvugt low half)
                    (and (= low half) (distinct (bvand mantissa u) zero))))
           (bvadd mantissa u) mantissa))))
; Interpret the printed leading digit and the retained fraction digits
; in units of 2^(power-52), before normalizing a carry.
(define-fun high ((p U)) U (bvlshr (adjusted p) (_ bv52 64)))
(define-fun fraction ((p U)) U
  (let ((s (places p))) (bvshl (bvlshr (bvand (adjusted p) mask) s) s)))
(define-fun rendered ((p U)) U
  (bvadd (bvmul (high p) lead) (fraction p)))
; Convert a significand in [0,2*lead] to binary64 magnitude bits.
; For a subnormal the exponent code contributes zero. For a normal
; the implicit one already contributes one exponent step. A carry
; at the top finite exponent yields exactly positive infinity.
(define-fun encode ((m U)) U
  (ite (= m zero) zero (bvadd (bvshl (bvadd power (_ bv1022 64)) (_ bv52 64)) m)))
; Independent oracle on the ordered magnitude codes. Neighbors on
; this precision grid are equally spaced in the input binade. Choose
; by distance, using the implicit bit for parity at zero precision.
(define-fun target ((p U)) U
  (let ((lo (bvand bits (bvneg (unit p)))))
    (let ((hi (bvadd lo (unit p)))
          (odd (ite (= p zero) (distinct raw zero)
                    (= (bvand (bvlshr lo (places p)) one) one))))
      (let ((down (bvsub bits lo)) (up (bvsub hi bits)))
        (ite (or (bvugt down up) (and (= down up) odd)) hi lo)))))
(define-fun agrees ((p U)) Bool
  (and (bvult (places p) (_ bv64 64))
       (distinct (unit p) zero)
       (bvuge (adjusted p) mantissa)
       (bvule (high p) (_ bv2 64))
       (=> (= (high p) (_ bv2 64)) (= (fraction p) zero))
       (bvule (rendered p) #x0020000000000000)
       (bvule (encode (rendered p)) #x7ff0000000000000)
       (= (encode (rendered p)) (target p))))
(push) (assert (not (agrees (_ bv0 64)))) (check-sat) (pop)
(push) (assert (not (agrees (_ bv1 64)))) (check-sat) (pop)
(push) (assert (not (agrees (_ bv2 64)))) (check-sat) (pop)
(push) (assert (not (agrees (_ bv3 64)))) (check-sat) (pop)
(push) (assert (not (agrees (_ bv4 64)))) (check-sat) (pop)
(push) (assert (not (agrees (_ bv5 64)))) (check-sat) (pop)
(push) (assert (not (agrees (_ bv6 64)))) (check-sat) (pop)
(push) (assert (not (agrees (_ bv7 64)))) (check-sat) (pop)
(push) (assert (not (agrees (_ bv8 64)))) (check-sat) (pop)
(push) (assert (not (agrees (_ bv9 64)))) (check-sat) (pop)
(push) (assert (not (agrees (_ bv10 64)))) (check-sat) (pop)
(push) (assert (not (agrees (_ bv11 64)))) (check-sat) (pop)
(push) (assert (not (agrees (_ bv12 64)))) (check-sat) (pop)
(push) (assert (not (agrees (_ bv13 64)))) (check-sat) (pop)
