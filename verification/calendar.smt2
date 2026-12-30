; Proleptic Gregorian arithmetic in src/os.rs. Each query asks for a
; counterexample. Positive divisors give Rust div_euclid and rem_euclid.
(set-logic QF_LIA)
(define-fun fits64 ((x Int)) Bool
  (and (<= (- 9223372036854775808) x) (<= x 9223372036854775807)))
(define-fun fits32 ((x Int)) Bool
  (and (<= (- 2147483648) x) (<= x 2147483647)))
(define-fun jan ((year Int)) Int
  (let ((z (- year 1)))
    (- (+ (* 365 z) (div z 4) (- (div z 100)) (div z 400)) 719162)))
(define-fun leap ((year Int)) Int
  (ite (and (= (mod year 4) 0)
            (or (not (= (mod year 100) 0)) (= (mod year 400) 0))) 1 0))
(declare-const y Int)

; 1-3. Each floor term changes exactly at its own leap boundary.
; Establish its 400-year increment in the same arithmetic domain.
(define-fun four () Bool
  (and (= (- (div y 4) (div (- y 1) 4)) (ite (= (mod y 4) 0) 1 0))
       (= (- (div (+ y 399) 4) (div (- y 1) 4)) 100)))
(push)
(assert (not four))
(check-sat)
(pop)
(define-fun hundred () Bool
  (and (= (- (div y 100) (div (- y 1) 100)) (ite (= (mod y 100) 0) 1 0))
       (= (- (div (+ y 399) 100) (div (- y 1) 100)) 4)))
(push)
(assert (not hundred))
(check-sat)
(pop)
(define-fun cycle () Bool
  (and (= (- (div y 400) (div (- y 1) 400)) (ite (= (mod y 400) 0) 1 0))
       (= (- (div (+ y 399) 400) (div (- y 1) 400)) 1)))
(push)
(assert (not cycle))
(check-sat)
(pop)
; 4. Compose the three established terms into the calendar laws.
(push)
(assert (and four hundred cycle))
(assert (not (and (= (jan 1970) 0)
                  (= (- (jan (+ y 1)) (jan y)) (+ 365 (leap y)))
                  (= (- (jan (+ y 400)) (jan y)) 146097)
                  (= (mod 146097 7) 0))))
(check-sat)
(pop)

; 5. Bounds on the year estimate for every timestamp, including the
; intermediate product. All candidate years and adjacent years are in
; the January kernel's arithmetic domain, before the narrower tm check.
(declare-const stamp Int)
(define-fun days () Int (div stamp 86400))
(define-fun clock () Int (mod stamp 86400))
(define-fun guess () Int (+ 1970 (div (* days 400) 146097)))
(push)
(assert (fits64 stamp))
(assert (not (and (fits64 (* days 400)) (fits64 (+ days 4))
                  (<= (- 299999999998) guess) (<= guess 299999999998)
                  (<= (jan (- guess 1)) days) (< days (jan (+ guess 2)))
                  (= stamp (+ (* days 86400) clock))
                  (<= 0 (div clock 3600)) (< (div clock 3600) 24)
                  (= clock (+ (* 3600 (div clock 3600))
                              (* 60 (mod (div clock 60) 60)) (mod clock 60))))))
(check-sat)
(pop)

; 6. The single correction puts the timestamp inside the returned year.
; Use an arbitrary day and candidate satisfying the sandwich from (5).
(declare-const day Int)
(define-fun corrected () Int
  (ite (< day (jan y)) (- y 1) (ite (>= day (jan (+ y 1))) (+ y 1) y)))
(push)
(assert (and (<= (jan (- y 1)) day) (< day (jan (+ y 2)))))
(assert (not (and (<= (jan corrected) day) (< day (jan (+ corrected 1))))))
(check-sat)
(pop)

; 7. All partial sums in january() fit a signed 64-bit word.
(push)
(assert (and (<= (- 300000000000) y) (<= y 300000000000)))
(assert (let ((z (- y 1)))
  (let ((a (* 365 z)))
    (let ((b (+ a (div z 4))))
      (let ((c (- b (div z 100))))
        (not (and (fits64 z) (fits64 a) (fits64 b) (fits64 c)
                  (fits64 (+ c (div z 400))) (fits64 (jan y)))))))))
(check-sat)
(pop)

; 8. Month boundaries. A closed form counts days preceding a zero-based
; month independently of the February correction and the sequence of
; 30/31 day entries in month_lengths. The prefix at index 12 is next year.
(define-fun before ((m Int) (l Int)) Int
  (- (div (+ (* 367 m) 5) 12) (ite (< m 2) 0 (- 2 l))))
(define-fun length ((m Int) (l Int)) Int
  (ite (= m 1) (+ 28 l)
    (ite (or (= m 3) (= m 5) (= m 8) (= m 10)) 30 31)))
(declare-const month Int)
(declare-const l Int)
(push)
(assert (and (<= 0 l) (<= l 1) (<= 0 month) (< month 12)))
(assert (not (and (= (before 0 l) 0) (= (before 12 l) (+ 365 l))
                  (<= 0 (before month l)) (<= (before month l) 366)
                  (<= 28 (length month l)) (<= (length month l) 31)
                  (= (+ (before month l) (length month l)) (before (+ month 1) l)))))
(check-sat)
(pop)

; 9. Invariant of the month-subtraction loop. The remaining count is
; positive, and either identifies this month or advances within the array.
(declare-const ordinal Int)
(define-fun left () Int (- ordinal (before month l)))
(push)
(assert (and (<= 0 l) (<= l 1) (<= 0 month) (< month 12)
             (< (before month l) ordinal) (<= ordinal (+ 365 l))))
(assert (not (ite (<= left (length month l))
  (and (<= 1 left) (<= ordinal (before (+ month 1) l)))
  (and (< (+ month 1) 12) (< (before (+ month 1) l) ordinal)
       (= (- left (length month l)) (- ordinal (before (+ month 1) l)))))))
(check-sat)
(pop)

; 10. Month input is zero-based after getfield subtracts one. Any signed
; month has a year carry and valid array index, also before year 1.
(define-fun normalized () Int (+ y (div month 12)))
(define-fun index () Int (mod month 12))
(push)
(assert (and (fits32 (- y 1900)) (fits32 month)))
(assert (not (and (<= 0 index) (< index 12)
                  (= (+ (* y 12) month) (+ (* normalized 12) index))
                  (<= (- 2400000000) normalized) (<= normalized 2400000000)
                  (<= (- 1000000000000) (jan normalized))
                  (<= (jan normalized) 1000000000000))))
(check-sat)
(pop)

; 11. Constructor arithmetic with possibly noncanonical fields.
; jan1 has the bound established by (10); prefix is before(index,l).
(declare-const jan1 Int)
(declare-const prefix Int)
(declare-const hour Int)
(declare-const minute Int)
(declare-const second Int)
(declare-const dst Int)
(define-fun date () Int (- (+ jan1 prefix day) 1))
(define-fun h () Int (* (- hour dst) 3600))
(define-fun m () Int (* minute 60))
(define-fun raw () Int (+ h m second))
(define-fun time () Int (+ (* date 86400) h m second))
(push)
(assert (and (<= (- 1000000000000) jan1) (<= jan1 1000000000000)
             (<= 0 prefix) (<= prefix 366) (fits32 day)
             (fits32 hour) (fits32 minute) (fits32 second)
             (<= 0 dst) (<= dst 1)))
(assert (not (and (fits64 (+ jan1 prefix)) (fits64 (+ jan1 prefix day))
                  (fits64 date) (fits64 (* date 86400)) (fits64 (- hour dst))
                  (fits64 h) (fits64 m) (fits64 (+ (* date 86400) h))
                  (fits64 (+ (* date 86400) h m)) (fits64 time)
                  (= (div time 86400) (+ date (div raw 86400)))
                  (= (mod time 86400) (mod raw 86400)))))
(check-sat)
(pop)

; 12. ISO 8601 equivalence. For any consecutive year lengths 365 or
; 366, the Thursday rule and the Monday of the week containing Jan 4
; select the same ISO year and week. Unix day zero is Thursday.
(define-fun mondayIndex ((d Int)) Int (mod (+ d 3) 7))
(define-fun weekOne ((first Int)) Int (- (+ first 3) (mondayIndex (+ first 3))))
(declare-const previous Int)
(declare-const following Int)
(define-fun sundayIndex () Int (mod (+ day 4) 7))
(define-fun weekday () Int (mod (+ sundayIndex 6) 7))
(define-fun thursday () Int (- (+ day 3) weekday))
(define-fun isoStart ((d Int) (p Int) (j Int) (f Int)) Int
  (ite (< d j) p (ite (>= d f) f j)))
(define-fun base () Int (isoStart thursday previous jan1 following))
(define-fun week () Int (+ 1 (div (- thursday base) 7)))
(define-fun firstMonday () Int
  (isoStart day (weekOne previous) (weekOne jan1) (weekOne following)))
(push)
(assert (and (<= 365 (- jan1 previous)) (<= (- jan1 previous) 366)
             (<= 365 (- following jan1)) (<= (- following jan1) 366)
             (<= jan1 day) (< day following)))
(assert (not (and (= weekday (mondayIndex day)) (= (mondayIndex thursday) 3)
                  (= (weekOne base) firstMonday)
                  (= (< thursday jan1) (< day (weekOne jan1)))
                  (= (>= thursday following) (>= day (weekOne following)))
                  (= week (+ 1 (div (- day firstMonday) 7)))
                  (<= 1 week) (<= week 53))))
(check-sat)
(pop)

; 13. The GNU display operation is signed narrowing, not a restriction
; on the original date table. Both the original and the ISO year may
; cross INT_MAX. Narrowing never changes representable signed inputs.
(define-fun display ((x Int)) Int (- (mod (+ x 2147483648) 4294967296) 2147483648))
(push)
(assert (and (<= (- 2147483649) y) (<= y 2147485548)))
(assert (not (and (fits32 (display y))
                  (= (display y) (ite (fits32 y) y
                     (ite (< y 0) (+ y 4294967296) (- y 4294967296))))
                  (<= 0 (mod (display y) 100)) (< (mod (display y) 100) 100))))
(check-sat)
(pop)

; 14. A successfully parsed integer field is narrowed only after
; subtracting its offset. Saturation at i64::MIN must reject the field,
; exactly as the split signed bounds check for calendar inputs does.
(declare-const field Int)
(declare-const delta Int)
(define-fun adjusted () Int (- field delta))
(define-fun saturated () Int
  (ite (< adjusted (- 9223372036854775808)) (- 9223372036854775808) adjusted))
(push)
(assert (and (fits64 field) (or (= delta 0) (= delta 1) (= delta 1900))))
(assert (not (and (= (fits32 saturated)
                     (ite (>= field 0) (<= adjusted 2147483647)
                                        (<= (+ (- 2147483648) delta) field)))
                  (=> (fits32 saturated) (= saturated adjusted)))))
(check-sat)
(pop)

; 15. A serial day belongs to only one calendar year. This also
; identifies exactly which days pass the signed tm_year check.
(declare-const other Int)
(push)
(assert (and (<= (jan y) day) (< day (jan (+ y 1)))))
(assert (not (and (=> (and (<= (jan other) day) (< day (jan (+ other 1))))
                      (= other y))
                  (= (fits32 (- y 1900))
                     (and (<= (jan (- 1900 2147483648)) day)
                          (< day (jan (+ 1900 2147483648))))))))
(check-sat)
(pop)

; 16. The month loop's output is unique, and every accepted date/time
; decomposed by (5)-(9) recomposes to the input timestamp with DST off.
; This is an arithmetic identity even for -1, rejected later by os.time.
(define-fun inMonth ((i Int) (n Int) (b Int)) Bool
  (and (<= 0 i) (< i 12) (< (before i b) n) (<= n (before (+ i 1) b))))
(push)
(assert (and (fits64 stamp) (= ordinal (+ (- days jan1) 1))
             (<= 0 l) (<= l 1) (inMonth month ordinal l)))
(assert (not (and
  (=> (inMonth other ordinal l) (= month other))
  (<= 1 left) (<= left (length month l))
  (= stamp (+ (* (+ jan1 (before month l) left (- 1)) 86400)
              (* (div clock 3600) 3600)
              (* (mod (div clock 60) 60) 60) (mod clock 60))))))
(check-sat)
(pop)

; 17. Count Sunday- or Monday-based weeks starting with the first
; occurrence of that weekday. The days preceding it are week zero.
(define-fun weekNumber ((n Int) (w Int)) Int (div (- (+ n 6) w) 7))
(define-fun anchoredWeek ((d Int) (first Int)) Int
  (ite (< d first) 0 (+ 1 (div (- d first) 7))))
(define-fun firstSunday () Int (+ jan1 (mod (- (+ jan1 4)) 7)))
(define-fun firstMondayOfYear () Int (+ jan1 (mod (- (+ jan1 3)) 7)))
(push)
(assert (and (= ordinal (+ (- day jan1) 1)) (<= 1 ordinal) (<= ordinal 366)))
(assert (not (and (= (weekNumber ordinal sundayIndex) (anchoredWeek day firstSunday))
                  (= (weekNumber ordinal weekday) (anchoredWeek day firstMondayOfYear))
                  (<= 0 (weekNumber ordinal sundayIndex)) (<= (weekNumber ordinal sundayIndex) 53)
                  (<= 0 (weekNumber ordinal weekday)) (<= (weekNumber ordinal weekday) 53))))
(check-sat)
(pop)

; 18. ISO years have 52 or 53 complete weeks. A Thursday start,
; or a Wednesday start in a leap year, gives precisely 53 weeks.
(define-fun span () Int (- (weekOne following) (weekOne jan1)))
(push)
(assert (and (<= 0 l) (<= l 1) (= following (+ jan1 365 l))))
(assert (not (and (or (= span 364) (= span 371))
                  (= (= span 371)
                     (or (= (mondayIndex jan1) 3)
                         (and (= l 1) (= (mondayIndex jan1) 2)))))))
(check-sat)
(pop)

; 19. Converting to a 12-hour clock with AM/PM preserves the hour.
; All subsequent minute and second fields stay within their bounds.
(define-fun hour24 () Int (div clock 3600))
(define-fun hour12 () Int (+ (mod (+ hour24 11) 12) 1))
(push)
(assert (not (and (<= 1 hour12) (<= hour12 12)
                  (= hour24 (+ (mod hour12 12) (ite (< hour24 12) 0 12)))
                  (<= 0 (mod (div clock 60) 60)) (< (mod (div clock 60) 60) 60)
                  (<= 0 (mod clock 60)) (< (mod clock 60) 60))))
(check-sat)
(pop)

; 20. Century and abbreviated year partition an ordinary signed year,
; including years below zero. Narrowing may change the ISO year by a
; whole 32-bit period; its two decimal digits remain the positive residue.
(push)
(assert (and (<= (- 2147481748) y) (<= y 2147485547)))
(assert (not (and (= (display y) (+ (* (div (display y) 100) 100)
                                   (mod (display y) 100)))
                  (= (mod (display y) 100)
                     (ite (fits32 y) (mod y 100) (mod (+ y 4) 100)))
                  (<= 0 (mod y 100)) (< (mod y 100) 100))))
(check-sat)
(pop)

; Reviewed Rust arithmetic projected above. The source guard detects
; changes to these inputs. It does not establish refinement of the model.
; BEGIN DAY
; const DAY: i64 = 86400;
; END DAY
; BEGIN january
; fn january(year: i64) -> i64 {
;     let y = year - 1;
;     365 * y + y.div_euclid(4) - y.div_euclid(100) + y.div_euclid(400) - 719162
; }
; END january
; BEGIN month_lengths
; fn month_lengths(year: i64) -> [i64; 12] {
;     [
;         31,
;         28 + i64::from(january(year + 1) - january(year) == 366),
;         31,
;         30,
;         31,
;         30,
;         31,
;         31,
;         30,
;         31,
;         30,
;         31,
;     ]
; }
; END month_lengths
; BEGIN display_year
; fn display_year(year: i64) -> i64 {
;     if cfg!(all(target_os = "linux", target_env = "gnu")) {
;         i64::from(year as i32)
;     } else {
;         year
;     }
; }
; END display_year
; BEGIN from_time
;     fn from_time(time: i64) -> Result<Self> {
;         let days = time.div_euclid(DAY);
;         // Gregorian years repeat every 146097 days. The estimate differs
;         // by at most one year, including for dates before the epoch.
;         let mut year = 1970 + (days * 400).div_euclid(146097);
;         if days < january(year) {
;             year -= 1;
;         } else if days >= january(year + 1) {
;             year += 1;
;         }
;         i32::try_from(year - 1900).map_err(|_| RANGE)?;
;         let yday = days - january(year) + 1;
;         let mut day = yday;
;         let mut month = 1;
;         for length in month_lengths(year) {
;             if day <= length {
;                 break;
;             }
;             day -= length;
;             month += 1;
;         }
;         let seconds = time.rem_euclid(DAY);
;         Ok(Self {
;             year,
;             month,
;             day,
;             hour: seconds / 3600,
;             min: seconds / 60 % 60,
;             sec: seconds % 60,
;             yday,
;             weekday: (days + 4).rem_euclid(7),
;         })
;     }
; END from_time
; BEGIN week
;         let hour = (h + 11) % 12 + 1;
;         let period = if h < 12 { "AM" } else { "PM" };
;         let monday = (w + 6) % 7;
;         let y = display_year(year);
;         // The Thursday of the ISO week determines its year and week number.
;         let thursday = january(y) + j - 1 + 3 - monday;
;         let iso = if thursday < january(y) {
;             y - 1
;         } else if thursday >= january(y + 1) {
;             y + 1
;         } else {
;             y
;         };
;         let week = (thursday - january(iso)) / 7 + 1;
;         let iso = display_year(iso);
; END week
; BEGIN field_limits
;         let mut parts = [0; 6];
;         for (slot, (key, default, delta)) in parts.iter_mut().zip([
;             ("year", None, 1900),
;             ("month", None, 1),
;             ("day", None, 0),
;             ("hour", Some(12), 0),
;             ("min", Some(0), 0),
;             ("sec", Some(0), 0),
;         ]) {
; END field_limits
; BEGIN checked_field
;                 if i32::try_from(n.saturating_sub(delta)).is_ok() {
;                     *slot = n;
;                     continue;
;                 }
; END checked_field
; BEGIN constructor
;         let [year, month, day, hour, min, sec] = parts;
;         let month = month - 1;
;         let dst = self.calendar_field(&mut table, "isdst")?;
;         let year = year + month.div_euclid(12);
;         let days = january(year)
;             + month_lengths(year)[..month.rem_euclid(12) as usize]
;                 .iter()
;                 .sum::<i64>()
;             + day
;             - 1;
;         let time = days * DAY + (hour - i64::from(super::truth(&dst))) * 3600 + min * 60 + sec;
; END constructor
; BEGIN week_fields
;                 b'U' => format!("{:02}", (j + 6 - w) / 7),
;                 b'V' => format!("{week:02}"),
;                 b'W' => format!("{:02}", (j + 6 - monday) / 7),
;                 b'y' => format!("{:02}", year.rem_euclid(100)),
;                 b'Y' => y.to_string(),
; END week_fields
; BEGIN century
;                 b'C' => y.div_euclid(100).to_string(),
; END century
