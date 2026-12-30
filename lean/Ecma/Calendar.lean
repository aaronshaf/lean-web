import Ecma.Notation.Name

/-!
# The calendar

Days since the epoch, midnight at the beginning of 1 January 1970 UTC, as dates of the proleptic Gregorian calendar (§21.4.1).
The algorithms of §21.4.1 compute with Numbers and are transcribed. Three sentences there and in the Date Time String Format
(§21.4.1.32) say what a date is without steps, and that is what these functions are for.
-/

namespace Ecma.Calendar

/-- DayFromYear (§21.4.1.6), on integers: "the day number of the first day of year _y_". -/
def dayFromYear (y : Int) : Int := 365 * (y - 1970) + (y - 1969) / 4 - (y - 1901) / 100 + (y - 1601) / 400

/-- The year that a day is in. 400 years have 146,097 days, 100 years 36,524 and 4 years 1,461; the last year of 4 has a day
more, except at the end of 100 years, and the last 100 of 400 years have a day more. Counting is from the first day of
1601, the year after one that is divisible by 400. -/
def yearOfDay (d : Int) : Int :=
  let r := (d + 134774) % 146097
  let c := min (r / 36524) 3
  let q := (r - 36524 * c) / 1461
  1601 + 400 * ((d + 134774) / 146097) + 100 * c + 4 * q + min ((r - 36524 * c - 1461 * q) / 365) 3

theorem dayFromYear_digits (e c q y : Int) (hc : 0 ≤ c ∧ c ≤ 3) (hq : 0 ≤ q ∧ q ≤ 24) (hy : 0 ≤ y ∧ y ≤ 3) :
    dayFromYear (1601 + 400 * e + 100 * c + 4 * q + y) = 146097 * e + 36524 * c + 1461 * q + 365 * y - 134774 := by
  unfold dayFromYear
  omega

/-- spec 011 FR2: "the largest integral Number _y_ (closest to +∞) such that TimeFromYear(_y_) ≤ _t_" (§21.4.1.8), for the day
that _t_ is in: the year starts on this day or before, and the next one after it. -/
theorem yearOfDay_spec (d : Int) : dayFromYear (yearOfDay d) ≤ d ∧ d < dayFromYear (yearOfDay d + 1) := by
  unfold yearOfDay
  simp only
  generalize hr : (d + 134774) % 146097 = r
  generalize he : (d + 134774) / 146097 = e
  have hd : d = 146097 * e + r - 134774 := by omega
  have hr0 : 0 ≤ r ∧ r ≤ 146096 := by omega
  generalize hc : min (r / 36524) 3 = c
  have hc0 : 0 ≤ c ∧ c ≤ 3 ∧ 0 ≤ r - 36524 * c ∧ (r - 36524 * c ≤ 36523 ∨ c = 3 ∧ r - 36524 * c ≤ 36524) := by omega
  generalize hs : r - 36524 * c = s at *
  generalize hq : s / 1461 = q
  have hq0 : 0 ≤ q ∧ q ≤ 24 ∧ 0 ≤ s - 1461 * q ∧ s - 1461 * q ≤ 1460 ∧ (q = 24 → s - 1461 * q ≤ 1459 ∨ c = 3) := by omega
  generalize ht : s - 1461 * q = t at *
  generalize hy : min (t / 365) 3 = y
  have hy0 : 0 ≤ y ∧ y ≤ 3 ∧ 365 * y ≤ t ∧ (t < 365 * y + 365 ∨ y = 3 ∧ t = 1460) := by omega
  rw [dayFromYear_digits e c q y ⟨hc0.1, hc0.2.1⟩ ⟨hq0.1, hq0.2.1⟩ ⟨hy0.1, hy0.2.1⟩]
  constructor
  · omega
  · by_cases h3 : y = 3
    · by_cases h24 : q = 24
      · by_cases hc3 : c = 3
        · have := dayFromYear_digits (e + 1) 0 0 0 (by omega) (by omega) (by omega)
          rw [show 1601 + 400 * e + 100 * c + 4 * q + y + 1 = 1601 + 400 * (e + 1) + 100 * 0 + 4 * 0 + 0 by omega, this]
          omega
        · have := dayFromYear_digits e (c + 1) 0 0 (by omega) (by omega) (by omega)
          rw [show 1601 + 400 * e + 100 * c + 4 * q + y + 1 = 1601 + 400 * e + 100 * (c + 1) + 4 * 0 + 0 by omega, this]
          omega
      · have := dayFromYear_digits e c (q + 1) 0 (by omega) (by omega) (by omega)
        rw [show 1601 + 400 * e + 100 * c + 4 * q + y + 1 = 1601 + 400 * e + 100 * c + 4 * (q + 1) + 0 by omega, this]
        omega
    · have := dayFromYear_digits e c q (y + 1) (by omega) (by omega) (by omega)
      rw [show 1601 + 400 * e + 100 * c + 4 * q + y + 1 = 1601 + 400 * e + 100 * c + 4 * q + (y + 1) by omega, this]
      omega

/-- spec 011 FR2: years start one after the other, so no larger year than `yearOfDay d` starts on `d` or before. -/
theorem dayFromYear_lt (y : Int) : dayFromYear y < dayFromYear (y + 1) := by
  unfold dayFromYear
  omega

/-- Whether a year has 366 days (DaysInYear, §21.4.1.5). -/
def isLeapYear (y : Int) : Bool := (y % 4 == 0 && y % 100 != 0) || y % 400 == 0

/-- How many days of a year are before a month, from 0 for January (§21.4.1.11). -/
def daysBeforeMonth (y : Int) (month : Nat) : Int :=
  let leap := match isLeapYear y with
    | true => 1
    | false => 0
  match month with
  | 0 => 0
  | 1 => 31
  | 2 => 59 + leap
  | 3 => 90 + leap
  | 4 => 120 + leap
  | 5 => 151 + leap
  | 6 => 181 + leap
  | 7 => 212 + leap
  | 8 => 243 + leap
  | 9 => 273 + leap
  | 10 => 304 + leap
  | _ => 334 + leap

/-- spec 011 FR2: after December comes the next year. -/
theorem december (y : Int) : dayFromYear y + daysBeforeMonth y 11 + 31 = dayFromYear (y + 1) := by
  unfold dayFromYear daysBeforeMonth isLeapYear
  simp only
  split
  · next h => simp at h; omega
  · next h => simp at h; omega

/-- The day a month starts on. -/
def monthStart (y : Int) (month : Nat) : Int := dayFromYear y + daysBeforeMonth y month

/-- The last month from `month` down that starts on day `d` of its year or before. -/
def monthFrom (y d : Int) : (month : Nat) → Nat
  | 0 => 0
  | m + 1 => match decide (daysBeforeMonth y (m + 1) ≤ d) with
    | true => m + 1
    | false => monthFrom y d m

/-- The year, the month from 0 and the day of the month from 1 of a day. -/
def dateOfDay (day : Int) : Int × Nat × Nat :=
  let y := yearOfDay day
  let d := day - dayFromYear y
  let m := monthFrom y d 11
  (y, m, (d - daysBeforeMonth y m).toNat + 1)

/-- The month that `monthFrom` finds is the last one that starts on the day of the year or before it: the next one starts later. -/
theorem monthFrom_spec (y d : Int) (h : 0 ≤ d) : ∀ n, daysBeforeMonth y (monthFrom y d n) ≤ d ∧ monthFrom y d n ≤ n ∧
    (monthFrom y d n < n → d < daysBeforeMonth y (monthFrom y d n + 1))
  | 0 => ⟨by simpa [monthFrom, daysBeforeMonth] using h, Nat.le_refl _, fun h => absurd h (Nat.lt_irrefl _)⟩
  | n + 1 => by
    unfold monthFrom
    cases hd : decide (daysBeforeMonth y (n + 1) ≤ d) with
    | true => exact ⟨of_decide_eq_true hd, Nat.le_refl _, fun h => absurd h (Nat.lt_irrefl _)⟩
    | false =>
      have ⟨h₁, h₂, h₃⟩ := monthFrom_spec y d h n
      refine ⟨h₁, by simp only; omega, fun _ => ?_⟩
      simp only
      rcases Nat.lt_or_eq_of_le h₂ with hlt | heq
      · exact h₃ hlt
      · rw [heq]; have := of_decide_eq_false hd; omega

/-- spec 010 FR10 (Temporal, `sec-temporal-iso-date-records`): the date of a day is one that there is: its month, which counts from 0, is one of
twelve, and the month has its day, which counts from 1. -/
theorem dateOfDay_valid (day : Int) : (dateOfDay day).2.1 ≤ 11 ∧ 1 ≤ (dateOfDay day).2.2 ∧
    ((dateOfDay day).2.1 = 11 → (dateOfDay day).2.2 ≤ 31) ∧
    ((dateOfDay day).2.1 < 11 → ((dateOfDay day).2.2 : Int) ≤
      daysBeforeMonth (dateOfDay day).1 ((dateOfDay day).2.1 + 1) - daysBeforeMonth (dateOfDay day).1 (dateOfDay day).2.1) := by
  have ⟨h₁, h₂⟩ := yearOfDay_spec day
  have hd := december (yearOfDay day)
  have ⟨m₁, m₂, m₃⟩ := monthFrom_spec (yearOfDay day) (day - dayFromYear (yearOfDay day)) (by omega) 11
  simp only [dateOfDay]
  refine ⟨m₂, by omega, fun h => ?_, fun h => ?_⟩
  · rw [h] at m₁ ⊢; omega
  · have := m₃ h; omega

/-- How many milliseconds a day has. -/
def msPerDay : Int := 86400000

/-! ## Date Time String Format (§21.4.1.32) -/

/-- A date and time that a String describes: the milliseconds from the epoch on the clock it speaks of, and how many
milliseconds that clock is ahead of UTC; `none` for local time. -/
structure DateTime where
  time : Int
  offset : Option Int
deriving DecidableEq, Repr

/-- The milliseconds of a date and a time of day; the month counts from 0. A day beyond the end of its month is one of the next
month, as in MakeDay (§21.4.1.28). -/
def timeOf (year : Int) (month day hour minute second ms : Nat) : Int :=
  (monthStart year month + day - 1) * msPerDay +
    ((hour * 60 + minute) * 60 + second) * 1000 + ms

/-- `n` decimal digits at the start of a text: their value, and what follows. -/
def digits : (n : Nat) → (value : Nat) → List Nat → Option (Nat × List Nat)
  | 0, v, us => some (v, us)
  | n + 1, v, u :: us => match Nat.ble 0x30 u && Nat.ble u 0x39 with
    | true => digits n (v * 10 + (u - 0x30)) us
    | false => none
  | _ + 1, _, [] => none

/-- `n` digits with a value from `lo` to `hi`. -/
def digitsIn (n lo hi : Nat) (us : List Nat) : Option (Nat × List Nat) :=
  match digits n 0 us with
  | some (v, us) => match Nat.ble lo v && Nat.ble v hi with
    | true => some (v, us)
    | false => none
  | none => none

/-- "`YYYY` is the year … as four decimal digits from 0000 to 9999, or as an expanded year of *"+"* or *"-"* followed by six
decimal digits. … The representation of the year 0 as -000000 is invalid." -/
def yearIn : List Nat → Option (Int × List Nat)
  | 0x2B :: us => match digits 6 0 us with
    | some (y, us) => some (y, us)
    | none => none
  | 0x2D :: us => match digits 6 0 us with
    | some (0, _) => none
    | some (y, us) => some (-(y : Int), us)
    | none => none
  | us => match digits 4 0 us with
    | some (y, us) => some (y, us)
    | none => none

/-- `YYYY`, `YYYY-MM` or `YYYY-MM-DD`: the year, the month from 0 and the day. "When the `MM` or `DD` elements are absent, *"01"* is
used." -/
def dateIn (us : List Nat) : Option ((Int × Nat × Nat) × List Nat) :=
  match yearIn us with
  | none => none
  | some (y, 0x2D :: us) => match digitsIn 2 1 12 us with
    | none => none
    | some (m, 0x2D :: us) => match digitsIn 2 1 31 us with
      | none => none
      | some (d, us) => some ((y, m - 1, d), us)
    | some (m, us) => some ((y, m - 1, 1), us)
  | some (y, us) => some ((y, 0, 1), us)

/-- `HH:mm`, `HH:mm:ss` or `HH:mm:ss.sss`, in milliseconds. `24:00` is "the midnight at the end of" the day. "When the `HH`, `mm`,
or `ss` elements are absent, *"00"* is used. When the `sss` element is absent, *"000"* is used." -/
def timeIn (us : List Nat) : Option (Nat × List Nat) :=
  match digitsIn 2 0 24 us with
  | some (h, 0x3A :: us) => match digitsIn 2 0 59 us with
    | none => none
    | some (m, 0x3A :: us) => match digitsIn 2 0 59 us with
      | none => none
      | some (s, 0x2E :: us) => match digitsIn 3 0 999 us with
        | none => none
        | some (ms, us) => within (((h * 60 + m) * 60 + s) * 1000 + ms) us
      | some (s, us) => within (((h * 60 + m) * 60 + s) * 1000) us
    | some (m, us) => within ((h * 60 + m) * 60000) us
  | _ => none
where
  within (t : Nat) (us : List Nat) : Option (Nat × List Nat) :=
    match Nat.ble t 86400000 with
    | true => some (t, us)
    | false => none

/-- `Z`, or "*"+"* or *"-"* followed by a time expression `HH:mm`", in milliseconds ahead of UTC. -/
def offsetIn : List Nat → Option Int
  | [0x5A] => some 0
  | sign :: us => match digitsIn 2 0 23 us with
    | some (h, 0x3A :: us) => match digitsIn 2 0 59 us with
      | some (m, []) => match sign with
        | 0x2B => some ((h * 60 + m : Nat) * 60000 : Int)
        | 0x2D => some (-((h * 60 + m : Nat) * 60000 : Int))
        | _ => none
      | _ => none
    | _ => none
  | [] => none

/-- The date and time that a String in the Date Time String Format stands for. "When the UTC offset representation is absent,
date-only forms are interpreted as a UTC time and date-time forms are interpreted as a local time" (§21.4.3.2). -/
def parse (us : List Nat) : Option DateTime :=
  match dateIn us with
  | some ((y, m, d), []) => some ⟨timeOf y m d 0 0 0 0, some 0⟩
  | some ((y, m, d), 0x54 :: us) => match timeIn us with
    | some (t, []) => some ⟨timeOf y m d 0 0 0 0 + t, none⟩
    | some (t, us) => match offsetIn us with
      | some o => some ⟨timeOf y m d 0 0 0 0 + t, some o⟩
      | none => none
    | none => none
  | _ => none

/-- The last `n` decimal digits of a number. -/
def padded : (n v : Nat) → (rest : List Nat) → List Nat
  | 0, _, rest => rest
  | n + 1, v, rest => padded n (Nat.div v 10) ((0x30 + Nat.mod v 10) :: rest)

/-- `YYYY`, or an expanded year. -/
def yearText (y : Int) : List Nat :=
  match decide (0 ≤ y) && decide (y ≤ 9999), decide (0 ≤ y) with
  | true, _ => padded 4 y.toNat []
  | false, true => 0x2B :: padded 6 y.toNat []
  | false, false => 0x2D :: padded 6 y.natAbs []

/-- `YYYY-MM-DDTHH:mm:ss.sssZ`, for milliseconds since the epoch. -/
def format (t : Int) : List Nat :=
  let ms := (t % msPerDay).toNat
  match dateOfDay (t / msPerDay) with
  | (y, m, d) => yearText y ++ 0x2D :: padded 2 (m + 1) (0x2D :: padded 2 d (0x54 :: padded 2 (Nat.div ms 3600000)
      (0x3A :: padded 2 (Nat.mod (Nat.div ms 60000) 60) (0x3A :: padded 2 (Nat.mod (Nat.div ms 1000) 60)
        (0x2E :: padded 3 (Nat.mod ms 1000) [0x5A])))))

end Ecma.Calendar
