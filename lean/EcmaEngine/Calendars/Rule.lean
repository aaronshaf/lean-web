import Ecma.Calendar

/-!
# How a calendar counts

A calendar other than that of ISO 8601 is three functions here: on which day a year starts, which months it has, and in which year a day is.
`Rule.Lawful` is what the proposal "Intl era and monthCode" takes for granted of each of them, and with it a day is a date and a date is a day,
each of one other (`dayOf_dateOf`, `dateOf_dayOf`).

Days are counted from 1 January 1970, which is day 0, as in `Ecma.Calendar`.
-/

namespace EcmaEngine.Calendars

/-- A month of a year: the number in its code, whether it is the leap month behind the one with that number, and how many days it has. -/
structure Month where
  number : Nat
  isLeap : Bool
  days : Nat
deriving DecidableEq, Repr

/-- How many days some months have. -/
def total : List Month → Nat
  | [] => 0
  | m :: ms => m.days + total ms

/-- Whether a month comes before another one, by their codes: a leap month comes behind the month with its number. -/
def Month.before (a b : Month) : Bool := Nat.blt a.number b.number || (Nat.beq a.number b.number && !a.isLeap && b.isLeap)

/-- How a calendar counts. -/
structure Rule where
  /-- How many months each year has besides leap months. -/
  common : Nat := 12
  /-- Whether a leap year has a month more, and not a day. -/
  hasLeapMonths : Bool := false
  /-- The day on which a year starts. -/
  first : Int → Int
  /-- The months of a year, in their order. -/
  months : Int → List Month
  /-- The year that a day is in. -/
  yearOf : Int → Int

/-- A date of a calendar: the year, and the month and the day, each counted from 1. -/
structure Date where
  year : Int
  month : Nat
  day : Nat
deriving DecidableEq, Repr

/-- The month that a day of the year is in, and the day of the month. All of these are counted from 0. -/
def locate : List Month → Nat → Nat × Nat
  | [], d => (0, d)
  | m :: ms, d => match Nat.blt d m.days with
    | true => (0, d)
    | false => match locate ms (d - m.days) with
      | (i, r) => (i + 1, r)

/-- The year that a day is in, when that is this one, the one before it or the one after it. -/
def settle (first : Int → Int) (y d : Int) : Int :=
  if d < first y then y - 1 else if first (y + 1) ≤ d then y + 1 else y

theorem settle_within {first : Int → Int} {y d : Int} (h₁ : first (y - 1) ≤ d) (h₂ : d < first (y + 2)) :
    first (settle first y d) ≤ d ∧ d < first (settle first y d + 1) := by
  unfold settle
  split
  · next h => exact ⟨h₁, by rw [show y - 1 + 1 = y by omega]; exact h⟩
  · next h =>
    split
    · next h' => exact ⟨h', by rw [show y + 1 + 1 = y + 2 by omega]; exact h₂⟩
    · next h' => omega

namespace Rule
variable (C : Rule)

/-- The date of a day. -/
def dateOf (d : Int) : Date :=
  let y := C.yearOf d
  match locate (C.months y) (d - C.first y).toNat with
  | (i, r) => { year := y, month := i + 1, day := r + 1 }

/-- The day of a date; `none` for a month or a day that isn't there. -/
def dayOf? (x : Date) : Option Int :=
  match x.month, x.day with
  | i + 1, r + 1 => match (C.months x.year)[i]? with
    | some m => match Nat.blt r m.days with
      | true => some (C.first x.year + total ((C.months x.year).take i) + r)
      | false => none
    | none => none
  | _, _ => none

/-- What is so of every calendar. -/
structure Lawful : Prop where
  /-- Behind the last day of a year comes the first day of the next one. -/
  next : ∀ y, C.first (y + 1) = C.first y + total (C.months y)
  /-- A day is in one year. -/
  within : ∀ d, C.first (C.yearOf d) ≤ d ∧ d < C.first (C.yearOf d + 1)
  /-- Each month has a day. -/
  has_days : ∀ y, ∀ m ∈ C.months y, 0 < m.days
  /-- The months of a year are in the order of their codes, and no two have the same one. -/
  in_order : ∀ y, (C.months y).Pairwise fun a b => a.before b = true
  /-- Every year has each month that is no leap month. -/
  has_common : ∀ y, ((C.months y).filter fun m => !m.isLeap).map (·.number) = List.range' 1 C.common
  /-- A leap month has the number of a month that every year has. -/
  leap_number : ∀ y, ∀ m ∈ C.months y, 1 ≤ m.number ∧ m.number ≤ C.common

end Rule

/-! ## A day is one date -/

theorem blt_iff {a b : Nat} : Nat.blt a b = true ↔ a < b := by rw [Nat.blt_eq]

theorem locate_spec : ∀ (ms : List Month) (d : Nat), d < total ms →
    ∃ m, ms[(locate ms d).1]? = some m ∧ (locate ms d).2 < m.days ∧ total (ms.take (locate ms d).1) + (locate ms d).2 = d
  | [], d, h => absurd h (Nat.not_lt_zero _)
  | m :: ms, d, h => by
    unfold locate
    cases hb : Nat.blt d m.days with
    | true => exact ⟨m, rfl, blt_iff.1 hb, by simp [total]⟩
    | false =>
      have hle : m.days ≤ d := Nat.not_lt.1 fun hlt => by rw [blt_iff.2 hlt] at hb; cases hb
      obtain ⟨n, h₁, h₂, h₃⟩ := locate_spec ms (d - m.days) (by simp only [total] at h; omega)
      refine ⟨n, h₁, h₂, ?_⟩
      show total ((m :: ms).take ((locate ms (d - m.days)).1 + 1)) + _ = d
      rw [List.take_succ_cons]
      simp only [total]
      omega

theorem locate_total : ∀ (ms : List Month) (i r : Nat) (m : Month), ms[i]? = some m → r < m.days → locate ms (total (ms.take i) + r) = (i, r)
  | [], i, _, _, h, _ => by simp at h
  | m :: ms, 0, r, n, h, hr => by
    obtain rfl : m = n := by simpa using h
    unfold locate
    simp only [List.take_zero, total, Nat.zero_add, blt_iff.2 hr]
  | m :: ms, i + 1, r, n, h, hr => by
    unfold locate
    rw [List.take_succ_cons]
    simp only [total]
    have : Nat.blt (m.days + total (ms.take i) + r) m.days = false := by
      cases hb : Nat.blt _ _ with
      | false => rfl
      | true => have := blt_iff.1 hb; omega
    rw [this]
    have h' := locate_total ms i r n (by simpa using h) hr
    rw [show m.days + total (ms.take i) + r - m.days = total (ms.take i) + r by omega, h']

theorem total_take_lt {ms : List Month} {i r : Nat} {m : Month} (h : ms[i]? = some m) (hr : r < m.days) : total (ms.take i) + r < total ms := by
  induction ms generalizing i with
  | nil => simp at h
  | cons n ms ih =>
    cases i with
    | zero => obtain rfl : n = m := by simpa using h
              simp only [List.take_zero, total]; omega
    | succ i =>
      have := ih (i := i) (by simpa using h)
      rw [List.take_succ_cons]
      simp only [total]
      omega

namespace Rule.Lawful
variable {C : Rule} (h : C.Lawful)
include h

theorem first_lt (y : Int) (hy : C.months y ≠ []) : C.first y < C.first (y + 1) := by
  rw [h.next]
  cases hm : C.months y with
  | nil => exact absurd hm hy
  | cons m ms =>
    have := h.has_days y m (hm ▸ List.mem_cons_self)
    simp only [total]
    omega

theorem first_le (y : Int) (k : Nat) : C.first y ≤ C.first (y + k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have := h.next (y + k)
    rw [show y + ((k + 1 : Nat) : Int) = y + k + 1 by omega, this]
    omega

/-- The year of a day is the only one that has it. -/
theorem yearOf_eq {y d : Int} (h₁ : C.first y ≤ d) (h₂ : d < C.first (y + 1)) : C.yearOf d = y := by
  have ⟨w₁, w₂⟩ := h.within d
  rcases Int.lt_trichotomy (C.yearOf d) y with hlt | heq | hgt
  · have := h.first_le (C.yearOf d + 1) (y - (C.yearOf d + 1)).toNat
    rw [show C.yearOf d + 1 + ((y - (C.yearOf d + 1)).toNat : Int) = y by omega] at this
    omega
  · exact heq
  · have := h.first_le (y + 1) (C.yearOf d - (y + 1)).toNat
    rw [show y + 1 + ((C.yearOf d - (y + 1)).toNat : Int) = C.yearOf d by omega] at this
    omega

/-- spec 010 FR10: the date of a day is the date of no other one. -/
theorem dayOf_dateOf (d : Int) : C.dayOf? (C.dateOf d) = some d := by
  have ⟨w₁, w₂⟩ := h.within d
  have hn := h.next (C.yearOf d)
  obtain ⟨m, h₁, h₂, h₃⟩ := locate_spec (C.months (C.yearOf d)) (d - C.first (C.yearOf d)).toNat (by omega)
  simp only [dateOf, dayOf?, h₁, blt_iff.2 h₂, Option.some.injEq]
  omega

/-- spec 010 FR10: and each date that there is comes back from its day. -/
theorem dateOf_dayOf {x : Date} {d : Int} (hx : C.dayOf? x = some d) : C.dateOf d = x := by
  obtain ⟨y, month, day⟩ := x
  unfold dayOf? at hx
  cases month with
  | zero => simp at hx
  | succ i =>
    cases day with
    | zero => simp at hx
    | succ r =>
      simp only at hx
      cases hm : (C.months y)[i]? with
      | none => simp [hm] at hx
      | some m =>
        cases hr : Nat.blt r m.days with
        | false => simp [hm, hr] at hx
        | true =>
          simp only [hm, hr, Option.some.injEq] at hx
          have hlt := total_take_lt hm (blt_iff.1 hr)
          have hy : C.yearOf d = y := h.yearOf_eq (by omega) (by rw [h.next]; omega)
          simp only [dateOf, hy]
          rw [show (d - C.first y).toNat = total ((C.months y).take i) + r by omega, locate_total _ _ _ _ hm (blt_iff.1 hr)]

/-- In a year without a leap month the number of a month is its place. -/
theorem number_of_common_year (y : Int) (hy : ∀ m ∈ C.months y, m.isLeap = false) {i : Nat} {m : Month} (hm : (C.months y)[i]? = some m) : m.number =
    i + 1 := by
  have e : (C.months y).filter (fun m => !m.isLeap) = C.months y := List.filter_eq_self.2 fun m hm => by rw [hy m hm]; rfl
  have := h.has_common y
  rw [e] at this
  have h₁ : ((C.months y).map (·.number))[i]? = some m.number := by rw [List.getElem?_map, hm]; rfl
  have hi : i < (List.range' 1 C.common).length := by
    rw [← this, List.length_map]
    exact (List.getElem?_eq_some_iff.1 hm).1
  rw [this, List.getElem?_eq_getElem hi, List.getElem_range'] at h₁
  have := Option.some.inj h₁
  omega

end Rule.Lawful

/-! ## The numbers of a date -/

/-- What a Calendar Date Record says of a date besides its era (`table-temporal-calendar-date-record-fields`). -/
structure Parts where
  year : Int
  /-- The place of the month in its year, from 1. -/
  month : Nat
  /-- The month itself, which gives the code. -/
  named : Month
  day : Nat
  /-- From 1, which is Monday. -/
  dayOfWeek : Int
  dayOfYear : Int
  daysInMonth : Nat
  daysInYear : Nat
  monthsInYear : Nat
  isInLeapYear : Bool
deriving DecidableEq, Repr

namespace Rule
variable (C : Rule)

/-- Whether a year is a leap year: it has a month more than others in a calendar that puts whole months in, and in one that does not a day more: 366
by the sun, and 355 by the moon. -/
def isLeapYear (year : Int) : Bool :=
  if C.hasLeapMonths then (C.months year).any (·.isLeap) else total (C.months year) == 366 || total (C.months year) == 355

/-- The numbers of the date that a day is. 1 January 1970 was a Thursday. -/
def partsOf (d : Int) : Parts :=
  let x := C.dateOf d
  let ms := C.months x.year
  let m := (ms[x.month - 1]?).getD { number := 0, isLeap := false, days := 0 }
  { year := x.year, month := x.month, named := m, day := x.day, dayOfWeek := (d + 3) % 7 + 1, dayOfYear := d - C.first x.year + 1
    daysInMonth := m.days, daysInYear := total ms, monthsInYear := ms.length, isInLeapYear := C.isLeapYear x.year }

/-- spec 010 FR10 (`sup-temporal-calendar-date-records`): the month, the day and the day of the year are counted from 1 and end where the month, the
year and the months of the year do; the day of the year is that of the months before it and the day; and the three numbers lead back to the day. -/
theorem Lawful.partsOf_spec {C : Rule} (h : C.Lawful) (d : Int) : let p := C.partsOf d
    (1 ≤ p.month ∧ p.month ≤ p.monthsInYear) ∧ (1 ≤ p.day ∧ p.day ≤ p.daysInMonth) ∧ (1 ≤ p.dayOfYear ∧ p.dayOfYear ≤ p.daysInYear) ∧
      (1 ≤ p.dayOfWeek ∧ p.dayOfWeek ≤ 7) ∧
      (C.months p.year)[p.month - 1]? = some p.named ∧ p.named.days = p.daysInMonth ∧
        p.dayOfYear = total ((C.months p.year).take (p.month - 1)) + p.day ∧
      C.dayOf? { year := p.year, month := p.month, day := p.day } = some d := by
  have ⟨w₁, w₂⟩ := h.within d
  rw [h.next] at w₂
  have ⟨m, l₁, l₂, l₃⟩ := locate_spec (C.months (C.yearOf d)) (d - C.first (C.yearOf d)).toNat (by omega)
  have back := h.dayOf_dateOf d
  have hlt : (locate (C.months (C.yearOf d)) (d - C.first (C.yearOf d)).toNat).1 < (C.months (C.yearOf d)).length := by
    exact (List.getElem?_eq_some_iff.1 l₁).1
  simp only [partsOf, dateOf, Nat.add_sub_cancel, l₁, Option.getD_some] at back ⊢
  exact ⟨by omega, by omega, by omega, by omega, trivial, trivial, by omega, back⟩

end Rule

end EcmaEngine.Calendars
