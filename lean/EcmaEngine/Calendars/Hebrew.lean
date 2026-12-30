import EcmaEngine.Calendars.Reckoned

/-!
# The Hebrew calendar

Its months follow the moon and its years the sun: 19 years have 235 months. The years are those of the civil calendar, whose first month is
Tishrei, and the leap month comes behind the fifth one ("Intl era and monthCode", `sec-ecma402-calendar-types` and `table-additional-month-codes`).

A year begins on the day of its first new moon, but later for one of four reasons. The new moon is reckoned, not seen: from one to the next there are
29 days, 12 hours and 793 of 1,080 parts of an hour. A day begins at six in the evening. These rules are as old as the calendar.
-/

namespace EcmaEngine.Calendars

namespace Hebrew

/-- How many months there are before a year, counted from the start of year 1. -/
def monthsBefore (y : Int) : Int := (235 * (y - 1) + 1) / 19

/-- The new moon of the first month of a year, in parts from a Saturday at six in the evening. That of year 1 was on Monday, five hours and 204 parts
into the day. A day has 25,920 parts, and a month 765,433. -/
def newMoon (y : Int) : Int := 25920 + 5 * 1080 + 204 + 765433 * monthsBefore y

/-- Whether a year has thirteen months: seven of 19 have. -/
def isLeap (y : Int) : Bool := decide ((7 * y + 1) % 19 < 7)

/-- The first day of a year, counted from a Sunday, for its new moon and for whether it and the year before have thirteen months.

- When the new moon comes at noon or later, the next day.
- When it comes on a Tuesday at 9 hours and 204 parts or later, and the year has twelve months, Thursday: the year would have 356 days.
- When it comes on a Monday at 15 hours and 589 parts or later, and the year before had thirteen months, Tuesday: that one would have 382 days.
- No year begins on a Sunday, a Wednesday or a Friday, but a day later. -/
def firstAfter (n : Int) (isLeap afterLeap : Bool) : Int :=
  let d := if 18 * 1080 ≤ n % 25920 then n / 25920 + 1
    else if isLeap = false ∧ n / 25920 % 7 = 2 ∧ 9 * 1080 + 204 ≤ n % 25920 then n / 25920 + 2
    else if afterLeap = true ∧ n / 25920 % 7 = 1 ∧ 15 * 1080 + 589 ≤ n % 25920 then n / 25920 + 1
    else n / 25920
  if d % 7 = 0 ∨ d % 7 = 3 ∨ d % 7 = 5 then d + 1 else d

/-- The first day of a year, counted from the Sunday of the week in which year 1 begins. -/
def firstOf (y : Int) : Int := firstAfter (newMoon y) (isLeap y) (isLeap (y - 1))

/-- The months of a year with `days` days. The second and the third are those whose lengths the first day of the next year decides: a full year has
355 or 385 days, and one that lacks a day 353 or 383. -/
def monthsOf (days : Int) (isLeap : Bool) : List Month :=
  let second := if days % 10 = 5 then 30 else 29
  let third := if days % 10 = 3 then 29 else 30
  match isLeap with
  | true => common 1 [30, second, third, 29, 30] ++ { number := 5, isLeap := true, days := 30 } :: common 6 [29, 30, 29, 30, 29, 30, 29]
  | false => common 1 [30, second, third, 29, 30, 29, 30, 29, 30, 29, 30, 29]

/-- The day on which a year starts. The Sunday of the week in which year 1 begins is 6 September of the year -3760. -/
def first (y : Int) : Int := firstOf y - 2092591

/-- The year that a day is in, or the one before it or behind it: a year has 35,975,351 / 98,496 days on average. -/
def about (d : Int) : Int := 98496 * (d + 2092591) / 35975351 + 1

end Hebrew

/-- The Hebrew calendar. -/
def hebrew : Rule where
  hasLeapMonths := true
  first := Hebrew.first
  months y := Hebrew.monthsOf (Hebrew.firstOf (y + 1) - Hebrew.firstOf y) (Hebrew.isLeap y)
  yearOf d := settle Hebrew.first (Hebrew.about d) d

/-! ## It is lawful -/

namespace Hebrew

theorem isLeap_iff (y : Int) : isLeap y = true ↔ (7 * y + 1) % 19 < 7 := decide_eq_true_iff
theorem isLeap_not (y : Int) : isLeap y = false ↔ ¬ (7 * y + 1) % 19 < 7 := decide_eq_false_iff_not

theorem firstAfter_bounds (n : Int) (a b : Bool) : n / 25920 ≤ firstAfter n a b ∧ firstAfter n a b ≤ n / 25920 + 2 := by
  unfold firstAfter
  simp only
  repeat' split
  all_goals omega

/-- A year with twelve months has 353, 354 or 355 days. -/
theorem common_year (n : Int) (before after : Bool) :
    let d := firstAfter (n + 12 * 765433) after false - firstAfter n false before
    d = 353 ∨ d = 354 ∨ d = 355 := by
  unfold firstAfter
  simp only [true_and, Bool.false_eq_true, false_and, ite_false]
  cases before <;> cases after <;> simp only [true_and, Bool.false_eq_true, Bool.true_eq_false, false_and, ite_false] <;> repeat' split
  all_goals omega

/-- A year with thirteen months has 383, 384 or 385 days; there is none such before it, nor behind it. -/
theorem leap_year (n : Int) :
    let d := firstAfter (n + 13 * 765433) false true - firstAfter n true false
    d = 383 ∨ d = 384 ∨ d = 385 := by
  unfold firstAfter
  simp only [true_and, Bool.false_eq_true, Bool.true_eq_false, false_and, ite_false]
  repeat' split
  all_goals omega

theorem monthsBefore_eq (y : Int) : monthsBefore y = 12 * (y - 1) + (7 * (y - 1) + 1) / 19 := by unfold monthsBefore; omega

theorem newMoon_next (y : Int) : newMoon (y + 1) = newMoon y + (if isLeap y = true then 13 else 12) * 765433 := by
  unfold newMoon
  rw [monthsBefore_eq, monthsBefore_eq, show y + 1 - 1 = y by omega]
  split
  · next h =>
    have h := (isLeap_iff y).1 h
    have : (7 * (y - 1) + 1) / 19 = (7 * y + 1) / 19 - 1 := by omega
    omega
  · next h =>
    have h := (isLeap_not y).1 (by simpa using h)
    have : (7 * (y - 1) + 1) / 19 = (7 * y + 1) / 19 := by omega
    omega

theorem days_of (y : Int) : (isLeap y = false ∧ let d := firstOf (y + 1) - firstOf y; d = 353 ∨ d = 354 ∨ d = 355) ∨
    (isLeap y = true ∧ let d := firstOf (y + 1) - firstOf y; d = 383 ∨ d = 384 ∨ d = 385) := by
  unfold firstOf
  rw [show y + 1 - 1 = y by omega, newMoon_next]
  cases h : isLeap y with
  | false => exact .inl ⟨rfl, by simpa using common_year (newMoon y) (isLeap (y - 1)) (isLeap (y + 1))⟩
  | true =>
    have h' := (isLeap_iff y).1 h
    have before : isLeap (y - 1) = false := (isLeap_not _).2 (by
      have : (7 * (y - 1) + 1) / 19 = (7 * y + 1) / 19 - 1 := by omega
      omega)
    have after : isLeap (y + 1) = false := (isLeap_not _).2 (by
      have : (7 * (y + 1) + 1) / 19 = (7 * y + 1) / 19 := by omega
      omega)
    rw [before, after]
    exact .inr ⟨rfl, by simpa using leap_year (newMoon y)⟩

theorem firstOf_bounds (y : Int) : newMoon y / 25920 ≤ firstOf y ∧ firstOf y ≤ newMoon y / 25920 + 2 := firstAfter_bounds _ _ _

theorem about_low (d : Int) : first (about d - 1) ≤ d := by
  have h := (firstOf_bounds (about d - 1)).2
  unfold newMoon monthsBefore about at h
  unfold first about
  omega

theorem about_high (d : Int) : d < first (about d + 2) := by
  have h := (firstOf_bounds (about d + 2)).1
  unfold newMoon monthsBefore about at h
  unfold first about
  omega

theorem monthsOf_total (days : Int) (isLeap : Bool) (h : (isLeap = false ∧ (days = 353 ∨ days = 354 ∨ days = 355)) ∨
    (isLeap = true ∧ (days = 383 ∨ days = 384 ∨ days = 385))) : (total (monthsOf days isLeap) : Int) = days := by
  rcases h with ⟨rfl, rfl | rfl | rfl⟩ | ⟨rfl, rfl | rfl | rfl⟩ <;> decide

theorem monthsOf_days (days : Int) (isLeap : Bool) : ∀ m ∈ monthsOf days isLeap, 0 < m.days := by
  unfold monthsOf
  simp only
  split <;> split <;> split <;> decide

theorem monthsOf_order (days : Int) (isLeap : Bool) : (monthsOf days isLeap).Pairwise fun a b => a.before b = true := by
  unfold monthsOf
  simp only
  split <;> split <;> split <;> decide

theorem monthsOf_common (days : Int) (isLeap : Bool) : ((monthsOf days isLeap).filter fun m => !m.isLeap).map (·.number) = List.range' 1 12 := by
  unfold monthsOf
  simp only
  split <;> split <;> split <;> decide

theorem monthsOf_number (days : Int) (isLeap : Bool) : ∀ m ∈ monthsOf days isLeap, 1 ≤ m.number ∧ m.number ≤ 12 := by
  unfold monthsOf
  simp only
  split <;> split <;> split <;> decide

end Hebrew

theorem hebrew_lawful : hebrew.Lawful where
  next y := by
    show Hebrew.first (y + 1) = Hebrew.first y + _
    rw [show ((total (hebrew.months y) : Nat) : Int) = _ from Hebrew.monthsOf_total _ _ (Hebrew.days_of y)]
    unfold Hebrew.first
    omega
  within d := settle_within (Hebrew.about_low d) (Hebrew.about_high d)
  has_days _ := Hebrew.monthsOf_days _ _
  in_order _ := Hebrew.monthsOf_order _ _
  has_common _ := Hebrew.monthsOf_common _ _
  leap_number _ := Hebrew.monthsOf_number _ _

end EcmaEngine.Calendars
