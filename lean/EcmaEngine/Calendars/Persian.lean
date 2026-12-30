import EcmaEngine.Calendars.Reckoned

/-!
# The Persian calendar

A year begins on the day of the spring equinox in Iran. The proposal "Intl era and monthCode" asks for the leap years that the calendar's authority
has published for the years 1206 to 1498, and leaves the others to implementations (`sec-ecma402-calendar-types`). Eight leap years in 33 give the
published ones, and every year here but for 78: there the leap year comes one year later. These 78 years are ICU's (`spec-data/icu/79.1/LICENSE.md`).
-/

namespace EcmaEngine.Calendars

namespace Persian

/-- The years that would be leap years by the rule of 33 years, and are not: the next one is. -/
def later : List Int := [
  1502, 1601, 1634, 1667, 1700, 1733, 1766, 1799, 1832, 1865, 1898, 1931, 1964, 1997, 2030, 2059, 2063, 2096, 2129, 2158, 2162, 2191, 2195, 2224,
  2228, 2257, 2261, 2290, 2294, 2323, 2327, 2356, 2360, 2389, 2393, 2422, 2426, 2455, 2459, 2488, 2492, 2521, 2525, 2554, 2558, 2587, 2591, 2620,
  2624, 2653, 2657, 2686, 2690, 2719, 2723, 2748, 2752, 2756, 2781, 2785, 2789, 2818, 2822, 2847, 2851, 2855, 2880, 2884, 2888, 2913, 2917, 2921,
  2946, 2950, 2954, 2979, 2983, 2987]

/-- Whether a year is a leap year by the rule of 33 years. -/
def byRule (y : Int) : Bool := decide ((8 * y + 29) % 33 < 8)
/-- Whether a year is a leap year. -/
def isLeap (y : Int) : Bool := later.contains (y - 1) || byRule y && !later.contains y
/-- What the leap year that comes later takes from the start of the next year. -/
def late (y : Int) : Int := match later.contains (y - 1) with | true => 1 | false => 0
/-- The day on which a year starts. Year 1 begins on 21 March 622. -/
def first (y : Int) : Int := 365 * (y - 1) + (8 * y + 21) / 33 - late y - 492268

end Persian

/-- The Persian calendar: six months of 31 days, five of 30, and one of 29 or 30. -/
def persian : Rule where
  first := Persian.first
  months y := common 1 [31, 31, 31, 31, 31, 31, 30, 30, 30, 30, 30, match Persian.isLeap y with | true => 30 | false => 29]
  yearOf d := settle Persian.first ((33 * (d + 492268) + 3) / 12053 + 1) d

namespace Persian

theorem late_cases (y : Int) : late y = 0 ∨ late y = 1 := by unfold late; cases later.contains (y - 1) <;> simp

/-- A leap year that comes later is one by the rule of 33 years, and the year behind it is none by that rule and does not move either. -/
theorem later_checked : (later.all fun y => byRule y && !byRule (y + 1) && !later.contains (y + 1)) = true := by decide +kernel

theorem of_later {y : Int} (h : later.contains y = true) : byRule y = true ∧ byRule (y + 1) = false ∧ later.contains (y + 1) = false := by
  have := List.all_eq_true.1 later_checked y (List.contains_iff_mem.1 h)
  simpa [and_assoc] using this

theorem byRule_days (y : Int) : (8 * (y + 1) + 21) / 33 = (8 * y + 21) / 33 + match byRule y with | true => 1 | false => 0 := by
  unfold byRule
  rw [show 8 * (y + 1) + 21 = 8 * y + 29 by omega]
  cases h : decide ((8 * y + 29) % 33 < 8) with
  | true =>
    have := of_decide_eq_true h
    have : (8 * y + 29) / 33 = (8 * y + 21) / 33 + 1 := by omega
    simp only; omega
  | false =>
    have := of_decide_eq_false h
    have : (8 * y + 29) / 33 = (8 * y + 21) / 33 := by omega
    simp only; omega

theorem first_next (y : Int) : first (y + 1) = first y + 365 + match isLeap y with | true => 1 | false => 0 := by
  unfold first late isLeap
  rw [byRule_days, show y + 1 - 1 = y by omega]
  cases h₁ : later.contains (y - 1) with
  | true =>
    have ⟨_, h₂, h₃⟩ := of_later h₁
    rw [show y - 1 + 1 = y by omega] at h₂ h₃
    rw [h₂, h₃]; simp only [Bool.true_or]; omega
  | false => cases h₂ : later.contains y with
    | true => rw [(of_later h₂).1]; simp only [Bool.false_or, Bool.not_true, Bool.and_false]; omega
    | false => cases byRule y <;> simp only [Bool.false_or, Bool.not_false, Bool.and_true] <;> omega

end Persian

theorem persian_lawful : persian.Lawful where
  next y := by
    show Persian.first (y + 1) = Persian.first y + _
    simp only [persian, common_total, List.sum_cons, List.sum_nil]
    rw [Persian.first_next]
    cases Persian.isLeap y <;> simp only <;> omega
  within d := by
    refine settle_within ?_ ?_
    · have := Persian.late_cases ((33 * (d + 492268) + 3) / 12053 + 1 - 1)
      unfold Persian.first; omega
    · have := Persian.late_cases ((33 * (d + 492268) + 3) / 12053 + 1 + 2)
      unfold Persian.first; omega
  has_days y := common_days (by
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    intro d h
    split at h <;> omega)
  in_order _ := common_order _ _
  has_common _ := common_numbers _ _
  leap_number _ m hm := ⟨common_number m hm, Nat.le_of_succ_le_succ (Nat.le_trans (common_number_le m hm) (by exact Nat.le_of_eq (Nat.add_comm _ _)))⟩

end EcmaEngine.Calendars
