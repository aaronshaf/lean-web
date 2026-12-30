import EcmaEngine.Calendars.Rule

/-!
# Calendars that go by the sun

Those of the proposal "Intl era and monthCode" whose years follow the sun, and those of twelve months of the moon that are reckoned and not
looked up. Each is given by its rule and by the day on which its years begin, as the proposal's section `sec-ecma402-calendar-types` says it.
-/

namespace EcmaEngine.Calendars

open Ecma.Calendar

/-- Whether a year of the Gregorian calendar is a leap year, as a number. -/
def leap (y : Int) : Nat := match isLeapYear y with | true => 1 | false => 0

/-- Months with these numbers of days, one after the other, the first of which has the number `i`. -/
def common (i : Nat) (days : List Nat) : List Month := match days with
  | [] => []
  | d :: ds => { number := i, isLeap := false, days := d } :: common (i + 1) ds

/-- The calendar of ISO 8601 with its years counted from another one: year 1 here is the year `epoch + 1` there. -/
def gregorian (epoch : Int) : Rule where
  first y := dayFromYear (y + epoch)
  months y := common 1 [31, 28 + leap (y + epoch), 31, 30, 31, 30, 31, 31, 30, 31, 30, 31]
  yearOf d := yearOfDay d - epoch

/-- A calendar of twelve months with 30 days and a thirteenth with five or six. Each fourth year has the sixth, the one before a year that can be
divided by four: a year begins on 29 August of the Julian calendar, or a day later. `start` is the first day of year 1, and `shift` what is added to a
year first. -/
def alexandrian (start shift : Int) : Rule where
  common := 13
  first y := start + 365 * (y + shift - 1) + (y + shift) / 4
  months y := common 1 [30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, match (y + shift + 1) % 4 == 0 with | true => 6 | false => 5]
  yearOf d := (4 * (d - start) + 1463) / 1461 - shift

/-- The Indian national calendar: a year starts on 22 March, and on 21 March in a leap year. -/
def indian : Rule where
  first y := dayFromYear (y + 78) + 80
  months y := common 1 [30 + leap (y + 78), 31, 31, 31, 31, 31, 30, 30, 30, 30, 30, 30]
  yearOf d := yearOfDay (d - 80) - 78

/-- A calendar of twelve months of the moon by a table of 30 years, eleven of which have a day more: the years 2, 5, 7, 10, 13, 16, 18, 21, 24, 26 and
29. `start` is the first day of year 1. -/
def tabular (start : Int) : Rule where
  first y := start + 354 * (y - 1) + (3 + 11 * y) / 30
  months y := common 1 [30, 29, 30, 29, 30, 29, 30, 29, 30, 29, 30, match decide ((14 + 11 * y) % 30 < 11) with | true => 30 | false => 29]
  yearOf d := (30 * (d - start) + 10646) / 10631

/-! ## Each is lawful -/

theorem leap_cases (y : Int) : (isLeapYear y = true ∧ leap y = 1) ∨ (isLeapYear y = false ∧ leap y = 0) := by
  unfold leap; cases isLeapYear y <;> simp

theorem dayFromYear_next (y : Int) : dayFromYear (y + 1) = dayFromYear y + 365 + leap y := by
  have := december y
  unfold daysBeforeMonth at this
  rcases leap_cases y with ⟨h, h'⟩ | ⟨h, h'⟩ <;> simp only [h] at this <;> rw [h'] <;> omega

theorem common_days : ∀ {i : Nat} {ds : List Nat}, (∀ d ∈ ds, 0 < d) → ∀ m ∈ common i ds, 0 < m.days
  | _, [], _, _, hm => by simp [common] at hm
  | i, d :: ds, h, m, hm => by
    simp only [common, List.mem_cons] at hm
    rcases hm with rfl | hm
    · exact h d List.mem_cons_self
    · exact common_days (fun d' hd => h d' (List.mem_cons_of_mem _ hd)) m hm

theorem common_number : ∀ {i : Nat} {ds : List Nat}, ∀ m ∈ common i ds, i ≤ m.number
  | _, [], _, hm => by simp [common] at hm
  | i, d :: ds, m, hm => by
    simp only [common, List.mem_cons] at hm
    rcases hm with rfl | hm
    · exact Nat.le_refl _
    · have := common_number m hm; omega

theorem common_number_le : ∀ {i : Nat} {ds : List Nat}, ∀ m ∈ common i ds, m.number + 1 ≤ i + ds.length
  | _, [], _, hm => by simp [common] at hm
  | i, d :: ds, m, hm => by
    simp only [common, List.mem_cons] at hm
    rcases hm with rfl | hm
    · simp only [List.length_cons]; omega
    · have := common_number_le m hm; simp only [List.length_cons]; omega

theorem common_order : ∀ (i : Nat) (ds : List Nat), (common i ds).Pairwise fun a b => a.before b = true
  | _, [] => .nil
  | i, d :: ds => .cons (fun m hm => by simp only [Month.before, blt_iff.2 (common_number m hm), Bool.true_or]) (common_order (i + 1) ds)

theorem common_numbers : ∀ (i : Nat) (ds : List Nat), ((common i ds).filter fun m => !m.isLeap).map (·.number) = List.range' i ds.length
  | _, [] => rfl
  | i, d :: ds => by
    simp only [common, Bool.not_false, List.filter_cons_of_pos, List.map_cons, List.length_cons, List.range'_succ, common_numbers (i + 1) ds]

theorem common_total : ∀ (i : Nat) (ds : List Nat), total (common i ds) = ds.sum
  | _, [] => rfl
  | i, d :: ds => by simp only [common, total, List.sum_cons, common_total (i + 1) ds]

theorem gregorian_lawful (epoch : Int) : (gregorian epoch).Lawful where
  next y := by
    simp only [gregorian, common_total, List.sum_cons, List.sum_nil]
    rw [show y + 1 + epoch = y + epoch + 1 by omega, dayFromYear_next]
    omega
  within d := by
    simp only [gregorian]
    have := yearOfDay_spec d
    rw [show yearOfDay d - epoch + epoch = yearOfDay d by omega, show yearOfDay d - epoch + 1 + epoch = yearOfDay d + 1 by omega]
    exact this
  has_days y := common_days (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
  in_order _ := common_order _ _
  has_common _ := common_numbers _ _
  leap_number _ m hm := ⟨common_number m hm, Nat.le_of_succ_le_succ (Nat.le_trans (common_number_le m hm) (by exact Nat.le_of_eq (Nat.add_comm _ _)))⟩

theorem alexandrian_lawful (start shift : Int) : (alexandrian start shift).Lawful where
  next y := by
    simp only [alexandrian, common_total, List.sum_cons, List.sum_nil]
    split
    · next h => have := beq_iff_eq.1 h; omega
    · next h => have := beq_eq_false_iff_ne.1 h; omega
  within d := by simp only [alexandrian]; omega
  has_days y := common_days (by
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    intro d h
    split at h <;> omega)
  in_order _ := common_order _ _
  has_common _ := common_numbers _ _
  leap_number _ m hm := ⟨common_number m hm, Nat.le_of_succ_le_succ (Nat.le_trans (common_number_le m hm) (by exact Nat.le_of_eq (Nat.add_comm _ _)))⟩

theorem indian_lawful : indian.Lawful where
  next y := by
    simp only [indian, common_total, List.sum_cons, List.sum_nil]
    rw [show y + 1 + 78 = y + 78 + 1 by omega, dayFromYear_next]
    omega
  within d := by
    simp only [indian]
    have := yearOfDay_spec (d - 80)
    rw [show yearOfDay (d - 80) - 78 + 78 = yearOfDay (d - 80) by omega, show yearOfDay (d - 80) - 78 + 1 + 78 = yearOfDay (d - 80) + 1 by omega]
    omega
  has_days y := common_days (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
  in_order _ := common_order _ _
  has_common _ := common_numbers _ _
  leap_number _ m hm := ⟨common_number m hm, Nat.le_of_succ_le_succ (Nat.le_trans (common_number_le m hm) (by exact Nat.le_of_eq (Nat.add_comm _ _)))⟩

theorem tabular_lawful (start : Int) : (tabular start).Lawful where
  next y := by
    simp only [tabular, common_total, List.sum_cons, List.sum_nil]
    rw [show 3 + 11 * (y + 1) = 14 + 11 * y by omega]
    cases h : decide ((14 + 11 * y) % 30 < 11) with
    | true =>
      have := of_decide_eq_true h
      have : (14 + 11 * y) / 30 = (3 + 11 * y) / 30 + 1 := by omega
      simp only; omega
    | false =>
      have := of_decide_eq_false h
      have : (14 + 11 * y) / 30 = (3 + 11 * y) / 30 := by omega
      simp only; omega
  within d := by simp only [tabular]; omega
  has_days y := common_days (by
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    intro d h
    split at h <;> omega)
  in_order _ := common_order _ _
  has_common _ := common_numbers _ _
  leap_number _ m hm := ⟨common_number m hm, Nat.le_of_succ_le_succ (Nat.le_trans (common_number_le m hm) (by exact Nat.le_of_eq (Nat.add_comm _ _)))⟩

/-! ## The calendars, by their names -/

/-- Buddhist years are 543 ahead of those of ISO 8601. -/
def buddhist : Rule := gregorian (-543)
def gregory : Rule := gregorian 0
def japanese : Rule := gregorian 0
/-- Year 1 of the Republic of China is 1912. -/
def roc : Rule := gregorian 1911

/-- Year 1 begins on 29 August 284 of ISO 8601, which is the same day of the Julian calendar. -/
def coptic : Rule := alexandrian (-615558) 0
/-- Year 1 begins on 27 August of the year 8. -/
def ethiopic : Rule := alexandrian (-716367) 0
/-- The same years, counted from 5,500 years before. -/
def ethioaa : Rule := alexandrian (-716367) (-5500)

/-- Year 1 begins on 19 July 622, a Friday. -/
def islamicCivil : Rule := tabular (-492148)
/-- Year 1 begins one day before, on a Thursday. -/
def islamicTbla : Rule := tabular (-492149)

end EcmaEngine.Calendars
