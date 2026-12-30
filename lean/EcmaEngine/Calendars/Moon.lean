import EcmaEngine.Calendars.Reckoned

/-!
# Years by the moon and the sun, reckoned with their mean motions

The calendars of China and Korea have a month from each new moon to the next, and name it for the solar term that is in it: twelve times a year the
sun has gone a twelfth of its way, and the winter solstice is in the eleventh month. A month without such a term is a leap month, and has the number
of the month before. The proposal "Intl era and monthCode" asks for published tables of some years, and leaves the others to implementations
(`sec-ecma402-calendar-types`). For those, new moons and terms are taken here to come at equal distances, as ICU4X does. -/

namespace EcmaEngine.Calendars

open Ecma.Calendar

/-- One new moon and one winter solstice, in milliseconds from the start of 1970 on the clock of a place. -/
structure Moon where
  newMoon : Int
  solstice : Int

namespace Moon
variable (M : Moon)

/-- The day of the new moon with a number: they are 29.5305888531 days apart. -/
def moon (k : Int) : Int := (M.newMoon + 2551442876 * k) / 86400000
/-- The day of a solar term: they are 30.436875 days apart, so that 400 years of the Gregorian calendar have 4,800. -/
def term (j : Int) : Int := (M.solstice + 2629746000 * j) / 86400000
/-- The last new moon on a day or before it. -/
def moonOf (d : Int) : Int := (86400000 * (d + 1) - 1 - M.newMoon) / 2551442876
/-- The last solar term on a day or before it. -/
def termOf (d : Int) : Int := (86400000 * (d + 1) - 1 - M.solstice) / 2629746000

/-- The term that is in the first month of a year: the second one after the solstice, which is in the year before. -/
def termOfYear (y : Int) : Int := 12 * (y - 2000) + 2
/-- The new moon with which a year starts. -/
def firstMoon (y : Int) : Int := M.moonOf (M.term (termOfYear y))

/-- `count` months from a new moon on, behind a month with a number. -/
def monthsFrom : (count : Nat) → (k : Int) → (number : Nat) → List Month
  | 0, _, _ => []
  | n + 1, k, number => match decide (M.termOf (M.moon k - 1) = M.termOf (M.moon (k + 1) - 1)) with
    | true => { number, isLeap := true, days := (M.moon (k + 1) - M.moon k).toNat } :: monthsFrom n (k + 1) number
    | false => { number := number + 1, isLeap := false, days := (M.moon (k + 1) - M.moon k).toNat } :: monthsFrom n (k + 1) (number + 1)

/-- The day on which a year starts. -/
def first (y : Int) : Int := M.moon (M.firstMoon y)
/-- The months of a year. -/
def months (y : Int) : List Month := M.monthsFrom (M.firstMoon (y + 1) - M.firstMoon y).toNat (M.firstMoon y) 0

/-! ## Months and terms -/

theorem moon_next (k : Int) : M.moon k + 29 ≤ M.moon (k + 1) ∧ M.moon (k + 1) ≤ M.moon k + 30 := by
  unfold moon; rw [Int.mul_add]; omega
theorem term_next (j : Int) : M.term j + 30 ≤ M.term (j + 1) ∧ M.term (j + 1) ≤ M.term j + 31 := by
  unfold term; rw [Int.mul_add]; omega
theorem moonOf_spec (d : Int) : M.moon (M.moonOf d) ≤ d ∧ d < M.moon (M.moonOf d + 1) := by unfold moon moonOf; rw [Int.mul_add]; omega
theorem termOf_spec (d : Int) : M.term (M.termOf d) ≤ d ∧ d < M.term (M.termOf d + 1) := by unfold term termOf; rw [Int.mul_add]; omega
theorem termOf_le {d e : Int} (h : d ≤ e) : M.termOf d ≤ M.termOf e := by unfold termOf; omega
theorem le_termOf (j d : Int) : j ≤ M.termOf d ↔ M.term j ≤ d := by unfold term termOf; omega
/-- A month has no two terms. -/
theorem termOf_month {d e : Int} (h : e ≤ d + 30) : M.termOf e ≤ M.termOf d + 1 := by unfold termOf; omega
/-- Two months one after the other have a term. -/
theorem termOf_months {d e : Int} (h : d + 31 ≤ e) : M.termOf d + 1 ≤ M.termOf e := by unfold termOf; omega

/-- The term before a year's first month is the one before that month's. -/
theorem termOf_firstMoon (y : Int) : M.termOf (M.first y - 1) = termOfYear y - 1 := by
  unfold first firstMoon
  have ⟨h₁, h₂⟩ := M.moonOf_spec (M.term (termOfYear y))
  have h₃ := (M.moon_next (M.moonOf (M.term (termOfYear y)))).2
  have h₄ := (M.term_next (termOfYear y - 1)).1
  rw [show termOfYear y - 1 + 1 = termOfYear y by omega] at h₄
  generalize M.moon (M.moonOf (M.term (termOfYear y))) = m at *
  unfold term termOf at *
  omega

theorem firstMoon_lt (y : Int) : M.firstMoon y < M.firstMoon (y + 1) := by
  have h : M.term (termOfYear y) + 300 ≤ M.term (termOfYear (y + 1)) := by unfold term termOfYear; omega
  have ⟨h₁, h₂⟩ := M.moonOf_spec (M.term (termOfYear y))
  have ⟨h₃, h₄⟩ := M.moonOf_spec (M.term (termOfYear (y + 1)))
  unfold firstMoon
  generalize M.moonOf (M.term (termOfYear y)) = a at *
  generalize M.moonOf (M.term (termOfYear (y + 1))) = b at *
  unfold moon at *
  rw [Int.mul_add] at *
  omega

/-! ## The months of a year -/

theorem monthsFrom_total : ∀ (n : Nat) (k : Int) (c : Nat), (total (M.monthsFrom n k c) : Int) = M.moon (k + n) - M.moon k
  | 0, k, _ => by simp [monthsFrom, total]
  | n + 1, k, c => by
    have h := (M.moon_next k).1
    have ih := fun c => monthsFrom_total n (k + 1) c
    rw [show k + 1 + (n : Int) = k + ((n + 1 : Nat) : Int) by omega] at ih
    unfold monthsFrom
    split
    · have := ih c; simp only [total]; omega
    · have := ih (c + 1); simp only [total]; omega

theorem monthsFrom_days : ∀ (n : Nat) (k : Int) (c : Nat), ∀ m ∈ M.monthsFrom n k c, 0 < m.days
  | 0, _, _, _, hm => by simp [monthsFrom] at hm
  | n + 1, k, c, m, hm => by
    have h := (M.moon_next k).1
    unfold monthsFrom at hm
    split at hm <;> rcases List.mem_cons.1 hm with rfl | hm
    · simp only; omega
    · exact monthsFrom_days n _ _ m hm
    · simp only; omega
    · exact monthsFrom_days n _ _ m hm

/-- What comes behind a month with a number has that one or a later one, and that one only as a leap month. -/
theorem monthsFrom_number : ∀ (n : Nat) (k : Int) (c : Nat), ∀ m ∈ M.monthsFrom n k c, c < m.number ∨ m.number = c ∧ m.isLeap = true
  | 0, _, _, _, hm => by simp [monthsFrom] at hm
  | n + 1, k, c, m, hm => by
    unfold monthsFrom at hm
    split at hm <;> rcases List.mem_cons.1 hm with rfl | hm
    · exact .inr ⟨rfl, rfl⟩
    · exact monthsFrom_number n _ _ m hm
    · exact .inl (Nat.lt_succ_self c)
    · rcases monthsFrom_number n _ _ m hm with h | h <;> left <;> omega

/-- Behind a leap month comes none with its number. -/
theorem monthsFrom_after_leap (n : Nat) (k : Int) (c : Nat) (h : M.termOf (M.moon (k - 1) - 1) = M.termOf (M.moon k - 1)) :
    ∀ m ∈ M.monthsFrom n k c, c < m.number := by
  cases n with
  | zero => simp [monthsFrom]
  | succ n =>
    intro m hm
    have h₁ := (M.moon_next (k - 1)).1
    rw [show k - 1 + 1 = k by omega] at h₁
    have h₂ := (M.moon_next k).1
    have h₃ : M.termOf (M.moon (k - 1) - 1) + 1 ≤ M.termOf (M.moon (k + 1) - 1) := M.termOf_months (by omega)
    unfold monthsFrom at hm
    rw [decide_eq_false (by omega)] at hm
    rcases List.mem_cons.1 hm with rfl | hm
    · exact Nat.lt_succ_self c
    · rcases M.monthsFrom_number n _ _ m hm with h | h <;> omega

theorem monthsFrom_order : ∀ (n : Nat) (k : Int) (c : Nat), (M.monthsFrom n k c).Pairwise fun a b => a.before b = true
  | 0, _, _ => .nil
  | n + 1, k, c => by
    unfold monthsFrom
    split
    · next h =>
      refine .cons (fun m hm => ?_) (monthsFrom_order n _ _)
      have h' := M.monthsFrom_after_leap n (k + 1) c (by rw [show k + 1 - 1 = k by omega]; exact of_decide_eq_true h) m hm
      simp only [Month.before, blt_iff.2 h', Bool.true_or]
    · refine .cons (fun m hm => ?_) (monthsFrom_order n _ _)
      rcases M.monthsFrom_number n _ _ m hm with h | ⟨h, h'⟩
      · simp only [Month.before, blt_iff.2 h, Bool.true_or]
      · simp only [Month.before, h, h', Nat.beq_refl, Bool.not_false, Bool.and_self, Bool.or_true]

/-- The months with a term are as many as the terms, and are numbered one after the other. -/
theorem monthsFrom_common : ∀ (n : Nat) (k : Int) (c : Nat), ((M.monthsFrom n k c).filter fun m => !m.isLeap).map (·.number) =
    List.range' (c + 1) (M.termOf (M.moon (k + n) - 1) - M.termOf (M.moon k - 1)).toNat
  | 0, k, c => by simp [monthsFrom]
  | n + 1, k, c => by
    have hk := M.moon_next k
    have h₁ : M.termOf (M.moon k - 1) ≤ M.termOf (M.moon (k + 1) - 1) := M.termOf_le (by omega)
    have h₂ : M.termOf (M.moon (k + 1) - 1) ≤ M.termOf (M.moon k - 1) + 1 := M.termOf_month (by omega)
    have h₃ : M.termOf (M.moon (k + 1) - 1) ≤ M.termOf (M.moon (k + 1 + n) - 1) := M.termOf_le (by
      have := M.monthsFrom_total n (k + 1) 0
      omega)
    unfold monthsFrom
    split
    · next h =>
      have h := of_decide_eq_true h
      simp only [Bool.not_true, Bool.false_eq_true, not_false_eq_true, List.filter_cons_of_neg, monthsFrom_common n]
      rw [show k + 1 + (n : Int) = k + ((n + 1 : Nat) : Int) by omega, h]
    · next h =>
      have h := of_decide_eq_false h
      simp only [Bool.not_false, List.filter_cons_of_pos, List.map_cons, monthsFrom_common n]
      rw [show k + 1 + (n : Int) = k + ((n + 1 : Nat) : Int) by omega] at h₃ ⊢
      rw [show (M.termOf (M.moon (k + ((n + 1 : Nat) : Int)) - 1) - M.termOf (M.moon k - 1)).toNat =
        (M.termOf (M.moon (k + ((n + 1 : Nat) : Int)) - 1) - M.termOf (M.moon (k + 1) - 1)).toNat + 1 by omega, List.range'_succ]

/-- Behind the last month of a year comes the first one of the next. -/
theorem next (y : Int) : M.first (y + 1) = M.first y + total (M.months y) := by
  have := M.firstMoon_lt y
  unfold first months
  rw [M.monthsFrom_total, show M.firstMoon y + ((M.firstMoon (y + 1) - M.firstMoon y).toNat : Int) = M.firstMoon (y + 1) by omega]
  omega

theorem has_common (y : Int) : ((M.months y).filter fun m => !m.isLeap).map (·.number) = List.range' 1 12 := by
  have h := M.firstMoon_lt y
  have h₁ := M.termOf_firstMoon y
  have h₂ := M.termOf_firstMoon (y + 1)
  unfold first at h₁ h₂
  unfold months
  rw [M.monthsFrom_common, show M.firstMoon y + ((M.firstMoon (y + 1) - M.firstMoon y).toNat : Int) = M.firstMoon (y + 1) by omega, h₁, h₂]
  unfold termOfYear
  rw [show (12 * (y + 1 - 2000) + 2 - 1 - (12 * (y - 2000) + 2 - 1)).toNat = 12 by omega]

/-- A month is numbered at most as many higher than the one before the first as there are terms. -/
theorem monthsFrom_number_le : ∀ (n : Nat) (k : Int) (c : Nat), ∀ m ∈ M.monthsFrom n k c,
    (m.number : Int) ≤ c + (M.termOf (M.moon (k + n) - 1) - M.termOf (M.moon k - 1))
  | 0, _, _, _, hm => by simp [monthsFrom] at hm
  | n + 1, k, c, m, hm => by
    have hk := M.moon_next k
    have h₁ : M.termOf (M.moon k - 1) ≤ M.termOf (M.moon (k + 1) - 1) := M.termOf_le (by omega)
    have h₂ : M.termOf (M.moon (k + 1) - 1) ≤ M.termOf (M.moon k - 1) + 1 := M.termOf_month (by omega)
    have h₃ : M.termOf (M.moon (k + 1) - 1) ≤ M.termOf (M.moon (k + 1 + n) - 1) := M.termOf_le (by
      have := M.monthsFrom_total n (k + 1) 0
      omega)
    have ih := fun c => monthsFrom_number_le n (k + 1) c
    rw [show k + 1 + (n : Int) = k + ((n + 1 : Nat) : Int) by omega] at h₃ ih
    unfold monthsFrom at hm
    split at hm
    · next h =>
      have h := of_decide_eq_true h
      rcases List.mem_cons.1 hm with rfl | hm
      · simp only; omega
      · have := ih c m hm; omega
    · next h =>
      have h := of_decide_eq_false h
      rcases List.mem_cons.1 hm with rfl | hm
      · simp only; omega
      · have := ih (c + 1) m hm; omega

/-- The first month of a year has a term, so no leap month has the number 0; and none has one above 12. -/
theorem leap_number (y : Int) : ∀ m ∈ M.months y, 1 ≤ m.number ∧ m.number ≤ 12 := by
  intro m hm
  have h := M.firstMoon_lt y
  have h₁ := M.termOf_firstMoon y
  have h₂ := M.termOf_firstMoon (y + 1)
  have h₄ := M.moonOf_spec (M.term (termOfYear y))
  unfold first at h₁ h₂
  have hle := M.monthsFrom_number_le _ _ _ m hm
  rw [show M.firstMoon y + ((M.firstMoon (y + 1) - M.firstMoon y).toNat : Int) = M.firstMoon (y + 1) by omega, h₁, h₂] at hle
  refine ⟨?_, by unfold termOfYear at hle; omega⟩
  unfold months at hm
  cases hn : (M.firstMoon (y + 1) - M.firstMoon y).toNat with
  | zero => omega
  | succ n =>
    have h₃ : termOfYear y ≤ M.termOf (M.moon (M.firstMoon y + 1) - 1) := by
      rw [M.le_termOf]; unfold firstMoon; omega
    rw [hn] at hm
    unfold monthsFrom at hm
    rw [decide_eq_false (by omega)] at hm
    rcases List.mem_cons.1 hm with rfl | hm
    · exact Nat.le_refl 1
    · rcases M.monthsFrom_number n _ _ m hm with h | h <;> omega

/-! ## The calendar -/

/-- The calendar with its years reckoned so. A year begins with the month that has the second term after the solstice, or with the one before it. -/
def rule : Rule where
  hasLeapMonths := true
  first := M.first
  months := M.months
  yearOf d := (M.termOf (M.moon (M.moonOf d + 1) - 1) - 2) / 12 + 2000

theorem moon_le {k l : Int} (h : k ≤ l) : M.moon k ≤ M.moon l := by unfold moon; omega
theorem moonOf_le (d k : Int) : M.moonOf d ≤ k ↔ d < M.moon (k + 1) := by unfold moon moonOf; rw [Int.mul_add]; omega
theorem firstMoon_le (y k : Int) : M.firstMoon y ≤ k ↔ termOfYear y ≤ M.termOf (M.moon (k + 1) - 1) := by
  unfold firstMoon
  rw [M.moonOf_le, M.le_termOf]
  omega

theorem lawful : M.rule.Lawful where
  next := M.next
  within d := by
    show M.first _ ≤ d ∧ d < M.first _
    have ⟨h₁, h₂⟩ := M.moonOf_spec d
    have h₃ := M.firstMoon_le (M.rule.yearOf d) (M.moonOf d)
    have h₄ := M.firstMoon_le (M.rule.yearOf d + 1) (M.moonOf d)
    simp only [rule, termOfYear] at h₃ h₄ ⊢
    exact ⟨Int.le_trans (M.moon_le (h₃.2 (by omega))) h₁, Int.lt_of_lt_of_le h₂ (M.moon_le (by omega))⟩
  has_days _ := M.monthsFrom_days _ _ _
  in_order _ := M.monthsFrom_order _ _ _
  has_common := M.has_common
  leap_number := M.leap_number

end Moon

end EcmaEngine.Calendars
