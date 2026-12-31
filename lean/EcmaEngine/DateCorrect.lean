import EcmaEngine.DateProgram
import EcmaEngine.DateSteps
import EcmaEngine.DateUntil

/-!
# The steps of CalendarDateUntil

What the algorithms of Temporal return that count from one date of the ISO 8601 calendar to another, in every model, with every host and store.
-/

namespace EcmaEngine.ShortcutCorrect.Dates

open Ecma Ecma.Machine KernelTest

variable {M : Model} {H : HostOps M} {P : Machine.Program} {σ : M.Store}

/-- A program has these algorithms as the texts after ES2026 have them. -/
def HasDates (P : Machine.Program) : Prop := ∀ a ∈ dating, P.def? a = (Later.def? a).map Def.plain

/-- How many days a year has. -/
def yearDays (y : Int) : Int := if Calendar.isLeapYear y then 366 else 365

theorem isLeapYear_iff (y : Int) : Calendar.isLeapYear y = true ↔ (y % 4 = 0 ∧ y % 100 ≠ 0) ∨ y % 400 = 0 := by unfold Calendar.isLeapYear; simp

/-- The milliseconds of a day, which the text has as the Number *86400000*𝔽. -/
def HasDay (M : Model) : Prop := M.numMath (M.numOf (.int 86400000)) = some (.int 86400000)

theorem eval_msPerDay (hm : HasDay M) (E : Env M) (L : Locals M) (σ : M.Store) :
    Machine.eval E L (.prim .toMath [.lit (.number (.rational 86400000 1))]) σ = .ok (int 86400000) σ := by
  show Prim.defined (M.numMath (M.numOf (.int 86400000))) σ = _
  rw [hm]; rfl

section
variable (has : HasDates P)
include has

theorem HasDates.fetch {a : AlgId} (ha : a ∈ dating) (pc : Nat) : Machine.fetch P a pc = Machine.fetch Later a pc := fetch_same (has a ha) pc

/-- `sec-epochdaynumberforyear` -/
theorem day_number (y : Int) (σ : M.Store) : Gives P H σ n%"EpochDayNumberForYear" [int y] fun v _ => v = int (Calendar.dayFromYear y) := by
  refine ⟨_, has n%"EpochDayNumberForYear" (by decide), rfl, rfl, ?_⟩
  exact .ret (has.fetch (a := n%"EpochDayNumberForYear") (by decide) 0) (fun E => by ints) (.refl _) rfl

/-- `sec-temporal-mathematicaldaysinyear` -/
theorem days_in_year (y : Int) (σ : M.Store) : Gives P H σ n%"MathematicalDaysInYear" [int y] fun v _ => v = int (yearDays y) := by
  refine ⟨_, has n%"MathematicalDaysInYear" (by decide), rfl, rfl, ?_⟩
  have at_ := has.fetch (a := n%"MathematicalDaysInYear") (by decide)
  have leap := isLeapYear_iff y
  have is365 (h : ¬((y % 4 = 0 ∧ y % 100 ≠ 0) ∨ y % 400 = 0)) : yearDays y = 365 := by unfold yearDays; rw [ite_eq_right (fun e => h (leap.1 e))]
  have is366 (h : (y % 4 = 0 ∧ y % 100 ≠ 0) ∨ y % 400 = 0) : yearDays y = 366 := by unfold yearDays; rw [ite_eq_left (leap.2 h)]
  have m4 (E : Env M) (L : Locals M) (σ : M.Store) (h : local? L 0 = int y) : Machine.eval E L (.prim .modulo [.var 0, .lit (.math 4 1)]) σ = .ok (int (y % 4)) σ :=
    eval_modulo (by decide) (by show readLocal _ σ = _; rw [h]; rfl) rfl
  have m100 (E : Env M) (L : Locals M) (σ : M.Store) (h : local? L 0 = int y) : Machine.eval E L (.prim .modulo [.var 0, .lit (.math 100 1)]) σ = .ok (int (y % 100)) σ :=
    eval_modulo (by decide) (by show readLocal _ σ = _; rw [h]; rfl) rfl
  have m400 (E : Env M) (L : Locals M) (σ : M.Store) (h : local? L 0 = int y) : Machine.eval E L (.prim .modulo [.var 0, .lit (.math 400 1)]) σ = .ok (int (y % 400)) σ :=
    eval_modulo (by decide) (by show readLocal _ σ = _; rw [h]; rfl) rfl
  refine .branch (at_ 0) (b := decide (y % 4 ≠ 0)) (fun E => test_compare .ne (m4 E _ σ rfl) rfl) (fun h => ?_) (fun h => ?_)
  · rw [decide_eq_true_eq] at h
    exact .ret (at_ 1) (fun E => rfl) (.refl _) (by rw [is365 (by omega)]; rfl)
  rw [decide_eq_false_iff_not] at h
  refine .branch (at_ 2) (b := decide (y % 100 ≠ 0)) (fun E => ?_) (fun h2 => ?_) (fun h2 => ?_)
  · show ifTrue _ (test E _ (.compare .eq (.prim .modulo [.var 0, .lit (.math 4 1)]) (.lit (.math 0 1))) σ) = _
    rw [test_compare .eq (m4 E _ σ rfl) rfl, show decide (y % 4 = 0) = true by rw [decide_eq_true_eq]; omega]
    show ifTrue _ (test E _ (.compare .ne (.prim .modulo [.var 0, .lit (.math 100 1)]) (.lit (.math 0 1))) σ) = _
    rw [test_compare .ne (m100 E _ σ rfl) rfl]
    cases decide (y % 100 ≠ 0) <;> rfl
  · rw [decide_eq_true_eq] at h2
    exact .ret (at_ 3) (fun E => rfl) (.refl _) (by rw [is366 (by omega)]; rfl)
  rw [decide_eq_false_iff_not] at h2
  refine .branch (at_ 4) (b := decide (y % 400 ≠ 0)) (fun E => ?_) (fun h3 => ?_) (fun h3 => ?_)
  · show ifTrue _ (test E _ (.compare .eq (.prim .modulo [.var 0, .lit (.math 100 1)]) (.lit (.math 0 1))) σ) = _
    rw [test_compare .eq (m100 E _ σ rfl) rfl, show decide (y % 100 = 0) = true by rw [decide_eq_true_eq]; omega]
    show ifTrue _ (test E _ (.compare .ne (.prim .modulo [.var 0, .lit (.math 400 1)]) (.lit (.math 0 1))) σ) = _
    rw [test_compare .ne (m400 E _ σ rfl) rfl]
    cases decide (y % 400 ≠ 0) <;> rfl
  · rw [decide_eq_true_eq] at h3
    exact .ret (at_ 5) (fun E => rfl) (.refl _) (by rw [is365 (by omega)]; rfl)
  rw [decide_eq_false_iff_not] at h3
  refine .yes (at_ 6) (fun E => (test_compare .eq (m400 E _ σ rfl) rfl).trans ?_) (.ret (at_ 7) (fun E => rfl) (.refl _) (by rw [is366 (by omega)]; rfl))
  exact congrArg (Res.ok · σ) (decide_eq_true (show y % 400 = 0 by omega))

/-- `sec-temporal-epochtimeforyear` -/
theorem time_for_year (hm : HasDay M) (y : Int) (σ : M.Store) : Gives P H σ n%"EpochTimeForYear" [int y] fun v _ => v = int (86400000 * Calendar.dayFromYear y) := by
  refine ⟨_, has n%"EpochTimeForYear" (by decide), rfl, rfl, ?_⟩
  have at_ := has.fetch (a := n%"EpochTimeForYear") (by decide)
  refine .eval (at_ 0) (fun E => eval_msPerDay hm E _ σ) (.refl _) ?_
  refine .value (at_ 1) (vs := [int y]) (fun E => rfl) (day_number has y σ) fun σ₁ hk => ?_
  exact .ret (at_ 2) (fun E => eval_mul rfl rfl) (.refl _) rfl

/-- `sec-temporal-epochtimetodaynumber` -/
theorem time_to_day (hm : HasDay M) (t : Int) (σ : M.Store) : Gives P H σ n%"EpochTimeToDayNumber" [int t] fun v _ => v = int (t / 86400000) := by
  refine ⟨_, has n%"EpochTimeToDayNumber" (by decide), rfl, rfl, ?_⟩
  exact .ret (has.fetch (a := n%"EpochTimeToDayNumber") (by decide) 0) (fun E => eval_floor (by decide) rfl (eval_msPerDay hm E _ σ)) (.refl _) rfl

/-- `sec-epochdaystoepochms` -/
theorem days_to_ms (hm : HasDay M) (d : Int) (σ : M.Store) : Gives P H σ n%"EpochDaysToEpochMs" [int d, int 0] fun v _ => v = int (86400000 * d) := by
  refine ⟨_, has n%"EpochDaysToEpochMs" (by decide), rfl, rfl, ?_⟩
  exact .ret (has.fetch (a := n%"EpochDaysToEpochMs") (by decide) 0) (fun E => eval_add (eval_mul rfl (eval_msPerDay hm E _ σ)) rfl) (.refl _)
    (by rw [Int.add_zero, Int.mul_comm])

/-- `sec-temporal-epochtimetoepochyear`: "the largest integral Number _y_ … such that EpochTimeForYear(_y_) ≤ _t_". `LargestYear` goes to it from a year nearby. -/
theorem largest_year (hm : HasDay M) (t : Int) (σ : M.Store) : Gives P H σ n%"LargestYear" [int t] fun v _ => v = int (Calendar.yearOfDay (t / 86400000)) := by
  refine ⟨_, has n%"LargestYear" (by decide), rfl, rfl, ?_⟩
  have at_ := has.fetch (a := n%"LargestYear") (by decide)
  have ⟨h1, h2⟩ := Calendar.yearOfDay_spec (t / 86400000)
  generalize Calendar.yearOfDay (t / 86400000) = y at h1 h2 ⊢
  have mono (a : Int) (n : Nat) : Calendar.dayFromYear a ≤ Calendar.dayFromYear (a + n) := by
    induction n with
    | zero => simp
    | succ n ih => have := Calendar.dayFromYear_lt (a + n); rw [show a + ((n + 1 : Nat) : Int) = a + n + 1 by omega]; omega
  have le {a b : Int} (h : a ≤ b) : Calendar.dayFromYear a ≤ Calendar.dayFromYear b := by
    have := mono a (b - a).toNat; rwa [show a + ((b - a).toNat : Int) = b by omega] at this
  -- the second loop goes back to the year, from a later one
  have back : ∀ (n : Nat) (L : Locals M) (σ : M.Store), L.size = 3 → local? L 0 = int t → local? L 1 = int (y + n) →
      Returns P H σ n%"LargestYear" 5 L fun v _ => v = int y := by
    intro n
    induction n with
    | zero =>
      intro L σ hs h0 hy
      refine .value (at_ 5) (vs := [int (y + (0 : Nat))]) (fun E => by show prependTo (local? L 1) _ = _; rw [hy]; rfl) (time_for_year has hm _ σ) fun σ₁ _ => ?_
      have g0 : local? (setLocal L 2 (int (86400000 * Calendar.dayFromYear (y + (0 : Nat))))) 0 = int t := (local?_apart _ (by decide)).trans h0
      have g2 : local? (setLocal L 2 (int (86400000 * Calendar.dayFromYear (y + (0 : Nat))))) 2 = int (86400000 * Calendar.dayFromYear (y + (0 : Nat))) :=
        local?_same _ (by rw [hs]; decide)
      refine .no (at_ 6) (fun E => ?_) (.int (at_ 9) (n := y) (fun E => ?_) rfl)
      · rw [test_compare .gt (a := 86400000 * Calendar.dayFromYear (y + (0 : Nat))) (b := t) (by show readLocal _ _ = _; rw [g2]; rfl) (by show readLocal _ _ = _; rw [g0]; rfl)]
        congr 1; rw [decide_eq_false_iff_not]; simp only [Int.natCast_zero, Int.add_zero]; omega
      · show readLocal _ _ = _
        rw [local?_apart _ (by decide), hy]; simp only [Int.natCast_zero, Int.add_zero]; rfl
    | succ n ih =>
      intro L σ hs h0 hy
      refine .value (at_ 5) (vs := [int (y + (n + 1 : Nat))]) (fun E => by show prependTo (local? L 1) _ = _; rw [hy]; rfl) (time_for_year has hm _ σ) fun σ₁ _ => ?_
      have g0 : local? (setLocal L 2 (int (86400000 * Calendar.dayFromYear (y + (n + 1 : Nat))))) 0 = int t := (local?_apart _ (by decide)).trans h0
      have g1 : local? (setLocal L 2 (int (86400000 * Calendar.dayFromYear (y + (n + 1 : Nat))))) 1 = int (y + (n + 1 : Nat)) := (local?_apart _ (by decide)).trans hy
      have g2 : local? (setLocal L 2 (int (86400000 * Calendar.dayFromYear (y + (n + 1 : Nat))))) 2 = int (86400000 * Calendar.dayFromYear (y + (n + 1 : Nat))) :=
        local?_same _ (by rw [hs]; decide)
      refine .yes (at_ 6) (fun E => ?_) ?_
      · rw [test_compare .gt (a := 86400000 * Calendar.dayFromYear (y + (n + 1 : Nat))) (b := t) (by show readLocal _ _ = _; rw [g2]; rfl) (by show readLocal _ _ = _; rw [g0]; rfl)]
        congr 1; rw [decide_eq_true_eq]; have := le (show y + 1 ≤ y + (n + 1 : Nat) by omega); omega
      refine .eval (at_ 7) (v := int (y + n)) (fun E => ?_) (.refl _) (.loop (at_ 8) (ih _ σ₁ (by rw [size_setLocal, size_setLocal, hs]) ?_ (local?_same _ (by rw [size_setLocal, hs]; decide))))
      · rw [eval_sub (a := y + (n + 1 : Nat)) (b := 1) (by show readLocal _ _ = _; rw [g1]; rfl) rfl, show y + ((n + 1 : Nat) : Int) - 1 = y + n by omega]
      · exact (local?_apart _ (by decide)).trans g0
  -- the first loop goes on for as long as the next year has begun
  have on : ∀ (n : Nat) (z : Int) (L : Locals M) (σ : M.Store), (y - z).toNat = n → L.size = 3 → local? L 0 = int t → local? L 1 = int z →
      Returns P H σ n%"LargestYear" 1 L fun v _ => v = int y := by
    intro n
    induction n with
    | zero =>
      intro z L σ hn hs h0 hz
      refine .value (at_ 1) (vs := [int (z + 1)]) (fun E => evalArgs_one (eval_add (a := z) (b := 1) (by show readLocal _ _ = _; rw [hz]; rfl) rfl) rfl) (time_for_year has hm _ σ) fun σ₁ _ => ?_
      have g0 : local? (setLocal L 2 (int (86400000 * Calendar.dayFromYear (z + 1)))) 0 = int t := (local?_apart _ (by decide)).trans h0
      have g2 : local? (setLocal L 2 (int (86400000 * Calendar.dayFromYear (z + 1)))) 2 = int (86400000 * Calendar.dayFromYear (z + 1)) := local?_same _ (by rw [hs]; decide)
      refine .no (at_ 2) (fun E => ?_) (back (z - y).toNat _ σ₁ (by rw [size_setLocal, hs]) g0 ((local?_apart _ (by decide)).trans (by rw [hz, show y + ((z - y).toNat : Int) = z by omega])))
      rw [test_compare .le (a := 86400000 * Calendar.dayFromYear (z + 1)) (b := t) (by show readLocal _ _ = _; rw [g2]; rfl) (by show readLocal _ _ = _; rw [g0]; rfl)]
      congr 1; rw [decide_eq_false_iff_not]; have := le (show y + 1 ≤ z + 1 by omega); omega
    | succ n ih =>
      intro z L σ hn hs h0 hz
      refine .value (at_ 1) (vs := [int (z + 1)]) (fun E => evalArgs_one (eval_add (a := z) (b := 1) (by show readLocal _ _ = _; rw [hz]; rfl) rfl) rfl) (time_for_year has hm _ σ) fun σ₁ _ => ?_
      have g0 : local? (setLocal L 2 (int (86400000 * Calendar.dayFromYear (z + 1)))) 0 = int t := (local?_apart _ (by decide)).trans h0
      have g1 : local? (setLocal L 2 (int (86400000 * Calendar.dayFromYear (z + 1)))) 1 = int z := (local?_apart _ (by decide)).trans hz
      have g2 : local? (setLocal L 2 (int (86400000 * Calendar.dayFromYear (z + 1)))) 2 = int (86400000 * Calendar.dayFromYear (z + 1)) := local?_same _ (by rw [hs]; decide)
      refine .yes (at_ 2) (fun E => ?_) ?_
      · rw [test_compare .le (a := 86400000 * Calendar.dayFromYear (z + 1)) (b := t) (by show readLocal _ _ = _; rw [g2]; rfl) (by show readLocal _ _ = _; rw [g0]; rfl)]
        congr 1; rw [decide_eq_true_eq]; have := le (show z + 1 ≤ y by omega); omega
      refine .eval (at_ 3) (v := int (z + 1)) (fun E => eval_add (by show readLocal _ _ = _; rw [g1]; rfl) rfl) (.refl _)
        (.loop (at_ 4) (ih (z + 1) _ σ₁ (by omega) (by rw [size_setLocal, size_setLocal, hs]) ?_ (local?_same _ (by rw [size_setLocal, hs]; decide))))
      exact (local?_apart _ (by decide)).trans g0
  refine .eval (at_ 0) (v := int (1970 + t * 400 / (146097 * 86400000))) (fun E => ?_) (.refl _) (on _ _ _ σ rfl rfl rfl rfl)
  exact eval_add rfl (eval_floor (by decide) (eval_mul rfl rfl) (eval_mul rfl (eval_msPerDay hm E _ σ)))

/-- `sec-temporal-epochtimetoepochyear` -/
theorem time_to_year (hm : HasDay M) (t : Int) (σ : M.Store) : Gives P H σ n%"EpochTimeToEpochYear" [int t] fun v _ => v = int (Calendar.yearOfDay (t / 86400000)) := by
  refine ⟨_, has n%"EpochTimeToEpochYear" (by decide), rfl, rfl, ?_⟩
  have at_ := has.fetch (a := n%"EpochTimeToEpochYear") (by decide)
  refine .value (at_ 0) (vs := [int t]) (fun E => rfl) (largest_year has hm t σ) fun σ₁ _ => ?_
  exact .int (at_ 1) (fun E => rfl) rfl

/-- 1 in a leap year. -/
def leapDay (y : Int) : Int := if Calendar.isLeapYear y then 1 else 0

omit has in
theorem yearDays_eq (y : Int) : yearDays y = 365 + leapDay y := by unfold yearDays leapDay; split <;> rfl

/-- `sec-temporal-mathematicalinleapyear`, of a time in the year `y` -/
theorem in_leap_year (hm : HasDay M) {t y : Int} (hy : Calendar.yearOfDay (t / 86400000) = y) (σ : M.Store) :
    Gives P H σ n%"MathematicalInLeapYear" [int t] fun v _ => v = int (leapDay y) := by
  refine ⟨_, has n%"MathematicalInLeapYear" (by decide), rfl, rfl, ?_⟩
  have at_ := has.fetch (a := n%"MathematicalInLeapYear") (by decide)
  refine .value (at_ 0) (vs := [int t]) (fun E => rfl) (time_to_year has hm t σ) fun σ₁ _ => ?_
  rw [hy]
  refine .value (at_ 1) (vs := [int y]) (fun E => rfl) (days_in_year has y σ₁) fun σ₂ _ => ?_
  cases hl : Calendar.isLeapYear y with
  | false =>
    have e : yearDays y = 365 := by unfold yearDays; rw [hl]; rfl
    have l : leapDay y = 0 := by unfold leapDay; rw [hl]; rfl
    rw [e, l]
    exact .yes (at_ 2) (fun E => (test_compare .eq (a := 365) (b := 365) rfl rfl).trans rfl) (.int (at_ 3) (fun E => rfl) rfl)
  | true =>
    have e : yearDays y = 366 := by unfold yearDays; rw [hl]; rfl
    have l : leapDay y = 1 := by unfold leapDay; rw [hl]; rfl
    rw [e, l]
    refine .no (at_ 2) (fun E => (test_compare .eq (a := 366) (b := 365) rfl rfl).trans rfl) ?_
    exact .yes (at_ 4) (fun E => (test_compare .eq (a := 366) (b := 366) rfl rfl).trans rfl) (.int (at_ 5) (fun E => rfl) rfl)

omit has in
/-- The year of the first day of a year. -/
theorem year_of_first (y : Int) : Calendar.yearOfDay (86400000 * Calendar.dayFromYear y / 86400000) = y := by
  rw [Int.mul_ediv_cancel_left _ (by decide)]
  have ⟨h1, h2⟩ := Calendar.yearOfDay_spec (Calendar.dayFromYear y)
  generalize Calendar.yearOfDay (Calendar.dayFromYear y) = z at h1 h2 ⊢
  have mono (a : Int) (n : Nat) : Calendar.dayFromYear a ≤ Calendar.dayFromYear (a + n) := by
    induction n with
    | zero => simp
    | succ n ih => have := Calendar.dayFromYear_lt (a + n); rw [show a + ((n + 1 : Nat) : Int) = a + n + 1 by omega]; omega
  rcases Int.lt_trichotomy z y with h | h | h
  · have := mono (z + 1) (y - (z + 1)).toNat
    rw [show z + 1 + ((y - (z + 1)).toNat : Int) = y by omega] at this
    omega
  · exact h
  · have := mono (y + 1) (z - (y + 1)).toNat
    have := Calendar.dayFromYear_lt y
    rw [show y + 1 + ((z - (y + 1)).toNat : Int) = z by omega] at *
    omega

/-- `sec-temporal-epochtimetodayinyear` -/
theorem day_in_year (hm : HasDay M) {t y : Int} (hy : Calendar.yearOfDay (t / 86400000) = y) (σ : M.Store) :
    Gives P H σ n%"EpochTimeToDayInYear" [int t] fun v _ => v = int (t / 86400000 - Calendar.dayFromYear y) := by
  refine ⟨_, has n%"EpochTimeToDayInYear" (by decide), rfl, rfl, ?_⟩
  have at_ := has.fetch (a := n%"EpochTimeToDayInYear") (by decide)
  refine .value (at_ 0) (vs := [int t]) (fun E => rfl) (time_to_day has hm t σ) fun σ₁ _ => ?_
  refine .value (at_ 1) (vs := [int t]) (fun E => rfl) (time_to_year has hm t σ₁) fun σ₂ _ => ?_
  rw [hy]
  refine .value (at_ 2) (vs := [int y]) (fun E => rfl) (day_number has y σ₂) fun σ₃ _ => ?_
  exact .int (at_ 3) (fun E => eval_sub rfl rfl) rfl

/-- `sec-temporal-epochtimetoweekday` -/
theorem week_day (hm : HasDay M) (t : Int) (σ : M.Store) : Gives P H σ n%"EpochTimeToWeekDay" [int t] fun v _ => v = int ((t / 86400000 + 4) % 7) := by
  refine ⟨_, has n%"EpochTimeToWeekDay" (by decide), rfl, rfl, ?_⟩
  have at_ := has.fetch (a := n%"EpochTimeToWeekDay") (by decide)
  refine .value (at_ 0) (vs := [int t]) (fun E => rfl) (time_to_day has hm t σ) fun σ₁ _ => ?_
  exact .int (at_ 1) (fun E => eval_modulo (by decide) (eval_add rfl rfl) rfl) rfl

/-- `sec-temporal-isodaysinmonth` -/
theorem days_in_month (hm : HasDay M) (y : Int) {m : Nat} (h : 1 ≤ m ∧ m ≤ 12) (σ : M.Store) :
    Gives P H σ n%"ISODaysInMonth" [int y, int m] fun v _ => v = int (IsoDate.daysInMonth y m) := by
  refine ⟨_, has n%"ISODaysInMonth" (by decide), rfl, rfl, ?_⟩
  have at_ := has.fetch (a := n%"ISODaysInMonth") (by decide)
  have : m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨ m = 8 ∨ m = 9 ∨ m = 10 ∨ m = 11 ∨ m = 12 := by omega
  have days (m : Nat) (n : Int) (h : m = 1 ∧ n = 31 ∨ m = 3 ∧ n = 31 ∨ m = 4 ∧ n = 30 ∨ m = 5 ∧ n = 31 ∨ m = 6 ∧ n = 30 ∨ m = 7 ∧ n = 31 ∨ m = 8 ∧ n = 31 ∨
      m = 9 ∧ n = 30 ∨ m = 10 ∧ n = 31 ∨ m = 11 ∧ n = 30 ∨ m = 12 ∧ n = 31) : IsoDate.daysInMonth y m = n := by
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      cases hl : Calendar.isLeapYear y <;> simp [IsoDate.daysInMonth, Calendar.daysBeforeMonth, hl]
  have feb : IsoDate.daysInMonth y 2 = 28 + leapDay y := by
    unfold leapDay; cases hl : Calendar.isLeapYear y <;> simp [IsoDate.daysInMonth, Calendar.daysBeforeMonth, hl]
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  case inr.inl =>
    refine .no (at_ 0) (fun E => rfl) (.no (at_ 2) (fun E => rfl) (.assert (at_ 4) (fun E => rfl) ?_))
    refine .value (at_ 5) (vs := [int y]) (fun E => rfl) (time_for_year has hm y σ) fun σ₁ _ => ?_
    refine .value (at_ 6) (vs := [int _]) (fun E => rfl) (in_leap_year has hm (year_of_first y) σ₁) fun σ₂ _ => ?_
    exact .int (at_ 7) (fun E => eval_add rfl rfl) (by rw [feb]; rfl)
  all_goals first
    | exact .yes (at_ 0) (fun E => rfl) (.int (at_ 1) (n := 31) (fun E => rfl) (by rw [days _ 31 (by omega)]))
    | exact .no (at_ 0) (fun E => rfl) (.yes (at_ 2) (fun E => rfl) (.int (at_ 3) (n := 30) (fun E => rfl) (by rw [days _ 30 (by omega)])))

omit has in
/-- "the interval from `lo` (inclusive) to `hi` (exclusive)" contains a day: a search in a List of that one. -/
theorem search_one {E : Env M} {L : Locals M} {lo hi : Exp} {a b d : Int} (h1 : local? L 1 = int d) (hs : L.size = 6)
    (hl : ∀ σ : M.Store, Machine.eval E (setLocal L 3 (int d)) lo σ = .ok (int a) σ) (hh : ∀ σ : M.Store, Machine.eval E (setLocal L 3 (int d)) hi σ = .ok (int b) σ) :
    ∃ σ', Machine.lookFor E L .any 3 (.list [.var 1]) (.and [.compare .le lo (.var 3), .compare .lt (.var 3) hi]) σ =
      .ok (if a ≤ d ∧ d < b then some (int d) else none) σ' ∧ Keeps σ σ' := by
  obtain ⟨r, σ', hn, hm⟩ := newList_makes σ [int d]
  refine ⟨σ', ?_, Keeps.list hm⟩
  have he : Machine.eval E L (.elements (.list [.var 1])) σ = .ok (.rest [int d]) σ' := by
    show elementsOf (makeList (andThen (.ok []) (readLocal (local? L 1) σ))) = _
    rw [h1]
    show elementsOf (Prim.newList [int d] σ) = _
    rw [hn]
    show Res.ok (Val.rest (M.elems σ' r)) σ' = _
    rw [(IsList.of hm).2]
  unfold lookFor find
  rw [he]
  show seek E _ 3 true [int d] L σ' = _
  unfold seek
  have h3 : Machine.eval E (setLocal L 3 (int d)) (.var 3) σ' = .ok (int d) σ' := by show readLocal _ _ = _; rw [local?_same _ (by omega)]; rfl
  have ht : test E (setLocal L 3 (int d)) (.and [.compare .le lo (.var 3), .compare .lt (.var 3) hi]) σ' = .ok (decide (a ≤ d ∧ d < b)) σ' := by
    show ifTrue _ (test E _ (.compare .le lo (.var 3)) σ') = _
    rw [test_compare .le (hl σ') h3]
    by_cases h : a ≤ d
    · simp only [h, decide_true, true_and]
      show ifTrue _ (test E _ (.compare .lt (.var 3) hi) σ') = _
      rw [test_compare .lt h3 (hh σ')]
      cases decide (d < b) <;> rfl
    · simp only [h, decide_false, false_and]; rfl
  simp only [ht]
  by_cases h : a ≤ d ∧ d < b
  · simp only [h, and_self, decide_true, ite_true]
  · simp only [h, decide_false, ite_false]; rfl

omit has in
/-- One month of EpochTimeToMonthInYear: the search, the question whether it found the day, and the month that is returned. -/
theorem month_step {pc : Nat} {at_ at' at'' : Notation.StepPath} {lo hi : Exp} {a b d k : Int} {l : Int} {L : Locals M} {Q : Value M → M.Store → Prop} {al : AlgId}
    (hs : fetch P al pc = some ⟨at_, .search .any 5 3 (.list [.var 1]) (.and [.compare .le lo (.var 3), .compare .lt (.var 3) hi])⟩)
    (hb : fetch P al (pc + 1) = some ⟨at', .branch (.is (.var 5) (.lit (.bool true))) 1⟩) (hr : fetch P al (pc + 2) = some ⟨at'', .ret (.lit (.math k 1))⟩)
    (size : L.size = 6) (h1 : local? L 1 = int d) (h2 : local? L 2 = int l)
    (hl : ∀ (E : Env M) (L : Locals M) (σ : M.Store), local? L 2 = int l → Machine.eval E L lo σ = .ok (int a) σ)
    (hh : ∀ (E : Env M) (L : Locals M) (σ : M.Store), local? L 2 = int l → Machine.eval E L hi σ = .ok (int b) σ)
    (found : a ≤ d ∧ d < b → ∀ σ', Q (int k) σ')
    (next : ¬(a ≤ d ∧ d < b) → ∀ (L' : Locals M) (σ' : M.Store), L'.size = 6 → local? L' 1 = int d → local? L' 2 = int l → Returns P H σ' al (pc + 3) L' Q) :
    Returns P H σ al pc L Q := fun cx ag dst a' pc' L' dst' below => by
  have g2 : local? (setLocal L 3 (int d)) 2 = int l := (local?_apart _ (by decide)).trans h2
  obtain ⟨σ₁, hf, hk⟩ := search_one (E := ⟨P, .alg a' pc' L' dst' :: below, cx, ag⟩) h1 size (fun σ => hl _ _ σ g2) (fun σ => hh _ _ σ g2) (σ := σ)
  by_cases h : a ≤ d ∧ d < b
  · rw [ite_eq_left h] at hf
    have five : local? (setLocal (setFound L 3 (some (int d))) 5 (.bool true)) 5 = (.bool true : Value M) := local?_same _ (by show 5 < (setLocal L 3 _).size; rw [size_setLocal]; omega)
    have rest : Returns P H σ₁ al (pc + 1) (setLocal (setFound L 3 (some (int d))) 5 (.bool true)) Q :=
      .yes hb (fun E => by rw [test_is (v := .bool true) (w := .bool true) (by show readLocal _ _ = _; rw [five]; rfl) rfl]; rfl) (.int hr (fun E => rfl) (found h σ₁))
    obtain ⟨n, w, σ₂, hg, hk', hq⟩ := rest cx ag dst a' pc' L' dst' below
    exact ⟨1 + n, w, σ₂, (goes_search hs hf rfl).trans hg, hk.trans hk', hq⟩
  · rw [ite_eq_right h] at hf
    have five : local? (setLocal L 5 (.bool false)) 5 = (.bool false : Value M) := local?_same _ (by omega)
    have rest : Returns P H σ₁ al (pc + 1) (setLocal L 5 (.bool false)) Q :=
      .no hb (fun E => by rw [test_is (v := .bool false) (w := .bool true) (by show readLocal _ _ = _; rw [five]; rfl) rfl]; rfl)
        (next h _ σ₁ (by rw [size_setLocal, size]) ((local?_apart _ (by decide)).trans h1) ((local?_apart _ (by decide)).trans h2))
    obtain ⟨n, w, σ₂, hg, hk', hq⟩ := rest cx ag dst a' pc' L' dst' below
    exact ⟨1 + n, w, σ₂, (goes_search hs hf rfl).trans hg, hk.trans hk', hq⟩

omit has in
/-- The day of the year on which each month begins, as EpochTimeToMonthInYear has it; the last number is the length of the year. -/
def begins (y : Int) : Nat → Int
  | 0 => 0
  | 1 => 31
  | 2 => 59 + leapDay y
  | 3 => 90 + leapDay y
  | 4 => 120 + leapDay y
  | 5 => 151 + leapDay y
  | 6 => 181 + leapDay y
  | 7 => 212 + leapDay y
  | 8 => 243 + leapDay y
  | 9 => 273 + leapDay y
  | 10 => 304 + leapDay y
  | 11 => 334 + leapDay y
  | _ => 365 + leapDay y

omit has in
theorem begins_eq (y : Int) {k : Nat} (h : k ≤ 11) : begins y k = Calendar.daysBeforeMonth y k := by
  have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> cases hl : Calendar.isLeapYear y <;>
    simp [begins, leapDay, Calendar.daysBeforeMonth, hl]

omit has in
/-- A month that begins on the day or before, and the next one after it, is the one that `monthFrom` finds. -/
theorem month_of (y d : Int) (h0 : 0 ≤ d) (k : Nat) (hk : k ≤ 11) (h1 : begins y k ≤ d) (h2 : k < 11 → d < begins y (k + 1)) : Calendar.monthFrom y d 11 = k := by
  have ⟨m1, m2, m3⟩ := Calendar.monthFrom_spec y d h0 11
  generalize Calendar.monthFrom y d 11 = m at m1 m2 m3 ⊢
  rw [begins_eq y hk] at h1
  have up (i j : Nat) (hij : i ≤ j) (hj : j ≤ 11) : Calendar.daysBeforeMonth y i ≤ Calendar.daysBeforeMonth y j := by
    rw [← begins_eq y hj, ← begins_eq y (by omega)]
    have hl : 0 ≤ leapDay y ∧ leapDay y ≤ 1 := by unfold leapDay; split <;> omega
    have a : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 := by omega
    have b : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 := by omega
    rcases a with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases b with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [begins] <;> omega
  rcases Nat.lt_trichotomy m k with h | h | h
  · have := m3 (by omega); have := up (m + 1) k (by omega) hk; omega
  · exact h
  · have h2 := h2 (by omega); rw [begins_eq y (by omega)] at h2; have := up (k + 1) m (by omega) m2; omega

/-- `sec-temporal-epochtimetomonthinyear` -/
theorem month_in_year (hm : HasDay M) {t y : Int} (hy : Calendar.yearOfDay (t / 86400000) = y) (σ : M.Store) :
    Gives P H σ n%"EpochTimeToMonthInYear" [int t] fun v _ => v = int (Calendar.monthFrom y (t / 86400000 - Calendar.dayFromYear y) 11) := by
  refine ⟨_, has n%"EpochTimeToMonthInYear" (by decide), rfl, rfl, ?_⟩
  have at_ := has.fetch (a := n%"EpochTimeToMonthInYear") (by decide)
  have ⟨y1, y2⟩ := Calendar.yearOfDay_spec (t / 86400000)
  rw [hy] at y1 y2
  have long : Calendar.dayFromYear (y + 1) = Calendar.dayFromYear y + 365 + leapDay y := by
    have := Calendar.december y
    rw [← begins_eq y (by decide)] at this
    simp only [begins] at this
    omega
  refine .value (at_ 0) (vs := [int t]) (fun E => rfl) (day_in_year has hm hy σ) fun σ₁ _ => ?_
  refine .value (at_ 1) (vs := [int t]) (fun E => rfl) (in_leap_year has hm hy σ₁) fun σ₂ _ => ?_
  generalize hd : t / 86400000 - Calendar.dayFromYear y = d
  have month (k : Nat) (hk : k ≤ 11) (h1 : begins y k ≤ d) (h2 : k < 11 → d < begins y (k + 1)) : (k : Int) = (Calendar.monthFrom y d 11 : Nat) := by
    rw [month_of y d (by omega) k hk h1 h2]
  refine month_step (at_ 2) (at_ 3) (at_ 4) (a := 0) (b := 31) (k := 0) rfl rfl rfl (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl) (fun h σ' => ?_) fun h0 L1 σ13 s1 a1 b1 => ?_
  · exact congrArg int (month 0 (by decide) (by simp only [begins]; omega) (by simp only [begins]; omega))
  refine month_step (at_ 5) (at_ 6) (at_ 7) (a := 31) (b := 59 + leapDay y) (k := 1) s1 a1 b1 (fun _ _ _ _ => rfl) (fun _ _ _ h => eval_add rfl (by show readLocal _ _ = _; rw [h]; rfl)) (fun h σ' => ?_) fun h1 L2 σ14 s2 a2 b2 => ?_
  · exact congrArg int (month 1 (by decide) (by simp only [begins]; omega) (by simp only [begins]; omega))
  refine month_step (at_ 8) (at_ 9) (at_ 10) (a := 59 + leapDay y) (b := 90 + leapDay y) (k := 2) s2 a2 b2 (fun _ _ _ h => eval_add rfl (by show readLocal _ _ = _; rw [h]; rfl)) (fun _ _ _ h => eval_add rfl (by show readLocal _ _ = _; rw [h]; rfl)) (fun h σ' => ?_) fun h2 L3 σ15 s3 a3 b3 => ?_
  · exact congrArg int (month 2 (by decide) (by simp only [begins]; omega) (by simp only [begins]; omega))
  refine month_step (at_ 11) (at_ 12) (at_ 13) (a := 90 + leapDay y) (b := 120 + leapDay y) (k := 3) s3 a3 b3 (fun _ _ _ h => eval_add rfl (by show readLocal _ _ = _; rw [h]; rfl)) (fun _ _ _ h => eval_add rfl (by show readLocal _ _ = _; rw [h]; rfl)) (fun h σ' => ?_) fun h3 L4 σ16 s4 a4 b4 => ?_
  · exact congrArg int (month 3 (by decide) (by simp only [begins]; omega) (by simp only [begins]; omega))
  refine month_step (at_ 14) (at_ 15) (at_ 16) (a := 120 + leapDay y) (b := 151 + leapDay y) (k := 4) s4 a4 b4 (fun _ _ _ h => eval_add rfl (by show readLocal _ _ = _; rw [h]; rfl)) (fun _ _ _ h => eval_add rfl (by show readLocal _ _ = _; rw [h]; rfl)) (fun h σ' => ?_) fun h4 L5 σ17 s5 a5 b5 => ?_
  · exact congrArg int (month 4 (by decide) (by simp only [begins]; omega) (by simp only [begins]; omega))
  refine month_step (at_ 17) (at_ 18) (at_ 19) (a := 151 + leapDay y) (b := 181 + leapDay y) (k := 5) s5 a5 b5 (fun _ _ _ h => eval_add rfl (by show readLocal _ _ = _; rw [h]; rfl)) (fun _ _ _ h => eval_add rfl (by show readLocal _ _ = _; rw [h]; rfl)) (fun h σ' => ?_) fun h5 L6 σ18 s6 a6 b6 => ?_
  · exact congrArg int (month 5 (by decide) (by simp only [begins]; omega) (by simp only [begins]; omega))
  refine month_step (at_ 20) (at_ 21) (at_ 22) (a := 181 + leapDay y) (b := 212 + leapDay y) (k := 6) s6 a6 b6 (fun _ _ _ h => eval_add rfl (by show readLocal _ _ = _; rw [h]; rfl)) (fun _ _ _ h => eval_add rfl (by show readLocal _ _ = _; rw [h]; rfl)) (fun h σ' => ?_) fun h6 L7 σ19 s7 a7 b7 => ?_
  · exact congrArg int (month 6 (by decide) (by simp only [begins]; omega) (by simp only [begins]; omega))
  refine month_step (at_ 23) (at_ 24) (at_ 25) (a := 212 + leapDay y) (b := 243 + leapDay y) (k := 7) s7 a7 b7 (fun _ _ _ h => eval_add rfl (by show readLocal _ _ = _; rw [h]; rfl)) (fun _ _ _ h => eval_add rfl (by show readLocal _ _ = _; rw [h]; rfl)) (fun h σ' => ?_) fun h7 L8 σ20 s8 a8 b8 => ?_
  · exact congrArg int (month 7 (by decide) (by simp only [begins]; omega) (by simp only [begins]; omega))
  refine month_step (at_ 26) (at_ 27) (at_ 28) (a := 243 + leapDay y) (b := 273 + leapDay y) (k := 8) s8 a8 b8 (fun _ _ _ h => eval_add rfl (by show readLocal _ _ = _; rw [h]; rfl)) (fun _ _ _ h => eval_add rfl (by show readLocal _ _ = _; rw [h]; rfl)) (fun h σ' => ?_) fun h8 L9 σ21 s9 a9 b9 => ?_
  · exact congrArg int (month 8 (by decide) (by simp only [begins]; omega) (by simp only [begins]; omega))
  refine month_step (at_ 29) (at_ 30) (at_ 31) (a := 273 + leapDay y) (b := 304 + leapDay y) (k := 9) s9 a9 b9 (fun _ _ _ h => eval_add rfl (by show readLocal _ _ = _; rw [h]; rfl)) (fun _ _ _ h => eval_add rfl (by show readLocal _ _ = _; rw [h]; rfl)) (fun h σ' => ?_) fun h9 L10 σ22 s10 a10 b10 => ?_
  · exact congrArg int (month 9 (by decide) (by simp only [begins]; omega) (by simp only [begins]; omega))
  refine month_step (at_ 32) (at_ 33) (at_ 34) (a := 304 + leapDay y) (b := 334 + leapDay y) (k := 10) s10 a10 b10 (fun _ _ _ h => eval_add rfl (by show readLocal _ _ = _; rw [h]; rfl)) (fun _ _ _ h => eval_add rfl (by show readLocal _ _ = _; rw [h]; rfl)) (fun h σ' => ?_) fun h10 L11 σ23 s11 a11 b11 => ?_
  · exact congrArg int (month 10 (by decide) (by simp only [begins]; omega) (by simp only [begins]; omega))
  refine month_step (at_ 35) (at_ 36) (at_ 37) (a := 334 + leapDay y) (b := 365 + leapDay y) (k := 11) s11 a11 b11 (fun _ _ _ h => eval_add rfl (by show readLocal _ _ = _; rw [h]; rfl)) (fun _ _ _ h => eval_add rfl (by show readLocal _ _ = _; rw [h]; rfl)) (fun h σ' => ?_) fun h11 L12 σ24 s12 a12 b12 => ?_
  · exact congrArg int (month 11 (by decide) (by simp only [begins]; omega) (by simp only [begins]; omega))
  exact absurd (show 334 + leapDay y ≤ d ∧ d < 365 + leapDay y by omega) h11

omit has in
theorem int_ofNat (n : Nat) : Int.ofNat n = (n : Int) := rfl

/-- `sec-temporal-epochtimetodate` -/
theorem date_in_month (hm : HasDay M) {t y : Int} (hy : Calendar.yearOfDay (t / 86400000) = y) (σ : M.Store) :
    Gives P H σ n%"EpochTimeToDate" [int t] fun v _ => v = int (Calendar.dateOfDay (t / 86400000)).2.2 := by
  refine ⟨_, has n%"EpochTimeToDate" (by decide), rfl, rfl, ?_⟩
  have at_ := has.fetch (a := n%"EpochTimeToDate") (by decide)
  have ⟨y1, y2⟩ := Calendar.yearOfDay_spec (t / 86400000)
  rw [hy] at y1 y2
  refine .value (at_ 0) (vs := [int t]) (fun E => rfl) (month_in_year has hm hy σ) fun σ₁ _ => ?_
  refine .value (at_ 1) (vs := [int t]) (fun E => rfl) (day_in_year has hm hy σ₁) fun σ₂ _ => ?_
  refine .value (at_ 2) (vs := [int t]) (fun E => rfl) (in_leap_year has hm hy σ₂) fun σ₃ _ => ?_
  have ⟨m1, m2, _⟩ := Calendar.monthFrom_spec y (t / 86400000 - Calendar.dayFromYear y) (by omega) 11
  have date : ((Calendar.dateOfDay (t / 86400000)).2.2 : Int) =
      t / 86400000 - Calendar.dayFromYear y - Calendar.daysBeforeMonth y (Calendar.monthFrom y (t / 86400000 - Calendar.dayFromYear y) 11) + 1 := by
    unfold Calendar.dateOfDay
    simp only [hy]
    omega
  generalize t / 86400000 - Calendar.dayFromYear y = d at m1 m2 date ⊢
  generalize Calendar.monthFrom y d 11 = m at m1 m2 date ⊢
  have value (k : Nat) (hk : k ≤ 11) {n : Int} (h : n = d - begins y k + 1) : m = k → n = ((Calendar.dateOfDay (t / 86400000)).2.2 : Int) := by
    rintro rfl; rw [date, h, begins_eq y hk]
  have all : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨ m = 8 ∨ m = 9 ∨ m = 10 ∨ m = 11 := by omega
  rcases all with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact .yes (at_ 3) (fun E => rfl) (.int (at_ 4) (fun E => eval_add rfl rfl) (congrArg int (value 0 (by decide) (by simp only [begins, int_ofNat]; omega) rfl)))
  · exact .no (at_ 3) (fun E => rfl) (.yes (at_ 5) (fun E => rfl) (.int (at_ 6) (fun E => eval_sub rfl rfl) (congrArg int (value 1 (by decide) (by simp only [begins, int_ofNat]; omega) rfl))))
  · exact .no (at_ 3) (fun E => rfl) (.no (at_ 5) (fun E => rfl) (.yes (at_ 7) (fun E => rfl) (.int (at_ 8) (fun E => eval_sub (eval_sub rfl rfl) rfl) (congrArg int (value 2 (by decide) (by simp only [begins, int_ofNat]; omega) rfl)))))
  · exact .no (at_ 3) (fun E => rfl) (.no (at_ 5) (fun E => rfl) (.no (at_ 7) (fun E => rfl) (.yes (at_ 9) (fun E => rfl) (.int (at_ 10) (fun E => eval_sub (eval_sub rfl rfl) rfl) (congrArg int (value 3 (by decide) (by simp only [begins, int_ofNat]; omega) rfl))))))
  · exact .no (at_ 3) (fun E => rfl) (.no (at_ 5) (fun E => rfl) (.no (at_ 7) (fun E => rfl) (.no (at_ 9) (fun E => rfl) (.yes (at_ 11) (fun E => rfl) (.int (at_ 12) (fun E => eval_sub (eval_sub rfl rfl) rfl) (congrArg int (value 4 (by decide) (by simp only [begins, int_ofNat]; omega) rfl)))))))
  · exact .no (at_ 3) (fun E => rfl) (.no (at_ 5) (fun E => rfl) (.no (at_ 7) (fun E => rfl) (.no (at_ 9) (fun E => rfl) (.no (at_ 11) (fun E => rfl) (.yes (at_ 13) (fun E => rfl) (.int (at_ 14) (fun E => eval_sub (eval_sub rfl rfl) rfl) (congrArg int (value 5 (by decide) (by simp only [begins, int_ofNat]; omega) rfl))))))))
  · exact .no (at_ 3) (fun E => rfl) (.no (at_ 5) (fun E => rfl) (.no (at_ 7) (fun E => rfl) (.no (at_ 9) (fun E => rfl) (.no (at_ 11) (fun E => rfl) (.no (at_ 13) (fun E => rfl) (.yes (at_ 15) (fun E => rfl) (.int (at_ 16) (fun E => eval_sub (eval_sub rfl rfl) rfl) (congrArg int (value 6 (by decide) (by simp only [begins, int_ofNat]; omega) rfl)))))))))
  · exact .no (at_ 3) (fun E => rfl) (.no (at_ 5) (fun E => rfl) (.no (at_ 7) (fun E => rfl) (.no (at_ 9) (fun E => rfl) (.no (at_ 11) (fun E => rfl) (.no (at_ 13) (fun E => rfl) (.no (at_ 15) (fun E => rfl) (.yes (at_ 17) (fun E => rfl) (.int (at_ 18) (fun E => eval_sub (eval_sub rfl rfl) rfl) (congrArg int (value 7 (by decide) (by simp only [begins, int_ofNat]; omega) rfl))))))))))
  · exact .no (at_ 3) (fun E => rfl) (.no (at_ 5) (fun E => rfl) (.no (at_ 7) (fun E => rfl) (.no (at_ 9) (fun E => rfl) (.no (at_ 11) (fun E => rfl) (.no (at_ 13) (fun E => rfl) (.no (at_ 15) (fun E => rfl) (.no (at_ 17) (fun E => rfl) (.yes (at_ 19) (fun E => rfl) (.int (at_ 20) (fun E => eval_sub (eval_sub rfl rfl) rfl) (congrArg int (value 8 (by decide) (by simp only [begins, int_ofNat]; omega) rfl)))))))))))
  · exact .no (at_ 3) (fun E => rfl) (.no (at_ 5) (fun E => rfl) (.no (at_ 7) (fun E => rfl) (.no (at_ 9) (fun E => rfl) (.no (at_ 11) (fun E => rfl) (.no (at_ 13) (fun E => rfl) (.no (at_ 15) (fun E => rfl) (.no (at_ 17) (fun E => rfl) (.no (at_ 19) (fun E => rfl) (.yes (at_ 21) (fun E => rfl) (.int (at_ 22) (fun E => eval_sub (eval_sub rfl rfl) rfl) (congrArg int (value 9 (by decide) (by simp only [begins, int_ofNat]; omega) rfl))))))))))))
  · exact .no (at_ 3) (fun E => rfl) (.no (at_ 5) (fun E => rfl) (.no (at_ 7) (fun E => rfl) (.no (at_ 9) (fun E => rfl) (.no (at_ 11) (fun E => rfl) (.no (at_ 13) (fun E => rfl) (.no (at_ 15) (fun E => rfl) (.no (at_ 17) (fun E => rfl) (.no (at_ 19) (fun E => rfl) (.no (at_ 21) (fun E => rfl) (.yes (at_ 23) (fun E => rfl) (.int (at_ 24) (fun E => eval_sub (eval_sub rfl rfl) rfl) (congrArg int (value 10 (by decide) (by simp only [begins, int_ofNat]; omega) rfl)))))))))))))
  · exact .no (at_ 3) (fun E => rfl) (.no (at_ 5) (fun E => rfl) (.no (at_ 7) (fun E => rfl) (.no (at_ 9) (fun E => rfl) (.no (at_ 11) (fun E => rfl) (.no (at_ 13) (fun E => rfl) (.no (at_ 15) (fun E => rfl) (.no (at_ 17) (fun E => rfl) (.no (at_ 19) (fun E => rfl) (.no (at_ 21) (fun E => rfl) (.no (at_ 23) (fun E => rfl) (.yes (at_ 25) (fun E => rfl) (.int (at_ 26) (fun E => eval_sub (eval_sub rfl rfl) rfl) (congrArg int (value 11 (by decide) (by simp only [begins, int_ofNat]; omega) rfl))))))))))))))

omit has in
/-- The numbers in EpochTimeOfMonth, before the leap day. -/
def table : List Int := [0, 31, 59, 90, 120, 151, 181, 212, 243, 273, 304, 334]

/-- `sec-temporal-epochtimeofmonth` -/
theorem time_of_month (hm : HasDay M) (y : Int) {k : Nat} (hk : k ≤ 11) (σ : M.Store) :
    Gives P H σ n%"EpochTimeOfMonth" [int y, int k] fun v _ => v = int (86400000 * Calendar.monthStart y k) := by
  refine ⟨_, has n%"EpochTimeOfMonth" (by decide), rfl, rfl, ?_⟩
  have at_ := has.fetch (a := n%"EpochTimeOfMonth") (by decide)
  have all : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 := by omega
  obtain ⟨n, hn, hb⟩ : ∃ n, table[k]? = some n ∧ begins y k = n + (if 1 < k then leapDay y else 0) := by
    rcases all with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨_, rfl, by simp [begins]⟩
  obtain ⟨σ₁, hk₁, he⟩ := eval_element (L := initialLocals [int y, int k] 5) (es := table.map fun n => .lit (.math n 1)) (vs := table.map int) (i := .var 1) (k := k)
    (v := int n) (σ := σ) (fun E => rfl) (fun E σ => rfl) (by rw [List.getElem?_map, hn]; rfl)
  refine .eval (at_ 0) (fun E => he E) hk₁ ?_
  have start : Calendar.monthStart y k = Calendar.dayFromYear y + begins y k := by rw [begins_eq y hk]; rfl
  refine .branch (at_ 1) (b := decide ((1 : Int) < k)) (fun E => test_compare .gt rfl rfl) (fun h => ?_) (fun h => ?_)
  · rw [decide_eq_true_eq] at h
    rw [ite_eq_left (by omega)] at hb
    refine .value (at_ 2) (vs := [int y]) (fun E => rfl) (time_for_year has hm y σ₁) fun σ₂ _ => ?_
    refine .value (at_ 3) (vs := [int _]) (fun E => rfl) (in_leap_year has hm (year_of_first y) σ₂) fun σ₃ _ => ?_
    refine .eval (at_ 4) (fun E => eval_add rfl rfl) (.refl _) ?_
    refine .value (at_ 5) (vs := [int y]) (fun E => rfl) (time_for_year has hm y σ₃) fun σ₄ _ => ?_
    refine .int (at_ 6) (fun E => eval_add rfl (eval_mul rfl (eval_msPerDay hm E _ σ₄))) (congrArg int ?_)
    rw [start, hb, Int.mul_add, Int.mul_comm (n + leapDay y)]
  · rw [decide_eq_false_iff_not] at h
    rw [ite_eq_right (by omega), Int.add_zero] at hb
    refine .value (at_ 5) (vs := [int y]) (fun E => rfl) (time_for_year has hm y σ₁) fun σ₄ _ => ?_
    refine .int (at_ 6) (fun E => eval_add rfl (eval_mul rfl (eval_msPerDay hm E _ σ₄))) (congrArg int ?_)
    rw [start, hb, Int.mul_add, Int.mul_comm n]

/-- `sec-isodatetoepochdays`, for a month from 0 to 11 -/
theorem date_to_days (hm : HasDay M) (y : Int) {k : Nat} (hk : k ≤ 11) (d : Int) (σ : M.Store) :
    Gives P H σ n%"ISODateToEpochDays" [int y, int k, int d] fun v _ => v = int (Calendar.monthStart y k + d - 1) := by
  refine ⟨_, has n%"ISODateToEpochDays" (by decide), rfl, rfl, ?_⟩
  have at_ := has.fetch (a := n%"ISODateToEpochDays") (by decide)
  refine .eval (at_ 0) (v := int y) (fun E => ?_) (.refl _) ?_
  · rw [eval_add (a := y) (b := (k : Int) / 12) rfl (eval_floor (by decide) rfl rfl), show y + (k : Int) / 12 = y by omega]
  refine .eval (at_ 1) (v := int k) (fun E => ?_) (.refl _) ?_
  · rw [eval_modulo (a := k) (b := 12) (by decide) rfl rfl, show (k : Int) % 12 = k by omega]
  refine .value (at_ 2) (vs := [int y, int k]) (fun E => rfl) (time_of_month has hm y hk σ) fun σ₁ _ => ?_
  refine .value (at_ 3) (vs := [int _]) (fun E => rfl) (time_to_day has hm _ σ₁) fun σ₂ _ => ?_
  rw [Int.mul_ediv_cancel_left _ (by decide)]
  exact .int (at_ 4) (fun E => eval_sub (eval_add rfl rfl) rfl) rfl

end
end EcmaEngine.ShortcutCorrect.Dates
