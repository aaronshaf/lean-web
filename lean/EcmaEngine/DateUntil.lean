import Ecma.Machine.Shortcut

/-!
# How far it is from one date to another

CalendarDateUntil (Temporal, `sec-temporal-calendardateuntil`) takes one step more for as long as the date that it comes to is not past the other one. So a number of
steps is right when none of the dates before it is past, and the next one is (`Counts`). Here that is said of the numbers that `IsoDate.until_` works out, for all dates
that there are. `EcmaEngine.DateCorrect` has the steps of the text.
-/

namespace Ecma.Machine.IsoDate

/-- A date that there is, in any year. -/
def IsReal (d : IsoDate) : Prop := 1 ≤ d.month ∧ d.month ≤ 12 ∧ 1 ≤ d.day ∧ (d.day : Int) ≤ daysInMonth d.year d.month

theorem isValid_iff (d : IsoDate) : d.isValid = true ↔ d.IsReal ∧ d.year.natAbs ≤ 999999 := by
  unfold isValid IsReal
  simp only [Bool.and_eq_true, Nat.ble_eq, decide_eq_true_eq, and_assoc]

/-- The month of a date, counted through all years. -/
def index (d : IsoDate) : Int := 12 * d.year + d.month - 1

theorem isBefore_iff {a b : IsoDate} (ha : 1 ≤ a.month ∧ a.month ≤ 12) (hb : 1 ≤ b.month ∧ b.month ≤ 12) :
    a.isBefore b = true ↔ a.index < b.index ∨ (a.index = b.index ∧ a.day < b.day) := by
  unfold isBefore index
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Nat.blt_eq, Nat.beq_eq]
  omega

theorem isBefore_false {a b : IsoDate} (ha : 1 ≤ a.month ∧ a.month ≤ 12) (hb : 1 ≤ b.month ∧ b.month ≤ 12) :
    a.isBefore b = false ↔ b.index < a.index ∨ (a.index = b.index ∧ b.day ≤ a.day) := by
  rw [← Bool.not_eq_true, isBefore_iff ha hb]
  omega

/-- How often one more step can be taken, when `past k` says whether the `k`-th one goes too far. -/
structure Counts (past : Nat → Bool) (n : Nat) : Prop where
  before : ∀ k, 1 ≤ k → k ≤ n → past k = false
  after : past (n + 1) = true

theorem addMonths_month (a : IsoDate) (n : Int) : 1 ≤ (a.addMonths n).month ∧ (a.addMonths n).month ≤ 12 := by
  unfold addMonths
  simp only
  omega

theorem addMonths_index (a : IsoDate) (n : Int) (h : 1 ≤ a.month) : (a.addMonths n).index = a.index + n := by
  unfold addMonths index
  simp only
  omega

/-- spec 011 FR4: the years. The one with the last year is past the other date, or not, and all with less years are not. -/
theorem years_count {a b : IsoDate} (ha : 1 ≤ a.month ∧ a.month ≤ 12) (hb : 1 ≤ b.month ∧ b.month ≤ 12) (ne : a.isBefore b = true ∨ b.isBefore a = true) :
    Counts (fun k => isPast (a.isBefore b) { a with year := a.year + signed (a.isBefore b) k } b) (yearsTo (a.isBefore b) a b) := by
  have at_ (y : Int) : IsoDate.index { a with year := y } = 12 * y + a.month - 1 := rfl
  have hab : a.index = 12 * a.year + a.month - 1 := rfl
  have hbb : b.index = 12 * b.year + b.month - 1 := rfl
  cases hf : a.isBefore b with
  | true =>
    have hlt := (isBefore_iff ha hb).1 hf
    unfold yearsTo stepsTo isPast signed
    simp only
    cases hp : b.isBefore { a with year := b.year } with
    | true =>
      have hp := (isBefore_iff hb (b := { a with year := b.year }) ha).1 hp
      rw [at_] at hp
      dsimp only at hp
      refine ⟨fun k h1 hk => ?_, ?_⟩
      · rw [isBefore_false hb (by exact ha), at_]; dsimp only at hk ⊢; omega
      · rw [isBefore_iff hb (by exact ha), at_]; dsimp only; omega
    | false =>
      have hp := (isBefore_false hb (b := { a with year := b.year }) ha).1 hp
      rw [at_] at hp
      dsimp only at hp
      refine ⟨fun k h1 hk => ?_, ?_⟩
      · rw [isBefore_false hb (by exact ha), at_]; dsimp only at hk ⊢; omega
      · rw [isBefore_iff hb (by exact ha), at_]; dsimp only; omega
  | false =>
    have hlt := (isBefore_iff hb ha).1 (ne.resolve_left (by rw [hf]; exact Bool.false_ne_true))
    unfold yearsTo stepsTo isPast signed
    simp only
    cases hp : IsoDate.isBefore { a with year := b.year } b with
    | true =>
      have hp := (isBefore_iff (a := { a with year := b.year }) ha hb).1 hp
      rw [at_] at hp
      dsimp only at hp
      refine ⟨fun k h1 hk => ?_, ?_⟩
      · rw [isBefore_false (by exact ha) hb, at_]; dsimp only at hk ⊢; omega
      · rw [isBefore_iff (by exact ha) hb, at_]; dsimp only; omega
    | false =>
      have hp := (isBefore_false (a := { a with year := b.year }) ha hb).1 hp
      rw [at_] at hp
      dsimp only at hp
      refine ⟨fun k h1 hk => ?_, ?_⟩
      · rw [isBefore_false (by exact ha) hb, at_]; dsimp only at hk ⊢; omega
      · rw [isBefore_iff (by exact ha) hb, at_]; dsimp only; omega

/-- spec 011 FR4: the months, from a date that is not past the other one. -/
theorem months_count {a b : IsoDate} (forward : Bool) (ha : 1 ≤ a.month ∧ a.month ≤ 12) (hb : 1 ≤ b.month ∧ b.month ≤ 12) (hp : isPast forward a b = false) :
    Counts (fun k => isPast forward (a.addMonths (signed forward k)) b) (monthsTo forward a b) := by
  have hab : a.index = 12 * a.year + a.month - 1 := rfl
  have hbb : b.index = 12 * b.year + b.month - 1 := rfl
  have same : IsoDate.index { b with day := a.day } = b.index := rfl
  have day (n : Int) : (a.addMonths n).day = a.day := rfl
  cases forward with
  | true =>
    unfold isPast at hp
    simp only at hp
    rw [isBefore_false hb ha] at hp
    unfold monthsTo stepsTo isPast signed
    simp only
    cases hq : b.isBefore { b with day := a.day } with
    | true =>
      have hq := (isBefore_iff hb (b := { b with day := a.day }) hb).1 hq
      rw [same] at hq
      refine ⟨fun k h1 hk => ?_, ?_⟩
      · rw [isBefore_false hb (addMonths_month _ _), addMonths_index _ _ ha.1, day]; simp only at hq hk ⊢; omega
      · rw [isBefore_iff hb (addMonths_month _ _), addMonths_index _ _ ha.1, day]; simp only at hq ⊢; omega
    | false =>
      have hq := (isBefore_false hb (b := { b with day := a.day }) hb).1 hq
      rw [same] at hq
      refine ⟨fun k h1 hk => ?_, ?_⟩
      · rw [isBefore_false hb (addMonths_month _ _), addMonths_index _ _ ha.1, day]; simp only at hq hk ⊢; omega
      · rw [isBefore_iff hb (addMonths_month _ _), addMonths_index _ _ ha.1, day]; simp only at hq ⊢; omega
  | false =>
    unfold isPast at hp
    simp only at hp
    rw [isBefore_false ha hb] at hp
    unfold monthsTo stepsTo isPast signed
    simp only
    cases hq : IsoDate.isBefore { b with day := a.day } b with
    | true =>
      have hq := (isBefore_iff (a := { b with day := a.day }) hb hb).1 hq
      rw [same] at hq
      refine ⟨fun k h1 hk => ?_, ?_⟩
      · rw [isBefore_false (addMonths_month _ _) hb, addMonths_index _ _ ha.1, day]; simp only at hq hk ⊢; omega
      · rw [isBefore_iff (addMonths_month _ _) hb, addMonths_index _ _ ha.1, day]; simp only at hq ⊢; omega
    | false =>
      have hq := (isBefore_false (a := { b with day := a.day }) hb hb).1 hq
      rw [same] at hq
      refine ⟨fun k h1 hk => ?_, ?_⟩
      · rw [isBefore_false (addMonths_month _ _) hb, addMonths_index _ _ ha.1, day]; simp only at hq hk ⊢; omega
      · rw [isBefore_iff (addMonths_month _ _) hb, addMonths_index _ _ ha.1, day]; simp only at hq ⊢; omega

/-! ## Dates and days -/

/-- The day on which a month starts, with the months counted through all years. -/
def start (i : Int) : Int := Calendar.monthStart (i / 12) (i % 12).toNat

theorem daysInMonth_ge (y : Int) {m : Nat} (h : 1 ≤ m ∧ m ≤ 12) : 28 ≤ daysInMonth y m := by
  obtain ⟨h1, h2⟩ := h
  have : m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨ m = 8 ∨ m = 9 ∨ m = 10 ∨ m = 11 ∨ m = 12 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> cases hl : Calendar.isLeapYear y <;>
    simp [daysInMonth, Calendar.daysBeforeMonth, hl] <;> omega

/-- After a month comes the next one, in December the first of another year. -/
theorem start_next (i : Int) : start (i + 1) = start i + daysInMonth (i / 12) ((i % 12).toNat + 1) := by
  unfold start Calendar.monthStart
  have hm : (i % 12).toNat < 12 := by omega
  generalize hk : (i % 12).toNat = k at hm ⊢
  by_cases h : k = 11
  · subst h
    rw [show (i + 1) / 12 = i / 12 + 1 by omega, show ((i + 1) % 12).toNat = 0 by omega, ← Calendar.december]
    show _ + Calendar.daysBeforeMonth _ 0 = _ + 31
    rw [show Calendar.daysBeforeMonth (i / 12 + 1) 0 = 0 from rfl]
    omega
  · rw [show (i + 1) / 12 = i / 12 by omega, show ((i + 1) % 12).toNat = k + 1 by omega]
    have : daysInMonth (i / 12) (k + 1) = Calendar.daysBeforeMonth (i / 12) (k + 1) - Calendar.daysBeforeMonth (i / 12) k := by
      have hk : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 := by omega
      rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    omega

theorem start_le (i : Int) (n : Nat) : start i ≤ start (i + n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have := start_next (i + n)
    have := daysInMonth_ge ((i + n) / 12) (m := ((i + n) % 12).toNat + 1) (by omega)
    rw [show i + ((n + 1 : Nat) : Int) = i + n + 1 by omega]
    omega

theorem toDay_eq (d : IsoDate) (h : 1 ≤ d.month ∧ d.month ≤ 12) : d.toDay = start d.index + d.day - 1 := by
  unfold toDay start index
  rw [show (12 * d.year + ↑d.month - 1) / 12 = d.year by omega, show ((12 * d.year + ↑d.month - 1) % 12).toNat = d.month - 1 by omega]

theorem index_year (d : IsoDate) (h : 1 ≤ d.month ∧ d.month ≤ 12) : d.index / 12 = d.year ∧ (d.index % 12).toNat + 1 = d.month := by
  unfold index; omega

/-- spec 011 FR4: a date is before another one when its day is. -/
theorem isBefore_day {a b : IsoDate} (ha : a.IsReal) (hb : b.IsReal) : a.isBefore b = true ↔ a.toDay < b.toDay := by
  obtain ⟨a1, a2, a3, a4⟩ := ha
  obtain ⟨b1, b2, b3, b4⟩ := hb
  rw [isBefore_iff ⟨a1, a2⟩ ⟨b1, b2⟩, toDay_eq a ⟨a1, a2⟩, toDay_eq b ⟨b1, b2⟩]
  have na := start_next a.index
  have nb := start_next b.index
  rw [(index_year a ⟨a1, a2⟩).1, (index_year a ⟨a1, a2⟩).2] at na
  rw [(index_year b ⟨b1, b2⟩).1, (index_year b ⟨b1, b2⟩).2] at nb
  constructor
  · rintro (h | ⟨h, hd⟩)
    · have := start_le (a.index + 1) (b.index - (a.index + 1)).toNat
      rw [show a.index + 1 + ((b.index - (a.index + 1)).toNat : Int) = b.index by omega] at this
      omega
    · rw [h]; omega
  · intro h
    rcases Int.lt_trichotomy a.index b.index with hi | hi | hi
    · exact .inl hi
    · exact .inr ⟨hi, by rw [hi] at h; omega⟩
    · have := start_le (b.index + 1) (a.index - (b.index + 1)).toNat
      rw [show b.index + 1 + ((a.index - (b.index + 1)).toNat : Int) = a.index by omega] at this
      omega

/-- The date of a day. -/
def ofDay (day : Int) : IsoDate :=
  match Calendar.dateOfDay day with
  | (y, m, d) => ⟨y, m + 1, d⟩

theorem ofDay_real (day : Int) : (ofDay day).IsReal ∧ (ofDay day).toDay = day := by
  have ⟨h1, h2, h3, h4⟩ := Calendar.dateOfDay_valid day
  have ⟨y1, y2⟩ := Calendar.yearOfDay_spec day
  have hm := (Calendar.monthFrom_spec (Calendar.yearOfDay day) (day - Calendar.dayFromYear (Calendar.yearOfDay day)) (by omega) 11).1
  have eq : ofDay day = ⟨(Calendar.dateOfDay day).1, (Calendar.dateOfDay day).2.1 + 1, (Calendar.dateOfDay day).2.2⟩ := rfl
  rw [eq]
  refine ⟨⟨Nat.le_add_left _ _, Nat.succ_le_succ h1, h2, ?_⟩, ?_⟩
  · simp only
    by_cases h : (Calendar.dateOfDay day).2.1 = 11
    · rw [h]; have := h3 h; show _ ≤ (31 : Int); omega
    · have := h4 (by omega)
      have hk : daysInMonth (Calendar.dateOfDay day).1 ((Calendar.dateOfDay day).2.1 + 1) =
          Calendar.daysBeforeMonth (Calendar.dateOfDay day).1 ((Calendar.dateOfDay day).2.1 + 1) - Calendar.daysBeforeMonth (Calendar.dateOfDay day).1 (Calendar.dateOfDay day).2.1 := by
        generalize (Calendar.dateOfDay day).2.1 = k at h h1 ⊢
        have hk : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 := by omega
        rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
      omega
  · unfold toDay Calendar.monthStart Calendar.dateOfDay
    simp only [Nat.add_sub_cancel]
    omega

/-! ## Weeks and days -/

theorem constrain_real (d : IsoDate) (h : 1 ≤ d.month ∧ d.month ≤ 12) (hd : 1 ≤ d.day) : d.constrain.IsReal := by
  have := daysInMonth_ge d.year h
  have e : Nat.min d.day (daysInMonth d.year d.month).toNat = min d.day (daysInMonth d.year d.month).toNat := rfl
  refine ⟨h.1, h.2, ?_, ?_⟩
  · show 1 ≤ Nat.min _ _; rw [e]; omega
  · show ((Nat.min _ _ : Nat) : Int) ≤ daysInMonth d.year d.month; rw [e]; omega

/-- A date that is not past another one is not after its day was made one that the month has. -/
theorem constrain_isPast {forward : Bool} {x b : IsoDate} (hx : 1 ≤ x.month ∧ x.month ≤ 12) (hb : b.IsReal) (h : isPast forward x b = false) :
    isPast forward x.constrain b = false := by
  obtain ⟨b1, b2, b3, b4⟩ := hb
  have hc : 1 ≤ x.constrain.month ∧ x.constrain.month ≤ 12 := hx
  have hi : x.constrain.index = x.index := rfl
  have hd : x.constrain.day = Nat.min x.day (daysInMonth x.year x.month).toNat := rfl
  have hxi := index_year x hx
  have hbi := index_year b ⟨b1, b2⟩
  cases forward with
  | true =>
    unfold isPast at h ⊢
    simp only at h ⊢
    rw [isBefore_false ⟨b1, b2⟩ hx] at h
    rw [isBefore_false ⟨b1, b2⟩ hc, hi, hd]
    have : Nat.min x.day (daysInMonth x.year x.month).toNat ≤ x.day := Nat.min_le_left _ _
    omega
  | false =>
    unfold isPast at h ⊢
    simp only at h ⊢
    rw [isBefore_false hx ⟨b1, b2⟩] at h
    rw [isBefore_false hc ⟨b1, b2⟩, hi, hd]
    rcases h with h | ⟨h, h'⟩
    · exact .inl h
    · refine .inr ⟨h, ?_⟩
      rw [h, hbi.1, hbi.2] at hxi
      rw [← hxi.1, ← hxi.2]
      show b.day ≤ min x.day _
      omega

/-- Where a day is that is `d` days away in the direction from one to the other. -/
theorem isPast_day {forward : Bool} {b : IsoDate} (hb : b.IsReal) (day : Int) :
    isPast forward (ofDay day) b = match forward with | true => decide (b.toDay < day) | false => decide (day < b.toDay) := by
  have ⟨hr, hd⟩ := ofDay_real day
  cases forward with
  | true =>
    have := isBefore_day hb hr
    rw [hd] at this
    show b.isBefore (ofDay day) = decide _
    rw [Bool.eq_iff_iff, this, decide_eq_true_eq]
  | false =>
    have := isBefore_day hr hb
    rw [hd] at this
    show (ofDay day).isBefore b = decide _
    rw [Bool.eq_iff_iff, this, decide_eq_true_eq]

/-- spec 011 FR4: steps of `size` days, from the day `s`, which is not past the date `b`. -/
theorem days_count {forward : Bool} {b : IsoDate} (hb : b.IsReal) {s : Int} (size : Nat) (hs : 0 < size)
    (up : forward = true → s ≤ b.toDay) (down : forward = false → b.toDay ≤ s) :
    Counts (fun k => isPast forward (ofDay (s + size * signed forward k)) b) (Nat.div (s - b.toDay).natAbs size) := by
  have hdiv : ∀ n : Nat, Nat.div n size = n / size := fun _ => rfl
  have h1 := Nat.div_mul_le_self (s - b.toDay).natAbs size
  have h2 := Nat.lt_div_mul_add hs (a := (s - b.toDay).natAbs)
  have mul (k : Nat) (hk : k ≤ (s - b.toDay).natAbs / size) : size * k ≤ (s - b.toDay).natAbs :=
    Nat.le_trans (Nat.mul_le_mul_left _ hk) (by rw [Nat.mul_comm]; exact h1)
  have next : (s - b.toDay).natAbs < size * ((s - b.toDay).natAbs / size + 1) := by rw [Nat.mul_add, Nat.mul_comm, Nat.mul_one]; exact h2
  have cast (k : Nat) : (size : Int) * (k : Int) = ((size * k : Nat) : Int) := by simp
  have neg (k : Nat) : (size : Int) * -(k : Int) = -((size * k : Nat) : Int) := by rw [Int.mul_neg, cast]
  rw [hdiv]
  generalize (s - b.toDay).natAbs / size = n at mul next
  cases forward with
  | true =>
    have h := up rfl
    refine ⟨fun k _ hk => ?_, ?_⟩
    · have hm := mul k hk
      show isPast true _ b = false
      rw [isPast_day hb]
      simp only [signed, cast, decide_eq_false_iff_not]
      generalize size * k = x at hm ⊢
      omega
    · show isPast true _ b = true
      rw [isPast_day hb]
      simp only [signed, cast, decide_eq_true_eq]
      generalize size * (n + 1) = x at next ⊢
      omega
  | false =>
    have h := down rfl
    refine ⟨fun k _ hk => ?_, ?_⟩
    · have hm := mul k hk
      show isPast false _ b = false
      rw [isPast_day hb]
      simp only [signed, neg, decide_eq_false_iff_not]
      generalize size * k = x at hm ⊢
      omega
    · show isPast false _ b = true
      rw [isPast_day hb]
      simp only [signed, neg, decide_eq_true_eq]
      generalize size * (n + 1) = x at next ⊢
      omega

/-! ## What the text asks at every step -/

theorem isBefore_fields (a b : IsoDate) :
    a.isBefore b = true ↔ a.year < b.year ∨ (a.year = b.year ∧ (a.month < b.month ∨ (a.month = b.month ∧ a.day < b.day))) := by
  unfold isBefore; simp

/-- What ISODateSurpasses asks: whether the date with these years, months, weeks and days added to it goes past the other one. -/
def surpasses (forward : Bool) (a b : IsoDate) (years months weeks days : Int) : Bool :=
  if isPast forward { a with year := a.year + years } b then true
  else if months = 0 ∧ weeks = 0 ∧ days = 0 then false
  else if isPast forward (addMonths { a with year := a.year + years } months) b then true
  else if weeks = 0 ∧ days = 0 then false
  else isPast forward (ofDay ((addMonths { a with year := a.year + years } months).constrain.toDay + (7 * weeks + days))) b

theorem addMonths_zero {a : IsoDate} (h : 1 ≤ a.month ∧ a.month ≤ 12) : a.addMonths 0 = a := by
  obtain ⟨y, m, d⟩ := a
  unfold addMonths
  simp only at h ⊢
  congr 1 <;> omega

/-- Years alone, when none is past. -/
theorem surpasses_years {forward : Bool} {a b : IsoDate} (y : Int) : surpasses forward a b y 0 0 0 = isPast forward { a with year := a.year + y } b := by
  unfold surpasses
  cases isPast forward { a with year := a.year + y } b <;> simp

/-- Months, from years that are not past. -/
theorem surpasses_months {forward : Bool} {a b : IsoDate} {y : Int} (hy : isPast forward { a with year := a.year + y } b = false) (m : Int) (hm : m ≠ 0) :
    surpasses forward a b y m 0 0 = isPast forward (addMonths { a with year := a.year + y } m) b := by
  unfold surpasses
  rw [hy]
  cases isPast forward (addMonths { a with year := a.year + y } m) b <;> simp [hm]

/-- Weeks and days, from years and months that are not past. -/
theorem surpasses_days {forward : Bool} {a b : IsoDate} {y m : Int} (hy : isPast forward { a with year := a.year + y } b = false)
    (hm : isPast forward (addMonths { a with year := a.year + y } m) b = false) (w d : Int) (hd : ¬(w = 0 ∧ d = 0)) :
    surpasses forward a b y m w d = isPast forward (ofDay ((addMonths { a with year := a.year + y } m).constrain.toDay + (7 * w + d))) b := by
  unfold surpasses
  rw [hy, hm]
  simp [hd]

/-- The number of steps of a count, when none was taken or the last one was not past. -/
theorem Counts.last {past : Nat → Bool} {n : Nat} (h : Counts past n) (h0 : past 0 = false) : past n = false := by
  cases n with
  | zero => exact h0
  | succ n => exact h.before (n + 1) (by omega) (Nat.le_refl _)

/-! ## What the function answers -/

theorem isPast_self (forward : Bool) (a : IsoDate) (h : 1 ≤ a.month ∧ a.month ≤ 12) : isPast forward a a = false := by
  cases forward <;> exact (isBefore_false h h).2 (.inr ⟨rfl, Nat.le_refl _⟩)

/-- A date is not past the other one, in the direction from it to the other one. -/
theorem notPast_start {a b : IsoDate} (ha : 1 ≤ a.month ∧ a.month ≤ 12) (hb : 1 ≤ b.month ∧ b.month ≤ 12) : isPast (a.isBefore b) a b = false := by
  cases h : a.isBefore b with
  | true =>
    have := (isBefore_iff ha hb).1 h
    exact (isBefore_false hb ha).2 (by omega)
  | false => exact h

/-- How many days a year has at most. -/
theorem year_length (y : Int) : Calendar.dayFromYear (y + 1) - Calendar.dayFromYear y ≤ 366 := by unfold Calendar.dayFromYear; omega

theorem years_length (y : Int) (n : Nat) : Calendar.dayFromYear (y + n) - Calendar.dayFromYear y ≤ 366 * n := by
  induction n with
  | zero => simp
  | succ n ih => have := year_length (y + n); rw [show y + ((n + 1 : Nat) : Int) = y + n + 1 by omega]; omega

theorem daysInMonth_le (y : Int) {m : Nat} (h : 1 ≤ m ∧ m ≤ 12) : daysInMonth y m ≤ 31 := by
  obtain ⟨h1, h2⟩ := h
  have : m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨ m = 8 ∨ m = 9 ∨ m = 10 ∨ m = 11 ∨ m = 12 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> cases hl : Calendar.isLeapYear y <;>
    simp [daysInMonth, Calendar.daysBeforeMonth, hl] <;> omega

/-- The day of a date is no farther from 1970 than 367 days for each year. -/
theorem toDay_small {d : IsoDate} (h : d.IsReal) {n : Nat} (hy : d.year.natAbs ≤ n) : d.toDay.natAbs ≤ 366 * (n + 2000) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have hd := daysInMonth_le d.year ⟨h1, h2⟩
  have hm : 0 ≤ Calendar.daysBeforeMonth d.year (d.month - 1) ∧ Calendar.daysBeforeMonth d.year (d.month - 1) ≤ 335 := by
    have : d.month = 1 ∨ d.month = 2 ∨ d.month = 3 ∨ d.month = 4 ∨ d.month = 5 ∨ d.month = 6 ∨ d.month = 7 ∨ d.month = 8 ∨ d.month = 9 ∨ d.month = 10 ∨ d.month = 11 ∨ d.month = 12 := by omega
    rcases this with h | h | h | h | h | h | h | h | h | h | h | h <;> rw [h] <;> cases hl : Calendar.isLeapYear d.year <;> simp [Calendar.daysBeforeMonth, hl]
  have hf : (Calendar.dayFromYear d.year).natAbs ≤ 366 * (n + 1970) := by unfold Calendar.dayFromYear; omega
  unfold toDay Calendar.monthStart
  omega

end Ecma.Machine.IsoDate
