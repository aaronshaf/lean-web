import Shaders.Wgsl.Numeric

/-!
# Intervals contain the results they stand for

WGSL §15.7 gives each floating-point operation an exact intermediate result and then a set of
allowed values around it. The semantics keeps that set as an interval. Spec 067 FR16 asks that
those intervals contain every allowed result, and the exact result where the text requires one.
-/

namespace Shaders

open Raster.Real Wgsl

/-! ## Membership -/

/-- An optional interval contains a result. `none` is any value of the type (WGSL §8.2, §15.7.4). -/
def containsResult : Option Interval → Rat → Prop
  | none, _ => True
  | some i, q => i.Has q

theorem Has.of_has {i : Interval} {x : Dyadic} (h : i.has x = true) : i.Has x.toRat := by
  simp only [Interval.has, decide_eq_true_eq] at h
  exact ⟨Dyadic.toRat_le_toRat_iff.mpr h.1, Dyadic.toRat_le_toRat_iff.mpr h.2⟩

theorem has_of_Has {i : Interval} {x : Dyadic} (h : i.Has x.toRat) : i.has x = true := by
  simp only [Interval.has, decide_eq_true_eq]
  exact ⟨Dyadic.toRat_le_toRat_iff.mp h.1, Dyadic.toRat_le_toRat_iff.mp h.2⟩

/-! ## Rounding of dyadic numbers -/

theorem toDyadic_mono {a b : Rat} {prec : Int} (h : a ≤ b) : a.toDyadic prec ≤ b.toDyadic prec := by
  rw [← Dyadic.toRat_le_toRat_iff, Rat.toRat_toDyadic, Rat.toRat_toDyadic]
  have hp : (0 : Rat) < 2 ^ prec := Rat.zpow_pos (by decide)
  have hab : a * 2 ^ prec ≤ b * 2 ^ prec := Rat.mul_le_mul_of_nonneg_right h (Rat.le_of_lt hp)
  have hf : ((a * 2 ^ prec).floor : Rat) ≤ ((b * 2 ^ prec).floor : Rat) :=
    Rat.intCast_le_intCast.mpr (Rat.floor_monotone hab)
  rw [Rat.div_def, Rat.div_def]
  exact Rat.mul_le_mul_of_nonneg_right hf (Rat.le_of_lt (Rat.inv_pos.mpr hp))

/-- A number of precision at most `prec` that is not greater than `x` is not greater than `x` rounded down. -/
theorem le_roundDown {x y : Dyadic} {prec : Int} (hp : y.precision ≤ some prec) (hy : y ≤ x) :
    y ≤ x.roundDown prec := by
  have yeq : y.roundDown prec = y := Dyadic.roundDown_eq_self_of_le hp
  have hy' : y.toRat.toDyadic prec = y := by rw [Dyadic.toDyadic_toRat, yeq]
  have hx : x.roundDown prec = x.toRat.toDyadic prec := (Dyadic.toDyadic_toRat x prec).symm
  rw [← hy', hx]
  exact toDyadic_mono (Dyadic.toRat_le_toRat_iff.mpr hy)

theorem roundUp_le {x y : Dyadic} {prec : Int} (hp : y.precision ≤ some prec) (hy : x ≤ y) :
    x.roundUp prec ≤ y := by
  rw [Dyadic.roundUp_eq_neg_roundDown_neg, ← Dyadic.toRat_le_toRat_iff, Dyadic.toRat_neg]
  have hp' : (-y).precision ≤ some prec := by simpa using hp
  have hy' : -y ≤ -x := by
    rw [← Dyadic.toRat_le_toRat_iff, Dyadic.toRat_neg, Dyadic.toRat_neg]
    exact Rat.neg_le_neg (Dyadic.toRat_le_toRat_iff.mpr hy)
  have hrd := Dyadic.toRat_le_toRat_iff.mpr (le_roundDown hp' hy')
  rw [Dyadic.toRat_neg] at hrd
  simpa using Rat.neg_le_neg hrd

theorem precision_le_of_le {o : Option Int} {p q : Int} (h : o ≤ some p) (hpq : p ≤ q) : o ≤ some q := by
  cases o with
  | none => exact Option.none_le
  | some r =>
    simp only [Option.some_le_some] at h ⊢
    exact Int.le_trans h hpq

theorem Format.down_le (f : Format) (x : Dyadic) : f.down x ≤ x := Dyadic.roundDown_le

theorem Format.le_up (f : Format) (x : Dyadic) : x ≤ f.up x := Dyadic.le_roundUp

/-! ## Flushing and rounding of intervals (§15.7.3, §15.7.4) -/

theorem flushed_has {f : Format} {i : Interval} {q : Rat} (h : i.Has q) : (flushed f i).Has q := by
  unfold flushed
  split
  · rename_i lo
    have h0 : (0 : Dyadic).toRat = 0 := rfl
    have hlow : (0 : Rat) < i.low.toRat := by
      have := Dyadic.toRat_lt_toRat_iff.mpr lo.1
      rwa [h0] at this
    refine ⟨?_, h.2⟩
    rw [h0]
    exact Rat.le_trans (Rat.le_of_lt hlow) h.1
  · split
    · rename_i _ hi
      have h0 : (0 : Dyadic).toRat = 0 := rfl
      have hhigh : i.high.toRat < 0 := by
        have := Dyadic.toRat_lt_toRat_iff.mpr hi.1
        rwa [h0] at this
      refine ⟨h.1, ?_⟩
      rw [h0]
      exact Rat.le_trans h.2 (Rat.le_of_lt hhigh)
    · exact h

theorem preserved_eq {f : Format} {i r : Interval} (hp : preserved f i = some r) :
    r = ⟨f.down i.low, f.up i.high⟩ := by
  unfold preserved at hp
  dsimp at hp
  split at hp
  · cases hp
  · cases hp
    rfl

theorem preserved_has {f : Format} {i r : Interval} {q : Rat} (h : i.Has q) (hp : preserved f i = some r) :
    r.Has q := by
  have hr := preserved_eq hp
  subst hr
  exact ⟨Rat.le_trans (Dyadic.toRat_le_toRat_iff.mpr (Format.down_le f i.low)) h.1,
    Rat.le_trans h.2 (Dyadic.toRat_le_toRat_iff.mpr (Format.le_up f i.high))⟩

theorem roundedRange_has {f : Format} {i r : Interval} {q : Rat} (h : i.Has q)
    (hp : roundedRange f i = some r) : r.Has q := by
  unfold roundedRange at hp
  cases hq : preserved f i with
  | none => simp [hq] at hp
  | some s =>
    simp [hq] at hp
    cases hp
    exact flushed_has (preserved_has h hq)

theorem withinError_rounded_has {f : Format} {error : Dyadic} {i r : Interval} {q : Rat}
    (h : i.Has q) (hw : withinError f error i = some r)
    (hfb : ({ low := f.up (i.low - error), high := f.down (i.high + error) } : Interval).high <
      ({ low := f.up (i.low - error), high := f.down (i.high + error) } : Interval).low) :
    r.Has q := by
  unfold withinError at hw
  dsimp at hw
  simp [hfb] at hw
  exact roundedRange_has h hw

/-- If the inward-rounded error interval still contains `q`, so does `withinError`. -/
theorem withinError_has_of_cover {f : Format} {error : Dyadic} {i r : Interval} {q : Rat}
    (hw : withinError f error i = some r)
    (hcov : ({ low := f.up (i.low - error), high := f.down (i.high + error) } : Interval).Has q)
    (hok : ¬ ({ low := f.up (i.low - error), high := f.down (i.high + error) } : Interval).high <
      ({ low := f.up (i.low - error), high := f.down (i.high + error) } : Interval).low) :
    r.Has q := by
  unfold withinError at hw
  dsimp at hw
  split at hw
  · exact (hok ‹_›).elim
  · split at hw
    · cases hw
    · cases hw
      exact flushed_has hcov

/-! ## Accuracy (§15.7.4.1) -/

theorem Accuracy.rounded_has {f : Format} {arguments : String → Option Interval} {exact : Option Interval}
    {inherited : String → Allowed} {q : Rat} {i r : Interval}
    (he : exact = some i) (hi : i.Has q) (hr : roundedRange f i = some r) :
    (Accuracy.rounded.allows f arguments exact inherited).range = some r ∧ r.Has q := by
  simp [Accuracy.allows, Allowed.ofRange, Allowed.range, he, hr]
  exact roundedRange_has hi hr

theorem Accuracy.exact_has {f : Format} {arguments : String → Option Interval} {exact : Option Interval}
    {inherited : String → Allowed} {q : Rat} {i r : Interval}
    (he : exact = some i) (hi : i.Has q) (hr : roundedRange f i = some r) :
    (Accuracy.exact.allows f arguments exact inherited).range = some r ∧ r.Has q := by
  simp [Accuracy.allows, Allowed.ofRange, Allowed.range, he, hr]
  exact roundedRange_has hi hr

theorem Accuracy.any_contains {f : Format} {arguments : String → Option Interval} {exact : Option Interval}
    {inherited : String → Allowed} {q : Rat} :
    containsResult (Accuracy.any.allows f arguments exact inherited).range q := by
  simp [Accuracy.allows, Allowed.range, containsResult]

/-! ## Exact results of operations (§15.7.1) -/

private theorem inv_between {a b c : Rat} (ha : 0 < a) (h : a ≤ b) (h' : b ≤ c) : c⁻¹ ≤ b⁻¹ ∧ b⁻¹ ≤ a⁻¹ := by
  have hb : 0 < b := Std.lt_of_lt_of_le ha h
  have hc : 0 < c := Std.lt_of_lt_of_le hb h'
  constructor
  · apply Rat.le_of_mul_le_mul_right (c := b * c) _ (Rat.mul_pos hb hc)
    rw [Rat.mul_comm b c, ← Rat.mul_assoc, Rat.inv_mul_cancel _ (Rat.ne_of_gt hc), Rat.one_mul, Rat.mul_comm c b, ← Rat.mul_assoc,
      Rat.inv_mul_cancel _ (Rat.ne_of_gt hb), Rat.one_mul]
    exact h'
  · apply Rat.le_of_mul_le_mul_right (c := a * b) _ (Rat.mul_pos ha hb)
    rw [Rat.mul_comm a b, ← Rat.mul_assoc, Rat.inv_mul_cancel _ (Rat.ne_of_gt hb), Rat.one_mul, Rat.mul_comm b a, ← Rat.mul_assoc,
      Rat.inv_mul_cancel _ (Rat.ne_of_gt ha), Rat.one_mul]
    exact h

private theorem pos_of_neg {t : Rat} (ht : t < 0) : 0 < -t := by
  have := Rat.neg_lt_neg ht
  rwa [Rat.neg_zero] at this

private theorem mul_pos_of_neg {a b : Rat} (ha : a < 0) (hb : b < 0) : 0 < a * b := by
  have := Rat.mul_pos (pos_of_neg ha) (pos_of_neg hb)
  rwa [Rat.neg_mul, Rat.mul_neg, Rat.neg_neg] at this

private theorem inv_between_neg {a b c : Rat} (hc : c < 0) (h : a ≤ b) (h' : b ≤ c) :
    c⁻¹ ≤ b⁻¹ ∧ b⁻¹ ≤ a⁻¹ := by
  have hb : b < 0 := Std.lt_of_le_of_lt h' hc
  have ha : a < 0 := Std.lt_of_le_of_lt h hb
  have hane : a ≠ 0 := Rat.ne_of_lt ha
  have hbne : b ≠ 0 := Rat.ne_of_lt hb
  have hcne : c ≠ 0 := Rat.ne_of_lt hc
  constructor
  · apply Rat.le_of_mul_le_mul_right (c := b * c) _ (mul_pos_of_neg hb hc)
    rw [Rat.mul_comm b c, ← Rat.mul_assoc, Rat.inv_mul_cancel _ hcne, Rat.one_mul, Rat.mul_comm c b, ← Rat.mul_assoc,
      Rat.inv_mul_cancel _ hbne, Rat.one_mul]
    exact h'
  · apply Rat.le_of_mul_le_mul_right (c := a * b) _ (mul_pos_of_neg ha hb)
    rw [Rat.mul_comm a b, ← Rat.mul_assoc, Rat.inv_mul_cancel _ hbne, Rat.one_mul, Rat.mul_comm b a, ← Rat.mul_assoc,
      Rat.inv_mul_cancel _ hane, Rat.one_mul]
    exact h

theorem not_has_zero {b : Interval} (h : b.has 0 = false) : 0 < b.low ∨ b.high < 0 := by
  have : ¬ (b.low ≤ 0 ∧ 0 ≤ b.high) := by
    intro hp
    have ht : b.has 0 = true := by
      simp only [Interval.has, decide_eq_true_eq]
      exact ⟨hp.1, hp.2⟩
    simp [h] at ht
  cases Decidable.em (b.low ≤ 0) with
  | inl hlo =>
    cases Decidable.em (0 ≤ b.high) with
    | inl hhi => exact (this ⟨hlo, hhi⟩).elim
    | inr hhi => exact .inr (Dyadic.not_le.mp hhi)
  | inr hlo => exact .inl (Dyadic.not_le.mp hlo)

/-- The quotient of two numbers is between the bounds of the quotient, if the divisor is of one sign. -/
theorem Has.div_of_one_sign {a b : Interval} {q r : Rat} (count : Nat)
    (h : a.Has q) (h' : b.Has r) (hb : b.has 0 = false) : (a.div count b).Has (q / r) := by
  cases not_has_zero hb with
  | inl hp => exact Interval.Has.div count h h' hp
  | inr hn =>
    have zero : (0 : Dyadic).toRat = 0 := rfl
    have hhigh : b.high.toRat < 0 := by
      have := Dyadic.toRat_lt_toRat_iff.mpr hn
      rwa [zero] at this
    have order : b.low.toRat ≤ b.high.toRat := Rat.le_trans h'.1 h'.2
    have hlow : b.low.toRat < 0 := Std.lt_of_le_of_lt order hhigh
    have ne : ∀ {x : Dyadic}, x.toRat < 0 → x ≠ 0 := fun hx e => by
      subst e; exact (Rat.lt_irrefl (a := (0 : Rat))) (by rwa [zero] at hx)
    have hl : b.low ≠ 0 := ne hlow
    have hh : b.high ≠ 0 := ne hhigh
    have inv := inv_between_neg hhigh h'.1 h'.2
    rw [Rat.div_def]
    refine mul_corners h.1 h.2 inv.1 inv.2 ?_ ?_ ?_ ?_ <;> rw [← Rat.div_def]
    · exact Interval.Has.hullLeft _ (Interval.Has.hullRight _ (quotient_has count a.low hh))
    · exact Interval.Has.hullLeft _ (Interval.Has.hullLeft _ (quotient_has count a.low hl))
    · exact Interval.Has.hullRight _ (Interval.Has.hullRight _ (quotient_has count a.high hh))
    · exact Interval.Has.hullRight _ (Interval.Has.hullLeft _ (quotient_has count a.high hl))

theorem operation_add_has {f : Format} {a b : Interval} {q r : Rat}
    (ha : a.Has q) (hb : b.Has r) :
    ∃ o i, operation f "+" = some o ∧ o.bounds [a, b] = some i ∧ i.Has (q + r) :=
  ⟨_, a.add b, rfl, rfl, ha.add hb⟩

theorem operation_sub_has {f : Format} {a b : Interval} {q r : Rat}
    (ha : a.Has q) (hb : b.Has r) :
    ∃ o i, operation f "-" = some o ∧ o.bounds [a, b] = some i ∧ i.Has (q - r) :=
  ⟨_, a.sub b, rfl, rfl, ha.sub hb⟩

theorem operation_mul_has {f : Format} {a b : Interval} {q r : Rat}
    (ha : a.Has q) (hb : b.Has r) :
    ∃ o i, operation f "*" = some o ∧ o.bounds [a, b] = some i ∧ i.Has (q * r) :=
  ⟨_, a.mul b, rfl, rfl, ha.mul hb⟩

theorem operation_neg_has {f : Format} {a : Interval} {q : Rat} (ha : a.Has q) :
    ∃ o i, operation f "neg" = some o ∧ o.bounds [a] = some i ∧ i.Has (-q) :=
  ⟨_, a.neg, rfl, rfl, ha.neg⟩

theorem operation_abs_has {f : Format} {a : Interval} {q : Rat} (ha : a.Has q) :
    ∃ o i, operation f "abs" = some o ∧ o.bounds [a] = some i ∧ i.Has (if q < 0 then -q else q) :=
  ⟨_, a.abs, rfl, rfl, ha.abs⟩

theorem operation_div_has {f : Format} {a b : Interval} {q r : Rat}
    (ha : a.Has q) (hb : b.Has r) (hz : b.has 0 = false) :
    ∃ o i, operation f "/" = some o ∧ o.bounds [a, b] = some i ∧ i.Has (q / r) := by
  refine ⟨_, a.div (f.fractionBits + 40) b, rfl, ?_, Has.div_of_one_sign _ ha hb hz⟩
  simp [hz]

theorem operation_sqrt_has {f : Format} {a i : Interval} {r : Rat}
    (hb : (operation f "sqrt").bind (·.bounds [a]) = some i) (hr : 0 ≤ r) (ha : a.Has (r * r)) :
    i.Has r := by
  simp [operation] at hb
  exact Interval.sqrt_has hb hr ha

private theorem least_le_left (x y : Dyadic) : least x y ≤ x := by
  unfold least; split
  · exact Std.le_of_lt ‹_›
  · exact Dyadic.le_refl _

private theorem least_le_right (x y : Dyadic) : least x y ≤ y := by
  unfold least; split
  · exact Dyadic.le_refl _
  · exact Dyadic.not_lt.mp ‹_›

private theorem le_greatest_left (x y : Dyadic) : x ≤ greatest x y := by
  unfold greatest; split
  · exact Std.le_of_lt ‹_›
  · exact Dyadic.le_refl _

private theorem le_greatest_right (x y : Dyadic) : y ≤ greatest x y := by
  unfold greatest; split
  · exact Dyadic.le_refl _
  · exact Dyadic.not_lt.mp ‹_›

theorem min_has {a b : Interval} {q r : Rat} (ha : a.Has q) (hb : b.Has r) :
    (⟨least a.low b.low, least a.high b.high⟩ : Interval).Has (if q ≤ r then q else r) := by
  have hlowq : (least a.low b.low).toRat ≤ q :=
    Rat.le_trans (Dyadic.toRat_le_toRat_iff.mpr (least_le_left a.low b.low)) ha.1
  have hlowr : (least a.low b.low).toRat ≤ r :=
    Rat.le_trans (Dyadic.toRat_le_toRat_iff.mpr (least_le_right a.low b.low)) hb.1
  constructor
  · split
    · exact hlowq
    · exact hlowr
  · have hqhi : q ≤ a.high.toRat := ha.2
    have hrhi : r ≤ b.high.toRat := hb.2
    have hle_a : a.high.toRat ≤ (least a.high b.high).toRat ∨
        (least a.high b.high) = b.high := by
      cases Decidable.em (b.high < a.high) with
      | inl h => exact .inr (by simp [least, h])
      | inr h => exact .inl (by simp [least, h])
    have hle_b : b.high.toRat ≤ (least a.high b.high).toRat ∨
        (least a.high b.high) = a.high := by
      cases Decidable.em (b.high < a.high) with
      | inl h => exact .inl (by simp [least, h])
      | inr h => exact .inr (by simp [least, h])
    split
    · rename_i hqr
      cases hle_a with
      | inl h => exact Rat.le_trans hqhi h
      | inr h =>
        rw [h]
        exact Rat.le_trans hqr hrhi
    · rename_i hqr
      have hrq : r ≤ q := Rat.le_of_lt (Rat.not_le.mp hqr)
      cases hle_b with
      | inl h => exact Rat.le_trans hrhi h
      | inr h =>
        rw [h]
        exact Rat.le_trans hrq hqhi

theorem max_has {a b : Interval} {q r : Rat} (ha : a.Has q) (hb : b.Has r) :
    (⟨greatest a.low b.low, greatest a.high b.high⟩ : Interval).Has (if q ≤ r then r else q) := by
  have hhighq : q ≤ (greatest a.high b.high).toRat :=
    Rat.le_trans ha.2 (Dyadic.toRat_le_toRat_iff.mpr (le_greatest_left a.high b.high))
  have hhighr : r ≤ (greatest a.high b.high).toRat :=
    Rat.le_trans hb.2 (Dyadic.toRat_le_toRat_iff.mpr (le_greatest_right a.high b.high))
  constructor
  · have hlo_a : (greatest a.low b.low).toRat ≤ q ∨ (greatest a.low b.low) = b.low := by
      cases Decidable.em (a.low < b.low) with
      | inl h => exact .inr (by simp [greatest, h])
      | inr h => exact .inl (by simp [greatest, h]; exact ha.1)
    have hlo_b : (greatest a.low b.low).toRat ≤ r ∨ (greatest a.low b.low) = a.low := by
      cases Decidable.em (a.low < b.low) with
      | inl h => exact .inl (by simp [greatest, h]; exact hb.1)
      | inr h => exact .inr (by simp [greatest, h])
    split
    · rename_i hqr
      cases hlo_b with
      | inl h => exact h
      | inr h =>
        rw [h]
        exact Rat.le_trans ha.1 hqr
    · rename_i hqr
      have hrq : r ≤ q := Rat.le_of_lt (Rat.not_le.mp hqr)
      cases hlo_a with
      | inl h => exact h
      | inr h =>
        rw [h]
        exact Rat.le_trans hb.1 hrq
  · split
    · exact hhighr
    · exact hhighq

theorem operation_min_has {f : Format} {a b : Interval} {q r : Rat} (ha : a.Has q) (hb : b.Has r) :
    ∃ o i, operation f "min" = some o ∧ o.bounds [a, b] = some i ∧
      i.Has (if q ≤ r then q else r) :=
  ⟨_, ⟨least a.low b.low, least a.high b.high⟩, rfl, rfl, min_has ha hb⟩

theorem operation_max_has {f : Format} {a b : Interval} {q r : Rat} (ha : a.Has q) (hb : b.Has r) :
    ∃ o i, operation f "max" = some o ∧ o.bounds [a, b] = some i ∧
      i.Has (if q ≤ r then r else q) :=
  ⟨_, ⟨greatest a.low b.low, greatest a.high b.high⟩, rfl, rfl, max_has ha hb⟩

/-! ## Hulls -/

theorem hull_has_left {a b : Interval} {q : Rat} (h : a.Has q) : (a.hull b).Has q :=
  Interval.Has.hullLeft b h

theorem hull_has_right {a b : Interval} {q : Rat} (h : b.Has q) : (a.hull b).Has q :=
  Interval.Has.hullRight a h

theorem everyOrder_single {f : Format} {op : Interval → Interval → Interval} {i : Interval} {q : Rat}
    (h : i.Has q) : match everyOrder f op 1 [i] with
  | some r => r.Has q
  | none => True := by
  simp [everyOrder]
  exact flushed_has h

/-! ## spec 067 FR16 -/

/-- spec 067 FR2, FR16: the interval semantics contains every result its accuracy allows, and the exact
result where the text requires one.**

The conjuncts are the interval operations of `Shaders`: exact arithmetic, division of one sign,
`sqrt`, `min` and `max`; rounding to a type and flushing of subnormals; the accuracy constructors
`.exact`, `.rounded` and `.any`; error bounds that still cover the exact result; and hulls of
reassociated sums and products. -/
theorem intervals_contain_results :
    (∀ (a b : Interval) (q r : Rat), a.Has q → b.Has r →
        (a.add b).Has (q + r) ∧ (a.sub b).Has (q - r) ∧ (a.mul b).Has (q * r)) ∧
    (∀ (a : Interval) (q : Rat), a.Has q → a.neg.Has (-q) ∧ a.abs.Has (if q < 0 then -q else q)) ∧
    (∀ (count : Nat) (a b : Interval) (q r : Rat), a.Has q → b.Has r → b.has 0 = false →
        (a.div count b).Has (q / r)) ∧
    (∀ (p : Nat) (a b : Interval) (r : Rat), a.sqrt p = some b → 0 ≤ r → a.Has (r * r) → b.Has r) ∧
    (∀ (f : Format) (i r : Interval) (q : Rat), i.Has q → preserved f i = some r → r.Has q) ∧
    (∀ (f : Format) (i r : Interval) (q : Rat), i.Has q → roundedRange f i = some r → r.Has q) ∧
    (∀ (f : Format) (i : Interval) (q : Rat), i.Has q → (flushed f i).Has q) ∧
    (∀ (f : Format) (error : Dyadic) (i r : Interval) (q : Rat),
        i.Has q →
        ({ low := f.up (i.low - error), high := f.down (i.high + error) } : Interval).high <
          ({ low := f.up (i.low - error), high := f.down (i.high + error) } : Interval).low →
        withinError f error i = some r → r.Has q) ∧
    (∀ (f : Format) (error : Dyadic) (i r : Interval) (q : Rat),
        ({ low := f.up (i.low - error), high := f.down (i.high + error) } : Interval).Has q →
        ¬ ({ low := f.up (i.low - error), high := f.down (i.high + error) } : Interval).high <
          ({ low := f.up (i.low - error), high := f.down (i.high + error) } : Interval).low →
        withinError f error i = some r → r.Has q) ∧
    (∀ (f : Format) (arguments : String → Option Interval) (exact : Option Interval)
        (inherited : String → Allowed) (q : Rat) (i r : Interval),
        exact = some i → i.Has q → roundedRange f i = some r →
        (Accuracy.exact.allows f arguments exact inherited).range = some r ∧
        (Accuracy.rounded.allows f arguments exact inherited).range = some r ∧ r.Has q) ∧
    (∀ (f : Format) (arguments : String → Option Interval) (exact : Option Interval)
        (inherited : String → Allowed) (q : Rat),
        containsResult (Accuracy.any.allows f arguments exact inherited).range q) ∧
    (∀ (f : Format) (a b : Interval) (q r : Rat), a.Has q → b.Has r →
        ∃ o i, operation f "+" = some o ∧ o.bounds [a, b] = some i ∧ i.Has (q + r)) ∧
    (∀ (f : Format) (a b : Interval) (q r : Rat), a.Has q → b.Has r →
        ∃ o i, operation f "-" = some o ∧ o.bounds [a, b] = some i ∧ i.Has (q - r)) ∧
    (∀ (f : Format) (a b : Interval) (q r : Rat), a.Has q → b.Has r →
        ∃ o i, operation f "*" = some o ∧ o.bounds [a, b] = some i ∧ i.Has (q * r)) ∧
    (∀ (f : Format) (a b : Interval) (q r : Rat), a.Has q → b.Has r → b.has 0 = false →
        ∃ o i, operation f "/" = some o ∧ o.bounds [a, b] = some i ∧ i.Has (q / r)) ∧
    (∀ (f : Format) (a : Interval) (q : Rat), a.Has q →
        ∃ o i, operation f "neg" = some o ∧ o.bounds [a] = some i ∧ i.Has (-q)) ∧
    (∀ (f : Format) (a : Interval) (q : Rat), a.Has q →
        ∃ o i, operation f "abs" = some o ∧ o.bounds [a] = some i ∧
          i.Has (if q < 0 then -q else q)) ∧
    (∀ (f : Format) (a i : Interval) (r : Rat),
        (operation f "sqrt").bind (·.bounds [a]) = some i → 0 ≤ r → a.Has (r * r) → i.Has r) ∧
    (∀ (f : Format) (a b : Interval) (q r : Rat), a.Has q → b.Has r →
        ∃ o i, operation f "min" = some o ∧ o.bounds [a, b] = some i ∧
          i.Has (if q ≤ r then q else r)) ∧
    (∀ (f : Format) (a b : Interval) (q r : Rat), a.Has q → b.Has r →
        ∃ o i, operation f "max" = some o ∧ o.bounds [a, b] = some i ∧
          i.Has (if q ≤ r then r else q)) ∧
    (∀ (a b : Interval) (q : Rat), a.Has q → (a.hull b).Has q) ∧
    (∀ (a b : Interval) (q : Rat), b.Has q → (a.hull b).Has q) ∧
    (∀ (f : Format) (op : Interval → Interval → Interval) (i : Interval) (q : Rat), i.Has q →
        match everyOrder f op 1 [i] with | some r => r.Has q | none => True) :=
  ⟨fun _ _ _ _ ha hb => ⟨ha.add hb, ha.sub hb, ha.mul hb⟩,
    fun _ _ ha => ⟨ha.neg, ha.abs⟩,
    fun _ _ _ _ _ ha hb hz => Has.div_of_one_sign _ ha hb hz,
    fun _ _ _ _ hb hr ha => Interval.sqrt_has hb hr ha,
    fun _ _ _ _ h hp => preserved_has h hp,
    fun _ _ _ _ h hp => roundedRange_has h hp,
    fun _ _ _ h => flushed_has h,
    fun _ _ _ _ _ h hfb hw => withinError_rounded_has h hw hfb,
    fun _ _ _ _ _ hcov hok hw => withinError_has_of_cover hw hcov hok,
    fun _ _ _ _ _ _ _ he hi hr =>
      let e := Accuracy.exact_has (arguments := _) (inherited := _) he hi hr
      let r' := Accuracy.rounded_has (arguments := _) (inherited := _) he hi hr
      ⟨e.1, r'.1, e.2⟩,
    fun _ _ _ _ _ => Accuracy.any_contains,
    fun _ _ _ _ _ ha hb => operation_add_has ha hb,
    fun _ _ _ _ _ ha hb => operation_sub_has ha hb,
    fun _ _ _ _ _ ha hb => operation_mul_has ha hb,
    fun _ _ _ _ _ ha hb hz => operation_div_has ha hb hz,
    fun _ _ _ ha => operation_neg_has ha,
    fun _ _ _ ha => operation_abs_has ha,
    fun _ _ _ _ hb hr ha => operation_sqrt_has hb hr ha,
    fun _ _ _ _ _ ha hb => operation_min_has ha hb,
    fun _ _ _ _ _ ha hb => operation_max_has ha hb,
    fun _ _ _ h => hull_has_left h,
    fun _ _ _ h => hull_has_right h,
    fun f op i q h => everyOrder_single (f := f) (op := op) (i := i) (q := q) h⟩

end Shaders
