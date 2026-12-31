import Shaders.Wgsl.IntervalProof

/-!
# The other exact functions are inside their intervals

`Shaders.intervals_contain_results` has the arithmetic, `sqrt`, `min` and `max`. Here are the other functions of `operation` that WGSL §17.5 defines
exactly: `%`, `ceil`, `floor`, `trunc`, `round`, `sign`, `saturate`, `step`, `clamp` and `inverseSqrt`. For all numbers in the intervals of the
arguments, the result that WGSL defines is in what `bounds` gives.
-/

namespace Shaders

open Raster.Real Wgsl

/-! ## What WGSL defines, for rational numbers -/

/-- `trunc`: the nearest whole number that is no further from 0 than `q`. -/
def wholePart (q : Rat) : Int := if q < 0 then q.ceil else q.floor

/-- `round`: the nearest whole number, and the even one of two that are as near. `nearestEven_says` proves that it is. -/
def nearestEven (q : Rat) : Int :=
  if q - q.floor < 1 / 2 then q.floor else if 1 / 2 < q - q.floor then q.floor + 1 else if q.floor % 2 = 0 then q.floor else q.floor + 1

/-- `sign`: 1 above 0, 0 for 0 and -1 below 0. -/
def signOf (q : Rat) : Rat := if 0 < q then 1 else if q < 0 then -1 else 0

/-- `clamp`: `min(max(e, low), high)`. For floating point numbers WGSL also allows the median of the three, which is another number only where
`high < low`; `Accuracy.median` adds that one. -/
def clampOf (q low high : Rat) : Rat := min (max q low) high

/-- `%`: `e1 - e2 * trunc(e1 ÷ e2)`. -/
def remainder (q r : Rat) : Rat := q - r * wholePart (q / r)

private theorem cast_add_one (n : Int) : ((n + 1 : Int) : Rat) = n + 1 := by rw [Rat.intCast_add]; rfl

/-- The nearest whole number has no other one nearer to `q`, and where another one is as near, it is even. -/
theorem nearestEven_says (q : Rat) (n : Int) :
    (q - nearestEven q).abs ≤ (q - n).abs ∧ ((q - n).abs = (q - nearestEven q).abs → n ≠ nearestEven q → nearestEven q % 2 = 0) := by
  have low := Rat.floor_le q
  have high := Rat.lt_floor_add_one q
  rw [cast_add_one] at high
  have side : (n : Rat) ≤ q.floor ∨ (q.floor : Rat) + 1 ≤ n := by
    rcases Int.lt_or_le q.floor n with h | h
    · exact .inr (by rw [← cast_add_one]; exact Rat.intCast_le_intCast.mpr h)
    · exact .inl (Rat.intCast_le_intCast.mpr h)
  have same : (n : Rat) = q.floor → n = q.floor := Rat.intCast_inj.mp
  have same' : (n : Rat) = q.floor + 1 → n = q.floor + 1 := fun h => Rat.intCast_inj.mp (by rw [cast_add_one]; exact h)
  unfold nearestEven Rat.abs
  split
  · constructor <;> grind
  · split
    · rw [cast_add_one]; constructor <;> grind
    · split
      · constructor <;> grind
      · rw [cast_add_one]; constructor <;> grind

/-- The remainder is nearer to 0 than the second number, and never on the other side of 0 than the first one. -/
theorem remainder_says (q : Rat) {r : Rat} (hr : r ≠ 0) :
    (remainder q r).abs < r.abs ∧ (0 ≤ q → 0 ≤ remainder q r) ∧ (q ≤ 0 → remainder q r ≤ 0) := by
  have back : q = r * (q / r) := by rw [Rat.mul_comm, Rat.div_mul_cancel hr]
  generalize q / r = t at back
  have eq : remainder q r = r * (t - wholePart t) := by
    have : q / r = t := by rw [back, Rat.mul_comm, Rat.mul_div_cancel hr]
    rw [remainder, this]; grind
  rw [eq]
  have part : (t = 0 ∧ t - wholePart t = 0) ∨ (0 < t ∧ 0 ≤ t - wholePart t ∧ t - wholePart t < 1) ∨
      (t < 0 ∧ t - wholePart t ≤ 0 ∧ -1 < t - wholePart t) := by
    by_cases zero : t = 0
    · subst zero; exact .inl (by decide +kernel)
    unfold wholePart
    split
    · have := Rat.le_ceil (x := t)
      have := Rat.ceil_lt (x := t)
      exact .inr (.inr (by grind))
    · have := Rat.floor_le t
      have := Rat.lt_floor_add_one t
      rw [cast_add_one] at this
      exact .inr (.inl (by grind))
  generalize t - (wholePart t : Rat) = d at part
  subst back
  rcases part with ⟨rfl, rfl⟩ | part
  · simpa [Rat.lt_iff_le_and_ne, Rat.abs_nonneg] using fun h => hr (by unfold Rat.abs at h; grind)
  unfold Rat.abs
  -- Each fact about `t` and `d` times the size of `r`.
  rcases (show r < 0 ∨ 0 < r by grind) with neg | pos
  · have pos : 0 < -r := by grind
    rcases part with ⟨a, b, c⟩ | ⟨a, b, c⟩
    · have a := Rat.mul_lt_mul_of_pos_left a pos
      have b := Rat.mul_le_mul_of_nonneg_left b (Rat.le_of_lt pos)
      have c := Rat.mul_lt_mul_of_pos_left c pos
      grind
    · have a := Rat.mul_lt_mul_of_pos_left a pos
      have b := Rat.mul_le_mul_of_nonneg_left b (Rat.le_of_lt pos)
      have c := Rat.mul_lt_mul_of_pos_left c pos
      simp only [Rat.neg_mul, Rat.mul_neg, Rat.mul_one, Rat.mul_zero] at a b c
      grind
  · rcases part with ⟨a, b, c⟩ | ⟨a, b, c⟩
    · have a := Rat.mul_lt_mul_of_pos_left a pos
      have b := Rat.mul_le_mul_of_nonneg_left b (Rat.le_of_lt pos)
      have c := Rat.mul_lt_mul_of_pos_left c pos
      grind
    · have a := Rat.mul_lt_mul_of_pos_left a pos
      have b := Rat.mul_le_mul_of_nonneg_left b (Rat.le_of_lt pos)
      have c := Rat.mul_lt_mul_of_pos_left c pos
      simp only [Rat.mul_neg, Rat.mul_one, Rat.mul_zero] at a b c
      grind

/-! ## Functions that never fall -/

/-- A function that never falls takes an interval into the interval of its values at both ends. -/
theorem Interval.rising_has {g : Dyadic → Dyadic} {h : Rat → Rat} {a : Interval} {q : Rat} (same : ∀ x, (g x).toRat = h x.toRat)
    (rises : ∀ {x y : Rat}, x ≤ y → h x ≤ h y) (ha : a.Has q) : (a.rising g).Has (h q) :=
  ⟨by rw [Interval.rising, same]; exact rises ha.1, by rw [Interval.rising, same]; exact rises ha.2⟩

/-- The same for a function whose values are whole numbers. -/
theorem Interval.rising_whole_has {g : Dyadic → Int} {h : Rat → Int} {a : Interval} {q : Rat} (same : ∀ x, g x = h x.toRat)
    (rises : ∀ {x y : Rat}, x ≤ y → h x ≤ h y) (ha : a.Has q) : (a.rising fun x => (g x : Dyadic)).Has (h q) :=
  Interval.rising_has (h := fun q => (h q : Rat)) (fun x => by rw [Dyadic.toRat_intCast, same]) (fun le => Rat.intCast_le_intCast.mpr (rises le)) ha

theorem ceil_rises {x y : Rat} (h : x ≤ y) : x.ceil ≤ y.ceil := Rat.ceil_le_iff.mpr (Rat.le_trans h Rat.le_ceil)

theorem wholePart_rises {x y : Rat} (h : x ≤ y) : wholePart x ≤ wholePart y := by
  unfold wholePart
  split <;> split
  · exact ceil_rises h
  · rename_i hx hy
    exact Int.le_trans (Rat.ceil_le_iff.mpr (Rat.le_of_lt hx)) (Rat.le_floor_iff.mpr (Rat.not_lt.mp hy))
  · grind
  · exact Rat.floor_monotone h

theorem nearestEven_rises {x y : Rat} (h : x ≤ y) : nearestEven x ≤ nearestEven y := by
  have floors := Rat.floor_monotone h
  rcases Int.lt_or_eq_of_le floors with lt | eq
  · unfold nearestEven
    repeat' split
    all_goals omega
  · unfold nearestEven
    rw [eq]
    repeat' split
    all_goals grind

theorem signOf_rises {x y : Rat} (h : x ≤ y) : signOf x ≤ signOf y := by
  unfold signOf
  repeat' split
  all_goals grind

theorem clampOf_rises {x y low low' high high' : Rat} (h : x ≤ y) (hl : low ≤ low') (hh : high ≤ high') :
    clampOf x low high ≤ clampOf y low' high' := by
  unfold clampOf
  grind

/-! ## The functions of dyadic numbers are those of rational ones -/

private theorem lt_floor_add (x : Dyadic) : x.toRat < (floor x : Rat) + 1 := by
  match x with
  | .zero => decide +kernel
  | .ofOdd n k hn =>
    rw [Dyadic.toRat_ofOdd_eq_mul_two_pow]
    match k with
    | .ofNat k =>
      have hk : (0 : Rat) < 2 ^ k := Rat.pow_pos (by decide)
      have h := Rat.intCast_lt_intCast.mpr (Int.lt_ediv_add_one_mul_self n (Int.pow_pos (n := 2) (m := k) (by decide)))
      rw [Rat.intCast_mul, cast_add_one, Rat.intCast_pow, show ((2 : Int) : Rat) = 2 from rfl] at h
      refine Rat.lt_of_mul_lt_mul_right (c := 2 ^ k) ?_ (Rat.le_of_lt hk)
      rw [Rat.mul_assoc, show -(Int.ofNat k) = -(k : Int) from rfl, Rat.zpow_neg, Rat.zpow_natCast, Rat.inv_mul_cancel _ (Rat.ne_of_gt hk), Rat.mul_one,
        show floor (.ofOdd n (Int.ofNat k) hn) = n >>> k from rfl, Int.shiftRight_eq_div_pow, Int.natCast_pow]
      exact h
    | .negSucc k =>
      rw [show -(Int.negSucc k) = ((k + 1 : Nat) : Int) from rfl, Rat.zpow_natCast, floor, Rat.intCast_mul, Rat.intCast_pow, show ((2 : Int) : Rat) = 2 from rfl]
      grind

theorem floor_eq (x : Dyadic) : floor x = x.toRat.floor := by
  have low := Rat.le_floor_iff.mpr (Fixed.floor_le x)
  have high := Rat.floor_lt_iff.mpr (by rw [cast_add_one]; exact lt_floor_add x)
  omega

theorem ceil_eq (x : Dyadic) : ceil x = x.toRat.ceil := by rw [ceil, floor_eq, Dyadic.toRat_neg, Rat.ceil_eq_neg_floor_neg]

private theorem toRat_zero : (0 : Dyadic).toRat = 0 := rfl
private theorem toRat_one : (1 : Dyadic).toRat = 1 := rfl
private theorem toRat_half : (twoTo (-1)).toRat = 1 / 2 := by decide +kernel

theorem truncate_eq (x : Dyadic) : truncate x = wholePart x.toRat := by
  simp only [truncate, wholePart, ceil_eq, floor_eq, ← Dyadic.toRat_lt_toRat_iff, toRat_zero]

theorem roundEven_eq (x : Dyadic) : roundEven x = nearestEven x.toRat := by
  simp only [roundEven, nearestEven, floor_eq, ← Dyadic.toRat_lt_toRat_iff, Dyadic.toRat_sub, Dyadic.toRat_intCast, toRat_half]

private theorem toRat_greatest (x y : Dyadic) : (greatest x y).toRat = max x.toRat y.toRat := by
  simp only [greatest, ← Dyadic.toRat_lt_toRat_iff]
  split <;> grind

private theorem toRat_least (x y : Dyadic) : (least x y).toRat = min x.toRat y.toRat := by
  simp only [least, ← Dyadic.toRat_lt_toRat_iff]
  split <;> grind

private theorem toRat_clamp (x low high : Dyadic) : (least (greatest x low) high).toRat = clampOf x.toRat low.toRat high.toRat := by
  rw [toRat_least, toRat_greatest, clampOf]

/-! ## The functions that give whole numbers, `sign`, `saturate`, `clamp` and `step` -/

theorem operation_ceil_has {f : Format} {a : Interval} {q : Rat} (ha : a.Has q) :
    ∃ o i, operation f "ceil" = some o ∧ o.bounds [a] = some i ∧ i.Has q.ceil :=
  ⟨_, _, rfl, rfl, Interval.rising_whole_has ceil_eq ceil_rises ha⟩

theorem operation_floor_has {f : Format} {a : Interval} {q : Rat} (ha : a.Has q) :
    ∃ o i, operation f "floor" = some o ∧ o.bounds [a] = some i ∧ i.Has q.floor :=
  ⟨_, _, rfl, rfl, Interval.rising_whole_has floor_eq Rat.floor_monotone ha⟩

theorem operation_trunc_has {f : Format} {a : Interval} {q : Rat} (ha : a.Has q) :
    ∃ o i, operation f "trunc" = some o ∧ o.bounds [a] = some i ∧ i.Has (wholePart q) :=
  ⟨_, _, rfl, rfl, Interval.rising_whole_has truncate_eq wholePart_rises ha⟩

theorem operation_round_has {f : Format} {a : Interval} {q : Rat} (ha : a.Has q) :
    ∃ o i, operation f "round" = some o ∧ o.bounds [a] = some i ∧ i.Has (nearestEven q) :=
  ⟨_, _, rfl, rfl, Interval.rising_whole_has roundEven_eq nearestEven_rises ha⟩

theorem operation_sign_has {f : Format} {a : Interval} {q : Rat} (ha : a.Has q) :
    ∃ o i, operation f "sign" = some o ∧ o.bounds [a] = some i ∧ i.Has (signOf q) := by
  refine ⟨_, _, rfl, rfl, Interval.rising_has (fun x => ?_) signOf_rises ha⟩
  simp only [signOf, ← Dyadic.toRat_lt_toRat_iff, toRat_zero]
  repeat' split
  all_goals rfl

theorem operation_saturate_has {f : Format} {a : Interval} {q : Rat} (ha : a.Has q) :
    ∃ o i, operation f "saturate" = some o ∧ o.bounds [a] = some i ∧ i.Has (clampOf q 0 1) :=
  ⟨_, _, rfl, rfl, Interval.rising_has (h := (clampOf · 0 1)) (fun x => toRat_clamp x 0 1) (clampOf_rises · Rat.le_refl Rat.le_refl) ha⟩

theorem operation_clamp_has {f : Format} {a b c : Interval} {q low high : Rat} (ha : a.Has q) (hb : b.Has low) (hc : c.Has high) :
    ∃ o i, operation f "clamp" = some o ∧ o.bounds [a, b, c] = some i ∧ i.Has (clampOf q low high) :=
  ⟨_, _, rfl, rfl, by rw [toRat_clamp]; exact clampOf_rises ha.1 hb.1 hc.1, by rw [toRat_clamp]; exact clampOf_rises ha.2 hb.2 hc.2⟩

theorem operation_step_has {f : Format} {a b : Interval} {edge q : Rat} (ha : a.Has edge) (hb : b.Has q) :
    ∃ o i, operation f "step" = some o ∧ o.bounds [a, b] = some i ∧ i.Has (if edge ≤ q then 1 else 0) := by
  refine ⟨_, _, rfl, rfl, ?_⟩
  obtain ⟨a1, a2⟩ := ha
  obtain ⟨b1, b2⟩ := hb
  simp only [← Dyadic.toRat_lt_toRat_iff, ← Dyadic.toRat_le_toRat_iff]
  split
  · rw [ite_eq_left (by grind)]
    exact Interval.has_point 1
  · split
    · rw [ite_eq_right (by grind)]
      exact Interval.has_point 0
    · simp only [Interval.Has, toRat_zero, toRat_one]
      split <;> grind

/-! ## The remainder -/

/-- The quotient of the numerator and the denominator, towards zero. -/
private theorem tdiv_eq (q : Rat) : q.num.tdiv q.den = wholePart q := by
  unfold wholePart
  split
  · rename_i h
    have h := Int.not_le.mp (mt Rat.num_nonneg.mp (Rat.not_le.mpr h))
    rw [Rat.ceil_eq_neg_floor_neg, Rat.floor_def, Rat.neg_num, Rat.neg_den, ← Int.tdiv_eq_ediv_of_nonneg (by omega), Int.neg_tdiv, Int.neg_neg]
  · rename_i h
    rw [Rat.floor_def, Int.tdiv_eq_ediv_of_nonneg (Rat.num_nonneg.mpr (Rat.not_lt.mp h))]

/-- Of two numbers the remainder has bounds, unless the second one is 0. -/
theorem operation_rem_has {f : Format} {x y : Dyadic} (hy : y ≠ 0) :
    ∃ o i, operation f "%" = some o ∧ o.bounds [.point x, .point y] = some i ∧ i.Has (remainder x.toRat y.toRat) := by
  refine ⟨_, .point (x - y * (((x.toRat / y.toRat).num.tdiv (x.toRat / y.toRat).den : Int) : Dyadic)), rfl, ite_eq_left ⟨rfl, rfl, hy⟩, ?_⟩
  rw [tdiv_eq, remainder, ← Dyadic.toRat_intCast, ← Dyadic.toRat_mul, ← Dyadic.toRat_sub]
  exact Interval.has_point _

/-- Wherever the remainder has bounds, it is in them. -/
theorem operation_rem_bounds_has {f : Format} {a b i : Interval} {q r : Rat} (h : (operation f "%").bind (·.bounds [a, b]) = some i)
    (ha : a.Has q) (hb : b.Has r) : i.Has (remainder q r) := by
  obtain ⟨x, x'⟩ := a
  obtain ⟨y, y'⟩ := b
  by_cases points : x = x' ∧ y = y' ∧ y ≠ 0
  · obtain ⟨rfl, rfl, hy⟩ := points
    obtain ⟨o, j, ho, hj, has⟩ := operation_rem_has (f := f) (x := x) hy
    rw [ho] at h
    cases Option.some.inj (hj.symm.trans h)
    rwa [show q = x.toRat from Std.le_antisymm ha.2 ha.1, show r = y.toRat from Std.le_antisymm hb.2 hb.1]
  · cases (ite_eq_right points).symm.trans h

/-! ## The reciprocal of the square root -/

/-- The power of two that the exponent says is not greater than the number. -/
private theorem exponent_le {x : Dyadic} {e : Int} (hx : 0 < x.toRat) (he : exponent x = some e) : 2 ^ e ≤ x.toRat := by
  match x with
  | .zero => cases he
  | .ofOdd n k hn =>
    simp only [exponent, Option.some.injEq] at he
    rw [Dyadic.toRat_ofOdd_eq_mul_two_pow] at hx ⊢
    have hk : (0 : Rat) < 2 ^ (-k) := Rat.zpow_pos (by decide)
    have pos : 0 < n := by
      refine Rat.intCast_lt_intCast.mp (Rat.lt_of_mul_lt_mul_right (c := 2 ^ (-k)) ?_ (Rat.le_of_lt hk))
      rw [show ((0 : Int) : Rat) = 0 from rfl, Rat.zero_mul]
      exact hx
    obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le (Int.le_of_lt pos)
    rw [Int.natAbs_natCast] at he
    have low : ((2 ^ m.log2 : Nat) : Rat) ≤ m := Rat.natCast_le_natCast.mpr (Nat.log2_self_le (by omega))
    rw [Rat.natCast_pow, show ((2 : Nat) : Rat) = 2 from rfl] at low
    rw [← he, Int.sub_eq_add_neg, Rat.zpow_add (by decide), Rat.zpow_natCast, Rat.intCast_natCast]
    exact Rat.mul_le_mul_of_nonneg_right low (Rat.le_of_lt hk)

/-- The lower bound of the root of a positive number is not 0, so that one can divide by it. -/
theorem sqrt_low_pos {p : Nat} {x : Dyadic} {i : Interval} (h : Raster.Real.sqrt p x = some i) (hx : 0 < x.toRat) : 0 < i.low.toRat := by
  unfold Raster.Real.sqrt at h
  split at h
  · cases h
  split at h
  · rename_i he
    match x with
    | .zero => exact absurd hx (by decide +kernel)
    | .ofOdd .. => cases he
  rename_i e he
  simp only at h
  generalize hk : e / 2 = k at h
  have hp : (1 : Rat) ≤ 2 ^ p := by
    have := Rat.natCast_le_natCast.mpr (Nat.pow_pos (n := p) (show 0 < 2 by decide))
    rwa [Rat.natCast_pow] at this
  have one : 1 ≤ (x * twoTo (-2 * k)).toRat := by
    have hk' : (0 : Rat) < 2 ^ (-2 * k) := Rat.zpow_pos (by decide)
    have le := Rat.mul_le_mul_of_nonneg_right (exponent_le hx he) (Rat.le_of_lt hk')
    rw [← Rat.zpow_add (by decide)] at le
    rw [Dyadic.toRat_mul, twoTo, scaled, Dyadic.toRat_ofIntWithPrec_eq_mul_two_pow, Int.neg_neg, show ((1 : Int) : Rat) = 1 from rfl, Rat.one_mul]
    refine Rat.le_trans ?_ le
    rcases (show e + -2 * k = 0 ∨ e + -2 * k = 1 by omega) with e0 | e1
    · rw [e0]; exact Rat.le_refl
    · rw [e1]; decide +kernel
  have low : 1 ≤ floor (x * twoTo (-2 * k) * twoTo p) := by
    rw [floor_eq, Rat.le_floor_iff, Fixed.toRat_mul_twoTo]
    have := Rat.mul_le_mul_of_nonneg_left hp (Rat.le_trans (by decide) one)
    rw [Rat.mul_one] at this
    exact Rat.le_trans one this
  have root : 0 < ((floor (x * twoTo (-2 * k) * twoTo p)).toNat * 2 ^ p).sqrt := by
    refine Nat.pos_of_ne_zero fun zero => ?_
    have above := Nat.lt_succ_sqrt ((floor (x * twoTo (-2 * k) * twoTo p)).toNat * 2 ^ p)
    have : 0 < (floor (x * twoTo (-2 * k) * twoTo p)).toNat * 2 ^ p := Nat.mul_pos (by omega) (Nat.pow_pos (by decide))
    rw [zero] at above
    omega
  have : 0 < (scaled ((floor (x * twoTo (-2 * k) * twoTo p)).toNat * 2 ^ p).sqrt (k - p)).toRat := by
    rw [scaled, Dyadic.toRat_ofIntWithPrec_eq_mul_two_pow]
    exact Rat.mul_pos (Rat.intCast_pos.mpr (Int.natCast_pos.mpr root)) (Rat.zpow_pos (by decide))
  split at h <;> cases h <;> exact this

private theorem le_of_square_le {x y : Rat} (hy : 0 ≤ y) (h : x * x ≤ y * y) : x ≤ y := by
  refine Rat.not_lt.mp fun k => ?_
  have h1 := Rat.mul_lt_mul_of_pos_left k (show 0 < x by grind)
  have h2 := Rat.mul_le_mul_of_nonneg_right (Rat.le_of_lt k) hy
  grind

private theorem square_nonneg (x : Rat) : 0 ≤ x * x := by
  rcases Std.le_total (a := 0) (b := x) with h | h
  · exact Rat.mul_nonneg h h
  · have := Rat.mul_nonneg (show 0 ≤ -x by grind) (show 0 ≤ -x by grind)
    grind

private theorem sqrt_isSome (p : Nat) {x : Dyadic} (hx : 0 < x) : ∃ i, Raster.Real.sqrt p x = some i := by
  unfold Raster.Real.sqrt
  rw [ite_eq_right (Dyadic.not_lt.mpr (Std.le_of_lt hx))]
  split <;> exact ⟨_, rfl⟩

/-- Bounds of `1 / √q` for an interval of positive numbers. Few such numbers are rational, so this says of every rational one on which side of the bounds it is:
what is not greater than `1 / √q` (its square times `q` is at most 1) is not above the upper bound, and what is not less is not below the lower one. -/
theorem operation_inverseSqrt_has {f : Format} {a : Interval} {q : Rat} (hl : 0 < a.low) (ha : a.Has q) :
    ∃ o i, operation f "inverseSqrt" = some o ∧ o.bounds [a] = some i ∧
      (∀ t : Rat, 0 ≤ t → t * t * q ≤ 1 → t ≤ i.high.toRat) ∧ (∀ t : Rat, 0 ≤ t → 1 ≤ t * t * q → i.low.toRat ≤ t) := by
  have pos : 0 < a.low.toRat := Dyadic.toRat_lt_toRat_iff.mpr hl
  have posHigh : 0 < a.high.toRat := Std.lt_of_lt_of_le pos (Rat.le_trans ha.1 ha.2)
  obtain ⟨u, hu⟩ := sqrt_isSome (digits f) hl
  obtain ⟨v, hv⟩ := sqrt_isSome (digits f) (Dyadic.toRat_lt_toRat_iff.mp posHigh)
  refine ⟨_, ⟨((Interval.point 1).div (f.fractionBits + 40) v).low, ((Interval.point 1).div (f.fractionBits + 40) u).high⟩, rfl, ?_, ?_⟩
  · simp only [ite_eq_right (Dyadic.not_le.mpr hl), Interval.fallingBounds, hu, hv]
    rfl
  have ends {x : Dyadic} {w : Interval} (hw : Raster.Real.sqrt (digits f) x = some w) (hx : 0 < x.toRat) :
      0 < w.low.toRat ∧ w.low.toRat ≤ w.high.toRat ∧ w.low.toRat * w.low.toRat ≤ x.toRat ∧ x.toRat ≤ w.high.toRat * w.high.toRat :=
    have ⟨_, h2, h3, h4⟩ := sqrt_says hw
    ⟨sqrt_low_pos hw hx, le_of_square_le h2 (Rat.le_trans h3 h4), h3, h4⟩
  obtain ⟨u0, u1, u2, _⟩ := ends hu pos
  obtain ⟨v0, v1, _, v3⟩ := ends hv posHigh
  have one := Interval.has_point 1
  rw [toRat_one] at one
  have upper := (one.div (f.fractionBits + 40) (show u.Has u.low.toRat from ⟨Rat.le_refl, u1⟩) (Dyadic.toRat_lt_toRat_iff.mp u0)).2
  have lower := (one.div (f.fractionBits + 40) (show v.Has v.high.toRat from ⟨v1, Rat.le_refl⟩) (Dyadic.toRat_lt_toRat_iff.mp v0)).1
  have v0' : 0 < v.high.toRat := Std.lt_of_lt_of_le v0 v1
  constructor
  · intro t _ h
    refine Rat.le_trans ?_ upper
    refine Rat.not_lt.mp fun k => Rat.not_le.mpr ((Rat.div_lt_iff u0).mp k) (le_of_square_le (by decide) ?_)
    have := Rat.mul_le_mul_of_nonneg_left (Rat.le_trans u2 ha.1) (square_nonneg t)
    grind
  · intro t ht h
    refine Rat.le_trans lower ?_
    refine Rat.not_lt.mp fun k => Rat.not_le.mpr ((Rat.lt_div_iff v0').mp k) (le_of_square_le (Rat.mul_nonneg ht (Rat.le_of_lt v0')) ?_)
    have := Rat.mul_le_mul_of_nonneg_left (Rat.le_trans ha.2 v3) (square_nonneg t)
    grind

/-- Where `1 / √q` is rational, it is in the bounds. -/
theorem operation_inverseSqrt_rational_has {f : Format} {a : Interval} {q r : Rat} (hl : 0 < a.low) (ha : a.Has q) (hr : 0 ≤ r) (root : r * r * q = 1) :
    ∃ o i, operation f "inverseSqrt" = some o ∧ o.bounds [a] = some i ∧ i.Has r :=
  have ⟨o, i, ho, hi, above, below⟩ := operation_inverseSqrt_has (f := f) hl ha
  ⟨o, i, ho, hi, below r hr (by rw [root]; exact Rat.le_refl), above r hr (by rw [root]; exact Rat.le_refl)⟩

/-! ## spec 067 FR16 -/

/-- spec 067 FR2, FR16: for all numbers in the intervals of its arguments, the exact result that WGSL §17.5 defines for a function is in the interval that
`operation` gives.

These are the functions that `intervals_contain_results` leaves: `ceil`, `floor`, `trunc`, `round`, `sign`, `saturate`, `clamp`, `step`, `%` and `inverseSqrt`. The
remainder has bounds only of two single numbers of which the second is not 0, and `inverseSqrt` only of positive numbers. -/
theorem every_operation_contains_its_result (f : Format) :
    (∀ (a : Interval) (q : Rat), a.Has q →
        (∃ o i, operation f "ceil" = some o ∧ o.bounds [a] = some i ∧ i.Has q.ceil) ∧
        (∃ o i, operation f "floor" = some o ∧ o.bounds [a] = some i ∧ i.Has q.floor) ∧
        (∃ o i, operation f "trunc" = some o ∧ o.bounds [a] = some i ∧ i.Has (wholePart q)) ∧
        (∃ o i, operation f "round" = some o ∧ o.bounds [a] = some i ∧ i.Has (nearestEven q)) ∧
        (∃ o i, operation f "sign" = some o ∧ o.bounds [a] = some i ∧ i.Has (signOf q)) ∧
        (∃ o i, operation f "saturate" = some o ∧ o.bounds [a] = some i ∧ i.Has (clampOf q 0 1))) ∧
    (∀ (a b c : Interval) (q low high : Rat), a.Has q → b.Has low → c.Has high →
        ∃ o i, operation f "clamp" = some o ∧ o.bounds [a, b, c] = some i ∧ i.Has (clampOf q low high)) ∧
    (∀ (a b : Interval) (edge q : Rat), a.Has edge → b.Has q →
        ∃ o i, operation f "step" = some o ∧ o.bounds [a, b] = some i ∧ i.Has (if edge ≤ q then 1 else 0)) ∧
    (∀ (x y : Dyadic), y ≠ 0 →
        ∃ o i, operation f "%" = some o ∧ o.bounds [.point x, .point y] = some i ∧ i.Has (remainder x.toRat y.toRat)) ∧
    (∀ (a b i : Interval) (q r : Rat), (operation f "%").bind (·.bounds [a, b]) = some i → a.Has q → b.Has r → i.Has (remainder q r)) ∧
    (∀ (a : Interval) (q : Rat), 0 < a.low → a.Has q →
        ∃ o i, operation f "inverseSqrt" = some o ∧ o.bounds [a] = some i ∧
          (∀ t : Rat, 0 ≤ t → t * t * q ≤ 1 → t ≤ i.high.toRat) ∧ (∀ t : Rat, 0 ≤ t → 1 ≤ t * t * q → i.low.toRat ≤ t)) ∧
    (∀ (a : Interval) (q r : Rat), 0 < a.low → a.Has q → 0 ≤ r → r * r * q = 1 →
        ∃ o i, operation f "inverseSqrt" = some o ∧ o.bounds [a] = some i ∧ i.Has r) :=
  ⟨fun _ _ ha => ⟨operation_ceil_has ha, operation_floor_has ha, operation_trunc_has ha, operation_round_has ha, operation_sign_has ha, operation_saturate_has ha⟩,
    fun _ _ _ _ _ _ ha hb hc => operation_clamp_has ha hb hc,
    fun _ _ _ _ ha hb => operation_step_has ha hb,
    fun _ _ hy => operation_rem_has hy,
    fun _ _ _ _ _ h ha hb => operation_rem_bounds_has h ha hb,
    fun _ _ hl ha => operation_inverseSqrt_has hl ha,
    fun _ _ _ hl ha hr root => operation_inverseSqrt_rational_has hl ha hr root⟩

end Shaders
