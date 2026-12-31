import Raster.Real.Elementary

/-!
# The bounds of the sine, the cosine and the arctangent have their numbers

`Raster.Real.Series` proves that the sums of the series are between their bounds, for an argument that is small. Here is that the argument which
`Raster.Real.sinCos` and `Raster.Real.arctan` give to the series is small, and that it is the one that belongs to the number.

Lean's library has no real numbers, so π is every number `c` that is between the bounds of `Raster.Real.pi`, and a value is what the sums of more and more
terms come to, as in `Raster.Real.exp_has`.
-/

namespace Raster.Real

/-! ## Sums -/

private theorem sumOf_congr {f g : Nat → Rat} {n : Nat} (h : ∀ k, k < n → f k = g k) : sumOf f n = sumOf g n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sumOf, sumOf, ih (fun k hk => h k (by omega)), h n (by omega)]

private theorem sumOf_le {f g : Nat → Rat} {n : Nat} (h : ∀ k, k < n → f k ≤ g k) : sumOf f n ≤ sumOf g n := by
  induction n with
  | zero => exact Rat.le_refl
  | succ n ih =>
    have := ih (fun k hk => h k (by omega))
    have := h n (by omega)
    simp only [sumOf]
    grind

private theorem sumOf_add (f g : Nat → Rat) (n : Nat) : sumOf (fun k => f k + g k) n = sumOf f n + sumOf g n := by
  induction n with
  | zero => exact (Rat.add_zero 0).symm
  | succ n ih => simp only [sumOf, ih]; grind

private theorem sumOf_sub (f g : Nat → Rat) (n : Nat) : sumOf (fun k => f k - g k) n = sumOf f n - sumOf g n := by
  induction n with
  | zero => exact (Rat.sub_self).symm
  | succ n ih => simp only [sumOf, ih]; grind

private theorem sumOf_mul (f : Nat → Rat) (c : Rat) (n : Nat) : sumOf (fun k => f k * c) n = sumOf f n * c := by
  induction n with
  | zero => simp only [sumOf, Rat.zero_mul]
  | succ n ih => simp only [sumOf, ih]; grind

private theorem sumOf_last (f : Nat → Rat) (n : Nat) : sumOf f (n + 1) = sumOf f n + f n := rfl

private theorem sumOf_first (f : Nat → Rat) (n : Nat) : sumOf f (n + 1) = f 0 + sumOf (fun k => f (k + 1)) n := by
  induction n with
  | zero => simp only [sumOf]; grind
  | succ n ih => rw [sumOf, ih]; simp only [sumOf]; grind

/-- What is added between two places is not more than what greater terms add there. -/
private theorem sumOf_between {b e : Nat → Rat} (h : ∀ k, -e k ≤ b k ∧ b k ≤ e k) {m n : Nat} (hn : m ≤ n) :
    -(sumOf e n - sumOf e m) ≤ sumOf b n - sumOf b m ∧ sumOf b n - sumOf b m ≤ sumOf e n - sumOf e m := by
  induction n with
  | zero =>
    obtain rfl : m = 0 := by omega
    constructor <;> grind
  | succ n ih =>
    by_cases hm : m ≤ n
    · have := ih hm
      have := h n
      simp only [sumOf]
      constructor <;> grind
    · obtain rfl : m = n + 1 := by omega
      constructor <;> grind

/-- The product of two numbers is not greater than that of two that are not less without their signs. -/
private theorem mul_size {a b e f : Rat} (ha : -e ≤ a ∧ a ≤ e) (hb : -f ≤ b ∧ b ≤ f) : -(e * f) ≤ a * b ∧ a * b ≤ e * f := by
  have hef : 0 ≤ e * f := Rat.mul_nonneg (by grind) (by grind)
  refine mul_corners ha.1 ha.2 hb.1 hb.2 ?_ ?_ ?_ ?_ <;> constructor <;> grind

/-! ## The product of two series -/

/-- The sum of the products of terms whose numbers are together `m`. -/
private def crossed (a b : Nat → Rat) (m : Nat) : Rat := sumOf (fun i => a i * b (m - i)) (m + 1)

/-- The rule for the derivative of a product, on the terms of two series. -/
private theorem crossed_succ {a b a' b' : Nat → Rat} (ha : ∀ i, (i + 1 : Nat) * a (i + 1) = a' i) (hb : ∀ i, (i + 1 : Nat) * b (i + 1) = b' i) (m : Nat) :
    (m + 1 : Nat) * crossed a b (m + 1) = crossed a' b m + crossed a b' m := by
  have split_ : (m + 1 : Nat) * crossed a b (m + 1) =
      sumOf (fun i => (i : Rat) * a i * b (m + 1 - i)) (m + 2) + sumOf (fun i => a i * (((m + 1 - i : Nat) : Rat) * b (m + 1 - i))) (m + 2) := by
    rw [crossed, Rat.mul_comm, ← sumOf_mul, ← sumOf_add]
    refine sumOf_congr fun i hi => ?_
    have : ((m + 1 : Nat) : Rat) = (i : Rat) + ((m + 1 - i : Nat) : Rat) := by rw [← Rat.natCast_add]; congr 1; omega
    rw [this]
    grind
  rw [split_, sumOf_first]
  have left : sumOf (fun i => ((i + 1 : Nat) : Rat) * a (i + 1) * b (m + 1 - (i + 1))) (m + 1) = crossed a' b m :=
    sumOf_congr fun i _ => by rw [ha, show m + 1 - (i + 1) = m - i by omega]
  have right : sumOf (fun i => a i * (((m + 1 - i : Nat) : Rat) * b (m + 1 - i))) (m + 1) = crossed a b' m :=
    sumOf_congr fun i hi => by rw [show m + 1 - i = m - i + 1 by omega, hb]
  rw [left, sumOf_last, right, Nat.sub_self, show ((0 : Nat) : Rat) = 0 from rfl]
  grind

private theorem sumOf_crossed (a b : Nat → Rat) (n : Nat) : sumOf (crossed a b) n = sumOf (fun i => a i * sumOf b (n - i)) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have : sumOf (fun i => a i * sumOf b (n + 1 - i)) (n + 1) = sumOf (fun i => a i * sumOf b (n - i) + a i * b (n - i)) (n + 1) :=
      sumOf_congr fun i hi => by rw [show n + 1 - i = n - i + 1 by omega, sumOf, Rat.mul_add]
    rw [this, sumOf_add, sumOf, ih, sumOf, Nat.sub_self]
    simp only [sumOf, crossed]
    grind

/-- The product of two sums is what the crossed terms come to, and no more besides than for series with greater terms. -/
private theorem product_le {a b e : Nat → Rat} (ha : ∀ k, -e k ≤ a k ∧ a k ≤ e k) (hb : ∀ k, -e k ≤ b k ∧ b k ≤ e k) (n : Nat) :
    sumOf a n * sumOf b n ≤ sumOf (crossed a b) n + (sumOf e n * sumOf e n - sumOf (crossed e e) n) := by
  rw [sumOf_crossed, sumOf_crossed, ← sumOf_mul, ← sumOf_mul, ← sumOf_sub, ← sumOf_add]
  refine sumOf_le fun i _ => ?_
  have := (mul_size (ha i) (sumOf_between hb (Nat.sub_le n i))).2
  grind

private theorem square_le {e : Nat → Rat} (he : ∀ k, 0 ≤ e k) (n : Nat) : sumOf e n * sumOf e n ≤ sumOf (crossed e e) (n + n) := by
  have sums (k : Nat) : 0 ≤ sumOf e k := sumOf_rises (count := 0) (fun k _ => he k) (Nat.zero_le k)
  rw [sumOf_crossed, ← sumOf_mul]
  refine Rat.le_trans (sumOf_le fun i hi => ?_) (sumOf_rises (fun i _ => Rat.mul_nonneg (he i) (sums _)) (Nat.le_add_right n n))
  exact Rat.mul_le_mul_of_nonneg_left (sumOf_rises (fun k _ => he k) (by omega)) (he i)

/-! ## The squares of the sine and the cosine are together 1 -/

private theorem succ_mul_div (k : Nat) (q : Rat) : ((k + 1 : Nat) : Rat) * (q / (k + 1 : Nat)) = q := by
  rw [Rat.mul_comm]
  exact Rat.div_mul_cancel (Rat.ne_of_gt (Rat.natCast_pos.mpr (Nat.succ_pos k)))

private theorem expTerm_succ (y : Rat) (k : Nat) : (k + 1 : Nat) * expTerm y (k + 1) = expTerm y k * y := succ_mul_div k _

/-- `eʸ eʸ = e^(2y)` -/
private theorem crossed_exp (y : Rat) (m : Nat) : crossed (expTerm y) (expTerm y) m = expTerm (2 * y) m := by
  induction m with
  | zero => simp only [crossed, sumOf, expTerm, Nat.sub_self, Rat.zero_add, Rat.mul_one]
  | succ m ih =>
    have pos : (0 : Rat) < (m + 1 : Nat) := Rat.natCast_pos.mpr (Nat.succ_pos m)
    have times : crossed (fun i => expTerm y i * y) (expTerm y) m + crossed (expTerm y) (fun i => expTerm y i * y) m =
        crossed (expTerm y) (expTerm y) m * (2 * y) := by
      simp only [crossed, ← sumOf_mul, ← sumOf_add]
      exact sumOf_congr fun i _ => by grind
    have both := crossed_succ (expTerm_succ y) (expTerm_succ y) m
    rw [times, ih, ← expTerm_succ] at both
    have := congrArg (· / ((m + 1 : Nat) : Rat)) both
    simp only [Rat.mul_comm ((m + 1 : Nat) : Rat), Rat.div_def, Rat.mul_assoc, Rat.inv_mul_cancel _ (Rat.ne_of_gt pos), Rat.mul_one] at this
    exact this

/-- The terms of the series of the sine and of the cosine with the power `k`, half of which are 0. -/
private def circle (x : Rat) : Nat → Rat × Rat
  | 0 => (0, 1)
  | k + 1 => ((circle x k).2 * x / (k + 1 : Nat), -((circle x k).1 * x) / (k + 1 : Nat))

private theorem div_size {a e : Rat} (h : -e ≤ a ∧ a ≤ e) (n : Nat) : -(e / n) ≤ a / n ∧ a / n ≤ e / n := by
  have inv : (0 : Rat) ≤ (n : Rat)⁻¹ := by
    have := div_nonneg (a := 1) (by decide) n
    rwa [Rat.div_def, Rat.one_mul] at this
  have low := Rat.mul_le_mul_of_nonneg_right h.1 inv
  have high := Rat.mul_le_mul_of_nonneg_right h.2 inv
  simp only [Rat.div_def]
  exact ⟨by grind, high⟩

private theorem circle_size (x : Rat) (k : Nat) :
    (-expTerm (sizeOf x) k ≤ (circle x k).1 ∧ (circle x k).1 ≤ expTerm (sizeOf x) k) ∧
      (-expTerm (sizeOf x) k ≤ (circle x k).2 ∧ (circle x k).2 ≤ expTerm (sizeOf x) k) := by
  induction k with
  | zero => exact ⟨by simp only [circle, expTerm]; decide, by simp only [circle, expTerm]; decide⟩
  | succ k ih =>
    have first := mul_size ih.2 (le_sizeOf x)
    have second := mul_size ih.1 (le_sizeOf x)
    exact ⟨div_size first _, div_size (by grind) _⟩

private theorem crossed_circle (x : Rat) (m : Nat) :
    crossed (fun k => (circle x k).1) (fun k => (circle x k).1) m + crossed (fun k => (circle x k).2) (fun k => (circle x k).2) m = if m = 0 then 1 else 0 := by
  cases m with
  | zero => simp only [crossed, sumOf, circle, Nat.sub_self, Rat.zero_add, Rat.mul_zero, Rat.mul_one, ite_true]
  | succ m =>
    have pos : (0 : Rat) < (m + 1 : Nat) := Rat.natCast_pos.mpr (Nat.succ_pos m)
    have sine := crossed_succ (a := fun k => (circle x k).1) (b := fun k => (circle x k).1) (fun i => succ_mul_div i _) (fun i => succ_mul_div i _) m
    have cosine := crossed_succ (a := fun k => (circle x k).2) (b := fun k => (circle x k).2) (fun i => succ_mul_div i _) (fun i => succ_mul_div i _) m
    have none_ : ((m + 1 : Nat) : Rat) * (crossed (fun k => (circle x k).1) (fun k => (circle x k).1) (m + 1) +
        crossed (fun k => (circle x k).2) (fun k => (circle x k).2) (m + 1)) = 0 := by
      rw [Rat.mul_add, sine, cosine]
      simp only [crossed, ← sumOf_add]
      rw [sumOf_congr (g := fun _ => 0 * 0) fun i _ => by grind, sumOf_mul, Rat.mul_zero]
    rcases Rat.mul_eq_zero.mp none_ with h | h
    · exact absurd h (Rat.ne_of_gt pos)
    · simpa using h

private theorem two_mul_succ (k : Nat) : 2 * (k + 1) = 2 * k + 1 + 1 := by omega

private theorem circle_even (x : Rat) (k : Nat) :
    (circle x (2 * k)).1 = 0 ∧ (circle x (2 * k)).2 = waveTerm 0 1 (x * x) k ∧
      (circle x (2 * k + 1)).1 = waveTerm 1 x (x * x) k ∧ (circle x (2 * k + 1)).2 = 0 := by
  have next (j : Nat) (h : (circle x j).1 = 0) : (circle x (j + 1)).2 = 0 := by simp only [circle, h]; grind
  have next' (j : Nat) (h : (circle x j).2 = 0) : (circle x (j + 1)).1 = 0 := by simp only [circle, h]; grind
  have twice (q : Rat) (a b : Nat) : -(q * x / (a : Rat) * x) / (b : Rat) = -(q * (x * x) / ((a * b : Nat) : Rat)) := by
    rw [Rat.natCast_mul]; simp only [Rat.div_def, Rat.inv_mul_rev]; grind
  have twice' (q : Rat) (a b : Nat) : -(q * x) / (a : Rat) * x / (b : Rat) = -(q * (x * x) / ((a * b : Nat) : Rat)) := by
    rw [Rat.natCast_mul]; simp only [Rat.div_def, Rat.inv_mul_rev]; grind
  induction k with
  | zero => exact ⟨rfl, rfl, by simp only [circle, waveTerm]; grind, next 0 rfl⟩
  | succ k ih =>
    obtain ⟨_, cosine, sine, zero⟩ := ih
    have zero' := next' _ zero
    refine ⟨zero', ?_, ?_, next _ zero'⟩
    · show (circle x (2 * k + 1 + 1)).2 = _
      simp only [circle, waveTerm, cosine, twice, Nat.zero_add]
    · show (circle x (2 * k + 1 + 1 + 1)).1 = _
      rw [circle, circle, sine, waveTerm]
      simp only [twice']
      rw [show 1 + 2 * k + 1 = 2 * k + 1 + 1 by omega, show 1 + 2 * k + 2 = 2 * k + 1 + 1 + 1 by omega]

private theorem sumOf_circle (x : Rat) (n : Nat) :
    sumOf (fun k => (circle x k).1) (n + n) = sumOf (waveTerm 1 x (x * x)) n ∧ sumOf (fun k => (circle x k).2) (n + n) = sumOf (waveTerm 0 1 (x * x)) n := by
  induction n with
  | zero => exact ⟨rfl, rfl⟩
  | succ n ih =>
    have ⟨a, b, c, d⟩ := circle_even x n
    rw [show n + 1 + (n + 1) = n + n + 1 + 1 by omega]
    rw [show 2 * n = n + n by omega] at a b c d
    simp only [sumOf, ih, a, b, c, d]
    constructor <;> grind

/-- From some number of terms on, the squares of the sums of the sine and the cosine are together less than any number above 1. -/
private theorem squares_near_one {x most : Rat} (small : x * x ≤ 64) (hm : 1 < most) (least : Nat) :
    ∃ n, least ≤ n ∧ sumOf (waveTerm 1 x (x * x)) n * sumOf (waveTerm 1 x (x * x)) n +
        sumOf (waveTerm 0 1 (x * x)) n * sumOf (waveTerm 0 1 (x * x)) n < most := by
  have size8 : sizeOf x ≤ 8 := by
    refine Rat.not_lt.mp fun h => ?_
    have a := Rat.mul_lt_mul_of_pos_left h (show 0 < sizeOf x by grind)
    have : sizeOf x * sizeOf x = x * x := by unfold sizeOf; split <;> grind
    grind
  have h0 := sizeOf_nonneg x
  let e := expTerm (2 * sizeOf x)
  have nonneg (k : Nat) : 0 ≤ e k := expTerm_nonneg (by grind) k
  have halves (k : Nat) (hk : 32 ≤ k) : 2 * e (k + 1) ≤ e k := by
    refine twice_div_le (Nat.succ_pos k) ?_
    have h32 : (32 : Rat) ≤ (k + 1 : Nat) := Rat.natCast_le_natCast.mpr (show 32 ≤ k + 1 by omega)
    have a := Rat.mul_le_mul_of_nonneg_left (show 2 * sizeOf x ≤ 16 by grind) (nonneg k)
    have b := Rat.mul_le_mul_of_nonneg_right h32 (nonneg k)
    show 2 * (e k * (2 * sizeOf x)) ≤ _ * e k
    grind
  have decays (j : Nat) : (j : Rat) * e (32 + j) ≤ e 32 := by
    have : ((j + 1 : Nat) : Rat) * e (32 + j) ≤ e 32 := by
      induction j with
      | zero => rw [show ((0 + 1 : Nat) : Rat) = 1 from rfl, Rat.one_mul]; exact Rat.le_refl
      | succ j ih =>
        have a := halves (32 + j) (by omega)
        have two : ((j + 1 + 1 : Nat) : Rat) ≤ 2 * ((j + 1 : Nat) : Rat) := by
          rw [show (2 : Rat) = ((2 : Nat) : Rat) from rfl, ← Rat.natCast_mul]
          exact Rat.natCast_le_natCast.mpr (by omega)
        have b := Rat.mul_le_mul_of_nonneg_right two (nonneg (32 + j + 1))
        have c := Rat.mul_le_mul_of_nonneg_left a (Rat.natCast_nonneg (a := j + 1))
        show _ * e (32 + j + 1) ≤ _
        grind
    rw [Rat.natCast_add] at this
    have := nonneg (32 + j)
    have one : ((1 : Nat) : Rat) = 1 := rfl
    grind
  -- So many terms that what is left out is less than the difference to 1.
  let j := (4 * e 32 / (most - 1)).ceil.toNat + 1
  have enough : 4 * e 32 < j * (most - 1) := by
    have pos : 0 < most - 1 := by grind
    have a : 4 * e 32 / (most - 1) < j := by
      have a := Rat.le_ceil (x := 4 * e 32 / (most - 1))
      have b := Rat.intCast_le_intCast.mpr (Int.self_le_toNat (4 * e 32 / (most - 1)).ceil)
      rw [Rat.intCast_natCast] at b
      show _ < (((4 * e 32 / (most - 1)).ceil.toNat + 1 : Nat) : Rat)
      rw [Rat.natCast_add]
      have one : ((1 : Nat) : Rat) = 1 := rfl
      grind
    have := Rat.mul_lt_mul_of_pos_right a pos
    rwa [Rat.div_mul_cancel (Rat.ne_of_gt pos)] at this
  let n := 32 + j + least
  refine ⟨n, by omega, ?_⟩
  have ⟨sine, cosine⟩ := sumOf_circle x n
  rw [← sine, ← cosine]
  have a := product_le (fun k => (circle_size x k).1) (fun k => (circle_size x k).1) (n + n)
  have b := product_le (fun k => (circle_size x k).2) (fun k => (circle_size x k).2) (n + n)
  have c := square_le (expTerm_nonneg h0) (n + n)
  rw [show crossed (expTerm (sizeOf x)) (expTerm (sizeOf x)) = e from funext (crossed_exp _)] at a b c
  have one : sumOf (crossed (fun k => (circle x k).1) (fun k => (circle x k).1)) (n + n) +
      sumOf (crossed (fun k => (circle x k).2) (fun k => (circle x k).2)) (n + n) = 1 := by
    rw [← sumOf_add, show n + n = 2 * n - 1 + 1 by omega, sumOf_first,
      sumOf_congr (g := fun _ => 0 * 0) fun i _ => by rw [crossed_circle]; simp, sumOf_mul, crossed_circle]
    simp only [ite_true, Rat.mul_zero, Rat.add_zero]
  have rest := (sumOf_near (term := e) (most := e) (count := n + n) (fun k hk => ⟨nonneg k, halves k (by omega)⟩)
    (fun k _ => ⟨by have := nonneg k; grind, Rat.le_refl⟩) (Nat.le_add_right (n + n) (n + n))).2
  have d := decays (n + n - 32)
  rw [show 32 + (n + n - 32) = n + n by omega] at d
  have f := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr (show j ≤ n + n - 32 by omega)) (nonneg (n + n))
  have jpos : (0 : Rat) < j := Rat.natCast_pos.mpr (Nat.succ_pos _)
  have last : 4 * e (n + n) < most - 1 := by
    refine Rat.not_le.mp fun h => ?_
    have := Rat.mul_le_mul_of_nonneg_left h (Rat.le_of_lt jpos)
    grind
  grind

/-! ## The bounds of π are close enough -/

/-- How far the two bounds of a number are from each other, in units of the last place. -/
private def width (a : Fixed) : Int := a.high - a.low

private theorem width_add (a b : Fixed) : width (a.add b) = width a + width b := by simp only [width, Fixed.add]; omega

private theorem width_sub (a b : Fixed) : width (a.sub b) = width a + width b := by simp only [width, Fixed.sub, Fixed.add, Fixed.neg]; omega

private theorem width_timesInt {n : Int} (hn : 0 ≤ n) (a : Fixed) : width (a.timesInt n) = n * width a := by
  rw [Fixed.timesInt, ite_eq_right (by omega), width, width, Int.mul_sub]

private theorem width_overNat {a : Fixed} {n : Nat} (hn : 0 < n) (h : 0 ≤ width a) : width (a.overNat n) ≤ width a + 2 := by
  have hn : (0 : Int) < n := by omega
  have a1 := Int.lt_mul_ediv_self_add (x := a.low) hn
  have a2 := Int.lt_mul_ediv_self_add (x := -a.high) hn
  simp only [width, Fixed.overNat] at h ⊢
  refine Int.not_lt.mp fun big => ?_
  have := Int.mul_le_mul_of_nonneg_left (show a.high - a.low + 3 ≤ -(-a.high / (n : Int)) - a.low / (n : Int) by omega) (Int.le_of_lt hn)
  have := Int.mul_le_mul_of_nonneg_right (show (1 : Int) ≤ n by omega) h
  grind

/-- What is known of the powers in the series for π: they are not negative, not greater than a quarter, and known to a few units in the last place. -/
private structure IsClose (one : Int) (a : Fixed) : Prop where
  low : 0 ≤ a.low
  order : a.low ≤ a.high
  high : 4 * a.high ≤ one
  width : width a ≤ 4

private theorem mul_nonneg_ends {p : Nat} {a b : Fixed} (ha : 0 ≤ a.low) (ha' : a.low ≤ a.high) (hb : 0 ≤ b.low) (hb' : b.low ≤ b.high) :
    a.mul p b = ⟨a.low * b.low / 2 ^ p, -(-(a.high * b.high) / 2 ^ p)⟩ := by
  have h1 := Int.mul_le_mul_of_nonneg_left hb' ha
  have h2 := Int.mul_le_mul_of_nonneg_right ha' hb
  have h3 := Int.mul_le_mul_of_nonneg_left hb' (Int.le_trans ha ha')
  have h4 := Int.mul_le_mul_of_nonneg_right ha' (Int.le_trans hb hb')
  simp only [Fixed.mul, Fixed.shiftDown, Fixed.shiftUp, Int.shiftRight_eq_div_pow, Int.natCast_pow]
  rw [show min (min (a.low * b.low) (a.low * b.high)) (min (a.high * b.low) (a.high * b.high)) = a.low * b.low by omega,
    show max (max (a.low * b.low) (a.low * b.high)) (max (a.high * b.low) (a.high * b.high)) = a.high * b.high by omega]
  rfl

private theorem IsClose.mul {p : Nat} {a b : Fixed} (ha : IsClose (2 ^ p) a) (hb : IsClose (2 ^ p) b) (hb16 : 16 * b.high ≤ 2 ^ p)
    (hp : (16 : Int) ≤ 2 ^ p) :
    IsClose (2 ^ p) (a.mul p b) ∧ 16 * ((a.mul p b).high - 1) ≤ a.high - 1 := by
  obtain ⟨a0, a1, a2, a3⟩ := ha
  obtain ⟨b0, b1, b2, b3⟩ := hb
  rw [mul_nonneg_ends a0 a1 b0 b1]
  generalize (2 : Int) ^ p = one at *
  have pos : 0 < one := by omega
  have l0 := Int.ediv_nonneg (Int.mul_nonneg a0 b0) (Int.le_of_lt pos)
  have l1 := Int.lt_mul_ediv_self_add (x := a.low * b.low) pos
  have l2 := Int.mul_ediv_self_le (x := a.low * b.low) (k := one) (by omega)
  have u1 := Int.lt_mul_ediv_self_add (x := -(a.high * b.high)) pos
  have u2 := Int.mul_ediv_self_le (x := -(a.high * b.high)) (k := one) (by omega)
  simp only [Raster.Real.width] at a3 b3
  generalize a.low * b.low / one = l at *
  generalize -(a.high * b.high) / one = u at *
  have m1 := Int.mul_le_mul_of_nonneg_left hb16 (Int.le_trans a0 a1)
  have m2 := Int.mul_le_mul_of_nonneg_left (show b.high ≤ b.low + 4 by omega) (Int.le_trans a0 a1)
  have m3 := Int.mul_le_mul_of_nonneg_right (show a.high ≤ a.low + 4 by omega) b0
  have m4 := Int.mul_le_mul_of_nonneg_left b1 (Int.le_trans a0 a1)
  have m5 := Int.mul_le_mul_of_nonneg_right a1 b0
  have order : l ≤ -u := by
    refine Int.le_of_mul_le_mul_left (a := one) ?_ pos
    grind
  have top : 16 * (-u - 1) ≤ a.high - 1 := by
    refine Int.le_sub_one_of_lt (Int.lt_of_mul_lt_mul_left (a := one) ?_ (Int.le_of_lt pos))
    grind
  refine ⟨⟨l0, order, by show 4 * -u ≤ one; omega, ?_⟩, top⟩
  show -u - l ≤ 4
  refine Int.le_of_lt_add_one (Int.lt_of_mul_lt_mul_left (a := one) ?_ (Int.le_of_lt pos))
  grind

private theorem oddPowers_width {p : Nat} {square : Fixed} {alternates : Bool} (hq : IsClose (2 ^ p) square) (hq16 : 16 * square.high ≤ 2 ^ p)
    (hp : (16 : Int) ≤ 2 ^ p) (count : Nat) {k : Nat} {power sum : Fixed} (h : IsClose (2 ^ p) power) (small : power.high - 1 ≤ 16 ^ count) :
    width (oddPowers p square alternates count k power sum).1 ≤ width sum + 6 * count ∧ (oddPowers p square alternates count k power sum).2.high ≤ 2 := by
  induction count generalizing k power sum with
  | zero =>
    have : (16 : Int) ^ 0 = 1 := rfl
    exact ⟨by simp only [oddPowers]; omega, by simp only [oddPowers]; omega⟩
  | succ n ih =>
    have ⟨next, less⟩ := h.mul hq hq16 hp
    have term := width_overNat (a := power) (n := 2 * k + 1) (by omega) (by have := h.order; simp only [width]; omega)
    have four := h.width
    rw [Int.pow_succ] at small
    have ⟨a, b⟩ := ih (k := k + 1)
      (sum := if alternates ∧ k % 2 = 1 then sum.sub (power.overNat (2 * k + 1)) else sum.add (power.overNat (2 * k + 1))) next (by omega)
    refine ⟨Int.le_trans a ?_, b⟩
    split
    · rw [width_sub]; omega
    · rw [width_add]; omega

/-- After as many terms as `arctanSmall` has, a power that is divided by 16 each time is not more than a unit in the last place. -/
private theorem two_pow_le (p : Nat) : (2 : Int) ^ p ≤ 16 ^ (p / 4 + 2) := by
  have : (2 : Nat) ^ p ≤ 16 ^ (p / 4 + 2) := by
    rw [show 16 = 2 ^ 4 from rfl, ← Nat.pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  exact_mod_cast this

private theorem arctanSmall_width {p : Nat} (hp : 10 ≤ p) {n : Nat} (hn : 5 ≤ n) :
    width (arctanSmall p ((Fixed.one p).overNat n)) ≤ 6 * (p / 4 : Nat) + 20 := by
  have big : (1024 : Int) ≤ 2 ^ p := by
    have : 1024 ≤ 2 ^ p := Nat.pow_le_pow_right (n := 2) (by decide) hp
    have := Int.ofNat_le.mpr this
    rwa [Int.natCast_pow] at this
  let z := (Fixed.one p).overNat n
  have npos : (0 : Int) < n := by omega
  have l0 : 0 ≤ z.low := Int.ediv_nonneg (show (0 : Int) ≤ 2 ^ p by omega) (by omega)
  have l1 := Int.lt_mul_ediv_self_add (x := (2 : Int) ^ p) npos
  have l2 := Int.mul_ediv_self_le (x := (2 : Int) ^ p) (k := n) (by omega)
  have u1 := Int.lt_mul_ediv_self_add (x := -(2 : Int) ^ p) npos
  have u2 := Int.mul_ediv_self_le (x := -(2 : Int) ^ p) (k := n) (by omega)
  have zl : z.low = 2 ^ p / (n : Int) := rfl
  have zh : z.high = -(-2 ^ p / (n : Int)) := rfl
  rw [← zl] at l1 l2
  rw [show (-2 ^ p / (n : Int)) = -z.high by omega] at u1 u2
  have order : z.low ≤ z.high := Int.le_of_mul_le_mul_left (a := (n : Int)) (by grind) npos
  have near : z.high ≤ z.low + 1 := by
    refine Int.le_of_lt_add_one (Int.lt_of_mul_lt_mul_left (a := (n : Int)) ?_ (Int.le_of_lt npos))
    grind
  have fifth : 5 * (z.high - 1) ≤ 2 ^ p := by
    have := Int.mul_le_mul_of_nonneg_right (show (5 : Int) ≤ n by omega) l0
    omega
  have close : IsClose (2 ^ p) z := ⟨l0, order, by omega, by simp only [width]; omega⟩
  have square : IsClose (2 ^ p) (z.mul p z) ∧ 16 * (z.mul p z).high ≤ 2 ^ p := by
    rw [mul_nonneg_ends l0 order l0 order]
    have few := two_pow_le p
    generalize (2 : Int) ^ p = one at *
    have pos : 0 < one := by omega
    have a0 := Int.ediv_nonneg (Int.mul_nonneg l0 l0) (Int.le_of_lt pos)
    have a1 := Int.lt_mul_ediv_self_add (x := z.low * z.low) pos
    have a2 := Int.mul_ediv_self_le (x := z.low * z.low) (k := one) (by omega)
    have b1 := Int.lt_mul_ediv_self_add (x := -(z.high * z.high)) pos
    have b2 := Int.mul_ediv_self_le (x := -(z.high * z.high)) (k := one) (by omega)
    generalize z.low * z.low / one = l at *
    generalize -(z.high * z.high) / one = u at *
    have h0 := Int.le_trans l0 order
    have m1 := Int.mul_le_mul_of_nonneg_left fifth h0
    have m2 := Int.mul_le_mul_of_nonneg_left fifth (Int.le_of_lt pos)
    have m3 := Int.mul_le_mul_of_nonneg_left near h0
    have m4 := Int.mul_le_mul_of_nonneg_right near l0
    have m5 := Int.mul_le_mul_of_nonneg_left order h0
    have m6 := Int.mul_le_mul_of_nonneg_right order l0
    have m7 := Int.mul_le_mul_of_nonneg_left big (Int.le_of_lt pos)
    have order' : l ≤ -u := by
      refine Int.le_of_mul_le_mul_left (a := one) ?_ pos
      grind
    have top : 16 * -u ≤ one := by
      refine Int.le_of_lt_add_one (Int.lt_of_mul_lt_mul_left (a := one) ?_ (Int.le_of_lt pos))
      grind
    refine ⟨⟨a0, order', by show 4 * -u ≤ one; omega, ?_⟩, top⟩
    show -u - l ≤ 4
    refine Int.le_of_lt_add_one (Int.lt_of_mul_lt_mul_left (a := one) ?_ (Int.le_of_lt pos))
    grind
  have few := two_pow_le p
  have ⟨a, b⟩ := oddPowers_width (alternates := true) (k := 0) (sum := ⟨0, 0⟩) square.1 square.2 (by omega) (p / 4 + 2) close (by omega)
  have shape : arctanSmall p z = (oddPowers p (z.mul p z) true (p / 4 + 2) 0 z ⟨0, 0⟩).1.withRest
      (oddPowers p (z.mul p z) true (p / 4 + 2) 0 z ⟨0, 0⟩).2 := rfl
  rw [shape]
  have zero : width ⟨0, 0⟩ = 0 := rfl
  rw [zero] at a
  generalize oddPowers p (z.mul p z) true (p / 4 + 2) 0 z ⟨0, 0⟩ = sums at a b ⊢
  simp only [width, Fixed.withRest, Fixed.widen] at a ⊢
  omega

/-- The sums of `z - z³/3 + z⁵/5 - …` are not far from `z`. -/
private theorem arctan_near {q : Rat} (h0 : 0 ≤ q) (half : 2 * (q * q) ≤ 1) {n : Nat} (hn : 1 ≤ n) :
    q - 2 * (q * (q * q)) ≤ sumOf (oddTerm true q (q * q)) n ∧ sumOf (oddTerm true q (q * q)) n ≤ q + 2 * (q * (q * q)) := by
  have nonneg := oddPower_nonneg h0 (Rat.mul_nonneg h0 h0)
  have := sumOf_near (term := oddTerm true q (q * q)) (most := oddPower q (q * q)) (count := 1) (fun k _ => ⟨nonneg k, ?_⟩) (fun k _ => ?_) hn
  · have one : sumOf (oddTerm true q (q * q)) 1 = q := by
      simp only [sumOf, oddTerm, oddPower, Nat.zero_mod, Nat.mul_zero, Nat.zero_add]
      simp [Rat.zero_add, Rat.div_def, show (1 : Rat)⁻¹ = 1 from by decide +kernel]
    rwa [one] at this
  · have := Rat.mul_le_mul_of_nonneg_left half (nonneg k)
    simp only [oddPower]
    grind
  · have a := div_le_self (nonneg k) (show 0 < 2 * k + 1 by omega)
    have b := div_nonneg (nonneg k) (2 * k + 1)
    unfold oddTerm
    split <;> constructor <;> grind

/-- There is a number between the bounds of π, and twice it is from 5 to 7. -/
private theorem pi_near (p : Nat) : ∃ c, (pi p).Has p c ∧ 5 ≤ 2 * c ∧ 2 * c ≤ 7 := by
  have fifth := (Fixed.Has.one p).overNat (by decide : 0 < 5)
  have small := (Fixed.Has.one p).overNat (by decide : 0 < 239)
  have a := oddSum_has (alternates := true) fifth (by decide +kernel) (by decide +kernel) (Nat.le_refl (p / 4 + 2))
  have b := oddSum_has (alternates := true) small (by decide +kernel) (by decide +kernel) (Nat.le_refl (p / 4 + 2))
  refine ⟨_, (a.timesInt 16).sub (b.timesInt 4), ?_⟩
  have a := arctan_near (q := 1 / (5 : Nat)) (by decide +kernel) (by decide +kernel) (show 1 ≤ p / 4 + 2 by omega)
  have b := arctan_near (q := 1 / (239 : Nat)) (by decide +kernel) (by decide +kernel) (show 1 ≤ p / 4 + 2 by omega)
  generalize sumOf (oddTerm true (1 / (5 : Nat)) (1 / (5 : Nat) * (1 / (5 : Nat)))) (p / 4 + 2) = s at *
  generalize sumOf (oddTerm true (1 / (239 : Nat)) (1 / (239 : Nat) * (1 / (239 : Nat)))) (p / 4 + 2) = t at *
  have five : ((5 : Nat) : Rat) = 5 := rfl
  have more : ((239 : Nat) : Rat) = 239 := rfl
  have c16 : ((16 : Int) : Rat) = 16 := rfl
  have c4 : ((4 : Int) : Rat) = 4 := rfl
  rw [five] at a
  rw [more] at b
  rw [c16, c4]
  constructor <;> grind

/-! ## What is left after whole turns is small -/

/-- What `Raster.Real.sinCos` leaves of a number, for the bounds of it and of a whole turn. -/
private def rest (own turn : Fixed) : Fixed := own.sub (turn.timesInt ((own.low + turn.low / 2) / turn.high))

/-- With no more than `most` turns the rest is from -8 to 8, if so many times what is not known of a turn is not too much. -/
private theorem rest_small {one m most : Int} {own turn : Fixed} (h1 : 0 < turn.high) (order : turn.low ≤ turn.high)
    (low : -m ≤ own.low) (high : own.low ≤ m) (own1 : own.low ≤ own.high) (own2 : own.high ≤ own.low + 1)
    (most1 : (m + turn.low / 2) / turn.high ≤ most) (most2 : -most ≤ (-m + turn.low / 2) / turn.high)
    (known : most * width turn + turn.high - turn.low / 2 + 1 ≤ 8 * one) (known' : most * width turn + turn.low / 2 ≤ 8 * one) :
    -(8 * one) ≤ (rest own turn).low ∧ (rest own turn).high ≤ 8 * one := by
  have k1 := Int.le_trans (Int.ediv_le_ediv h1 (show own.low + turn.low / 2 ≤ m + turn.low / 2 by omega)) most1
  have k2 := Int.le_trans most2 (Int.ediv_le_ediv h1 (show -m + turn.low / 2 ≤ own.low + turn.low / 2 by omega))
  have r1 := Int.lt_mul_ediv_self_add (x := own.low + turn.low / 2) h1
  have r2 := Int.mul_ediv_self_le (x := own.low + turn.low / 2) (k := turn.high) (by omega)
  simp only [rest]
  generalize (own.low + turn.low / 2) / turn.high = k at *
  generalize turn.low / 2 = half at *
  have w0 : 0 ≤ width turn := by simp only [width]; omega
  have w1 := Int.mul_le_mul_of_nonneg_right k1 w0
  have w2 := Int.mul_le_mul_of_nonneg_right k2 w0
  generalize hw : width turn = w at *
  have hw : turn.high = turn.low + w := by simp only [width] at hw; omega
  have wide : k * turn.high = k * turn.low + k * w := by rw [hw, Int.mul_add]
  have all := Int.mul_nonneg (show 0 ≤ most by omega) w0
  rw [Int.mul_comm turn.high k] at r1 r2
  rw [Int.neg_mul] at w2
  simp only [Fixed.sub, Fixed.add, Fixed.neg, Fixed.timesInt]
  split
  · have := Int.mul_nonneg (show 0 ≤ -k by omega) w0
    rw [Int.neg_mul] at this
    constructor <;> simp only <;> omega
  · have := Int.mul_nonneg (show 0 ≤ k by omega) w0
    constructor <;> simp only <;> omega

/-- What `Raster.Real.sinCos` takes for a whole turn. -/
private def wholeTurn (p : Nat) : Fixed := (pi p).timesInt 2

/-- The greatest number that `Raster.Real.sinCos` takes, in units of the last place. -/
private def greatestFor (p : Nat) : Int := 2 ^ (p / 2) * 2 ^ p

/-- With the digits `p` a whole turn is known well enough for `most` turns. -/
private abbrev IsEnough (p : Nat) (most : Int) : Prop :=
  0 < (wholeTurn p).high ∧ (wholeTurn p).low ≤ (wholeTurn p).high ∧ (greatestFor p + (wholeTurn p).low / 2) / (wholeTurn p).high ≤ most ∧
    -most ≤ (-greatestFor p + (wholeTurn p).low / 2) / (wholeTurn p).high ∧
    most * width (wholeTurn p) + (wholeTurn p).high - (wholeTurn p).low / 2 + 1 ≤ 8 * 2 ^ p ∧
    most * width (wholeTurn p) + (wholeTurn p).low / 2 ≤ 8 * 2 ^ p

private theorem enough_first : ∀ p, p < 24 → 7 ≤ p → IsEnough p (max ((greatestFor p + (wholeTurn p).low / 2) / (wholeTurn p).high)
    (-((-greatestFor p + (wholeTurn p).low / 2) / (wholeTurn p).high))) := by decide +kernel

private theorem width_le_turns (h : Nat) (hh : 12 ≤ h) : 120 * (h : Int) + 800 ≤ 2 ^ h := by
  induction h with
  | zero => omega
  | succ h ih =>
    by_cases eq : h = 11
    · subst eq; decide
    · have := ih (by omega)
      rw [Int.pow_succ]
      omega

private theorem enough_later {p : Nat} (hp : 24 ≤ p) : IsEnough p (2 ^ (p / 2)) := by
  have ⟨c, hc, c5, c7⟩ := pi_near p
  have ⟨low, high⟩ := hc.timesInt 2
  have hp0 : (0 : Rat) ≤ 2 ^ p := Rat.le_of_lt (Rat.pow_pos (by decide))
  have cast (n : Int) : ((n * 2 ^ p : Int) : Rat) = n * 2 ^ p := by rw [Rat.intCast_mul, Rat.intCast_pow]; rfl
  have low : (wholeTurn p).low ≤ 7 * 2 ^ p := by
    refine Rat.intCast_le_intCast.mp (Rat.le_trans low ?_)
    rw [cast]
    exact Rat.mul_le_mul_of_nonneg_right c7 hp0
  have high : 5 * 2 ^ p ≤ (wholeTurn p).high := by
    refine Rat.intCast_le_intCast.mp (Rat.le_trans ?_ high)
    rw [cast]
    exact Rat.mul_le_mul_of_nonneg_right c5 hp0
  have order : (wholeTurn p).low ≤ (wholeTurn p).high := by
    have := hc.timesInt 2
    exact Rat.intCast_le_intCast.mp (Rat.le_trans this.1 this.2)
  have wide : width (wholeTurn p) ≤ 2 ^ (p / 2) := by
    have a := arctanSmall_width (p := p) (n := 5) (by omega) (by omega)
    have b := arctanSmall_width (p := p) (n := 239) (by omega) (by omega)
    have c := width_le_turns (p / 2) (by omega)
    rw [wholeTurn, width_timesInt (by decide)]
    simp only [pi]
    rw [width_sub, width_timesInt (by decide), width_timesInt (by decide)]
    omega
  have two : (2 : Int) ≤ 2 ^ (p / 2) := by
    have := width_le_turns (p / 2) (by omega)
    omega
  have square : (2 : Int) ^ (p / 2) * 2 ^ (p / 2) ≤ 2 ^ p := by
    have : 2 ^ (p / 2 + p / 2) ≤ 2 ^ p := Nat.pow_le_pow_right (n := 2) (by decide) (by omega)
    have := Int.ofNat_le.mpr this
    rwa [Int.natCast_pow, Int.natCast_pow, Int.pow_add] at this
  unfold IsEnough greatestFor
  simp only [width] at wide ⊢
  generalize wholeTurn p = turn at *
  generalize (2 : Int) ^ (p / 2) = most at *
  generalize (2 : Int) ^ p = one at *
  have m1 := Int.mul_le_mul_of_nonneg_left wide (show 0 ≤ most by omega)
  have m2 := Int.mul_le_mul_of_nonneg_left high (show 0 ≤ most by omega)
  have m3 := Int.mul_le_mul_of_nonneg_right two (show 0 ≤ most by omega)
  have m4 := Int.mul_le_mul_of_nonneg_right two (show 0 ≤ one by omega)
  have m5 : most * (5 * one) = 5 * (most * one) := by grind
  refine ⟨by omega, order, ?_, ?_, by omega, by omega⟩
  · exact Int.ediv_le_of_le_mul (by omega) (by omega)
  · refine Int.le_ediv_of_mul_le (by omega) ?_
    rw [Int.neg_mul]
    omega

/-- Whether bounds have all numbers from -1 to 1. -/
private abbrev HasAll (p : Nat) (a : Fixed) : Prop := a.low ≤ -2 ^ p ∧ 2 ^ p ≤ a.high

/-- With few digits either the rest is from -8 to 8, or the bounds say nothing. -/
private theorem few_digits : ∀ p, p < 7 → ∀ n, n < 2 * (greatestFor p).toNat + 1 → ∀ more : Nat, more < 2 →
    let r := rest ⟨n - greatestFor p, n - greatestFor p + more⟩ (wholeTurn p)
    (-(8 * 2 ^ p) ≤ r.low ∧ r.high ≤ 8 * 2 ^ p) ∨ (HasAll p (waveSum p r r 1) ∧ HasAll p (waveSum p r (.one p) 0)) := by decide +kernel

private theorem rest_cases {p : Nat} {own : Fixed} (low : -greatestFor p ≤ own.low) (high : own.low ≤ greatestFor p) (own1 : own.low ≤ own.high)
    (own2 : own.high ≤ own.low + 1) : let r := rest own (wholeTurn p)
    (-(8 * 2 ^ p) ≤ r.low ∧ r.high ≤ 8 * 2 ^ p) ∨ (HasAll p (waveSum p r r 1) ∧ HasAll p (waveSum p r (.one p) 0)) := by
  by_cases few : p < 7
  · have := few_digits p few (own.low + greatestFor p).toNat (by omega) (own.high - own.low).toNat (by omega)
    rwa [show (((own.low + greatestFor p).toNat : Int) - greatestFor p) = own.low by omega,
      show own.low + ((own.high - own.low).toNat : Int) = own.high by omega] at this
  · left
    by_cases first : p < 24
    · have ⟨a, b, c, d, e, f⟩ := enough_first p first (by omega)
      exact rest_small a b low high own1 own2 c d e f
    · have ⟨a, b, c, d, e, f⟩ := enough_later (p := p) (by omega)
      exact rest_small a b low high own1 own2 c d e f

/-! ## The sine and the cosine -/

/-- A number from -1 to 1 as it is, and the nearest of these for another one. The sums of the sine and the cosine come to a number from -1 to 1, so the sums
that are brought there come to the same one. -/
def nearestWithinOne (q : Rat) : Rat := if q < -1 then -1 else if 1 < q then 1 else q

private theorem toRat_greatest (x y : Dyadic) : (greatest x y).toRat = if x.toRat < y.toRat then y.toRat else x.toRat := by
  simp only [greatest, Dyadic.toRat_lt_toRat_iff]
  split <;> rfl

private theorem toRat_least (x y : Dyadic) : (least x y).toRat = if y.toRat < x.toRat then y.toRat else x.toRat := by
  simp only [least, Dyadic.toRat_lt_toRat_iff]
  split <;> rfl

private theorem withinOne_has {i : Interval} {q : Rat} (low : i.low.toRat ≤ 1) (high : -1 ≤ i.high.toRat)
    (h : i.Has q ∨ i.low.toRat ≤ -1 ∧ 1 ≤ i.high.toRat) : (withinOne i).Has (nearestWithinOne q) := by
  have one : (1 : Dyadic).toRat = 1 := rfl
  have minus : (-1 : Dyadic).toRat = -1 := rfl
  simp only [withinOne, Interval.Has, toRat_greatest, toRat_least, one, minus, nearestWithinOne] at h ⊢
  constructor <;> grind

private theorem HasAll.within {p : Nat} {a : Fixed} (h : HasAll p a) (q : Rat) : (withinOne (a.interval p)).Has (nearestWithinOne q) := by
  have hp : (0 : Rat) ≤ 2 ^ p := Rat.le_of_lt (Rat.pow_pos (by decide))
  have cast : (((2 : Int) ^ p : Int) : Rat) = 2 ^ p := Rat.intCast_pow ..
  have low := Rat.intCast_le_intCast.mpr h.1
  have high := Rat.intCast_le_intCast.mpr h.2
  rw [Rat.intCast_neg, cast] at low
  rw [cast] at high
  have first := Fixed.Has.interval 0 (show a.Has p (-1) from ⟨by grind, by grind⟩)
  have last := Fixed.Has.interval 0 (show a.Has p 1 from ⟨by grind, by grind⟩)
  rw [Rat.zpow_zero, Rat.mul_one] at first last
  exact withinOne_has (Rat.le_trans first.1 (by decide +kernel)) (Rat.le_trans (by decide +kernel) last.2) (.inr ⟨first.1, last.2⟩)

private theorem lt_floor_add (x : Dyadic) : x.toRat < (floor x : Rat) + 1 := by
  match x with
  | .zero => decide +kernel
  | .ofOdd n k hn =>
    rw [Dyadic.toRat_ofOdd_eq_mul_two_pow]
    match k with
    | .ofNat k =>
      have hk : (0 : Rat) < 2 ^ k := Rat.pow_pos (by decide)
      have hk' : (0 : Int) < 2 ^ k := Int.pow_pos (by decide)
      have h := Rat.intCast_lt_intCast.mpr (Int.lt_mul_ediv_self_add (x := n) hk')
      rw [Rat.intCast_add, Rat.intCast_mul, Rat.intCast_pow] at h
      refine Rat.not_le.mp fun le => ?_
      have := Rat.mul_le_mul_of_nonneg_right le (Rat.le_of_lt hk)
      rw [Rat.mul_assoc, show -(Int.ofNat k) = -(k : Int) from rfl, Rat.zpow_neg, Rat.zpow_natCast, Rat.inv_mul_cancel _ (Rat.ne_of_gt hk), Rat.mul_one,
        show floor (.ofOdd n (Int.ofNat k) hn) = n >>> k from rfl, Int.shiftRight_eq_div_pow, Int.natCast_pow] at this
      have two : ((2 : Int) : Rat) = 2 := rfl
      have two' : ((2 : Nat) : Int) = 2 := rfl
      rw [two] at h
      rw [two'] at this
      grind
    | .negSucc k =>
      have := Fixed.floor_le (.ofOdd n (Int.negSucc k) hn)
      rw [show -(Int.negSucc k) = ((k + 1 : Nat) : Int) from rfl, Rat.zpow_natCast, floor, Rat.intCast_mul, Rat.intCast_pow]
      have two : ((2 : Int) : Rat) = 2 := rfl
      rw [two]
      grind

private theorem ceil_le_floor (x : Dyadic) : floor x ≤ ceil x ∧ ceil x ≤ floor x + 1 := by
  have a := Fixed.floor_le x
  have b := Fixed.le_ceil x
  have c := lt_floor_add (-x)
  have d := lt_floor_add x
  rw [Dyadic.toRat_neg] at c
  refine ⟨Rat.intCast_le_intCast.mp (Rat.le_trans a b), ?_⟩
  have : ceil x < floor x + 2 := by
    refine Rat.intCast_lt_intCast.mp ?_
    have two : ((2 : Int) : Rat) = 2 := rfl
    rw [ceil, Rat.intCast_neg, Rat.intCast_add, two]
    grind
  omega

private theorem toRat_abs (x : Dyadic) : (abs x).toRat = sizeOf x.toRat := by
  have zero : (0 : Dyadic).toRat = 0 := rfl
  simp only [abs, sizeOf, ← Dyadic.toRat_lt_toRat_iff, zero]
  split
  · exact Dyadic.toRat_neg _
  · rfl

private theorem toRat_twoTo (e : Nat) : (twoTo e).toRat = 2 ^ e := by
  rw [twoTo, scaled, Dyadic.toRat_ofIntWithPrec_eq_mul_two_pow, Int.neg_neg, Rat.zpow_natCast]
  exact Rat.one_mul _

private theorem sumOf_waveTerm_zero (first : Nat) (start : Rat) {n : Nat} (hn : 1 ≤ n) : sumOf (waveTerm first start 0) n = start := by
  obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [sumOf_first, sumOf_congr (g := fun _ => 0 * 0) fun i _ => by rw [waveTerm, Rat.mul_zero, Rat.div_def, Rat.zero_mul]; decide +kernel,
    sumOf_mul, Rat.mul_zero, Rat.add_zero]
  rfl

/-- Bounds that have all sums from some number of terms on are not above 1 and not below -1. -/
private theorem waves_reach {i j : Interval} {x : Rat} {least : Nat} (small : x * x ≤ 64)
    (sine : ∀ n, least ≤ n → i.Has (sumOf (waveTerm 1 x (x * x)) n))
    (cosine : ∀ n, least ≤ n → j.Has (sumOf (waveTerm 0 1 (x * x)) n)) :
    (i.low.toRat ≤ 1 ∧ -1 ≤ i.high.toRat) ∧ (j.low.toRat ≤ 1 ∧ -1 ≤ j.high.toRat) := by
  have square (q : Rat) : 0 ≤ q * q := by
    have := Rat.mul_nonneg (sizeOf_nonneg q) (sizeOf_nonneg q)
    unfold sizeOf at this
    split at this <;> grind
  have above {l s : Rat} (hl : 1 < l) (h : l ≤ s) : l ≤ s * s := by
    have := Rat.mul_le_mul_of_nonneg_left (show 1 ≤ s by grind) (show 0 ≤ s by grind)
    grind
  have below {l s : Rat} (hl : l < -1) (h : s ≤ l) : -l ≤ s * s := by
    have := above (show 1 < -l by grind) (show -l ≤ -s by grind)
    grind
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> refine Rat.not_lt.mp fun far => ?_
  · have ⟨n, hn, h⟩ := squares_near_one small far least
    have := above far (sine n hn).1
    have := square (sumOf (waveTerm 0 1 (x * x)) n)
    grind
  · have ⟨n, hn, h⟩ := squares_near_one small (show 1 < -i.high.toRat by grind) least
    have := below far (sine n hn).2
    have := square (sumOf (waveTerm 0 1 (x * x)) n)
    grind
  · have ⟨n, hn, h⟩ := squares_near_one small far least
    have := above far (cosine n hn).1
    have := square (sumOf (waveTerm 1 x (x * x)) n)
    grind
  · have ⟨n, hn, h⟩ := squares_near_one small (show 1 < -j.high.toRat by grind) least
    have := below far (cosine n hn).2
    have := square (sumOf (waveTerm 1 x (x * x)) n)
    grind

/-- spec 065 FR5: the bounds of `sin x` and `cos x` have the sums of the series of `sin r` and `cos r`, where `x = 2 k c + r` for every `c` that can be π by
its bounds. A sum that is a little above 1 or below -1 counts as 1 or -1, which is nearer to what the sums come to. -/
theorem sinCos_has {p : Nat} {x : Dyadic} {i : Interval × Interval} (h : sinCos p x = some i) :
    ∃ k : Int, ∀ c : Rat, (pi p).Has p c → ∀ n : Nat, p / 8 + 12 ≤ n →
      let r := x.toRat - k * (2 * c)
      i.1.Has (nearestWithinOne (sumOf (waveTerm 1 r (r * r)) n)) ∧ i.2.Has (nearestWithinOne (sumOf (waveTerm 0 1 (r * r)) n)) := by
  unfold sinCos at h
  split at h
  · cases h
  rename_i size
  split at h
  · rename_i zero
    cases h
    subst zero
    refine ⟨0, fun c _ n hn => ?_⟩
    have none_ : (0 : Dyadic).toRat - ((0 : Int) : Rat) * (2 * c) = 0 := by
      rw [show ((0 : Int) : Rat) = 0 from rfl, show (0 : Dyadic).toRat = 0 from rfl, Rat.zero_mul]; exact Rat.sub_self
    simp only [none_, Rat.mul_zero, sumOf_waveTerm_zero _ _ (show 1 ≤ n by omega)]
    exact ⟨Interval.has_point 0, Interval.has_point 1⟩
  · have ⟨own1, own2⟩ := ceil_le_floor (x * twoTo p)
    have hp : (0 : Rat) ≤ 2 ^ p := Rat.le_of_lt (Rat.pow_pos (by decide))
    have size : sizeOf x.toRat ≤ 2 ^ (p / 2) := by
      have := Dyadic.toRat_le_toRat_iff.mpr (Dyadic.not_lt.mp size)
      rwa [toRat_abs, show ((p : Int) / 2) = ((p / 2 : Nat) : Int) by omega, toRat_twoTo] at this
    have most : ((greatestFor p : Int) : Rat) = 2 ^ (p / 2) * 2 ^ p := by rw [greatestFor, Rat.intCast_mul, Rat.intCast_pow, Rat.intCast_pow]; rfl
    have a := Fixed.floor_le (x * twoTo p)
    have b := lt_floor_add (x * twoTo p)
    rw [Fixed.toRat_mul_twoTo] at a b
    have s := le_sizeOf x.toRat
    have s1 := Rat.mul_le_mul_of_nonneg_right (show -x.toRat ≤ 2 ^ (p / 2) by grind) hp
    have s2 := Rat.mul_le_mul_of_nonneg_right (show x.toRat ≤ 2 ^ (p / 2) by grind) hp
    have high : floor (x * twoTo p) ≤ greatestFor p := Rat.intCast_le_intCast.mp (by rw [most]; grind)
    have low : -greatestFor p ≤ floor (x * twoTo p) := by
      have : -greatestFor p < floor (x * twoTo p) + 1 := Rat.intCast_lt_intCast.mp (by
        have one : ((1 : Int) : Rat) = 1 := rfl
        rw [Rat.intCast_neg, Rat.intCast_add, most, one]; grind)
      omega
    have cases_ := rest_cases (own := Fixed.ofInterval p (.point x)) low high own1 own2
    simp only [Option.some.injEq] at h
    subst h
    refine ⟨((Fixed.ofInterval p (.point x)).low + (wholeTurn p).low / 2) / (wholeTurn p).high, fun c hc n hn => ?_⟩
    have hr : (rest (Fixed.ofInterval p (.point x)) (wholeTurn p)).Has p _ :=
      (Fixed.Has.ofInterval (Interval.has_point x)).sub ((hc.timesInt 2).timesInt
        (((Fixed.ofInterval p (.point x)).low + (wholeTurn p).low / 2) / (wholeTurn p).high))
    rw [show ((2 : Int) : Rat) = 2 from rfl] at hr
    show (withinOne ((waveSum p (rest _ (wholeTurn p)) (rest _ (wholeTurn p)) 1).interval p)).Has _ ∧
      (withinOne ((waveSum p (rest _ (wholeTurn p)) (.one p) 0).interval p)).Has _
    generalize x.toRat - _ * (2 * c) = r at hr ⊢
    generalize rest _ (wholeTurn p) = own at hr cases_ ⊢
    rcases cases_ with ⟨l, u⟩ | ⟨sine, cosine⟩
    · have pos : (0 : Rat) < 2 ^ p := Rat.pow_pos (by decide)
      have cast : ((8 * 2 ^ p : Int) : Rat) = 8 * 2 ^ p := by rw [Rat.intCast_mul, Rat.intCast_pow]; rfl
      have l := Rat.le_trans (Rat.intCast_le_intCast.mpr l) hr.1
      have u := Rat.le_trans hr.2 (Rat.intCast_le_intCast.mpr u)
      rw [Rat.intCast_neg, cast, ← Rat.neg_mul] at l
      rw [cast] at u
      have l := Rat.le_of_mul_le_mul_right l pos
      have u := Rat.le_of_mul_le_mul_right u pos
      have small : r * r ≤ 64 := by have := (mul_size ⟨l, u⟩ ⟨l, u⟩).2; grind
      have sine (n : Nat) (hn : p / 8 + 12 ≤ n) := (waveSum_has (first := 1) hr hr small hn).interval 0
      have cosine (n : Nat) (hn : p / 8 + 12 ≤ n) := (waveSum_has (first := 0) hr (.one p) small hn).interval 0
      simp only [Rat.zpow_zero, Rat.mul_one] at sine cosine
      have ⟨⟨a, b⟩, c, d⟩ := waves_reach small sine cosine
      exact ⟨withinOne_has a b (.inl (sine n hn)), withinOne_has c d (.inl (cosine n hn))⟩
    · exact ⟨sine.within _, cosine.within _⟩

/-! ## The arctangent -/

/-- `tan (2 a)`, from `t = tan a` -/
def tanTwice (t : Rat) : Rat := 2 * t / (1 - t * t)

/-- `tan (8 a)`, from `t = tan a` -/
def tanEightfold (t : Rat) : Rat := tanTwice (tanTwice (tanTwice t))

/-- Of a number `x` the integer `k` and the number `z` from -1 to 1 for which `arctan x = k π/2 + arctan z`: for one that is further from 0 than 1, `z` is
`-1/x`. -/
def arctanParts (x : Rat) : Int × Rat := if sizeOf x ≤ 1 then (0, x) else (if x < 0 then -1 else 1, -1 / x)

private theorem tanTwice_neg (t : Rat) : tanTwice (-t) = -tanTwice t := by
  simp only [tanTwice, Rat.div_def, show -t * -t = t * t by grind]
  grind

private theorem tanEightfold_neg (t : Rat) : tanEightfold (-t) = -tanEightfold t := by simp only [tanEightfold, tanTwice_neg]

private theorem tanTwice_mul {t : Rat} (h0 : 0 ≤ t) (h1 : t < 1) : 0 < 1 - t * t ∧ tanTwice t * (1 - t * t) = 2 * t := by
  have pos : 0 < 1 - t * t := by
    have := Rat.mul_le_mul_of_nonneg_left (Rat.le_of_lt h1) h0
    grind
  exact ⟨pos, Rat.div_mul_cancel (Rat.ne_of_gt pos)⟩

/-- The tangent of twice an angle, for a tangent from 0 to `a`. -/
private theorem tanTwice_le {t a b : Rat} (h0 : 0 ≤ t) (h : t ≤ a) (ha : a < 1) (hb : 0 ≤ b) (hab : 2 * a ≤ b * (1 - a * a)) :
    0 ≤ tanTwice t ∧ tanTwice t ≤ b := by
  have ⟨pos, eq⟩ := tanTwice_mul h0 (Std.lt_of_le_of_lt h ha)
  constructor
  · refine Rat.le_of_mul_le_mul_right (c := 1 - t * t) ?_ pos
    rw [eq]
    grind
  · refine Rat.le_of_mul_le_mul_right (c := 1 - t * t) ?_ pos
    rw [eq]
    have m1 := Rat.mul_le_mul_of_nonneg_left h h0
    have m2 := Rat.mul_le_mul_of_nonneg_right h (Rat.le_trans h0 h)
    have := Rat.mul_le_mul_of_nonneg_left (show 1 - a * a ≤ 1 - t * t by grind) hb
    grind

private theorem tanTwice_steps {t : Rat} (h0 : 0 ≤ t) (h : t ≤ 1 / 8) :
    (0 ≤ tanTwice t ∧ tanTwice t < 1) ∧ (0 ≤ tanTwice (tanTwice t) ∧ tanTwice (tanTwice t) < 1) ∧ 0 ≤ tanEightfold t := by
  have a := tanTwice_le (b := 1 / 3) h0 h (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have b := tanTwice_le (b := 3 / 4) a.1 a.2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have c := tanTwice_le (b := 24 / 7) b.1 b.2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨⟨a.1, Std.lt_of_le_of_lt a.2 (by decide +kernel)⟩, ⟨b.1, Std.lt_of_le_of_lt b.2 (by decide +kernel)⟩, c.1⟩

/-- `z / (1 + √(1 + z²))`, the tangent of half the angle, as `Raster.Real.arctanUnit` has it. -/
private def half (p : Nat) (z : Fixed) : Fixed := z.div p ((Fixed.one p).add (((Fixed.one p).add (z.mul p z)).sqrt p))

/-- A number is not less than what the bounds of a root say from below, and not greater than what they say from above. -/
private theorem root_says {p : Nat} {a : Fixed} {q : Rat} (h : a.Has p q) (h0 : 0 ≤ q) :
    ((a.sqrt p).low : Rat) * (a.sqrt p).low ≤ q * 2 ^ p * 2 ^ p ∧ q * 2 ^ p * 2 ^ p ≤ ((a.sqrt p).high : Rat) * (a.sqrt p).high := by
  have hp : (0 : Rat) ≤ 2 ^ p := Rat.le_of_lt (Rat.pow_pos (by decide))
  constructor
  · show (((a.low.toNat * 2 ^ p).sqrt : Int) : Rat) * (((a.low.toNat * 2 ^ p).sqrt : Int) : Rat) ≤ _
    have := Rat.natCast_le_natCast.mpr (Nat.sqrt_le (a.low.toNat * 2 ^ p))
    rw [Rat.intCast_natCast, ← Rat.natCast_mul]
    refine Rat.le_trans this ?_
    rw [Rat.natCast_mul, Rat.natCast_pow]
    refine Rat.mul_le_mul_of_nonneg_right ?_ hp
    rw [← Rat.intCast_natCast]
    by_cases h' : 0 ≤ a.low
    · rw [Int.toNat_of_nonneg h']
      exact h.1
    · rw [Int.toNat_of_nonpos (by omega)]
      exact Rat.mul_nonneg h0 hp
  · show _ ≤ ((((a.high.toNat * 2 ^ p).sqrt + 1 : Nat) : Int) : Rat) * ((((a.high.toNat * 2 ^ p).sqrt + 1 : Nat) : Int) : Rat)
    have := Rat.natCast_le_natCast.mpr (Nat.le_of_lt (Nat.lt_succ_sqrt (a.high.toNat * 2 ^ p)))
    rw [Rat.intCast_natCast, ← Rat.natCast_mul]
    refine Rat.le_trans ?_ this
    rw [Rat.natCast_mul, Rat.natCast_pow]
    refine Rat.mul_le_mul_of_nonneg_right (Rat.le_trans h.2 ?_) hp
    rw [← Rat.intCast_natCast]
    exact Rat.intCast_le_intCast.mpr (Int.self_le_toNat _)

/-- The divisor of `half`: whichever number the bounds have for `z`, there is one between the bounds of `1 + √(1 + z²)` that is not greater than it, and one
that is not less. -/
private theorem divisor_has {p : Nat} {z : Fixed} {q : Rat} (hz : z.Has p q) :
    let d := (Fixed.one p).add (((Fixed.one p).add (z.mul p z)).sqrt p)
    0 < d.low ∧ (∃ s, 0 ≤ s ∧ s * s ≤ 1 + q * q ∧ d.Has p (1 + s)) ∧ (∃ s, 0 ≤ s ∧ 1 + q * q ≤ s * s ∧ d.Has p (1 + s)) := by
  have pos : (0 : Rat) < 2 ^ p := Rat.pow_pos (by decide)
  have square : 0 ≤ q * q := by have := Rat.mul_nonneg (sizeOf_nonneg q) (sizeOf_nonneg q); unfold sizeOf at this; split at this <;> grind
  have ⟨low, high⟩ := root_says ((Fixed.Has.one p).add (hz.mul hz)) (show 0 ≤ 1 + q * q by grind)
  generalize e : ((Fixed.one p).add (z.mul p z)).sqrt p = a at low high
  have l0 : (0 : Rat) ≤ a.low := by rw [← e]; exact Rat.intCast_le_intCast.mpr (Int.natCast_nonneg _)
  have h0 : (0 : Rat) ≤ a.high := by rw [← e]; exact Rat.intCast_le_intCast.mpr (show (0 : Int) ≤ ((_ + 1 : Nat) : Int) from Int.natCast_nonneg _)
  have order : (a.low : Rat) ≤ a.high := by
    refine Rat.not_lt.mp fun lt => ?_
    have m1 := Rat.mul_lt_mul_of_pos_left lt (show (0 : Rat) < a.low by grind)
    have m2 := Rat.mul_le_mul_of_nonneg_right (Rat.le_of_lt lt) h0
    grind
  have inv : (2 ^ p : Rat)⁻¹ * 2 ^ p = 1 := Rat.inv_mul_cancel _ (Rat.ne_of_gt pos)
  have inv0 : (0 : Rat) ≤ (2 ^ p)⁻¹ := Rat.le_of_lt (Rat.inv_pos.mpr pos)
  have back (n : Rat) : n * (2 ^ p)⁻¹ * 2 ^ p = n := by rw [Rat.mul_assoc, inv, Rat.mul_one]
  have has {n : Rat} (h1 : (a.low : Rat) ≤ n) (h2 : n ≤ a.high) : ((Fixed.one p).add a).Has p (1 + n * (2 ^ p)⁻¹) :=
    (Fixed.Has.one p).add ⟨by rw [back]; exact h1, by rw [back]; exact h2⟩
  refine ⟨?_, ⟨a.low * (2 ^ p)⁻¹, Rat.mul_nonneg l0 inv0, ?_, has Rat.le_refl order⟩,
    ⟨a.high * (2 ^ p)⁻¹, Rat.mul_nonneg h0 inv0, ?_, has order Rat.le_refl⟩⟩
  · have one : (0 : Int) < 2 ^ p := Int.pow_pos (by decide)
    have := Rat.intCast_le_intCast.mp l0
    show 0 < 2 ^ p + a.low
    omega
  · refine Rat.le_of_mul_le_mul_right (c := 2 ^ p * 2 ^ p) ?_ (Rat.mul_pos pos pos)
    have := back a.low
    generalize (a.low : Rat) * (2 ^ p)⁻¹ = s at *
    rw [← this] at low
    grind
  · refine Rat.le_of_mul_le_mul_right (c := 2 ^ p * 2 ^ p) ?_ (Rat.mul_pos pos pos)
    have := back a.high
    generalize (a.high : Rat) * (2 ^ p)⁻¹ = s at *
    rw [← this] at high
    grind

/-- When the bounds have a number that is not less than the tangent of twice an angle, those of the half have one that is not less than that of the angle. -/
private theorem half_above {p : Nat} {z : Fixed} {q t : Rat} (hz : z.Has p q) (h0 : 0 ≤ t) (h1 : t < 1) (h : tanTwice t ≤ q) :
    ∃ r, (half p z).Has p r ∧ t ≤ r := by
  have ⟨pos, ⟨s, s0, hs, hd⟩, _⟩ := divisor_has hz
  refine ⟨_, hz.div hd pos, ?_⟩
  have ⟨tpos, eq⟩ := tanTwice_mul h0 h1
  have le := Rat.mul_le_mul_of_nonneg_right h (Rat.le_of_lt tpos)
  rw [eq] at le
  have spos : 0 < 1 + s := by grind
  refine Rat.le_of_mul_le_mul_right (c := 1 + s) ?_ spos
  rw [Rat.div_mul_cancel (Rat.ne_of_gt spos)]
  -- With `t s > q - t` it is `t² s² > (q - t)²`, but that is not less than `t² (1 + q²)`.
  refine Rat.not_lt.mp fun far => ?_
  have q0 : t ≤ q := by
    refine Rat.not_lt.mp fun lt => ?_
    have := Rat.mul_le_mul_of_nonneg_right (Rat.le_of_lt lt) (Rat.le_of_lt tpos)
    have := Rat.mul_nonneg (Rat.mul_nonneg h0 h0) h0
    have zero : t = 0 := by grind
    rw [zero] at le lt
    grind
  have m1 := Rat.mul_le_mul_of_nonneg_left hs (Rat.mul_nonneg h0 h0)
  have m2 := Rat.mul_le_mul_of_nonneg_left (show q - t ≤ t * s by grind) (show 0 ≤ q - t by grind)
  have m3 := Rat.mul_lt_mul_of_pos_right (show q - t < t * s by grind) (show 0 < t * s by grind)
  have m4 := Rat.mul_le_mul_of_nonneg_left le (show 0 ≤ q by grind)
  grind

/-- And when they have one that is not greater. -/
private theorem half_below {p : Nat} {z : Fixed} {q t : Rat} (hz : z.Has p q) (q0 : 0 ≤ q) (h0 : 0 ≤ t) (h1 : t < 1) (h : q ≤ tanTwice t) :
    ∃ r, (half p z).Has p r ∧ 0 ≤ r ∧ r ≤ t := by
  have ⟨pos, _, ⟨s, s0, hs, hd⟩⟩ := divisor_has hz
  have ⟨tpos, eq⟩ := tanTwice_mul h0 h1
  have le := Rat.mul_le_mul_of_nonneg_right h (Rat.le_of_lt tpos)
  rw [eq] at le
  have spos : 0 < 1 + s := by grind
  refine ⟨_, hz.div hd pos, ?_, ?_⟩
  · rw [Rat.div_def]
    exact Rat.mul_nonneg q0 (Rat.le_of_lt (Rat.inv_pos.mpr spos))
  refine Rat.le_of_mul_le_mul_right (c := 1 + s) ?_ spos
  rw [Rat.div_mul_cancel (Rat.ne_of_gt spos)]
  refine Rat.not_lt.mp fun far => ?_
  have ts := Rat.mul_nonneg h0 s0
  have m1 := Rat.mul_le_mul_of_nonneg_left hs (Rat.mul_nonneg h0 h0)
  have m2 := Rat.mul_le_mul_of_nonneg_left (show t * s ≤ q - t by grind) ts
  have m3 := Rat.mul_lt_mul_of_pos_right (show t * s < q - t by grind) (show 0 < q - t by grind)
  have m4 := Rat.mul_le_mul_of_nonneg_left le q0
  grind

private theorem oddTerm_neg (t : Rat) (n : Nat) : sumOf (oddTerm true (-t) (-t * -t)) n = -sumOf (oddTerm true t (t * t)) n := by
  have power (k : Nat) : oddPower (-t) (t * t) k = -oddPower t (t * t) k := by
    induction k with
    | zero => rfl
    | succ k ih => simp only [oddPower, ih]; grind
  rw [show -t * -t = t * t by grind, show -sumOf (oddTerm true t (t * t)) n = sumOf (oddTerm true t (t * t)) n * -1 by grind, ← sumOf_mul]
  refine sumOf_congr fun k _ => ?_
  simp only [oddTerm, power, Rat.div_def]
  split <;> grind

/-- The sums of the arctangent rise with the number. -/
private theorem arctan_rises {t u : Rat} (h0 : 0 ≤ t) (h : t ≤ u) (small : 2 * (u * u) ≤ 1) (n : Nat) :
    sumOf (oddTerm true t (t * t)) n ≤ sumOf (oddTerm true u (u * u)) n := by
  have u0 := Rat.le_trans h0 h
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact Rat.le_refl
  let most : Nat → Rat := oddPower (u - t) (u * u)
  have most0 (k : Nat) : 0 ≤ most k := oddPower_nonneg (by grind) (Rat.mul_nonneg u0 u0) k
  have powers (k : Nat) : (0 ≤ oddPower t (t * t) k ∧ (u - t) * oddPower u (u * u) k = u * most k) ∧
      oddPower t (t * t) k ≤ oddPower u (u * u) k ∧ oddPower u (u * u) k - oddPower t (t * t) k ≤ (2 * k + 1 : Nat) * most k := by
    have t0 := oddPower_nonneg h0 (Rat.mul_nonneg h0 h0) k
    induction k with
    | zero =>
      have one : ((2 * 0 + 1 : Nat) : Rat) = 1 := rfl
      exact ⟨⟨h0, by simp only [oddPower, most]; grind⟩, h, by simp only [oddPower, most, one]; grind⟩
    | succ k ih =>
      have t0' := oddPower_nonneg h0 (Rat.mul_nonneg h0 h0) k
      have ⟨⟨_, same⟩, a, b⟩ := ih t0'
      have cast : ((2 * (k + 1) + 1 : Nat) : Rat) = ((2 * k + 1 : Nat) : Rat) + 2 := by rw [show 2 * (k + 1) + 1 = 2 * k + 1 + 2 by omega, Rat.natCast_add]; rfl
      have squares : t * t ≤ u * u := Rat.le_trans (Rat.mul_le_mul_of_nonneg_left h h0) (Rat.mul_le_mul_of_nonneg_right h u0)
      have next : most (k + 1) = most k * (u * u) := rfl
      rw [cast, next]
      simp only [oddPower] at t0 ⊢
      generalize oddPower t (t * t) k = v at *
      generalize oddPower u (u * u) k = w at *
      generalize most k = m at *
      generalize ((2 * k + 1 : Nat) : Rat) = c at *
      have m1 := Rat.mul_le_mul_of_nonneg_left squares t0'
      have m2 := Rat.mul_le_mul_of_nonneg_right a (Rat.mul_nonneg u0 u0)
      have m3 := Rat.mul_le_mul_of_nonneg_right b (Rat.mul_nonneg u0 u0)
      -- `v (u² - t²) ≤ w (u - t) 2 u`
      have m4 := Rat.mul_le_mul_of_nonneg_right a (Rat.mul_nonneg (show 0 ≤ u - t by grind) (show 0 ≤ u + t by grind))
      have m5 := Rat.mul_le_mul_of_nonneg_left (show u + t ≤ 2 * u by grind) (Rat.mul_nonneg (Rat.le_trans t0' a) (show 0 ≤ u - t by grind))
      have m6 : w * (u - t) * (2 * u) = 2 * (m * (u * u)) := by rw [show w * (u - t) * (2 * u) = (u - t) * w * (2 * u) by grind, same]; grind
      exact ⟨⟨t0, by grind⟩, by grind, by grind⟩
  have near := (sumOf_near (term := fun k => oddTerm true u (u * u) k - oddTerm true t (t * t) k) (most := most) (count := 1)
    (fun k _ => ⟨most0 k, ?_⟩) (fun k _ => ?_) hn).1
  · rw [sumOf_sub, sumOf_sub] at near
    have one (q : Rat) : oddTerm true q (q * q) 0 = q := by simp [oddTerm, oddPower, Rat.div_def, show (1 : Rat)⁻¹ = 1 from by decide +kernel]
    have next : most 1 = (u - t) * (u * u) := rfl
    simp only [sumOf, one, next] at near
    have := Rat.mul_le_mul_of_nonneg_left small (show 0 ≤ u - t by grind)
    grind
  · have := Rat.mul_le_mul_of_nonneg_left small (most0 k)
    show 2 * (most k * (u * u)) ≤ most k
    grind
  · have ⟨_, a, b⟩ := powers k
    have pos : (0 : Rat) < (2 * k + 1 : Nat) := Rat.natCast_pos.mpr (by omega)
    have low : 0 ≤ (oddPower u (u * u) k - oddPower t (t * t) k) / (2 * k + 1 : Nat) := div_nonneg (by grind) _
    have high : (oddPower u (u * u) k - oddPower t (t * t) k) / (2 * k + 1 : Nat) ≤ most k := by
      refine Rat.le_of_mul_le_mul_right (c := ((2 * k + 1 : Nat) : Rat)) ?_ pos
      rw [Rat.div_mul_cancel (Rat.ne_of_gt pos), Rat.mul_comm (most k)]
      exact b
    have := most0 k
    simp only [oddTerm, Rat.div_def] at low high ⊢
    split <;> constructor <;> grind

/-- The bounds of the arctangent of a number from 0 to 1 have one that is not greater than eight times that of `t`, when the number is not greater than the
tangent of the eightfold angle; and one that is not less, when that is not less. -/
private theorem arctanUnit_near {p : Nat} {z : Fixed} {q t : Rat} (hz : z.Has p q) (q0 : 0 ≤ q) (q1 : q ≤ 1)
    (h0 : 0 ≤ t) (h8 : t ≤ 1 / 8) {n : Nat} (hn : p / 4 + 2 ≤ n) :
    (q ≤ tanEightfold t → ∃ r, (arctanUnit p z).Has p r ∧ r ≤ 8 * sumOf (oddTerm true t (t * t)) n) ∧
      (tanEightfold t ≤ q → ∃ r, (arctanUnit p z).Has p r ∧ 8 * sumOf (oddTerm true t (t * t)) n ≤ r) := by
  have below {t : Rat} (h0 : 0 ≤ t) (h8 : t ≤ 1 / 8) (h : q ≤ tanEightfold t) : ∃ r, (half p (half p (half p z))).Has p r ∧ 0 ≤ r ∧ r ≤ t := by
    have ⟨a, b, _⟩ := tanTwice_steps h0 h8
    have ⟨r, h1, r0, h2⟩ := half_below hz q0 b.1 b.2 h
    have ⟨s, h1, s0, h2⟩ := half_below h1 r0 a.1 a.2 h2
    exact half_below h1 s0 h0 (Std.lt_of_le_of_lt h8 (by decide +kernel)) h2
  have series {r : Rat} (h : (half p (half p (half p z))).Has p r) (r0 : 0 ≤ r) (r8 : r ≤ 1 / 8) :
      (arctanUnit p z).Has p (8 * sumOf (oddTerm true r (r * r)) n) := by
    have small : r * r ≤ 1 / 8 * (1 / 8) := Rat.le_trans (Rat.mul_le_mul_of_nonneg_left r8 r0) (Rat.mul_le_mul_of_nonneg_right r8 (by decide +kernel))
    exact (oddSum_has h r0 (Rat.le_trans (Rat.mul_le_mul_of_nonneg_left small (by decide)) (by decide +kernel)) hn).timesInt 8
  have small : 2 * (t * t) ≤ 1 := by
    have : t * t ≤ 1 / 8 * (1 / 8) := Rat.le_trans (Rat.mul_le_mul_of_nonneg_left h8 h0) (Rat.mul_le_mul_of_nonneg_right h8 (by decide +kernel))
    exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_left this (by decide)) (by decide +kernel)
  constructor <;> intro h
  · have ⟨r, has, r0, le⟩ := below h0 h8 h
    exact ⟨_, series has r0 (Rat.le_trans le h8), Rat.mul_le_mul_of_nonneg_left (arctan_rises r0 le small n) (by decide)⟩
  · -- A number between the bounds that is not less than `t`, but is still small: one from below is not greater than 1/8.
    have ⟨l, hasl, l0, l8⟩ := below (t := 1 / 8) (by decide +kernel) Rat.le_refl (Rat.le_trans q1 (by decide +kernel))
    have ⟨a, b, _⟩ := tanTwice_steps h0 h8
    have ⟨r, h1, h2⟩ := half_above hz b.1 b.2 h
    have ⟨s, h1, h2⟩ := half_above h1 a.1 a.2 h2
    have ⟨r, has, le⟩ := half_above h1 h0 (Std.lt_of_le_of_lt h8 (by decide +kernel)) h2
    by_cases order : t ≤ l
    · have lsmall : l * l ≤ 1 / 8 * (1 / 8) := Rat.le_trans (Rat.mul_le_mul_of_nonneg_left l8 l0) (Rat.mul_le_mul_of_nonneg_right l8 (by decide +kernel))
      exact ⟨_, series hasl l0 l8, Rat.mul_le_mul_of_nonneg_left
        (arctan_rises h0 order (Rat.le_trans (Rat.mul_le_mul_of_nonneg_left lsmall (by decide)) (by decide +kernel)) n) (by decide)⟩
    · have hp : (0 : Rat) ≤ 2 ^ p := Rat.le_of_lt (Rat.pow_pos (by decide))
      have between : (half p (half p (half p z))).Has p t :=
        ⟨Rat.le_trans hasl.1 (Rat.mul_le_mul_of_nonneg_right (Rat.le_of_lt (Rat.not_le.mp order)) hp),
          Rat.le_trans (Rat.mul_le_mul_of_nonneg_right le hp) has.2⟩
      exact ⟨_, series between h0 h8, Rat.le_refl⟩

private theorem inv_neg (q : Rat) : (-q)⁻¹ = -q⁻¹ := by grind

private theorem tanEightfold_pos {t : Rat} (h0 : 0 < t) (h8 : t ≤ 1 / 8) : 0 < tanEightfold t := by
  have ⟨a, b, _⟩ := tanTwice_steps (Rat.le_of_lt h0) h8
  have pos {t : Rat} (h0 : 0 < t) (h1 : t < 1) : 0 < tanTwice t := by
    have ⟨pos, _⟩ := tanTwice_mul (Rat.le_of_lt h0) h1
    rw [tanTwice, Rat.div_def]
    exact Rat.mul_pos (by grind) (Rat.inv_pos.mpr pos)
  exact pos (pos (pos h0 (Std.lt_of_le_of_lt h8 (by decide +kernel))) a.2) b.2

/-- The same for a number `t` with any sign. -/
private theorem arctanUnit_signed {p : Nat} {z : Fixed} {q t : Rat} (hz : z.Has p q) (q0 : 0 < q) (q1 : q ≤ 1)
    (low : -1 / 8 ≤ t) (high : t ≤ 1 / 8) {n : Nat}
    (hn : p / 4 + 2 ≤ n) : (q ≤ tanEightfold t → ∃ r, (arctanUnit p z).Has p r ∧ r ≤ 8 * sumOf (oddTerm true t (t * t)) n) ∧
      (tanEightfold t ≤ q → ∃ r, (arctanUnit p z).Has p r ∧ 8 * sumOf (oddTerm true t (t * t)) n ≤ r) := by
  by_cases h0 : 0 ≤ t
  · exact arctanUnit_near hz (Rat.le_of_lt q0) q1 h0 high hn
  · have low : -t ≤ 1 / 8 := by grind
    have other : 0 ≤ -t := by grind
    have sign := (tanTwice_steps other low).2.2
    rw [tanEightfold_neg] at sign
    constructor <;> intro h
    · grind
    · have ⟨r, has, le⟩ := (arctanUnit_near hz (Rat.le_of_lt q0) q1 (Rat.le_refl (a := 0)) (by decide +kernel) hn).2
        (Rat.le_trans (by decide +kernel) (Rat.le_of_lt q0))
      have small : 2 * (-t * -t) ≤ 1 := by
        have : -t * -t ≤ 1 / 8 * (1 / 8) := Rat.le_trans (Rat.mul_le_mul_of_nonneg_left low other) (Rat.mul_le_mul_of_nonneg_right low (by decide +kernel))
        exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_left this (by decide)) (by decide +kernel)
      have rises := arctan_rises (Rat.le_refl (a := 0)) other small n
      have zero := oddTerm_neg 0 n
      rw [oddTerm_neg] at rises
      rw [show (-0 : Rat) = 0 by decide +kernel] at zero
      exact ⟨r, has, by grind⟩

private theorem arctan_eq (p : Nat) {x : Dyadic} (hx : x ≠ 0) :
    let acute := if abs x ≤ 1 then arctanUnit p (.ofInterval p (quotient (p + 8) (abs x) 1)) else
      ((pi p).overNat 2).sub (arctanUnit p (.ofInterval p (quotient (p + 8) 1 (abs x))))
    arctan p x = (if x < 0 then acute.neg else acute).interval p := by
  have one : abs 1 = 1 := by decide +kernel
  have positive : ¬((1 : Dyadic) < 0) := by decide +kernel
  simp only [arctan, arctan2, hx, one, positive, and_false, ite_false, Option.getD_some]

/-- spec 065 FR5: the bounds of `arctan x` are around `k c / 2 + 8 arctan t`, by the sums of the series of `arctan t`, for every `c` that can be π by its
bounds: `arctan x` is `k π/2 + arctan z`, and a `t` whose eightfold angle has a tangent that is not less than `z` gives a sum that is not below the lower
bound, and one for which it is not greater a sum that is not above the upper one. The number itself, `tan (arctan z / 8)`, is seldom a fraction; by
`arctan_arguments` there are fractions on both sides of it that are as close to each other as one likes. -/
theorem arctan_has {p : Nat} {x : Dyadic} {c t : Rat} (hc : (pi p).Has p c) (low : -1 / 8 ≤ t) (high : t ≤ 1 / 8) {n : Nat} (hn : p / 4 + 2 ≤ n) :
    let (k, z) := arctanParts x.toRat
    let angle := k * (c / 2) + 8 * sumOf (oddTerm true t (t * t)) n
    (z ≤ tanEightfold t → (arctan p x).low.toRat ≤ angle) ∧ (tanEightfold t ≤ z → angle ≤ (arctan p x).high.toRat) := by
  have zero : (0 : Dyadic).toRat = 0 := rfl
  have one : (1 : Dyadic).toRat = 1 := rfl
  have c0 : ((0 : Int) : Rat) = 0 := rfl
  have c1 : ((1 : Int) : Rat) = 1 := rfl
  have c1' : ((-1 : Int) : Rat) = -1 := rfl
  have c2 : ((2 : Nat) : Rat) = 2 := rfl
  have low' : -1 / 8 ≤ -t := by grind
  have high' : -t ≤ 1 / 8 := by grind
  have ends {a : Fixed} {q : Rat} (h : a.Has p q) : (a.interval p).low.toRat ≤ q ∧ q ≤ (a.interval p).high.toRat := by
    have := h.interval 0
    rwa [Rat.zpow_zero, Rat.mul_one] at this
  have quarter := hc.overNat (n := 2) (by decide)
  rw [c2] at quarter
  by_cases hx : x = 0
  · subst hx
    -- The bounds are both 0, and `t` has the sign that its eightfold tangent has.
    have parts : arctanParts (0 : Dyadic).toRat = (0, 0) := by decide +kernel
    have bounds : arctan p 0 = .point 0 := by simp [arctan]
    have none_ := oddTerm_neg 0 n
    rw [show (-0 : Rat) = 0 by decide +kernel] at none_
    have half {u : Rat} (h : u ≤ 1 / 8) (h0 : 0 ≤ u) : 2 * (u * u) ≤ 1 := by
      have : u * u ≤ 1 / 8 * (1 / 8) := Rat.le_trans (Rat.mul_le_mul_of_nonneg_left h h0) (Rat.mul_le_mul_of_nonneg_right h (by decide +kernel))
      exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_left this (by decide)) (by decide +kernel)
    rw [parts, bounds]
    simp only [Interval.point, zero, c0]
    constructor <;> intro h
    · have h0 : 0 ≤ t := by
        refine Rat.not_lt.mp fun lt => ?_
        have := tanEightfold_pos (t := -t) (by grind) high'
        rw [tanEightfold_neg] at this
        grind
      have := arctan_rises Rat.le_refl h0 (half high h0) n
      grind
    · have h0 : 0 ≤ -t := by
        refine Rat.not_lt.mp fun lt => ?_
        have := tanEightfold_pos (t := t) (by grind) high
        grind
      have := arctan_rises Rat.le_refl h0 (half high' h0) n
      rw [oddTerm_neg] at this
      grind
  have size0 : x.toRat ≠ 0 := by rw [ne_eq, Dyadic.toRat_eq_zero_iff]; exact hx
  have absx := toRat_abs x
  have within : abs x ≤ 1 ↔ sizeOf x.toRat ≤ 1 := by rw [← absx, ← one, Dyadic.toRat_le_toRat_iff]
  have negative : x < 0 ↔ x.toRat < 0 := by rw [← zero, Dyadic.toRat_lt_toRat_iff]
  rw [arctan_eq p hx]
  simp only [within, negative, arctanParts]
  by_cases small : sizeOf x.toRat ≤ 1
  · have hz := Fixed.Has.ofInterval (p := p) (quotient_has (p + 8) (abs x) (b := 1) (by decide +kernel))
    rw [absx, one, show sizeOf x.toRat / 1 = sizeOf x.toRat by rw [Rat.div_def, show (1 : Rat)⁻¹ = 1 by decide +kernel, Rat.mul_one]] at hz
    have pos : 0 < sizeOf x.toRat := by unfold sizeOf; split <;> grind
    have plus := arctanUnit_signed hz pos small low high hn
    have minus := arctanUnit_signed hz pos small low' high' hn
    rw [oddTerm_neg, tanEightfold_neg] at minus
    simp only [small, ite_true, c0]
    by_cases sign : x.toRat < 0
    · simp only [sign, ite_true]
      have same : sizeOf x.toRat = -x.toRat := by simp only [sizeOf, sign, ite_true]
      rw [same] at minus
      constructor <;> intro h
      · have ⟨r, has, le⟩ := minus.2 (by grind)
        have := (ends has.neg).1
        grind
      · have ⟨r, has, le⟩ := minus.1 (by grind)
        have := (ends has.neg).2
        grind
    · simp only [sign, ite_false]
      have same : sizeOf x.toRat = x.toRat := by simp only [sizeOf, sign, ite_false]
      rw [same] at plus
      constructor <;> intro h
      · have ⟨r, has, le⟩ := plus.1 h
        have := (ends has).1
        grind
      · have ⟨r, has, le⟩ := plus.2 h
        have := (ends has).2
        grind
  · have large : 0 < sizeOf x.toRat := by grind
    have hz := Fixed.Has.ofInterval (p := p) (quotient_has (p + 8) 1 (b := abs x) (fun e => by rw [e, zero] at absx; grind))
    rw [absx, one] at hz
    have pos : 0 < 1 / sizeOf x.toRat := by rw [Rat.div_def, Rat.one_mul]; exact Rat.inv_pos.mpr large
    have less : 1 / sizeOf x.toRat ≤ 1 := by
      refine Rat.le_of_mul_le_mul_right (c := sizeOf x.toRat) ?_ large
      rw [Rat.div_mul_cancel (Rat.ne_of_gt large)]
      grind
    have plus := arctanUnit_signed hz pos less low high hn
    have minus := arctanUnit_signed hz pos less low' high' hn
    rw [oddTerm_neg, tanEightfold_neg] at minus
    simp only [small, ite_false]
    by_cases sign : x.toRat < 0
    · simp only [sign, ite_true, c1']
      have same : 1 / sizeOf x.toRat = -1 / x.toRat := by simp only [sizeOf, sign, ite_true, Rat.div_def, inv_neg]; grind
      rw [same] at plus
      constructor <;> intro h
      · have ⟨r, has, le⟩ := plus.1 h
        have := (ends (quarter.sub has).neg).1
        grind
      · have ⟨r, has, le⟩ := plus.2 h
        have := (ends (quarter.sub has).neg).2
        grind
    · simp only [sign, ite_false, c1]
      have same : 1 / sizeOf x.toRat = -(-1 / x.toRat) := by simp only [sizeOf, sign, ite_false, Rat.div_def]; grind
      rw [same] at minus
      constructor <;> intro h
      · have ⟨r, has, le⟩ := minus.2 (by grind)
        have := (ends (quarter.sub has)).1
        grind
      · have ⟨r, has, le⟩ := minus.1 (by grind)
        have := (ends (quarter.sub has)).2
        grind

/-- spec 065 FR5: when `t` is exactly the tangent of an eighth of the angle, the bounds have the number. -/
theorem arctan_has_exact {p : Nat} {x : Dyadic} {c t : Rat} (hc : (pi p).Has p c) (low : -1 / 8 ≤ t) (high : t ≤ 1 / 8)
    (exact_ : tanEightfold t = (arctanParts x.toRat).2) {n : Nat} (hn : p / 4 + 2 ≤ n) :
    (arctan p x).Has ((arctanParts x.toRat).1 * (c / 2) + 8 * sumOf (oddTerm true t (t * t)) n) :=
  have both := arctan_has (x := x) hc low high hn
  ⟨both.1 (exact_ ▸ Rat.le_refl), both.2 (exact_ ▸ Rat.le_refl)⟩

private theorem arctanParts_within (x : Rat) : -1 ≤ (arctanParts x).2 ∧ (arctanParts x).2 ≤ 1 := by
  unfold arctanParts
  split
  · have := le_sizeOf x
    constructor <;> grind
  · rename_i large
    have pos : 0 < sizeOf x := by grind
    have less : (sizeOf x)⁻¹ ≤ 1 := by
      refine Rat.le_of_mul_le_mul_right (c := sizeOf x) ?_ pos
      rw [Rat.inv_mul_cancel _ (Rat.ne_of_gt pos)]
      grind
    have more := Rat.le_of_lt (Rat.inv_pos.mpr pos)
    simp only [Rat.div_def]
    unfold sizeOf at less more
    split at less <;> simp only [*, ite_true, ite_false, inv_neg] at more less <;> constructor <;> grind

/-- spec 065 FR5: the numbers `t` that `arctan_has` speaks of are there for every `x`, on both sides and as close to each other as one likes. -/
theorem arctan_arguments (x : Rat) {near : Rat} (hn : 0 < near) :
    ∃ t u : Rat, -1 / 8 ≤ t ∧ t ≤ u ∧ u ≤ 1 / 8 ∧ u - t ≤ near ∧
      tanEightfold t ≤ (arctanParts x).2 ∧ (arctanParts x).2 ≤ tanEightfold u := by
  have ⟨low, high⟩ := arctanParts_within x
  generalize (arctanParts x).2 = z at *
  have halved (n : Nat) : ∃ t u : Rat, -1 / 8 ≤ t ∧ t ≤ u ∧ u ≤ 1 / 8 ∧ (n + 1 : Nat) * (u - t) ≤ 1 ∧
      tanEightfold t ≤ z ∧ z ≤ tanEightfold u := by
    induction n with
    | zero => exact ⟨-1 / 8, 1 / 8, Rat.le_refl, by decide +kernel, Rat.le_refl, by decide +kernel,
        Rat.le_trans (by decide +kernel) low, Rat.le_trans high (by decide +kernel)⟩
    | succ n ih =>
      have ⟨t, u, h1, h2, h3, h4, h5, h6⟩ := ih
      have some_ : (0 : Rat) ≤ n := Rat.natCast_nonneg
      have a := Rat.mul_nonneg some_ (show 0 ≤ u - t by grind)
      have one : ((1 : Nat) : Rat) = 1 := rfl
      simp only [Rat.natCast_add, one] at h4 ⊢
      rcases Std.le_total (a := tanEightfold ((t + u) / 2)) (b := z) with h | h
      · exact ⟨(t + u) / 2, u, by grind, by grind, h3, by grind, h, h6⟩
      · exact ⟨t, (t + u) / 2, h1, by grind, by grind, by grind, h5, h⟩
  have ⟨t, u, h1, h2, h3, h4, h5, h6⟩ := halved near⁻¹.ceil.toNat
  refine ⟨t, u, h1, h2, h3, ?_, h5, h6⟩
  have a := Rat.le_ceil (x := near⁻¹)
  have b := Rat.intCast_le_intCast.mpr (Int.self_le_toNat near⁻¹.ceil)
  rw [Rat.intCast_natCast] at b
  have one : ((1 : Nat) : Rat) = 1 := rfl
  rw [Rat.natCast_add, one] at h4
  have m := Rat.mul_le_mul_of_nonneg_right (show near⁻¹ ≤ near⁻¹.ceil.toNat + 1 by grind) (show 0 ≤ u - t by grind)
  have k := Rat.mul_le_mul_of_nonneg_right (Rat.le_trans m h4) (Rat.le_of_lt hn)
  have cancel : near⁻¹ * near = 1 := Rat.inv_mul_cancel _ (Rat.ne_of_gt hn)
  grind

end Raster.Real
