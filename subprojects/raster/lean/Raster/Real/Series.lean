import Raster.Real.Fixed

/-!
# Sums of series

The exponential function, the logarithm, the arctangent, the sine and the cosine of small numbers, as sums of series. What a sum leaves out is not more
than twice the next term, for every term from there on is at most half of the one before it, and so much is added to the bounds.

Lean's library has no real numbers. So the theorems speak of the sums of more and more terms: from some number of terms on, all of them are between the
bounds, and so is what they come to, which is the number that the series is written for.
-/

namespace Raster.Real

/-- The sum of the terms with the numbers below `count`. -/
def sumOf (term : Nat → Rat) : (count : Nat) → Rat
  | 0 => 0
  | k + 1 => sumOf term k + term k

/-- When the terms from one number on are not greater than some that halve, all sums from there on are as close as twice the first of these. -/
theorem sumOf_near {term most : Nat → Rat} {count : Nat} (halves : ∀ k, count ≤ k → 0 ≤ most k ∧ 2 * most (k + 1) ≤ most k)
    (small : ∀ k, count ≤ k → -most k ≤ term k ∧ term k ≤ most k) {n : Nat} (hn : count ≤ n) :
    sumOf term count - 2 * most count ≤ sumOf term n ∧ sumOf term n ≤ sumOf term count + 2 * most count := by
  have all : sumOf term count - 2 * most count ≤ sumOf term n - 2 * most n ∧ sumOf term n + 2 * most n ≤ sumOf term count + 2 * most count := by
    induction n with
    | zero =>
      obtain rfl : count = 0 := by omega
      exact ⟨Rat.le_refl, Rat.le_refl⟩
    | succ n ih =>
      by_cases h : count ≤ n
      · have := ih h
        have := halves n h
        have := small n h
        simp only [sumOf]
        grind
      · obtain rfl : count = n + 1 := by omega
        exact ⟨Rat.le_refl, Rat.le_refl⟩
  have := (halves n hn).1
  grind

/-- When no term from one number on is negative, no sum from there on is less. -/
theorem sumOf_rises {term : Nat → Rat} {count : Nat} (positive : ∀ k, count ≤ k → 0 ≤ term k) {n : Nat} (hn : count ≤ n) :
    sumOf term count ≤ sumOf term n := by
  induction n with
  | zero =>
    obtain rfl : count = 0 := by omega
    exact Rat.le_refl
  | succ n ih =>
    by_cases h : count ≤ n
    · have := ih h
      have := positive n h
      simp only [sumOf]
      grind
    · obtain rfl : count = n + 1 := by omega
      exact Rat.le_refl

/-- Bounds of what the sums of some terms come to, from bounds of one of them and of what is not less than the next term. -/
def Fixed.withRest (sum next : Fixed) : Fixed := sum.widen (2 * max next.high 0)

theorem Fixed.Has.withRest {p : Nat} {sum next : Fixed} {term most : Nat → Rat} {count : Nat} (hs : sum.Has p (sumOf term count))
    (hm : next.Has p (most count)) (halves : ∀ k, count ≤ k → 0 ≤ most k ∧ 2 * most (k + 1) ≤ most k)
    (small : ∀ k, count ≤ k → -most k ≤ term k ∧ term k ≤ most k) {n : Nat} (hn : count ≤ n) : (sum.withRest next).Has p (sumOf term n) := by
  have ⟨low, high⟩ := sumOf_near halves small hn
  have hp : (0 : Rat) ≤ 2 ^ p := Rat.le_of_lt (Rat.pow_pos (by decide))
  have low := Rat.mul_le_mul_of_nonneg_right low hp
  have high := Rat.mul_le_mul_of_nonneg_right high hp
  have top : (next.high : Rat) ≤ ((max next.high 0 : Int) : Rat) := Rat.intCast_le_intCast.mpr (Int.le_max_left ..)
  have next := hm.2
  simp only [Fixed.withRest, Fixed.Has, Fixed.widen, Rat.intCast_add, Rat.intCast_sub, Rat.intCast_mul] at hs ⊢
  have two : ((2 : Int) : Rat) = 2 := rfl
  rw [two]
  generalize (2 : Rat) ^ p = t at *
  constructor <;> grind

/-! ## The exponential function -/

/-- `xᵏ / k!` -/
def expTerm (x : Rat) : Nat → Rat
  | 0 => 1
  | k + 1 => expTerm x k * x / (k + 1 : Nat)

/-- The sum of `count` more terms of `1 + x + x²/2! + x³/3! + …`, from the one with number `k` on, which is `term`; and the next one. -/
def powers (p : Nat) (x : Fixed) : (count k : Nat) → (term sum : Fixed) → Fixed × Fixed
  | 0, _, term, sum => (sum, term)
  | n + 1, k, term, sum => powers p x n (k + 1) ((term.mul p x).overNat (k + 1)) (sum.add term)

theorem powers_has {p : Nat} {x : Fixed} {q : Rat} (hx : x.Has p q) (count : Nat) {k : Nat} {term sum : Fixed} (ht : term.Has p (expTerm q k))
    (hs : sum.Has p (sumOf (expTerm q) k)) :
    (powers p x count k term sum).1.Has p (sumOf (expTerm q) (k + count)) ∧ (powers p x count k term sum).2.Has p (expTerm q (k + count)) := by
  induction count generalizing k term sum with
  | zero => exact ⟨hs, ht⟩
  | succ n ih =>
    have := ih (k := k + 1) ((ht.mul hx).overNat (Nat.succ_pos k)) (hs.add ht)
    rwa [show k + 1 + n = k + (n + 1) by omega] at this

/-- The exponential of a number from 0 to 4. -/
def expSmall (p : Nat) (x : Fixed) : Fixed :=
  let (sum, next) := powers p x (p / 5 + 8) 0 (.one p) ⟨0, 0⟩
  sum.withRest next

theorem div_nonneg {a : Rat} (ha : 0 ≤ a) (n : Nat) : 0 ≤ a / n := by
  rw [Rat.div_def]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact Rat.mul_nonneg ha (by rw [show ((0 : Nat) : Rat) = 0 from rfl, Rat.inv_zero]; exact Rat.le_refl)
  · exact Rat.mul_nonneg ha (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr hn)))

theorem expTerm_nonneg {x : Rat} (hx : 0 ≤ x) (k : Nat) : 0 ≤ expTerm x k := by
  induction k with
  | zero => exact Rat.natCast_nonneg (a := 1)
  | succ k ih => exact div_nonneg (Rat.mul_nonneg ih hx) (k + 1)

/-- `a / n` is at most half of `b`, when `2 a` is at most `n b`. -/
theorem twice_div_le {a b : Rat} {n : Nat} (hn : 0 < n) (h : 2 * a ≤ n * b) : 2 * (a / n) ≤ b := by
  have pos : (0 : Rat) < n := Rat.natCast_pos.mpr hn
  refine Rat.le_of_mul_le_mul_right (c := n) ?_ pos
  rw [Rat.mul_assoc, Rat.div_mul_cancel (Rat.ne_of_gt pos), Rat.mul_comm b]
  exact h

/-- spec 065 FR5: from some number of terms on, the sums of `1 + x + x²/2! + …` are between the bounds. -/
theorem expSmall_has {p : Nat} {x : Fixed} {q : Rat} (hx : x.Has p q) (h0 : 0 ≤ q) (h4 : q ≤ 4) {n : Nat} (hn : p / 5 + 8 ≤ n) :
    (expSmall p x).Has p (sumOf (expTerm q) n) := by
  have ⟨hs, ht⟩ := powers_has hx (p / 5 + 8) (k := 0) (.one p) (.zero p)
  rw [Nat.zero_add] at hs ht
  refine Fixed.Has.withRest hs ht (fun k hk => ⟨expTerm_nonneg h0 k, ?_⟩) (fun k _ => ?_) hn
  · refine twice_div_le (Nat.succ_pos k) ?_
    have nonneg := expTerm_nonneg h0 k
    have h8 : (8 : Rat) ≤ (k + 1 : Nat) := Rat.natCast_le_natCast.mpr (show 8 ≤ k + 1 by omega)
    have a := Rat.mul_le_mul_of_nonneg_left h4 nonneg
    have b := Rat.mul_le_mul_of_nonneg_right h8 nonneg
    grind
  · have := expTerm_nonneg h0 k
    exact ⟨by grind, Rat.le_refl⟩

/-! ## The arctangent and its like with one sign for all terms -/

/-- `z^(2k+1)`, for the square of `z` -/
def oddPower (z square : Rat) : Nat → Rat
  | 0 => z
  | k + 1 => oddPower z square k * square

/-- `z^(2k+1) / (2k+1)`, with a sign that changes if so -/
def oddTerm (alternates : Bool) (z square : Rat) (k : Nat) : Rat :=
  if alternates ∧ k % 2 = 1 then -(oddPower z square k / (2 * k + 1 : Nat)) else oddPower z square k / (2 * k + 1 : Nat)

/-- The sum of `z^(2k+1) / (2k+1)`, with one sign for all of them (`artanh z`) or with a sign that changes (`arctan z`), and the first power that
is not in it. -/
def oddPowers (p : Nat) (square : Fixed) (alternates : Bool) : (count k : Nat) → (power sum : Fixed) → Fixed × Fixed
  | 0, _, power, sum => (sum, power)
  | n + 1, k, power, sum =>
    let term := power.overNat (2 * k + 1)
    oddPowers p square alternates n (k + 1) (power.mul p square) (if alternates ∧ k % 2 = 1 then sum.sub term else sum.add term)

theorem oddPowers_has {p : Nat} {square : Fixed} {z s : Rat} {alternates : Bool} (hq : square.Has p s) (count : Nat) {k : Nat} {power sum : Fixed}
    (ht : power.Has p (oddPower z s k)) (hs : sum.Has p (sumOf (oddTerm alternates z s) k)) :
    (oddPowers p square alternates count k power sum).1.Has p (sumOf (oddTerm alternates z s) (k + count)) ∧
      (oddPowers p square alternates count k power sum).2.Has p (oddPower z s (k + count)) := by
  induction count generalizing k power sum with
  | zero => exact ⟨hs, ht⟩
  | succ n ih =>
    rw [show k + (n + 1) = k + 1 + n by omega]
    refine ih (k := k + 1) (ht.mul hq) ?_
    have term := ht.overNat (n := 2 * k + 1) (by omega)
    simp only [sumOf, oddTerm]
    split
    · rw [← Rat.sub_eq_add_neg]
      exact hs.sub term
    · exact hs.add term

theorem oddPower_nonneg {z s : Rat} (hz : 0 ≤ z) (hs : 0 ≤ s) (k : Nat) : 0 ≤ oddPower z s k := by
  induction k with
  | zero => exact hz
  | succ k ih => exact Rat.mul_nonneg ih hs

theorem div_le_self {a : Rat} (ha : 0 ≤ a) {n : Nat} (hn : 0 < n) : a / n ≤ a := by
  have pos : (0 : Rat) < n := Rat.natCast_pos.mpr hn
  have one : (1 : Rat) ≤ n := Rat.natCast_le_natCast.mpr hn
  refine Rat.le_of_mul_le_mul_right (c := n) ?_ pos
  rw [Rat.div_mul_cancel (Rat.ne_of_gt pos)]
  have := Rat.mul_le_mul_of_nonneg_left one ha
  rwa [Rat.mul_one] at this

/-- The sum of a series of odd powers, with what it leaves out. -/
def oddSum (p : Nat) (z : Fixed) (alternates : Bool) (count : Nat) : Fixed :=
  let (sum, next) := oddPowers p (z.mul p z) alternates count 0 z ⟨0, 0⟩
  sum.withRest next

/-- spec 065 FR5: from some number of terms on, the sums of `z ± z³/3 + z⁵/5 ± …` are between the bounds. -/
theorem oddSum_has {p : Nat} {z : Fixed} {q : Rat} {alternates : Bool} (hz : z.Has p q) (h0 : 0 ≤ q) (half : 2 * (q * q) ≤ 1) {count n : Nat}
    (hn : count ≤ n) : (oddSum p z alternates count).Has p (sumOf (oddTerm alternates q (q * q)) n) := by
  have ⟨hs, ht⟩ := oddPowers_has (alternates := alternates) (z := q) (hz.mul hz) count (k := 0) hz (.zero p)
  rw [Nat.zero_add] at hs ht
  have nonneg := oddPower_nonneg h0 (Rat.mul_nonneg h0 h0)
  refine Fixed.Has.withRest hs ht (fun k _ => ⟨nonneg k, ?_⟩) (fun k _ => ?_) hn
  · have := Rat.mul_le_mul_of_nonneg_left half (nonneg k)
    simp only [oddPower]
    grind
  · have a := div_le_self (nonneg k) (show 0 < 2 * k + 1 by omega)
    have b := div_nonneg (nonneg k) (2 * k + 1)
    unfold oddTerm
    split <;> constructor <;> grind

/-- `artanh z` for `z` from 0 to 1/3 -/
def artanh (p : Nat) (z : Fixed) : Fixed := oddSum p z false (p / 3 + 2)

/-- `arctan z` for `z` from 0 to 1/4 -/
def arctanSmall (p : Nat) (z : Fixed) : Fixed := oddSum p z true (p / 4 + 2)

/-! ## The sine and the cosine -/

/-- `±x^(first+2k) / (first+2k)!`, for the square of `x` and `x^first / first!` -/
def waveTerm (first : Nat) (start square : Rat) : Nat → Rat
  | 0 => start
  | k + 1 => -(waveTerm first start square k * square / ((first + 2 * k + 1) * (first + 2 * k + 2) : Nat))

/-- The sum of `count` more terms of `x^m/m! - x^(m+2)/(m+2)! + …`, from the one with the power `first + 2k` on, and the next one. -/
def alternate (p : Nat) (square : Fixed) (first : Nat) : (count k : Nat) → (term sum : Fixed) → Fixed × Fixed
  | 0, _, term, sum => (sum, term)
  | n + 1, k, term, sum =>
    alternate p square first n (k + 1) ((term.mul p square).overNat ((first + 2 * k + 1) * (first + 2 * k + 2))).neg (sum.add term)

theorem alternate_has {p : Nat} {square : Fixed} {s start : Rat} {first : Nat} (hq : square.Has p s) (count : Nat) {k : Nat} {term sum : Fixed}
    (ht : term.Has p (waveTerm first start s k)) (hs : sum.Has p (sumOf (waveTerm first start s) k)) :
    (alternate p square first count k term sum).1.Has p (sumOf (waveTerm first start s) (k + count)) ∧
      (alternate p square first count k term sum).2.Has p (waveTerm first start s (k + count)) := by
  induction count generalizing k term sum with
  | zero => exact ⟨hs, ht⟩
  | succ n ih =>
    rw [show k + (n + 1) = k + 1 + n by omega]
    exact ih (k := k + 1) ((ht.mul hq).overNat (Nat.mul_pos (by omega) (by omega))).neg (hs.add ht)

/-- The absolute value of a fraction. -/
def sizeOf (q : Rat) : Rat := if q < 0 then -q else q

theorem sizeOf_nonneg (q : Rat) : 0 ≤ sizeOf q := by
  unfold sizeOf
  split <;> grind

theorem le_sizeOf (q : Rat) : -sizeOf q ≤ q ∧ q ≤ sizeOf q := by
  unfold sizeOf
  split <;> constructor <;> grind

/-- What has the absolute value of a number, and is not negative, is the absolute value. -/
theorem eq_sizeOf {q r : Rat} (h : 0 ≤ r) (same : q = r ∨ q = -r) : sizeOf q = r := by
  unfold sizeOf
  split <;> grind

/-- The absolute value of a number between two multiples. -/
def Fixed.abs (a : Fixed) : Fixed := ⟨0, max a.high (-a.low)⟩

theorem Fixed.Has.abs {p : Nat} {a : Fixed} {q : Rat} (h : a.Has p q) : a.abs.Has p (sizeOf q) := by
  have hp : (0 : Rat) ≤ 2 ^ p := Rat.le_of_lt (Rat.pow_pos (by decide))
  have left : (a.high : Rat) ≤ ((max a.high (-a.low) : Int) : Rat) := Rat.intCast_le_intCast.mpr (Int.le_max_left ..)
  have right : ((-a.low : Int) : Rat) ≤ ((max a.high (-a.low) : Int) : Rat) := Rat.intCast_le_intCast.mpr (Int.le_max_right ..)
  rw [Rat.intCast_neg] at right
  have low := h.1
  have high := h.2
  have zero : ((0 : Int) : Rat) = 0 := rfl
  simp only [Fixed.Has, Fixed.abs, zero, sizeOf]
  split
  · have := Rat.mul_nonneg (a := -q) (by grind) hp
    exact ⟨this, by grind⟩
  · exact ⟨Rat.mul_nonneg (by grind) hp, Rat.le_trans high left⟩

/-- The sum of the series of the cosine (`first` is 0 and `start` 1) or the sine (1 and `x`) of a number from -4 to 4 or a little more. -/
def waveSum (p : Nat) (x start : Fixed) (first : Nat) : Fixed :=
  let (sum, next) := alternate p (x.mul p x) first (p / 8 + 12) 0 start ⟨0, 0⟩
  sum.withRest next.abs

/-- spec 065 FR5: from some number of terms on, the sums of `1 - x²/2! + x⁴/4! - …` and of `x - x³/3! + x⁵/5! - …` are between the bounds. -/
theorem waveSum_has {p : Nat} {x start : Fixed} {q t : Rat} {first : Nat} (hx : x.Has p q) (ht : start.Has p t) (small : q * q ≤ 64) {n : Nat}
    (hn : p / 8 + 12 ≤ n) : (waveSum p x start first).Has p (sumOf (waveTerm first t (q * q)) n) := by
  have ⟨hs, hr⟩ := alternate_has (hx.mul hx) (p / 8 + 12) (first := first) (k := 0) ht (.zero p)
  rw [Nat.zero_add] at hs hr
  have square : 0 ≤ q * q := by
    by_cases h : 0 ≤ q
    · exact Rat.mul_nonneg h h
    · have := Rat.mul_nonneg (a := -q) (b := -q) (by grind) (by grind)
      grind
  refine Fixed.Has.withRest (most := fun k => sizeOf (waveTerm first t (q * q) k)) hs hr.abs (fun k hk => ⟨sizeOf_nonneg _, ?_⟩)
    (fun k _ => le_sizeOf _) hn
  let d := (first + 2 * k + 1) * (first + 2 * k + 2)
  have big : 128 ≤ d := Nat.le_trans (show 128 ≤ 25 * 26 by decide) (Nat.mul_le_mul (by omega) (by omega))
  generalize e : waveTerm first t (q * q) k = u
  have next : sizeOf (waveTerm first t (q * q) (k + 1)) = sizeOf u * (q * q) / d := by
    refine eq_sizeOf (div_nonneg (Rat.mul_nonneg (sizeOf_nonneg u) square) d) ?_
    rw [waveTerm, e, show ((first + 2 * k + 1) * (first + 2 * k + 2) : Nat) = d from rfl]
    unfold sizeOf
    split
    · exact .inl (by rw [Rat.div_def, Rat.div_def]; grind)
    · exact .inr rfl
  rw [next]
  refine twice_div_le (by omega) ?_
  have big : (128 : Rat) ≤ d := Rat.natCast_le_natCast.mpr big
  have a := Rat.mul_le_mul_of_nonneg_left small (sizeOf_nonneg u)
  have b := Rat.mul_le_mul_of_nonneg_right big (sizeOf_nonneg u)
  grind

end Raster.Real
