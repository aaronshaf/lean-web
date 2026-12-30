import Raster.Real.Interval

/-!
# Numbers between two multiples of a power of two

A number that is known up to two integers, which stand for multiples of `2^(-p)`. The sums of series are made of these, for every step costs the same:
its result is rounded down for the lower bound and up for the upper one. The theorems say that no step loses the number.
-/

namespace Raster.Real

/-- A number between two multiples of `2^(-p)`, for some `p`. -/
structure Fixed where
  low : Int
  high : Int
deriving Repr, Inhabited

namespace Fixed

/-- `n / 2ᵏ`, rounded down and up. -/
def shiftDown (n : Int) (k : Nat) : Int := n >>> k
def shiftUp (n : Int) (k : Nat) : Int := -((-n) >>> k)

def one (p : Nat) : Fixed := ⟨2 ^ p, 2 ^ p⟩

def ofInterval (p : Nat) (x : Interval) : Fixed := ⟨floor (x.low * twoTo p), ceil (x.high * twoTo p)⟩

/-- As fractions, times a power of two. -/
def interval (p : Nat) (a : Fixed) (exponent : Int := 0) : Interval := ⟨scaled a.low (exponent - p), scaled a.high (exponent - p)⟩

def neg (a : Fixed) : Fixed := ⟨-a.high, -a.low⟩
def add (a b : Fixed) : Fixed := ⟨a.low + b.low, a.high + b.high⟩
def sub (a b : Fixed) : Fixed := a.add b.neg

/-- The product with an integer. -/
def timesInt (n : Int) (a : Fixed) : Fixed := if n < 0 then ⟨n * a.high, n * a.low⟩ else ⟨n * a.low, n * a.high⟩

def mul (p : Nat) (a b : Fixed) : Fixed :=
  let w := a.low * b.low
  let x := a.low * b.high
  let y := a.high * b.low
  let z := a.high * b.high
  ⟨shiftDown (min (min w x) (min y z)) p, shiftUp (max (max w x) (max y z)) p⟩

/-- Divided by a positive integer. -/
def overNat (a : Fixed) (n : Nat) : Fixed := ⟨a.low / n, -((-a.high) / n)⟩

/-- Divided by a number that is positive. -/
def div (p : Nat) (a b : Fixed) : Fixed :=
  let down (x y : Int) : Int := (x * 2 ^ p) / y
  let up (x y : Int) : Int := -((-x * 2 ^ p) / y)
  ⟨min (down a.low b.low) (down a.low b.high), max (up a.high b.low) (up a.high b.high)⟩

/-- The square root of a number that is not negative. -/
def sqrt (p : Nat) (a : Fixed) : Fixed :=
  let root (n : Int) : Nat := (n.toNat * 2 ^ p).sqrt
  ⟨root a.low, root a.high + 1⟩

/-- A number with this much more on both sides, in the last place. -/
def widen (a : Fixed) (more : Int) : Fixed := ⟨a.low - more, a.high + more⟩

/-! ## No step loses the number -/

/-- Whether a rational number is between the two multiples of `2^(-p)`. -/
def Has (p : Nat) (a : Fixed) (q : Rat) : Prop := (a.low : Rat) ≤ q * 2 ^ p ∧ q * 2 ^ p ≤ (a.high : Rat)

private theorem two_pow_pos (p : Nat) : (0 : Rat) < 2 ^ p := Rat.pow_pos (by decide)

private theorem two_pow_cast (p : Nat) : (((2 : Int) ^ p : Int) : Rat) = 2 ^ p := by
  induction p with
  | zero => rfl
  | succ p ih => rw [Int.pow_succ, Rat.intCast_mul, ih, Rat.pow_succ]; rfl

theorem Has.one (p : Nat) : (one p).Has p 1 := by
  simp only [Has, Fixed.one, two_pow_cast, Rat.one_mul]
  exact ⟨Rat.le_refl, Rat.le_refl⟩

theorem Has.zero (p : Nat) : Has p ⟨0, 0⟩ 0 := by
  simp only [Has, Rat.zero_mul]
  exact ⟨Rat.le_refl, Rat.le_refl⟩

theorem Has.neg {p : Nat} {a : Fixed} {q : Rat} (h : a.Has p q) : a.neg.Has p (-q) := by
  simp only [Has, Fixed.neg, Rat.intCast_neg] at h ⊢
  grind

theorem Has.add {p : Nat} {a b : Fixed} {q r : Rat} (h : a.Has p q) (h' : b.Has p r) : (a.add b).Has p (q + r) := by
  simp only [Has, Fixed.add, Rat.intCast_add] at h h' ⊢
  grind

theorem Has.sub {p : Nat} {a b : Fixed} {q r : Rat} (h : a.Has p q) (h' : b.Has p r) : (a.sub b).Has p (q - r) := by
  rw [Rat.sub_eq_add_neg]
  exact h.add h'.neg

theorem Has.widen {p : Nat} {a : Fixed} {q r : Rat} {more : Int} (h : a.Has p q) (above : r * 2 ^ p ≤ q * 2 ^ p + more)
    (below : q * 2 ^ p - more ≤ r * 2 ^ p) : (a.widen more).Has p r := by
  simp only [Has, Fixed.widen, Rat.intCast_add, Rat.intCast_sub] at h ⊢
  grind

theorem Has.timesInt {p : Nat} {a : Fixed} {q : Rat} (n : Int) (h : a.Has p q) : (a.timesInt n).Has p (n * q) := by
  unfold Fixed.timesInt
  split <;> simp only [Has, Rat.intCast_mul] at h ⊢ <;> rw [Rat.mul_assoc]
  · rename_i hn
    have hn : (0 : Rat) ≤ -(n : Rat) := by
      have := Rat.intCast_le_intCast.mpr (show (0 : Int) ≤ -n by omega)
      rwa [Rat.intCast_neg] at this
    have := Rat.mul_le_mul_of_nonneg_left h.1 hn
    have := Rat.mul_le_mul_of_nonneg_left h.2 hn
    grind
  · rename_i hn
    have hn : (0 : Rat) ≤ n := Rat.intCast_le_intCast.mpr (show (0 : Int) ≤ n by omega)
    exact ⟨Rat.mul_le_mul_of_nonneg_left h.1 hn, Rat.mul_le_mul_of_nonneg_left h.2 hn⟩

/-- An integer divided by a positive one, rounded down. -/
private theorem div_mul_le (n : Int) {d : Int} (hd : 0 < d) : ((n / d : Int) : Rat) * d ≤ n := by
  rw [← Rat.intCast_mul]
  exact Rat.intCast_le_intCast.mpr (Int.ediv_mul_le n (by omega))

/-- And rounded up. -/
private theorem le_neg_div_mul (n : Int) {d : Int} (hd : 0 < d) : (n : Rat) ≤ ((-(-n / d) : Int) : Rat) * d := by
  have := div_mul_le (-n) hd
  rw [Rat.intCast_neg] at this ⊢
  grind

private theorem shiftDown_mul_le (n : Int) (p : Nat) : (shiftDown n p : Rat) * 2 ^ p ≤ n := by
  have := div_mul_le n (d := 2 ^ p) (Int.pow_pos (by decide))
  rw [shiftDown, Int.shiftRight_eq_div_pow, Int.natCast_pow]
  rwa [two_pow_cast] at this

private theorem le_shiftUp_mul (n : Int) (p : Nat) : (n : Rat) ≤ (shiftUp n p : Rat) * 2 ^ p := by
  have := le_neg_div_mul n (d := 2 ^ p) (Int.pow_pos (by decide))
  rw [shiftUp, Int.shiftRight_eq_div_pow, Int.natCast_pow]
  rwa [two_pow_cast] at this

private theorem cast_min_le (a b : Int) : ((min a b : Int) : Rat) ≤ a ∧ ((min a b : Int) : Rat) ≤ b :=
  ⟨Rat.intCast_le_intCast.mpr (Int.min_le_left ..), Rat.intCast_le_intCast.mpr (Int.min_le_right ..)⟩

private theorem cast_le_max (a b : Int) : (a : Rat) ≤ ((max a b : Int) : Rat) ∧ (b : Rat) ≤ ((max a b : Int) : Rat) :=
  ⟨Rat.intCast_le_intCast.mpr (Int.le_max_left ..), Rat.intCast_le_intCast.mpr (Int.le_max_right ..)⟩

theorem Has.mul {p : Nat} {a b : Fixed} {q r : Rat} (h : a.Has p q) (h' : b.Has p r) : (a.mul p b).Has p (q * r) := by
  have hp := two_pow_pos p
  have l1 := cast_min_le (min (a.low * b.low) (a.low * b.high)) (min (a.high * b.low) (a.high * b.high))
  have l2 := cast_min_le (a.low * b.low) (a.low * b.high)
  have l3 := cast_min_le (a.high * b.low) (a.high * b.high)
  have u1 := cast_le_max (max (a.low * b.low) (a.low * b.high)) (max (a.high * b.low) (a.high * b.high))
  have u2 := cast_le_max (a.low * b.low) (a.low * b.high)
  have u3 := cast_le_max (a.high * b.low) (a.high * b.high)
  have ⟨low, high⟩ := mul_corners (low := ((min (min (a.low * b.low) (a.low * b.high)) (min (a.high * b.low) (a.high * b.high)) : Int) : Rat))
    (high := ((max (max (a.low * b.low) (a.low * b.high)) (max (a.high * b.low) (a.high * b.high)) : Int) : Rat)) h.1 h.2 h'.1 h'.2
    (by rw [← Rat.intCast_mul]; grind) (by rw [← Rat.intCast_mul]; grind) (by rw [← Rat.intCast_mul]; grind) (by rw [← Rat.intCast_mul]; grind)
  have down := shiftDown_mul_le (min (min (a.low * b.low) (a.low * b.high)) (min (a.high * b.low) (a.high * b.high))) p
  have up := le_shiftUp_mul (max (max (a.low * b.low) (a.low * b.high)) (max (a.high * b.low) (a.high * b.high))) p
  have product : q * r * 2 ^ p * 2 ^ p = q * 2 ^ p * (r * 2 ^ p) := by
    generalize (2 : Rat) ^ p = t
    grind
  constructor
  · refine Rat.le_of_mul_le_mul_right (c := 2 ^ p) ?_ hp
    rw [product]
    exact Rat.le_trans down low
  · refine Rat.le_of_mul_le_mul_right (c := 2 ^ p) ?_ hp
    rw [product]
    exact Rat.le_trans high up

theorem Has.overNat {p : Nat} {a : Fixed} {q : Rat} {n : Nat} (hn : 0 < n) (h : a.Has p q) : (a.overNat n).Has p (q / n) := by
  have pos : (0 : Rat) < n := Rat.natCast_pos.mpr hn
  have cancel : q / n * n = q := Rat.div_mul_cancel (Rat.ne_of_gt pos)
  have down := div_mul_le a.low (d := n) (by omega)
  have up := le_neg_div_mul a.high (d := n) (by omega)
  rw [Rat.intCast_natCast] at down up
  have product : q / n * 2 ^ p * n = q * 2 ^ p := by
    rw [Rat.mul_assoc, Rat.mul_comm (2 ^ p) (n : Rat), ← Rat.mul_assoc, cancel]
  constructor
  · refine Rat.le_of_mul_le_mul_right (c := n) ?_ pos
    rw [product]
    exact Rat.le_trans down h.1
  · refine Rat.le_of_mul_le_mul_right (c := n) ?_ pos
    rw [product]
    exact Rat.le_trans h.2 up

theorem Has.div {p : Nat} {a b : Fixed} {q r : Rat} (h : a.Has p q) (h' : b.Has p r) (hb : 0 < b.low) : (a.div p b).Has p (q / r) := by
  have hp := two_pow_pos p
  have hb : (0 : Rat) < b.low := Rat.intCast_lt_intCast.mpr hb
  have hr : 0 < r * 2 ^ p := Std.lt_of_lt_of_le hb h'.1
  have hr0 : r ≠ 0 := fun e => by rw [e, Rat.zero_mul] at hr; exact absurd hr Rat.lt_irrefl
  have hh : 0 < b.high := Rat.intCast_lt_intCast.mp (Std.lt_of_lt_of_le hr h'.2)
  have hl : 0 < b.low := Rat.intCast_lt_intCast.mp hb
  -- Times the divisor both sides are what is divided.
  have product : q / r * 2 ^ p * (r * 2 ^ p) = q * 2 ^ p * 2 ^ p := by
    have : q / r * r = q := Rat.div_mul_cancel hr0
    generalize (2 : Rat) ^ p = t at *
    grind
  have cast (n : Int) : ((n * 2 ^ p : Int) : Rat) = n * 2 ^ p := by rw [Rat.intCast_mul, two_pow_cast]
  constructor
  · refine Rat.le_of_mul_le_mul_right (c := r * 2 ^ p) ?_ hr
    rw [product]
    refine Rat.le_trans ?_ (Rat.mul_le_mul_of_nonneg_right h.1 (Rat.le_of_lt hp))
    have x := div_mul_le (a.low * 2 ^ p) hl
    have y := div_mul_le (a.low * 2 ^ p) hh
    have ⟨m, n⟩ := cast_min_le (a.low * 2 ^ p / b.low) (a.low * 2 ^ p / b.high)
    have m := Rat.mul_le_mul_of_nonneg_right m (Rat.le_of_lt hb)
    have n := Rat.mul_le_mul_of_nonneg_right n (Rat.le_of_lt (Std.lt_of_lt_of_le hr h'.2))
    have between := mul_between ((min (a.low * 2 ^ p / b.low) (a.low * 2 ^ p / b.high) : Int) : Rat) h'.1 h'.2
    rw [cast] at x y
    show ((min (a.low * 2 ^ p / b.low) (a.low * 2 ^ p / b.high) : Int) : Rat) * (r * 2 ^ p) ≤ _
    grind
  · refine Rat.le_of_mul_le_mul_right (c := r * 2 ^ p) ?_ hr
    rw [product]
    refine Rat.le_trans (Rat.mul_le_mul_of_nonneg_right h.2 (Rat.le_of_lt hp)) ?_
    have x := le_neg_div_mul (a.high * 2 ^ p) hl
    have y := le_neg_div_mul (a.high * 2 ^ p) hh
    rw [← Int.neg_mul] at x y
    have ⟨m, n⟩ := cast_le_max (-(-a.high * 2 ^ p / b.low)) (-(-a.high * 2 ^ p / b.high))
    have m := Rat.mul_le_mul_of_nonneg_right m (Rat.le_of_lt hb)
    have n := Rat.mul_le_mul_of_nonneg_right n (Rat.le_of_lt (Std.lt_of_lt_of_le hr h'.2))
    have between := mul_between ((max (-(-a.high * 2 ^ p / b.low)) (-(-a.high * 2 ^ p / b.high)) : Int) : Rat) h'.1 h'.2
    rw [cast] at x y
    show _ ≤ ((max (-(-a.high * 2 ^ p / b.low)) (-(-a.high * 2 ^ p / b.high)) : Int) : Rat) * (r * 2 ^ p)
    grind

/-- The product with a power of two, as a fraction. -/
theorem toRat_mul_twoTo (x : Dyadic) (p : Nat) : (x * twoTo p).toRat = x.toRat * 2 ^ p := by
  rw [Dyadic.toRat_mul, twoTo, scaled, Dyadic.toRat_ofIntWithPrec_eq_mul_two_pow, Int.neg_neg, Rat.zpow_natCast]
  rw [show ((1 : Int) : Rat) = 1 from rfl, Rat.one_mul]

theorem floor_le (x : Dyadic) : (floor x : Rat) ≤ x.toRat := by
  match x with
  | .zero => exact Rat.le_refl
  | .ofOdd n k hn =>
    rw [Dyadic.toRat_ofOdd_eq_mul_two_pow]
    match k with
    | .ofNat k =>
      have h := shiftDown_mul_le n k
      have hk := two_pow_pos k
      refine Rat.le_of_mul_le_mul_right (c := 2 ^ k) ?_ hk
      rw [Rat.mul_assoc, show -(Int.ofNat k) = -(k : Int) from rfl, Rat.zpow_neg, Rat.zpow_natCast, Rat.inv_mul_cancel _ (Rat.ne_of_gt hk), Rat.mul_one]
      exact h
    | .negSucc k =>
      rw [show -(Int.negSucc k) = ((k + 1 : Nat) : Int) from rfl, Rat.zpow_natCast, floor, Rat.intCast_mul, two_pow_cast]
      exact Rat.le_refl

theorem le_ceil (x : Dyadic) : x.toRat ≤ (ceil x : Rat) := by
  have := floor_le (-x)
  rw [Dyadic.toRat_neg] at this
  rw [ceil, Rat.intCast_neg]
  grind

theorem Has.ofInterval {p : Nat} {x : Interval} {q : Rat} (h : x.Has q) : (ofInterval p x).Has p q := by
  have hp := Rat.le_of_lt (two_pow_pos p)
  have low := floor_le (x.low * twoTo p)
  have high := le_ceil (x.high * twoTo p)
  rw [toRat_mul_twoTo] at low high
  exact ⟨Rat.le_trans low (Rat.mul_le_mul_of_nonneg_right h.1 hp), Rat.le_trans (Rat.mul_le_mul_of_nonneg_right h.2 hp) high⟩

theorem Has.interval {p : Nat} {a : Fixed} {q : Rat} (e : Int) (h : a.Has p q) : (a.interval p e).Has (q * 2 ^ e) := by
  have hp := two_pow_pos p
  have he : (0 : Rat) < 2 ^ e := Rat.zpow_pos (by decide)
  have cancel : (2 ^ p : Rat)⁻¹ * 2 ^ p = 1 := Rat.inv_mul_cancel _ (Rat.ne_of_gt hp)
  have at_ (n : Int) : (scaled n (e - p)).toRat * 2 ^ p = n * 2 ^ e := by
    rw [scaled, Dyadic.toRat_ofIntWithPrec_eq_mul_two_pow, Int.neg_neg, Int.sub_eq_add_neg, Rat.zpow_add (by decide), Rat.zpow_neg, Rat.zpow_natCast,
      Rat.mul_assoc, Rat.mul_assoc, cancel, Rat.mul_one]
  have product : q * 2 ^ e * 2 ^ p = q * 2 ^ p * 2 ^ e := by rw [Rat.mul_assoc, Rat.mul_comm (2 ^ e), ← Rat.mul_assoc]
  constructor
  · refine Rat.le_of_mul_le_mul_right (c := 2 ^ p) ?_ hp
    rw [show (a.interval p e).low = scaled a.low (e - p) from rfl, at_, product]
    exact Rat.mul_le_mul_of_nonneg_right h.1 (Rat.le_of_lt he)
  · refine Rat.le_of_mul_le_mul_right (c := 2 ^ p) ?_ hp
    rw [show (a.interval p e).high = scaled a.high (e - p) from rfl, at_, product]
    exact Rat.mul_le_mul_of_nonneg_right h.2 (Rat.le_of_lt he)

end Fixed

end Raster.Real
