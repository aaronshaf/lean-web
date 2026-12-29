/-!
# Mathematical values

"Mathematical values: Arbitrary real numbers, used as the default numeric type. Extended mathematical
values: Mathematical values together with +∞ and -∞." (§5.2.6)

Every mathematical value the algorithms compute exactly is a rational number, so that is what
`Ecma.Math` holds, with the two infinities. Integers have their own constructor: almost every value
is one, and both the kernel and compiled code add two integers in a few steps. A value has one
representation, so equal values are equal data.

Where the specification leaves an operation undefined (`+∞ - +∞`, division by 0), the operation here
returns `none`, and the machine stops: such a step is an editorial error, not a value.
-/

namespace Ecma

/-- An extended mathematical value (§5.2.6) that the specification computes exactly. -/
inductive Math where
  /-- An integer. -/
  | int (n : Int)
  /-- A rational number that is not an integer. -/
  | frac (q : Rat) (h : q.den ≠ 1)
  /-- +∞ -/
  | posInf
  /-- -∞ -/
  | negInf
deriving DecidableEq

namespace Math

/-- a < b on integers, by comparing natural numbers: a few steps for the kernel. -/
def intLt : Int → Int → Bool
  | .ofNat a, .ofNat b => Nat.blt a b
  | .ofNat _, .negSucc _ => false
  | .negSucc _, .ofNat _ => true
  | .negSucc a, .negSucc b => Nat.blt b a

theorem intLt_iff (a b : Int) : intLt a b = true ↔ a < b := by
  cases a <;> cases b <;>
    simp only [intLt, Nat.blt_eq, Bool.false_eq_true, true_iff, false_iff, Int.ofNat_eq_natCast] <;>
    omega

theorem intLt_eq (a b : Int) : intLt a b = decide (a < b) := by
  rw [Bool.eq_iff_iff, intLt_iff, decide_eq_true_iff]

instance : Inhabited Math := ⟨int 0⟩

instance (n : Nat) : OfNat Math n := ⟨int n⟩

/-- The mathematical value of a rational number. -/
def ofRat (q : Rat) : Math :=
  if h : q.den = 1 then int q.num else frac q h

/-- The rational number a finite value is. -/
def rat? : Math → Option Rat
  | int n => some n
  | frac q _ => some q
  | _ => none

theorem rat?_ofRat (q : Rat) : (ofRat q).rat? = some q := by
  unfold ofRat
  split
  · next h => simp only [rat?, Option.some.injEq]; exact Rat.ext rfl h.symm
  · rfl

/-- A finite value has one representation. -/
theorem ofRat_of_rat? {x : Math} {q : Rat} (h : x.rat? = some q) : ofRat q = x := by
  cases x with
  | int n => simp only [rat?, Option.some.injEq] at h; subst h; rfl
  | frac q' h' => simp only [rat?, Option.some.injEq] at h; subst h; simp [ofRat, h']
  | posInf => simp [rat?] at h
  | negInf => simp [rat?] at h

/-- Finite values are equal when their rational numbers are. -/
theorem eq_of_rat? {x y : Math} {q : Rat} (hx : x.rat? = some q) (hy : y.rat? = some q) : x = y :=
  (ofRat_of_rat? hx).symm.trans (ofRat_of_rat? hy)

/-- -x -/
def neg : Math → Math
  | int n => int (-n)
  | frac q h => frac (-q) h
  | posInf => negInf
  | negInf => posInf

/-- x + y. "indeterminate forms are not defined" (§5.2.6): `none` for +∞ + -∞. -/
def add : Math → Math → Option Math
  | int a, int b => some (int (a + b))
  | int a, frac q _ => some (ofRat (a + q))
  | frac q _, int b => some (ofRat (q + b))
  | frac p _, frac q _ => some (ofRat (p + q))
  | posInf, negInf => none
  | negInf, posInf => none
  | posInf, _ => some posInf
  | negInf, _ => some negInf
  | _, posInf => some posInf
  | _, negInf => some negInf

/-- x - y -/
def sub (x y : Math) : Option Math := add x (neg y)

/-- The sign of a value: -1, 0 or 1. -/
def sign : Math → Int
  | int n => n.sign
  | frac q _ => q.num.sign
  | posInf => 1
  | negInf => -1

/-- The infinity with a sign; `none` for 0 × ∞, which is indeterminate. -/
def infinity : Int → Option Math
  | .ofNat 0 => none
  | .ofNat (_ + 1) => some posInf
  | .negSucc _ => some negInf

/-- x × y -/
def mul : Math → Math → Option Math
  | int a, int b => some (int (a * b))
  | int a, frac q _ => some (ofRat (a * q))
  | frac q _, int b => some (ofRat (q * b))
  | frac p _, frac q _ => some (ofRat (p * q))
  | x, y => infinity (sign x * sign y)

/-- x / y, for a finite x and a finite y that is not 0. -/
def div (x y : Math) : Option Math :=
  match x.rat?, y.rat? with
  | some p, some q => if q = 0 then none else some (ofRat (p / q))
  | _, _ => none

/-- x raised to an integer power, for a finite x that is not 0 when the power is negative. -/
def pow (x : Math) (e : Int) : Option Math :=
  match x, e with
  | int a, .ofNat n => some (int (a ^ n))
  | x, e =>
    match x.rat? with
    | some p => if p = 0 ∧ e < 0 then none else some (ofRat (p ^ e))
    | none => none

/-- "The mathematical function floor(x) produces the largest integer (closest to +∞) that is not
larger than x." (§5.2.6) For a finite x. -/
def floor : Math → Option Int
  | int n => some n
  | frac q _ => some q.floor
  | _ => none

/-- "The mathematical function truncate(x) removes the fractional part of x by rounding towards zero,
producing -floor(-x) if x < 0 and otherwise producing floor(x)." (§5.2.6) For a finite x. -/
def truncate : Math → Option Int
  | int n => some n
  | frac q _ => some (if q < 0 then -(-q).floor else q.floor)
  | _ => none

/-- "The notation “x modulo y” (y must be finite and non-zero) computes a value k of the same sign as y
(or zero) such that abs(k) < abs(y) and x - k = q × y for some integer q." (§5.2.6) -/
def modulo : Math → Math → Option Math
  | int a, int b => if b = 0 then none else some (int (Int.fmod a b))
  | x, y =>
    match x.rat?, y.rat? with
    | some p, some q => if q = 0 then none else some (ofRat (p - q * (p / q).floor))
    | _, _ => none

/-- "The mathematical function abs(x) produces the absolute value of x, which is -x if x < 0 and
otherwise is x itself." (§5.2.6) -/
def abs (x : Math) : Math :=
  match x with
  | int n => int n.natAbs
  | frac q h => if q < 0 then frac (-q) h else frac q h
  | _ => posInf

/-- x < y, over the extended real numbers. -/
def lt : Math → Math → Bool
  | int a, int b => intLt a b
  | int a, frac q _ => decide ((a : Rat) < q)
  | frac q _, int b => decide (q < (b : Rat))
  | frac p _, frac q _ => decide (p < q)
  | negInf, negInf => false
  | negInf, _ => true
  | posInf, _ => false
  | _, posInf => true
  | _, negInf => false

/-- x ≤ y, over the extended real numbers. -/
def le (x y : Math) : Bool := !lt y x

/-- "The mathematical function min(x1, x2, …, xN) produces the mathematically smallest" (§5.2.6). -/
def min (x y : Math) : Math := if lt y x then y else x

/-- "The mathematical function max(x1, x2, …, xN) produces the mathematically largest" (§5.2.6). -/
def max (x y : Math) : Math := if lt x y then y else x

/-- Whether a value is an integer: "a mathematical value which is in the set of integers" (§5.2.6). -/
def isInt : Math → Bool
  | int _ => true
  | _ => false

/-- x = y -/
def same : Math → Math → Bool
  | int (.ofNat a), int (.ofNat b) => Nat.beq a b
  | int (.negSucc a), int (.negSucc b) => Nat.beq a b
  | int _, int _ => false
  | frac p _, frac q _ => decide (p = q)
  | posInf, posInf => true
  | negInf, negInf => true
  | _, _ => false

theorem same_iff (x y : Math) : same x y = true ↔ x = y := by
  cases x with
  | int a => cases y with
    | int b => cases a <;> cases b <;> simp [same, Int.ofNat_inj]
    | _ => simp [same]
  | _ => cases y <;> simp [same]

/-! ## The operations are those of the rational numbers -/

theorem rat?_int (n : Int) : (int n).rat? = some (n : Rat) := rfl

theorem rat?_add {x y : Math} {p q : Rat} (hx : x.rat? = some p) (hy : y.rat? = some q) :
    (add x y).bind rat? = some (p + q) := by
  cases x <;> cases y <;> simp only [rat?, Option.some.injEq, reduceCtorEq] at hx hy <;>
    subst hx <;> subst hy <;> simp [add, rat?_ofRat, rat?_int, Rat.intCast_add]

theorem rat?_neg {x : Math} {p : Rat} (hx : x.rat? = some p) : (neg x).rat? = some (-p) := by
  cases x <;> simp only [rat?, Option.some.injEq, reduceCtorEq] at hx <;>
    subst hx <;> simp [neg, rat?, Rat.intCast_neg]

theorem rat?_sub {x y : Math} {p q : Rat} (hx : x.rat? = some p) (hy : y.rat? = some q) :
    (sub x y).bind rat? = some (p - q) := by
  rw [sub, rat?_add hx (rat?_neg hy), Rat.sub_eq_add_neg]

theorem rat?_mul {x y : Math} {p q : Rat} (hx : x.rat? = some p) (hy : y.rat? = some q) :
    (mul x y).bind rat? = some (p * q) := by
  cases x <;> cases y <;> simp only [rat?, Option.some.injEq, reduceCtorEq] at hx hy <;>
    subst hx <;> subst hy <;> simp [mul, rat?_ofRat, rat?_int, Rat.intCast_mul]

theorem rat?_pow {x : Math} {p : Rat} (hx : x.rat? = some p) {e : Int} (h : p ≠ 0 ∨ 0 ≤ e) :
    (pow x e).bind rat? = some (p ^ e) := by
  have hf : ¬(p = 0 ∧ e < 0) := fun h' => h.elim (· h'.1) fun h => by omega
  unfold pow
  split
  · next a n =>
    simp only [rat?, Option.some.injEq] at hx
    subst hx
    show some (((a ^ n : Int)) : Rat) = _
    rw [Rat.intCast_pow]
    exact congrArg some (Rat.zpow_natCast _ _).symm
  · simp only [hx, hf, ite_false]
    exact rat?_ofRat _

theorem rat?_div {x y : Math} {p q : Rat} (hx : x.rat? = some p) (hy : y.rat? = some q)
    (h : q ≠ 0) : (div x y).bind rat? = some (p / q) := by
  simp [div, hx, hy, h, rat?_ofRat]

theorem lt_iff {x y : Math} {p q : Rat} (hx : x.rat? = some p) (hy : y.rat? = some q) :
    lt x y = true ↔ p < q := by
  cases x <;> cases y <;> simp only [rat?, Option.some.injEq, reduceCtorEq] at hx hy <;>
    subst hx <;> subst hy <;> simp [lt, intLt_iff, Rat.intCast_lt_intCast]

theorem floor_eq {x : Math} {p : Rat} (hx : x.rat? = some p) : floor x = some p.floor := by
  cases x <;> simp only [rat?, Option.some.injEq, reduceCtorEq] at hx <;>
    subst hx <;> simp [floor, Rat.floor_intCast]

/-! ## The functions that the text defines (§5.2.6) -/

/-- "The mathematical function floor(x) produces the largest integer (closest to +∞) that is not larger than x." -/
theorem floor_spec {x : Math} {p : Rat} (hx : x.rat? = some p) : ∃ n, floor x = some n ∧ (n : Rat) ≤ p ∧ ∀ m : Int, (m : Rat) ≤ p → m ≤ n :=
  ⟨p.floor, floor_eq hx, Rat.floor_le p, fun _ h => Rat.le_floor_iff.2 h⟩

/-- "The mathematical function truncate(x) removes the fractional part of x by rounding towards zero, producing -floor(-x) if x < 0 and otherwise
producing floor(x)." -/
theorem truncate_spec {x : Math} {p : Rat} (hx : x.rat? = some p) : truncate x = if x.lt 0 then (floor x.neg).map (-·) else floor x := by
  have h0 : (0 : Math).rat? = some ((0 : Int) : Rat) := rfl
  have hn := rat?_neg hx
  by_cases h : p < 0
  · rw [ite_eq_left ((lt_iff hx h0).2 (by simpa using h)), floor_eq hn]
    cases x with
    | int n =>
      simp only [rat?, Option.some.injEq] at hx; subst hx
      simp [truncate, ← Rat.intCast_neg, Rat.floor_intCast]
    | frac q hq => simp only [rat?, Option.some.injEq] at hx; subst hx; simp [truncate, h]
    | _ => simp [rat?] at hx
  · rw [ite_eq_right (fun h' => h (by simpa using (lt_iff hx h0).1 h')), floor_eq hx]
    cases x with
    | int n => simp only [rat?, Option.some.injEq] at hx; subst hx; simp [truncate, Rat.floor_intCast]
    | frac q hq => simp only [rat?, Option.some.injEq] at hx; subst hx; simp [truncate, h]
    | _ => simp [rat?] at hx

/-- "The mathematical function abs(x) produces the absolute value of x, which is -x if x < 0 and otherwise is x itself", of the extended values. -/
theorem abs_spec (x : Math) : abs x = if x.lt 0 then neg x else x := by
  cases x with
  | int n =>
    show int n.natAbs = if intLt n 0 = true then int (-n) else int n
    rw [intLt_eq]
    by_cases h : n < 0
    · simp only [h, decide_true, ite_true]; congr 1; omega
    · simp only [h, decide_false]; show int _ = int n; congr 1; omega
  | frac q h =>
    show (if q < 0 then _ else _) = if decide (q < ((0 : Int) : Rat)) = true then _ else _
    by_cases h' : q < 0 <;> simp [h', neg]
  | posInf => rfl
  | negInf => rfl

/-- The remainder that goes with the floor of a quotient is between 0 and the divisor, and not the divisor. -/
theorem sub_mul_floor {p q : Rat} (h : q ≠ 0) :
    (0 < q → 0 ≤ p - q * (p / q).floor ∧ p - q * (p / q).floor < q) ∧ (q < 0 → q < p - q * (p / q).floor ∧ p - q * (p / q).floor ≤ 0) := by
  have h₁ := Rat.floor_le (p / q)
  have h₂ := Rat.lt_floor_add_one (p / q)
  rw [Rat.intCast_add] at h₂
  have hp : p / q * q = p := Rat.div_mul_cancel h
  constructor
  · intro hq
    have a := Rat.mul_le_mul_of_nonneg_right h₁ (Rat.le_of_lt hq)
    have b := Rat.mul_lt_mul_of_pos_right h₂ hq
    constructor <;> grind
  · intro hq
    have hq' : 0 < -q := by grind
    have a := Rat.mul_le_mul_of_nonneg_right h₁ (Rat.le_of_lt hq')
    have b := Rat.mul_lt_mul_of_pos_right h₂ hq'
    constructor <;> grind

/-- The remainder of the division that rounds down is between 0 and the divisor, and not the divisor. -/
theorem fmod_bounds (a : Int) {b : Int} (h : b ≠ 0) : (0 < b → 0 ≤ a.fmod b ∧ a.fmod b < b) ∧ (b < 0 → b < a.fmod b ∧ a.fmod b ≤ 0) := by
  refine ⟨fun hb => ⟨Int.fmod_nonneg_of_pos a hb, Int.fmod_lt_of_pos a hb⟩, fun hb => ?_⟩
  have h₁ := Int.emod_nonneg a h
  have h₂ : a % b < -b := by have := Int.emod_lt_of_pos a (b := -b) (by omega); rwa [Int.emod_neg] at this
  rw [Int.fmod_eq_emod]
  split
  · next hd =>
    have : a % b = 0 := by
      rcases hd with hd | hd
      · omega
      · exact Int.emod_eq_zero_of_dvd hd
    omega
  · next hd =>
    have : a % b ≠ 0 := fun h' => hd (.inr (Int.dvd_of_emod_eq_zero h'))
    omega

/-- The floor of a quotient of integers is the quotient that rounds down. -/
theorem floor_div_intCast {a b : Int} (h : b ≠ 0) : ((a : Rat) / (b : Rat)).floor = Int.fdiv a b := by
  have hb : (b : Rat) ≠ 0 := by simpa using h
  obtain ⟨pos, neg⟩ := sub_mul_floor (p := a) hb
  have e : (a : Rat) - b * ((a : Rat) / b).floor = ((a - b * ((a : Rat) / b).floor : Int) : Rat) := by
    rw [Rat.intCast_sub, Rat.intCast_mul]
  rw [e] at pos neg
  have z : (0 : Rat) = ((0 : Int) : Rat) := rfl
  simp only [z, Rat.intCast_le_intCast, Rat.intCast_lt_intCast] at pos neg
  generalize ((a : Rat) / (b : Rat)).floor = n at pos neg
  obtain ⟨pos', neg'⟩ := fmod_bounds a h
  have key := Int.mul_fdiv_add_fmod a b
  generalize a.fdiv b = m at key ⊢
  generalize a.fmod b = r at key pos' neg'
  -- both remainders are between 0 and b, so b times the difference of the quotients is less than b
  have d : b * (n - m) = r - (a - b * n) := by rw [Int.mul_sub]; omega
  -- A product with a factor that is no less than 1, or no more than -1, is as large as the other factor.
  have large (x y : Int) (hx : 0 ≤ x) (hy : 1 ≤ y) : x ≤ x * y := by simpa using Int.mul_le_mul_of_nonneg_left hy hx
  have same : n - m = 0 := by
    rcases Std.lt_trichotomy b 0 with hb | hb | hb
    · have := neg hb; have := neg' hb
      rcases Std.lt_trichotomy (n - m) 0 with hn | hn | hn
      · have := large (-b) (-(n - m)) (by omega) (by omega); rw [Int.neg_mul_neg] at this; omega
      · exact hn
      · have := large (-b) (n - m) (by omega) (by omega); rw [Int.neg_mul] at this; omega
    · exact absurd hb h
    · have := pos hb; have := pos' hb
      rcases Std.lt_trichotomy (n - m) 0 with hn | hn | hn
      · have := large b (-(n - m)) (by omega) (by omega); rw [Int.mul_neg] at this; omega
      · exact hn
      · have := large b (n - m) (by omega) (by omega); omega
  omega

/-- "The notation “x modulo y” (y must be finite and non-zero) computes a value k of the same sign as y (or zero) such that abs(k) < abs(y) and
x - k = q × y for some integer q." -/
theorem modulo_spec {x y : Math} {p q : Rat} (hx : x.rat? = some p) (hy : y.rat? = some q) (h : q ≠ 0) : ∃ k : Rat,
    (modulo x y).bind rat? = some k ∧ (0 < q → 0 ≤ k ∧ k < q) ∧ (q < 0 → q < k ∧ k ≤ 0) ∧ ∃ n : Int, p - k = n * q := by
  refine ⟨p - q * (p / q).floor, ?_, (sub_mul_floor h).1, (sub_mul_floor h).2, (p / q).floor, by grind⟩
  have general (x y : Math) (hx : x.rat? = some p) (hy : y.rat? = some q) : (match x.rat?, y.rat? with
      | some p, some q => if q = 0 then none else some (ofRat (p - q * (p / q).floor))
      | _, _ => none).bind rat? = some (p - q * (p / q).floor) := by
    simp only [hx, hy, h, ite_false, Option.bind_some, rat?_ofRat]
  cases x with
  | int a => cases y with
    | int b =>
      simp only [rat?, Option.some.injEq] at hx hy; subst hx; subst hy
      have hb : b ≠ 0 := by simpa using h
      simp only [modulo, hb, ite_false, Option.bind_some, rat?, Option.some.injEq]
      rw [floor_div_intCast hb, Int.fmod_def, Rat.intCast_sub, Rat.intCast_mul]
    | _ => exact general _ _ hx hy
  | _ => exact general _ _ hx hy

end Math

end Ecma
