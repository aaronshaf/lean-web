import Ecma.Log2

/-!
# Integers near a large power of two

BigInt.asIntN and BigInt.asUintN take an integer modulo 2 ^ _bits_, for up to 2 ^ 53 - 1 bits (§21.2.2.1, §21.2.2.2). Such a
power has more digits than there is memory, and nobody needs them: the integer is far smaller, so it stays as it is, or a
negative one is added to the power. The number 2 ^ n + a is kept as `n` and `a`, and these theorems say that the operations on
the two are those on the number.
-/

namespace Ecma.NearPower

/-- Whether an integer is small beside `2 ^ n`: less than half of it. -/
def isSmall (a : Int) (n : Nat) : Bool := Nat.ble (log2 a.natAbs + 2) n

theorem lt_of_isSmall {a : Int} {n : Nat} (h : isSmall a n = true) : 2 * a.natAbs < 2 ^ n := by
  have h : log2 a.natAbs + 2 ≤ n := Nat.le_of_ble_eq_true h
  rw [log2_eq] at h
  have h1 : a.natAbs < 2 ^ (Nat.log2 a.natAbs + 1) := Nat.lt_log2_self
  have h2 : 2 ^ (Nat.log2 a.natAbs + 1) * 2 ≤ 2 ^ n := Nat.pow_le_pow_right (n := 2) (by decide) h
  omega

theorem bounds {a : Int} {n : Nat} (h : isSmall a n = true) : 2 * a < 2 ^ n ∧ -(2 ^ n) < 2 * a := by
  have h := lt_of_isSmall h
  have hp : ((2 ^ n : Nat) : Int) = 2 ^ n := by simp
  omega

/-- spec 012 FR7, spec 011 FR8: what a small integer is modulo `2 ^ n`: itself, or `2 ^ n + a` for a negative one. -/
theorem emod_two_pow {a : Int} {n : Nat} (h : isSmall a n = true) : a % 2 ^ n = if 0 ≤ a then a else 2 ^ n + a := by
  have ⟨h1, h2⟩ := bounds h
  split
  · exact Int.emod_eq_of_lt (by assumption) (by omega)
  · rw [← Int.add_emod_left]
    exact Int.emod_eq_of_lt (by omega) (by omega)

/-- What a number is divided by `2 ^ n`, rounded down: its integer part without the last `n` bits. BigInt::leftShift does that for a
shift to the right (§6.1.6.2.9), and it takes no power of 2. -/
theorem floor_div_two_pow (q : Rat) (n : Nat) : (q / ((2 ^ n : Nat) : Rat)).floor = q.floor >>> n := by
  have hpos : (0 : Rat) < ((2 ^ n : Nat) : Rat) := Rat.natCast_pos.2 (Nat.two_pow_pos n)
  have hq : q / ((2 ^ n : Nat) : Rat) * ((2 ^ n : Nat) : Rat) = q := by
    rw [Rat.div_def, Rat.mul_assoc, Rat.inv_mul_cancel _ (Rat.ne_of_gt hpos), Rat.mul_one]
  have hle : ∀ x : Int, x ≤ (q / ((2 ^ n : Nat) : Rat)).floor ↔ x ≤ q.floor >>> n := fun x => by
    rw [Int.shiftRight_eq_div_pow, Int.le_ediv_iff_mul_le (by exact_mod_cast Nat.two_pow_pos n), Rat.le_floor_iff, Rat.le_floor_iff,
      Rat.intCast_mul]
    show _ ↔ (x : Rat) * ((2 ^ n : Nat) : Rat) ≤ _
    conv => rhs; rw [← hq]
    exact ⟨fun h => Rat.mul_le_mul_of_nonneg_right h (Rat.le_of_lt hpos), fun h => Rat.le_of_mul_le_mul_right h hpos⟩
  exact Int.le_antisymm ((hle _).1 (Int.le_refl _)) ((hle _).2 (Int.le_refl _))

/-- How 2 ^ n + a and 2 ^ m + b compare, when `a` and `b` are small beside both powers. -/
def compare (n : Nat) (a : Int) (m : Nat) (b : Int) : Option Ordering :=
  match isSmall a n && isSmall b n && isSmall a m && isSmall b m with
  | true => some (match Nat.blt n m, Nat.blt m n, decide (a < b), decide (b < a) with
    | true, _, _, _ => .lt
    | _, true, _, _ => .gt
    | _, _, true, _ => .lt
    | _, _, _, true => .gt
    | _, _, _, _ => .eq)
  | false => none

theorem blt_false {n m : Nat} (h : m ≤ n) : Nat.blt n m = false := by
  cases hb : Nat.blt n m
  · rfl
  · rw [Nat.blt_eq] at hb; omega

theorem two_pow_lt {n m : Nat} (h : n < m) : (2 : Int) * 2 ^ n ≤ 2 ^ m := by
  have : 2 ^ n * 2 ≤ 2 ^ m := Nat.pow_le_pow_right (n := 2) (by decide) h
  have h1 : ((2 ^ n : Nat) : Int) = 2 ^ n := by simp
  have h2 : ((2 ^ m : Nat) : Int) = 2 ^ m := by simp
  omega

/-- spec 012 FR7, spec 011 FR8: when `compare` answers, it says how the two integers compare. -/
theorem compare_spec {n m : Nat} {a b : Int} {o : Ordering} (h : compare n a m b = some o) :
    (o = .lt ↔ (2 ^ n + a : Int) < 2 ^ m + b) ∧ (o = .gt ↔ (2 ^ m + b : Int) < 2 ^ n + a) := by
  unfold compare at h
  split at h
  · next hs =>
    simp only [Bool.and_eq_true] at hs
    obtain ⟨⟨⟨ha, hb⟩, ha'⟩, hb'⟩ := hs
    have ⟨a1, a2⟩ := bounds ha
    have ⟨b1, b2⟩ := bounds hb
    have ⟨a3, a4⟩ := bounds ha'
    have ⟨b3, b4⟩ := bounds hb'
    rcases Nat.lt_trichotomy n m with hl | rfl | hl
    · have := two_pow_lt hl
      simp only [Nat.blt_eq.mpr hl, Option.some.injEq] at h
      subst h
      constructor <;> simp <;> omega
    · simp only [blt_false (Nat.le_refl n)] at h
      rcases Int.lt_trichotomy a b with hab | rfl | hab
      · simp [hab] at h
        subst h
        constructor <;> simp <;> omega
      · simp at h
        subst h
        constructor <;> simp
      · simp [hab, show ¬a < b by omega] at h
        subst h
        constructor <;> simp <;> omega
    · have := two_pow_lt hl
      simp only [blt_false (Nat.le_of_lt hl), Nat.blt_eq.mpr hl, Option.some.injEq] at h
      subst h
      constructor <;> simp <;> omega
  · cases h

/-- A small integer is less than 2 ^ n + b. -/
theorem lt_power {a b : Int} {n : Nat} (ha : isSmall a n = true) (hb : isSmall b n = true) : a < 2 ^ n + b := by
  have := bounds ha
  have := bounds hb
  omega

end Ecma.NearPower
