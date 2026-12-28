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

/-- What a small integer is modulo `2 ^ n`: itself, or `2 ^ n + a` for a negative one. -/
theorem emod_two_pow {a : Int} {n : Nat} (h : isSmall a n = true) : a % 2 ^ n = if 0 ≤ a then a else 2 ^ n + a := by
  have ⟨h1, h2⟩ := bounds h
  split
  · exact Int.emod_eq_of_lt (by assumption) (by omega)
  · rw [← Int.add_emod_left]
    exact Int.emod_eq_of_lt (by omega) (by omega)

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
