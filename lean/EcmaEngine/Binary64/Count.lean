import EcmaEngine.Binary64.Bits
import EcmaEngine.Binary64.Laws

/-!
# How many Numbers there are

ECMA-262 counts the values of the Number type (§6.1.6.1). Here each of them gets a number of its own, and there are as many numbers as the
text says there are values.
-/

namespace EcmaEngine.Binary64

/-- Whether a Number is one of the "finite" ones (§6.1.6.1). -/
def isFinite : Binary64 → Bool
  | .finite .. => true
  | _ => false

/-- The place of a magnitude among all magnitudes, the smallest first: `m * 2 ^ e` units. -/
def place (m e : Nat) : Nat := e * 2 ^ 52 + m

/-- The place of a Number among all: the finite ones that are not negative, those that are, the infinities and *NaN*. -/
def order : Binary64 → Nat
  | .finite false m e _ => place m e
  | .finite true m e _ => 2047 * 2 ^ 52 + place m e
  | .inf false => 2 ^ 64 - 2 ^ 53
  | .inf true => 2 ^ 64 - 2 ^ 53 + 1
  | .nan => 2 ^ 64 - 2 ^ 53 + 2

theorem place_lt {m e : Nat} (h : canonical m e = true) : place m e < 2047 * 2 ^ 52 := by
  rw [canonical_iff] at h; unfold place; omega

theorem place_inj {m e m' e' : Nat} (h : canonical m e = true) (h' : canonical m' e' = true) (hp : place m e = place m' e') :
    m = m' ∧ e = e' := by
  rw [canonical_iff] at h h'; unfold place at hp; omega

theorem place_surj {n : Nat} (h : n < 2047 * 2 ^ 52) : ∃ m e, canonical m e = true ∧ place m e = n := by
  by_cases hs : n < 2 ^ 53
  · exact ⟨n, 0, by rw [canonical_iff]; omega, by unfold place; omega⟩
  · exact ⟨n % 2 ^ 52 + 2 ^ 52, n / 2 ^ 52 - 1, by rw [canonical_iff]; omega, by unfold place; omega⟩

/-- spec 012 FR1 (§6.1.6.1): "The other 18,437,736,874,454,810,624 (that is, 2^64 - 2^53) values are called the finite numbers. Half of these
are positive numbers and half are negative numbers": each has a number below that of its own, each number belongs to one, and the first
half of them belongs to those without a sign. -/
theorem finite_numbers : (∀ x : Binary64, x.isFinite = true → x.order < 18437736874454810624) ∧
    (∀ x y : Binary64, x.order = y.order → x = y) ∧
    (∀ n < 18437736874454810624, ∃ x : Binary64, x.isFinite = true ∧ x.order = n) ∧
    (∀ x : Binary64, x.isFinite = true → (x.order < 18437736874454810624 / 2 ↔ x.view.isNeg = false)) ∧
    18437736874454810624 = 2 ^ 64 - 2 ^ 53 := by
  refine ⟨?_, ?_, ?_, ?_, by decide⟩
  · intro x h
    cases x with
    | finite neg m e hc => have := place_lt hc; cases neg <;> simp only [order] <;> omega
    | _ => cases h
  · intro x y h
    cases x with
    | nan => cases y with
      | nan => rfl
      | inf s => cases s <;> simp [order] at h
      | finite s m e hc => have := place_lt hc; cases s <;> simp only [order] at h <;> omega
    | inf s => cases y with
      | nan => cases s <;> simp [order] at h
      | inf t => cases s <;> cases t <;> first | rfl | simp [order] at h
      | finite t m e hc => have := place_lt hc; cases s <;> cases t <;> simp only [order] at h <;> omega
    | finite s m e hc =>
      have hp := place_lt hc
      cases y with
      | nan => cases s <;> simp only [order] at h <;> omega
      | inf t => cases s <;> cases t <;> simp only [order] at h <;> omega
      | finite t m' e' hc' =>
        have hp' := place_lt hc'
        cases s <;> cases t <;> simp only [order] at h <;> first
          | omega
          | (obtain ⟨rfl, rfl⟩ := place_inj hc hc' (by omega); rfl)
  · intro n h
    by_cases hn : n < 2047 * 2 ^ 52
    · obtain ⟨m, e, hc, hp⟩ := place_surj hn
      exact ⟨.finite false m e hc, rfl, hp⟩
    · obtain ⟨m, e, hc, hp⟩ := place_surj (n := n - 2047 * 2 ^ 52) (by omega)
      exact ⟨.finite true m e hc, rfl, by simp only [order, hp]; omega⟩
  · intro x h
    cases x with
    | finite neg m e hc =>
      have := place_lt hc
      show _ ↔ (view _).isNeg = false
      rw [isNeg_finite]
      cases neg <;> simp only [order] <;> simp <;> omega
    | _ => cases h

/-- spec 012 FR1 (§6.1.6.1): "The Number type has exactly 18,437,736,874,454,810,627 (that is, 2^64 - 2^53 + 3) values, representing the
double-precision floating point IEEE 754-2019 binary64 values …, except that the 9,007,199,254,740,990 (that is, 2^53 - 2) distinct NaN
values of the IEEE Standard are represented in ECMAScript as a single special *NaN* value." -/
theorem number_type : (∀ x : Binary64, x.order < 18437736874454810627) ∧ (∀ x y : Binary64, x.order = y.order → x = y) ∧
    (∀ n < 18437736874454810627, ∃ x : Binary64, x.order = n) ∧ 18437736874454810627 = 2 ^ 64 - 2 ^ 53 + 3 := by
  obtain ⟨hf, hi, hs, _⟩ := finite_numbers
  refine ⟨?_, hi, ?_, by decide⟩
  · intro x
    cases x with
    | nan => decide
    | inf s => cases s <;> decide
    | finite s m e hc => have := hf (.finite s m e hc) rfl; omega
  · intro n h
    by_cases hn : n < 18437736874454810624
    · obtain ⟨x, _, hx⟩ := hs n hn; exact ⟨x, hx⟩
    · rcases (by omega : n = 2 ^ 64 - 2 ^ 53 ∨ n = 2 ^ 64 - 2 ^ 53 + 1 ∨ n = 2 ^ 64 - 2 ^ 53 + 2) with rfl | rfl | rfl
      · exact ⟨.inf false, rfl⟩
      · exact ⟨.inf true, rfl⟩
      · exact ⟨.nan, rfl⟩

end EcmaEngine.Binary64
