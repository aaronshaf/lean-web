import Crypto.Number.Field

/-!
# Twisted Edwards curves

a x² + y² = 1 + d x² y², with the addition of RFC 8032, 3: that a sum is on the curve, and that its denominators are not 0 when
a is a square and d is not, so that the addition is complete. Ed25519 has a = -1 and Ed448 a = 1.
-/

namespace Crypto

theorem Edwards.rearrange {p : Nat} [IsPrime p] (d u v : Field p) : d * u * u * (v * v) = d * ((u * v) * (u * v)) := by grind

theorem Edwards.square {p : Nat} [IsPrime p] {d A B : Field p} (nz : B ≠ 0) (key : A * A = d * (B * B)) : (A / B) * (A / B) = d := by
  grind

/-- With a square a = s², d not a square, 2 ≠ 0, two points of a x² + y² = 1 + d x² y², and e with e² = 1,
d x₁x₂y₁y₂ ≠ e: the denominators of the sum, 1 + d x₁x₂y₁y₂ and 1 - d x₁x₂y₁y₂, are not 0 (Bernstein and Lange, "Faster
addition and doubling on elliptic curves", Theorem 3.3) (spec 063 FR5). -/
theorem Edwards.denominator_ne {p : Nat} [IsPrime p] {a d s x1 y1 x2 y2 e : Field p} (hs : s * s = a)
    (two : (2 : Field p) ≠ 0) (hd : ∀ z : Field p, z * z ≠ d) (he : e * e = 1)
    (h1 : a * x1 * x1 + y1 * y1 = 1 + d * x1 * x1 * y1 * y1) (h2 : a * x2 * x2 + y2 * y2 = 1 + d * x2 * x2 * y2 * y2) :
    d * x1 * x2 * y1 * y2 ≠ e := by
  intro h
  have hx1 : x1 ≠ 0 := by intro zero; subst zero; grind
  have hx2 : x2 ≠ 0 := by intro zero; subst zero; grind
  have hy1 : y1 ≠ 0 := by intro zero; subst zero; grind
  have hy2 : y2 ≠ 0 := by intro zero; subst zero; grind
  -- d x₂²y₂² (a x₁² + y₁²) = d x₂²y₂² + (d x₁x₂y₁y₂)² = d x₂²y₂² + 1 = a x₂² + y₂².
  have star : d * (x2 * y2) * (x2 * y2) * (a * x1 * x1 + y1 * y1) = a * x2 * x2 + y2 * y2 :=
    calc d * (x2 * y2) * (x2 * y2) * (a * x1 * x1 + y1 * y1)
        = d * (x2 * y2) * (x2 * y2) * (1 + d * x1 * x1 * y1 * y1) := by rw [h1]
      _ = d * x2 * x2 * y2 * y2 + (d * x1 * x2 * y1 * y2) * (d * x1 * x2 * y1 * y2) := by grind
      _ = 1 + d * x2 * x2 * y2 * y2 := by rw [h, he]; grind
      _ = a * x2 * x2 + y2 * y2 := h2.symm
  -- So d is the square of (s x₂ ± e y₂) / (x₂ y₂ (s x₁ ± y₁)), unless s x₁ + y₁ and s x₁ - y₁ are both 0.
  have plus : d * (x2 * y2) * (x2 * y2) * ((s * x1 + y1) * (s * x1 + y1)) = (s * x2 + e * y2) * (s * x2 + e * y2) :=
    calc d * (x2 * y2) * (x2 * y2) * ((s * x1 + y1) * (s * x1 + y1))
        = d * (x2 * y2) * (x2 * y2) * ((s * s) * x1 * x1 + y1 * y1) + 2 * s * x2 * y2 * (d * x1 * x2 * y1 * y2) := by grind
      _ = (s * s) * x2 * x2 + y2 * y2 + 2 * s * x2 * y2 * e := by rw [hs, star, h]
      _ = (s * x2 + e * y2) * (s * x2 + e * y2) := by
        have : e * e * (y2 * y2) = y2 * y2 := by rw [he]; grind
        grind
  have minus : d * (x2 * y2) * (x2 * y2) * ((s * x1 - y1) * (s * x1 - y1)) = (s * x2 - e * y2) * (s * x2 - e * y2) :=
    calc d * (x2 * y2) * (x2 * y2) * ((s * x1 - y1) * (s * x1 - y1))
        = d * (x2 * y2) * (x2 * y2) * ((s * s) * x1 * x1 + y1 * y1) - 2 * s * x2 * y2 * (d * x1 * x2 * y1 * y2) := by grind
      _ = (s * s) * x2 * x2 + y2 * y2 - 2 * s * x2 * y2 * e := by rw [hs, star, h]
      _ = (s * x2 - e * y2) * (s * x2 - e * y2) := by
        have : e * e * (y2 * y2) = y2 * y2 := by rw [he]; grind
        grind
  by_cases f : s * x1 + y1 = 0
  · by_cases g : s * x1 - y1 = 0
    · -- Then 2 y₁ = 0, and y₁ is not 0.
      exact hy1 (by grind)
    · have nz : x2 * y2 * (s * x1 - y1) ≠ 0 := by grind
      have key : (s * x2 - e * y2) * (s * x2 - e * y2) = d * ((x2 * y2 * (s * x1 - y1)) * (x2 * y2 * (s * x1 - y1))) := by
        rw [← minus]; exact Edwards.rearrange d (x2 * y2) (s * x1 - y1)
      exact hd _ (Edwards.square nz key)
  · have nz : x2 * y2 * (s * x1 + y1) ≠ 0 := by grind
    have key : (s * x2 + e * y2) * (s * x2 + e * y2) = d * ((x2 * y2 * (s * x1 + y1)) * (x2 * y2 * (s * x1 + y1))) := by
      rw [← plus]; exact Edwards.rearrange d (x2 * y2) (s * x1 + y1)
    exact hd _ (Edwards.square nz key)

theorem Edwards.div_form {p : Nat} [IsPrime p] (a d A B P M : Field p) (hp : P ≠ 0) (hm : M ≠ 0)
    (cleared : a * A * A * (M * M) + B * B * (P * P) = (P * M) * (P * M) + d * (A * A) * (B * B)) :
    a * (A / P) * (A / P) + (B / M) * (B / M) = 1 + d * (A / P) * (A / P) * (B / M) * (B / M) := by
  grind

/-- The sum of two points of a x² + y² = 1 + d x² y² is on the curve, when its denominators are not 0 (RFC 8032, 3) (spec 063
FR5). -/
theorem Edwards.add_on_curve {p : Nat} [IsPrime p] {a d x1 y1 x2 y2 : Field p}
    (h1 : a * x1 * x1 + y1 * y1 = 1 + d * x1 * x1 * y1 * y1) (h2 : a * x2 * x2 + y2 * y2 = 1 + d * x2 * x2 * y2 * y2)
    (hp : 1 + d * x1 * x2 * y1 * y2 ≠ 0) (hm : 1 - d * x1 * x2 * y1 * y2 ≠ 0) :
    let x3 := (x1 * y2 + x2 * y1) / (1 + d * x1 * x2 * y1 * y2)
    let y3 := (y1 * y2 - a * x1 * x2) / (1 - d * x1 * x2 * y1 * y2)
    a * x3 * x3 + y3 * y3 = 1 + d * x3 * x3 * y3 * y3 := by
  intro x3 y3
  have cleared : a * (x1 * y2 + x2 * y1) * (x1 * y2 + x2 * y1) *
        ((1 - d * x1 * x2 * y1 * y2) * (1 - d * x1 * x2 * y1 * y2)) +
      (y1 * y2 - a * x1 * x2) * (y1 * y2 - a * x1 * x2) * ((1 + d * x1 * x2 * y1 * y2) * (1 + d * x1 * x2 * y1 * y2)) =
      ((1 + d * x1 * x2 * y1 * y2) * (1 - d * x1 * x2 * y1 * y2)) *
        ((1 + d * x1 * x2 * y1 * y2) * (1 - d * x1 * x2 * y1 * y2)) +
      d * ((x1 * y2 + x2 * y1) * (x1 * y2 + x2 * y1)) * ((y1 * y2 - a * x1 * x2) * (y1 * y2 - a * x1 * x2)) := by
    grind
  exact Edwards.div_form a d _ _ _ _ hp hm cleared

end Crypto
