import Crypto.Test.DsaTransform

/-!
# What the theorems about ML-DSA's inverse transform and its products refuse

As `Test/DsaStrength.lean` does for sampling (spec 005 FR13): what each theorem says is a predicate of an implementation, which ours
meets and a wrong one does not.
-/

namespace Crypto.Test.DsaStrength

open Crypto Crypto.MlDsa

/-- What `MlDsa.nttInverse_ntt` and `MlDsa.ntt_nttInverse` say of an inverse. -/
def Inverts (I : Poly → Poly) : Prop := (∀ w, I (ntt w) = w) ∧ ∀ w, ntt (I w) = w

/-- spec 063 FR7: ours does. -/
theorem inverts_spec : Inverts nttInverse := ⟨nttInverse_ntt, ntt_nttInverse⟩

set_option maxRecDepth 100000 in
theorem scaled_differs : ¬ x1.scale (2 ^ 8) = x1 := fun h => by
  have same : (x1.scale (2 ^ 8)).at 1 = x1.at 1 := by rw [h]
  exact absurd same (by decide +kernel)

/-- spec 063 FR7: an inverse without its last factor, 8347681 (Algorithm 42, step 21), is refused both ways: by `MlDsa.nttInverse_ntt`, and
by `MlDsa.ntt_nttInverse`. -/
theorem no_last_factor_is_refused : (¬ ∀ w, Lattice.inverse zeta [1, 2, 4, 8, 16, 32, 64, 128] (ntt w) = w) ∧
    ¬ ∀ w, ntt (Lattice.inverse zeta [1, 2, 4, 8, 16, 32, 64, 128] w) = w :=
  ⟨fun h => scaled_differs ((inverse_ntt x1).symm.trans (h x1)),
    fun h => scaled_differs ((Lattice.transform_inverse [128, 64, 32, 16, 8, 4, 2, 1] zeta_opposite x1).symm.trans (h x1))⟩

/-- What `MlDsa.ntt_mul` says of a product of T_q. -/
def Multiplies (M : Poly → Poly → Poly) : Prop := ∀ a b, ntt (a.mul b) = M (ntt a) (ntt b)

/-- spec 063 FR7: ours does. -/
theorem multiplies_spec : Multiplies multiply := ntt_mul

/-- A product number by number with each number's square: the product of a field's elements, but not of these. -/
def squares (a b : Poly) : Poly := Vector.ofFn fun i => a[i] * a[i] * b[i]

/-- X². -/
def x2 : Poly := Vector.ofFn fun i => if i.val = 2 then 1 else 0

/-- X X = X², by the product of R_q: the only coefficient of X is the one of X¹. -/
theorem x1_mul_x1 : x1.mul x1 = x2 := Lattice.Poly.ext_at fun j hj => by
  rw [Lattice.Poly.mul, Lattice.Poly.at_sum _ _ _ hj]
  rw [Lattice.total_congr (G := fun i => (if i = 1 then (1 : Field q) else 0) * (x1.shifts i).at j) fun i hi => by
    rw [Lattice.Poly.at_scale _ _ _ hj, x1, Lattice.Poly.at_ofFn _ _ hi]]
  have single : (Lattice.total 256 fun i => (if i = 1 then (1 : Field q) else 0) * (x1.shifts i).at j) = (x1.shifts 1).at j := by
    have := Lattice.total_single 256 1 (fun i => (x1.shifts i).at j)
    rw [ite_eq_left (by decide)] at this
    rw [← this]
    exact Lattice.total_congr fun i _ => by
      by_cases h : i = 1
      · subst h; grind
      · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]; grind
  rw [single, show x1.shifts 1 = x1.shift from rfl, Lattice.Poly.at_shift _ _ hj, x2, Lattice.Poly.at_ofFn _ _ hj]
  by_cases zero : j = 0
  · subst zero
    rw [ite_eq_left rfl, x1, Lattice.Poly.at_ofFn _ _ (by decide)]
    dsimp only
    rw [ite_eq_right (by decide), ite_eq_right (by decide)]
    grind
  · rw [ite_eq_right zero, x1, Lattice.Poly.at_ofFn _ _ (by omega)]
    dsimp only
    by_cases two : j = 2
    · rw [ite_eq_left (by omega), ite_eq_left two]
    · rw [ite_eq_right (by omega), ite_eq_right two]

set_option maxRecDepth 100000 in
/-- The values of X and X² at ζ^(2 BitRev_8(0) + 1) = 1753. -/
theorem values_at_zero : (ntt x1).at 0 = 1753 ∧ (ntt x2).at 0 = 1753 * 1753 := by
  constructor
  · rw [ntt_eq x1 (by decide)]; decide +kernel
  · rw [ntt_eq x2 (by decide)]; decide +kernel

/-- spec 063 FR7: it is refused by X times X: 1753² is not 1753³. -/
theorem squares_is_refused : ¬ Multiplies squares := fun h => by
  have same := congrArg (Lattice.Poly.at · 0) (h x1 x1)
  rw [x1_mul_x1, squares, Lattice.Poly.at_ofFn _ _ (by decide)] at same
  simp only [Lattice.Poly.getElem_eq_at] at same
  rw [values_at_zero.1, values_at_zero.2] at same
  exact absurd same (by decide +kernel)

end Crypto.Test.DsaStrength
