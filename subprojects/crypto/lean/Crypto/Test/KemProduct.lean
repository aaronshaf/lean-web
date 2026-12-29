import Crypto.Test.KemTransform

/-!
# What the theorems about ML-KEM's inverse transform and its products refuse

As `Test/KemStrength.lean` does for decapsulation (spec 005 FR13): what each theorem says is a predicate of an implementation, which ours
meets and a wrong one does not.
-/

namespace Crypto.Test.KemStrength

open Crypto Crypto.MlKem

set_option maxRecDepth 100000 in
theorem scaled_differs : ¬ x1.scale (2 ^ 7) = x1 := fun h => by
  have same : (x1.scale (2 ^ 7)).at 1 = x1.at 1 := by rw [h]
  exact absurd same (by decide +kernel)

/-- spec 063 FR7: an inverse without the last factor, 3303, does not undo the transform (`MlKem.nttInverse_ntt`), and the transform does
not undo it either (`MlKem.ntt_nttInverse`). -/
theorem no_last_factor_is_refused : (¬ ∀ f, Lattice.inverse zeta [2, 4, 8, 16, 32, 64, 128] (ntt f) = f) ∧
    ¬ ∀ f, ntt (Lattice.inverse zeta [2, 4, 8, 16, 32, 64, 128] f) = f :=
  ⟨fun h => scaled_differs ((inverse_ntt x1).symm.trans (h x1)),
    fun h => scaled_differs ((Lattice.transform_inverse [128, 64, 32, 16, 8, 4, 2] zeta_opposite x1).symm.trans (h x1))⟩

set_option maxRecDepth 100000 in
/-- X is X modulo X² - 17. -/
theorem ntt_x1 : (ntt x1).at 0 = 0 ∧ (ntt x1).at 1 = 1 :=
  ⟨(ntt_eq x1 (i := 0) (r := 0) (by decide) (by decide)).trans (by decide +kernel),
    (ntt_eq x1 (i := 0) (r := 1) (by decide) (by decide)).trans (by decide +kernel)⟩

/-- The product number by number, which is ML-DSA's. -/
def byNumbers (f g : Poly) : Poly := Vector.ofFn fun i => f[i] * g[i]

theorem at_byNumbers (f g : Poly) {i : Nat} (hi : i < 256) : (byNumbers f g).at i = f.at i * g.at i := by
  rw [byNumbers, Lattice.Poly.at_ofFn _ _ hi, Lattice.Poly.getElem_eq_at, Lattice.Poly.getElem_eq_at]

theorem at_product (f g : Poly) : (multiply f g).at 0 = f.at 0 * g.at 0 + f.at 1 * g.at 1 * Lattice.root zeta 2 0 :=
  at_multiply f g (j := 0) (by decide)

/-- spec 063 FR7: it is no product of ML-KEM's residues (`MlKem.ntt_mul`): X² is 17 modulo X² - 17, and not 0. -/
theorem product_by_numbers_is_refused : ¬ ∀ f g : Poly, ntt (f.mul g) = byNumbers (ntt f) (ntt g) := fun h => by
  have same := (congrArg (Lattice.Poly.at · 0) (ntt_mul x1 x1)).symm.trans (congrArg (Lattice.Poly.at · 0) (h x1 x1))
  have values : (0 : Field q) * 0 + 1 * 1 * Lattice.root zeta 2 0 = 0 * 0 := by
    have := (at_product (ntt x1) (ntt x1)).symm.trans (same.trans (at_byNumbers _ _ (by decide)))
    rwa [ntt_x1.1, ntt_x1.2] at this
  rw [root_eq 0 (by decide)] at values
  exact absurd values (by decide +kernel)

end Crypto.Test.KemStrength
