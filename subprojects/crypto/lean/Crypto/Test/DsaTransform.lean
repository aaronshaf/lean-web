import Crypto.Lattice.Signing

/-!
# What the theorems about ML-DSA's transform refuse

As `Test/DsaStrength.lean` does for sampling (spec 005 FR13): what each theorem says is a predicate of an implementation, which ours
meets and a wrong one does not.
-/

namespace Crypto.Test.DsaStrength

open Crypto Crypto.MlDsa

/-- What `MlDsa.ntt_eq` says of a transform. -/
def Transforms (N : Poly → Poly) : Prop := ∀ w i, i < 256 → (N w).at i = eval w ((1753 : Field q) ^ (2 * bitRev8 i + 1))

/-- spec 063 FR7: `ntt` does that. -/
theorem ntt_spec : Transforms ntt := fun w _ hi => ntt_eq w hi

/-- X. -/
def x1 : Poly := Vector.ofFn fun i => if i.val = 1 then 1 else 0

/-- The values in the natural order, without BitRev_8. -/
def naturalOrder (w : Poly) : Poly := Vector.ofFn fun j => eval w ((1753 : Field q) ^ (2 * j.val + 1))

/-- spec 063 FR7: it is refused, and so is a transform that does nothing. -/
theorem natural_order_is_refused : ¬ Transforms naturalOrder ∧ ¬ Transforms id := by
  constructor
  · intro h
    have := h x1 1 (by decide)
    exact absurd this (by decide +kernel)
  · intro h
    exact absurd (h x1 0 (by decide)) (by decide +kernel)

end Crypto.Test.DsaStrength
