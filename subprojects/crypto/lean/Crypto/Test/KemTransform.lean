import Crypto.Lattice.Decryption

/-!
# What the theorems about ML-KEM's transform refuse

As `Test/KemStrength.lean` does for decapsulation (spec 005 FR13): what each theorem says is a predicate of an implementation, which ours
meets and a wrong one does not.
-/

namespace Crypto.Test.KemStrength

open Crypto Crypto.MlKem

/-- What `MlKem.ntt_eq` says of a transform. -/
def Transforms (N : Poly → Poly) : Prop :=
  ∀ f i r, i < 128 → r < 2 → (N f).at (2 * i + r) = Lattice.residue f 2 ((17 : Field q) ^ (2 * bitRev7 i + 1)) r

/-- spec 063 FR7: `ntt` does that. -/
theorem ntt_spec : Transforms ntt := fun f _ _ hi hr => ntt_eq f hi hr

/-- X and X². -/
def x1 : Poly := Vector.ofFn fun i => if i.val = 1 then 1 else 0
def x2 : Poly := Vector.ofFn fun i => if i.val = 2 then 1 else 0

/-- The transform with its blocks in the natural order, without BitRev_7. -/
def naturalOrder (f : Poly) : Poly := Vector.ofFn fun j => Lattice.residue f 2 ((17 : Field q) ^ (2 * (j.val / 2) + 1)) (j.val % 2)

/-- spec 063 FR7: it is refused, and so is a transform that does nothing. -/
theorem natural_order_is_refused : ¬ Transforms naturalOrder ∧ ¬ Transforms id := by
  constructor
  · intro h
    exact absurd (h x2 1 0 (by decide) (by decide)) (by decide +kernel)
  · intro h
    exact absurd (h x2 0 0 (by decide) (by decide)) (by decide +kernel)

end Crypto.Test.KemStrength
