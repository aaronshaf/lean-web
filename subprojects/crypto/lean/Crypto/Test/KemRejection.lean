import Crypto.Test.KemStrength

/-!
# What the theorem about ML-KEM's rejection refuses

As `Test/KemStrength.lean` does for the secret of a message (spec 005 FR13): a decapsulation that never rejects.
-/

namespace Crypto.Test.KemStrength

open Crypto Crypto.MlKem

/-- 64 bytes whose first number of 2 bits is 1, which no message gives: compressed to 2 bits, 0 and 1665 are 0 and 2. -/
def neither : ByteArray := (ByteArray.empty.push 1) ++ zeros 63

theorem rejection_of_it_zeros : (J (zeros 32 ++ neither))[0]! = 82 := by decide +kernel
theorem rejection_of_it_ones : (J (ones ++ neither))[0]! = 111 := by decide +kernel

theorem rejections_of_it_differ : J (zeros 32 ++ neither) ≠ J (ones ++ neither) := fun same =>
  absurd (rejection_of_it_zeros.symm.trans ((congrArg (·[0]!) same).trans rejection_of_it_ones)) (by decide)

theorem first_of_it : (Lattice.unpack 2 neither)[0] = 1 := by decide +kernel

theorem no_message_gives_it (m : ByteArray) : shorten 2 (lengthen 1 m) ≠ neither := fun same => by
  have zero : 0 < 256 := by decide
  have first : (Lattice.unpack 2 (shorten 2 (lengthen 1 m)))[0] = compress 2 (decompress 1 (Lattice.unpack 1 m)[0]) := by
    rw [← at_lengthen 1 m zero, ← Lattice.Poly.getElem_nat _ zero]
    simp only [unpack_shorten, Vector.getElem_map]
  have none_ : ∀ b < 2, compress 2 (decompress 1 b) ≠ 1 := by decide +kernel
  refine none_ _ (Lattice.unpack_lt 1 m zero) ?_
  rw [← first]
  exact (congrArg (fun B => (Lattice.unpack 2 B)[0]) same).trans first_of_it

/-- spec 063 FR15: the second is refused by a ciphertext that no message gives. -/
theorem never_rejecting_is_refused : ¬ Rejects neverRejecting := fun h => by
  have secret (z : ByteArray) (hz : z.size = 32) :
      (G (pkeDecrypt (bare 2) .empty neither ++ H (G ((zeros 32).push 0)).1)).1 = J (z ++ neither) := by
    have keys := keys_bare 2 (d := zeros 32) (by decide +kernel) hz
    have given := h keys (c := neither) (by decide +kernel) fun m K sent => by
      obtain ⟨_, encrypted, _⟩ := encaps_eq.mp sent
      rw [encrypts_bare, Option.some.injEq] at encrypted
      exact absurd encrypted (no_message_gives_it m)
    rw [neverRejecting, (keyGen_eq keys).2.2.2.1, Option.some.injEq, decrypts_bare] at given
    rw [decrypts_bare]
    exact given
  exact rejections_of_it_differ ((secret (zeros 32) (by decide +kernel)).symm.trans (secret ones (by decide +kernel)))

end Crypto.Test.KemStrength
