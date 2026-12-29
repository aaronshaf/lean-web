import Crypto.Lattice.Decryption

/-!
# What the theorems about ML-KEM's encodings refuse

As `Test/KemStrength.lean` does for decapsulation (spec 005 FR13): what each theorem says is a predicate of an implementation, which ours
meets and a wrong one does not.
-/

namespace Crypto.Test.KemStrength

open Crypto Crypto.MlKem
open Crypto.Lattice (unpack)

/-! ## Bytes -/

/-- 1 and then zeros. -/
def firstOne : Vector Nat 256 := Vector.ofFn fun i => if i.val = 0 then 1 else 0

/-- spec 063 FR7: numbers with the most significant byte first, the other order of bytes, are refused by `Lattice.unpack_pack` and
`Lattice.pack_unpack`. -/
theorem big_endian_is_refused :
    (¬ ∀ (d : Nat) (F : Vector Nat 256), (∀ x ∈ F, x < 2 ^ d) → unpack d (ofNatBE (32 * d) (Lattice.join d F.toList)) = F) ∧
      ¬ ∀ (d : Nat) (B : ByteArray), B.size = 32 * d → ofNatBE (32 * d) (Lattice.join d (unpack d B).toList) = B :=
  ⟨fun h => absurd (h 1 firstOne (by decide +kernel)) (by decide +kernel),
    fun h => absurd (h 1 (ByteArray.empty.push 1 ++ zeros 31) (by decide +kernel)) (by decide +kernel)⟩

/-! ## Rounding -/

/-- spec 063 FR7: rounding down is refused by `MlKem.compress_decompress`. -/
theorem rounding_down_is_refused : ¬ ∀ d < 12, ∀ y < 2 ^ d, 2 ^ d * (decompress d y).val / q % 2 ^ d = y := fun h =>
  absurd (h 2 (by decide) 1 (by decide)) (by decide +kernel)

end Crypto.Test.KemStrength
