import Crypto.Number.Field
import Crypto.Number.Primes

/-!
# Examples of numbers modulo a prime

The fields that the curves compute in: a small one, whole, and that of P-256.
-/

namespace Crypto.Test.Field

open Crypto

/-- 7 is prime, which the field below needs. -/
instance : IsPrime 7 := ⟨Primes.prime_of_certified (by decide)⟩

/-! ## A small field -/

/-- spec 063 FR5: the inverses modulo 7, that of 0 being 0; Fermat's little theorem for each element; and the square roots of the
squares 0, 1, 2 and 4, where 3, 5 and 6 have none. -/
theorem field_seven :
    ((List.range 7).map fun (n : Nat) => ((n : Field 7)⁻¹).val) = [0, 1, 4, 5, 2, 3, 6] ∧
      ((List.range 7).all fun (n : Nat) => (n : Field 7) = 0 ∨ (n : Field 7) ^ 6 = 1) ∧
      ((List.range 7).map fun (n : Nat) => ((n : Field 7).sqrt?).map Field.val) =
        [some 0, some 1, some 4, none, some 2, none, none] := by decide +kernel

/-! ## The field of P-256 -/

abbrev p256 : Nat := 2 ^ 256 - 2 ^ 224 + 2 ^ 192 + 2 ^ 96 - 1

instance : IsPrime p256 := ⟨Primes.p256⟩

/-- The coordinates of the generator of P-256 (SP 800-186, 3.2.1.3). -/
def gx : Field p256 := 0x6b17d1f2e12c4247f8bce6e563a440f277037d812deb33a0f4a13945d898c296
def gy : Field p256 := 0x4fe342e2fe1a7f9b8ee7eb4a7c0f9e162bce33576b315ececbb6406837bf51f5

set_option maxRecDepth 100000 in
/-- spec 063 FR5: in the field of P-256, an inverse and Fermat's little theorem; the generator is a point of the curve
y² = x³ - 3x + b; and of its y² the square root that `sqrt?` finds is y or -y, as SEC 1, 2.3.4 needs. -/
theorem field_p256 :
    gx * gx⁻¹ = 1 ∧ gx ^ (p256 - 1) = 1 ∧
      gy * gy = gx * gx * gx - 3 * gx + 0x5ac635d8aa3a93e7b3ebbd55769886bc651d06b0cc53b0f63bce3c3e27d2604b ∧
      ((gy * gy).sqrt? = some gy ∨ (gy * gy).sqrt? = some (-gy)) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel

end Crypto.Test.Field
