import Crypto.Test.Curve

/-!
# Examples of points

Points of P-256 read and written, computed by the kernel, and a case on each side of each limit.
-/

namespace Crypto.Test.Curve

open Crypto Crypto.Curves

set_option maxRecDepth 100000 in
/-- spec 063 FR3: the generator of P-256 in both encodings, and back (SEC 1, 2.3.3 and 2.3.4). -/
theorem encodings :
    (Point.base P256).encode true = ofNatBE 33 0x036b17d1f2e12c4247f8bce6e563a440f277037d812deb33a0f4a13945d898c296 ∧
      (Point.decode ((Point.base P256).encode true) : Option (Point P256)) = some (Point.base P256) ∧
      (Point.decode ((Point.base P256).encode false) : Option (Point P256)) = some (Point.base P256) ∧
      (Point.decode (ByteArray.empty.push 0) : Option (Point P256)) = some .infinity := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel

set_option maxRecDepth 100000 in
/-- spec 063 FR15: what is no point of the curve (SEC 1, 2.3.4): another first byte; another length; a coordinate that is p, not
below it; a point off the curve; and an x for which x³ - 3x + b has no square root, which 4 is. -/
theorem points_refused :
    let none? (m : ByteArray) := (Point.decode m : Option (Point P256)).isNone
    none? ((Point.base P256).encode true |>.set! 0 5) ∧ none? (ByteArray.empty.push 1) ∧
      none? (((Point.base P256).encode true).extract 0 32) ∧
      none? (ByteArray.empty.push 2 ++ ofNatBE 32 p256) ∧
      none? ((Point.base P256).encode false |>.set! 64 0) ∧
      none? (ByteArray.empty.push 2 ++ ofNatBE 32 4) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

set_option maxRecDepth 100000 in
/-- spec 063 FR15: a private key is from 1 to n - 1 (SEC 1, 3.2.1), for ECDH too (3.3.1), and the point at infinity is no valid
public key (3.2.2.1). -/
theorem key_limits :
    P256.publicKey 0 = none ∧ P256.publicKey P256.n = none ∧ Ecdh.derive P256 0 (Point.base P256) = none ∧
      Ecdh.derive P256 P256.n (Point.base P256) = none ∧ (Point.infinity : Point P256).isValid = false := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

end Crypto.Test.Curve
