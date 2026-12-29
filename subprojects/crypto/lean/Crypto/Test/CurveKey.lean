import Crypto.Test.Curve

/-!
# An example of a public key

The second half of the multiplication that `Test/Curve.lean` begins, and what it gives: the public key of RFC 6979's example.
-/

namespace Crypto.Test.Curve

open Crypto Crypto.Curves

set_option maxRecDepth 100000 in
theorem part5 : Point.mulGo (Point.base P256) (x >>> 96) 32 (checkpoint 4) = checkpoint 5 := by decide +kernel

set_option maxRecDepth 100000 in
theorem part6 : Point.mulGo (Point.base P256) (x >>> 64) 32 (checkpoint 5) = checkpoint 6 := by decide +kernel

set_option maxRecDepth 100000 in
theorem part7 : Point.mulGo (Point.base P256) (x >>> 32) 32 (checkpoint 6) = checkpoint 7 := by decide +kernel

set_option maxRecDepth 100000 in
theorem part8 : Point.mulGo (Point.base P256) (x >>> 0) 32 (checkpoint 7) = checkpoint 8 := by decide +kernel

set_option maxRecDepth 100000 in
/-- The last point is RFC 6979's public key U (A.2.5), with both coordinates there. -/
theorem checkpoint_eight : (Point.ofCoordinates? 0x60FED4BA255A9D31C961EB74C6356D68C049B8923B61FA6CE669622E60F29FB6
    0x7903FE1008B8BC99A41AE9E95628BC64F2F1B20C2D7E9F5177A3C294D4462299 : Option (Point P256)) = some (checkpoint 8) := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- spec 063 FR3, FR5: the public key of RFC 6979's private key on P-256 (A.2.5), as the kernel computes it. -/
theorem public_key : (P256.publicKey x : Option (Point P256)) = some (checkpoint 8) := by
  have range : 0 < x ∧ x < P256.n := by decide +kernel
  rw [Curve.publicKey, ite_eq_left range, Point.mul, show x.log2 + 1 = 224 + 32 by decide +kernel, Point.mulGo_add, part1,
    show 224 = 192 + 32 from rfl, Point.mulGo_add, part2, show 192 = 160 + 32 from rfl, Point.mulGo_add, part3,
    show 160 = 128 + 32 from rfl, Point.mulGo_add, part4, show 128 = 96 + 32 from rfl, Point.mulGo_add, part5,
    show 96 = 64 + 32 from rfl, Point.mulGo_add, part6, show 64 = 32 + 32 from rfl, Point.mulGo_add, part7,
    show 32 = 0 + 32 from rfl, Point.mulGo_add, part8]
  rfl

end Crypto.Test.Curve
