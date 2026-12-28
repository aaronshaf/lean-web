import Crypto.Curve.Ecdsa
import Crypto.Curve.Nist

/-!
# Examples of ECDSA

A case on each side of each limit. The signatures of RFC 6979, NIST's and Wycheproof's run in the suites `crypto/cavp`,
`crypto/acvp` and `crypto/wycheproof`: each takes one or two multiplications, more than a module's memory holds in the kernel.
-/

namespace Crypto.Test.Ecdsa

open Crypto Crypto.Curves

set_option maxRecDepth 100000 in
/-- spec 063 FR15: the private key and the number k are from 1 to n - 1 (FIPS 186-5, 6.4.1), and a signature is refused unless
0 < r, s < n (6.4.2); a signature as r and s has as many bytes for each as n has. -/
theorem ecdsa_limits :
    Ecdsa.sign P256 .sha256 0 1 .empty = none ∧ Ecdsa.sign P256 .sha256 P256.n 1 .empty = none ∧
      Ecdsa.sign P256 .sha256 1 0 .empty = none ∧ Ecdsa.sign P256 .sha256 1 P256.n .empty = none ∧
      Ecdsa.verify P256 .sha256 (Point.base P256) .empty 0 1 = false ∧
      Ecdsa.verify P256 .sha256 (Point.base P256) .empty 1 0 = false ∧
      Ecdsa.verify P256 .sha256 (Point.base P256) .empty P256.n 1 = false ∧
      Ecdsa.verify P256 .sha256 (Point.base P256) .empty 1 P256.n = false ∧
      (Ecdsa.decodeP1363 P256 (zeros 64)).isSome ∧ Ecdsa.decodeP1363 P256 (zeros 63) = none ∧
      Ecdsa.decodeP1363 P256 (zeros 65) = none := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- spec 063 FR3: the number e of a digest is its leftmost len(n) bits (FIPS 186-5, 6.4.1, step 2): all 256 of SHA-256's for
P-256, and the first 384 of SHA-512's for P-384. -/
theorem digest_bits :
    Ecdsa.leftmost P256 (tabulate 32 fun _ => 0xff) = 2 ^ 256 - 1 ∧ Ecdsa.leftmost P384 (tabulate 64 fun _ => 0xff) = 2 ^ 384 - 1 ∧
      Ecdsa.leftmost P521 (tabulate 64 fun _ => 0xff) = 2 ^ 512 - 1 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel

end Crypto.Test.Ecdsa
