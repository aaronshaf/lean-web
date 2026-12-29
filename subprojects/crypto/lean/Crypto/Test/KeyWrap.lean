import Crypto.Cipher.Aes
import Crypto.Cipher.KeyWrap

/-!
# Examples of key wrap

An example that the standard or NIST publishes, computed by the kernel, and a case on each side of each limit. NIST's and Wycheproof's
vectors run in the suites `crypto/cavp` and `crypto/wycheproof`.
-/

namespace Crypto.Test.Modes

open Crypto

/-- Steps of key wrap from the one after `t` on, with AES-128 under the key of RFC 3394, 4.1. -/
def wrapSteps (t : Nat) (a r1 r2 : UInt64) : Option (UInt64 × Array UInt64) :=
  (Crypto.Aes.withKey (ofNatBE 16 0x000102030405060708090a0b0c0d0e0f)).map fun c => KeyWrap.wrapSteps c 3 t a #[r1, r2]

/-- spec 063 FR2: the first three and the last three of the twelve steps of key wrap, with the registers that RFC 3394, 4.1 gives. -/
theorem keyWrap_example :
    wrapSteps 0 KeyWrap.initialValue 0x0011223344556677 0x8899aabbccddeeff =
        some (0xfc967627be93720b, #[0xfe6e8d679c5d3460, 0xd132ee38147e76f8]) ∧
      wrapSteps 9 0xebe1ce91067024fa 0xbe114b343eb00981 0x64bae5818d0570bb =
        some (0x1fa68b0a8112b447, #[0xaef34bd8fb5a7b82, 0x9d3e862371d2cfe5]) := by
  constructor <;> decide +kernel

/-- spec 063 FR15: key wrap takes two blocks of 64 bits or more, and only whole ones (RFC 3394, 2). -/
theorem keyWrap_limits (c : BlockCipher) :
    (KeyWrap.wrap c (zeros 16)).isSome ∧ KeyWrap.wrap c (zeros 8) = none ∧ KeyWrap.wrap c (zeros 17) = none ∧
      KeyWrap.unwrap c (zeros 16) = none ∧ KeyWrap.unwrap c (zeros 25) = none := by
  simp [KeyWrap.wrap, KeyWrap.unwrap]

end Crypto.Test.Modes
