import Crypto.Hash.Function

/-!
# Examples of SHAKE128

FIPS 202: an example, and an output that is no whole bytes, computed by the kernel. NIST's vectors run in the suite
`crypto/cavp`.
-/

namespace Crypto.Test.Hash

set_option maxRecDepth 100000 in
/-- spec 063 FR1: NIST's `SHAKE128ShortMsg` at `Len = 24`. -/
theorem shake128_example : Sha3.shake128 (ofNatBE 3 0x1b3b6e) 128 = ofNatBE 16
    0xd7335497e4cd3666885edbb0824d7a75 := by decide +kernel

set_option maxRecDepth 100000 in
/-- spec 063 FR1: an output of 100 bits, of which the last byte has the first 4 in its low half: NIST's `SHAKE128VariableOut` for
bit-oriented implementations. -/
theorem shake128_bits : Sha3.shake128 (ofNatBE 16 0xfdbdffa5a155f2e2ecb06e020a1a234c) 100 = ofNatBE 13
    0x6b7b3b8fb8b54e942238020806 := by decide +kernel

end Crypto.Test.Hash
