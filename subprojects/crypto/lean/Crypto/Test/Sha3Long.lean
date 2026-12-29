import Crypto.Hash.Function

/-!
# Examples of SHA3-384, SHA3-512 and SHAKE256

FIPS 202: an example for each, computed by the kernel. NIST's vectors run in the suite `crypto/cavp`.
-/

namespace Crypto.Test.Hash

set_option maxRecDepth 100000 in
/-- spec 063 FR1: NIST's `SHA3_384ShortMsg` at `Len = 24`. -/
theorem sha3_384_example : Hash.sha3_384.digest (ofNatBE 3 0x6ab7d6) = ofNatBE 48
    0xea12d6d32d69ad2154a57e0e1be481a45add739ee7dd6e2a27e544b6c8b5ad122654bbf95134d567987156295d5e57db := by decide +kernel

set_option maxRecDepth 100000 in
/-- spec 063 FR1: NIST's `SHA3_512ShortMsg` at `Len = 24`. -/
theorem sha3_512_example : Hash.sha3_512.digest (ofNatBE 3 0x37d518) = ofNatBE 64
    0x4aa96b1547e6402c0eee781acaa660797efe26ec00b4f2e0aec4a6d10688dd64cbd7f12b3b6c7f802e2096c041208b9289aec380d1a748fdfcd4128553d781e3 := by decide +kernel

set_option maxRecDepth 100000 in
/-- spec 063 FR1: NIST's `SHAKE256ShortMsg` at `Len = 24`. -/
theorem shake256_example : Sha3.shake256 (ofNatBE 3 0x21eda6) 256 = ofNatBE 32
    0xf7d02b4512be5ddcc25d148c71664dfd34e16abea26d6e7287f45e08ed6fcd87 := by decide +kernel

end Crypto.Test.Hash
