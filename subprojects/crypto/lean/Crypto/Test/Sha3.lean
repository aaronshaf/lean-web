import Crypto.Hash.Function

/-!
# Examples of SHA3-224 and SHA3-256

FIPS 202: an example for each, and a message that is no whole byte, computed by the kernel. NIST's vectors run in the suite
`crypto/cavp`.
-/

namespace Crypto.Test.Hash

set_option maxRecDepth 100000 in
/-- spec 063 FR1: NIST's `SHA3_224ShortMsg` at `Len = 24`. -/
theorem sha3_224_example : Hash.sha3_224.digest (ofNatBE 3 0xbf5831) = ofNatBE 28
    0x1bb36bebde5f3cb6d8e4672acf6eec8728f31a54dacc2560da2a00cc := by decide +kernel

set_option maxRecDepth 100000 in
/-- spec 063 FR1: NIST's `SHA3_256ShortMsg` at `Len = 24`. -/
theorem sha3_256_example : Hash.sha3_256.digest (ofNatBE 3 0xb053fa) = ofNatBE 32
    0x9d0ff086cd0ec06a682c51c094dc73abdc492004292344bd41b82a60498ccfdb := by decide +kernel

set_option maxRecDepth 100000 in
/-- spec 063 FR1: NIST's `SHA3_256ShortMsg` for bit-oriented implementations at `Len = 5`: the first bits are the low ones here. -/
theorem sha3_256_bits : Sha3.digest 32 (ofNatBE 1 0x1f) 5 = ofNatBE 32
    0x3620b189e194c3ca52f6357aefb4d2473ef4ca23011ca75eccb4cc4cb438d54b := by decide +kernel

end Crypto.Test.Hash
