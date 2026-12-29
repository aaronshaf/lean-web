import Crypto.Hash.Function

/-!
# Examples of SHA-1 and SHA-2

One example for each function, computed by the kernel. `Test/Md4.lean` and `Test/Md5.lean` have theirs, and `Test/Sha3.lean`,
`Test/Sha3Long.lean` and `Test/Shake.lean` those of FIPS 202. NIST's vectors run in the suite `crypto/cavp`, and
`Crypto.Test.Tables` checks the tables of constants.
-/

namespace Crypto.Test.Hash

/-- "abc" -/
def abc : ByteArray := ofNatBE 3 0x616263

set_option maxRecDepth 100000 in
/-- spec 063 FR1: SHA-1 of "abc" (RFC 3174, 7.3). -/
theorem sha1_abc : Hash.sha1.digest abc = ofNatBE 20 0xa9993e364706816aba3e25717850c26c9cd0d89d := by decide +kernel

set_option maxRecDepth 100000 in
/-- spec 063 FR1: SHA-224 and SHA-256 of "abc" (RFC 6234, 8.5). -/
theorem sha256_abc :
    Hash.sha224.digest abc = ofNatBE 28 0x23097d223405d8228642a477bda255b32aadbce4bda0b3f7e36c9da7 ∧
      Hash.sha256.digest abc = ofNatBE 32 0xba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- spec 063 FR1: SHA-384 and SHA-512 of "abc" (RFC 6234, 8.5). -/
theorem sha512_abc :
    Hash.sha384.digest abc = ofNatBE 48
        0xcb00753f45a35e8bb5a03d699ac65007272c32ab0eded1631a8b605a43ff5bed8086072ba1e7cc2358baeca134c825a7 ∧
      Hash.sha512.digest abc = ofNatBE 64
        0xddaf35a193617abacc417349ae20413112e6fa4e89a97ea20a9eeee64b55d39a2192992a274fc1a836ba3c23a3feebbd454d4423643ce80e2a9ac94fa54ca49f := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- spec 063 FR1: messages of 5 bits, the first bits of their byte: NIST's `SHA256ShortMsg` and `SHA512ShortMsg` for
bit-oriented implementations, at `Len = 5`. -/
theorem five_bits :
    Sha2.digest256 ⟨ofNatBE 1 0x98, 3⟩ = ofNatBE 32 0x8f136783ea6f000dccc4295d4db99b648f1c8f483b27248db103ba7cd567dbba ∧
      Sha2.digest512 ⟨ofNatBE 1 0x58, 3⟩ = ofNatBE 64
        0xe7dc46180d17f06c35ccec407eb6c6f6d512d6dcfb27b461f71361655dee3ccb3b724b19602a53111f02746ca03273ee58a900f18d67980fa3d403acb0ddc472 := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- spec 063 FR1: NIST's `SHA512_224ShortMsg` and `SHA512_256ShortMsg` at `Len = 24`. -/
theorem sha512_t_examples :
    Hash.sha512_224.digest (ofNatBE 3 0x497604) = ofNatBE 28 0xa9c345d58a959af20a42c84e28523ba47e3bf8fad8e8c3f32b7a72ae ∧
      Hash.sha512_256.digest (ofNatBE 3 0x6f63b4) = ofNatBE 32 0xa9e2427cec314b2814aaba87039485fc8d3ade992fa1d9acbb7f6769460a7317 := by
  decide +kernel

end Crypto.Test.Hash
