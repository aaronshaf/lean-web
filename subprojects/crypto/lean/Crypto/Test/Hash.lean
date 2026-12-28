import Crypto.Hash.Function

/-!
# Examples of hash functions

One example for each function, computed by the kernel. NIST's vectors run in the suite `crypto/cavp`, and `Crypto.Test.Tables`
checks the tables of constants.
-/

namespace Crypto.Test.Hash

/-- "abc" -/
def abc : ByteArray := ofNatBE 3 0x616263

/-- The digest of a text, as a number. -/
def ofText (hash : Hash) (text : String) : Nat := toNatBE (hash.digest text.toUTF8)

set_option maxRecDepth 100000 in
/-- spec 063 FR1: the MD4 test suite of RFC 1320, A.5. -/
theorem md4_examples :
    ofText .md4 "" = 0x31d6cfe0d16ae931b73c59d7e0c089c0 ∧
      ofText .md4 "a" = 0xbde52cb31de33e46245e05fbdbd6fb24 ∧
      ofText .md4 "abc" = 0xa448017aaf21d8525fc10ae87aa6729d ∧
      ofText .md4 "message digest" = 0xd9130a8164549fe818874806e1c7014b ∧
      ofText .md4 "abcdefghijklmnopqrstuvwxyz" = 0xd79e1c308aa5bbcdeea8ed63df412da9 ∧
      ofText .md4 "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789" = 0x043f8582f241db351ce627e153e7f0e4 ∧
      ofText .md4 "12345678901234567890123456789012345678901234567890123456789012345678901234567890" =
        0xe33b4ddc9c38f2199c3e7b164fcc0536 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

set_option maxRecDepth 100000 in
/-- spec 063 FR1: the MD5 test suite of RFC 1321, A.5. -/
theorem md5_examples :
    ofText .md5 "" = 0xd41d8cd98f00b204e9800998ecf8427e ∧
      ofText .md5 "a" = 0x0cc175b9c0f1b6a831c399e269772661 ∧
      ofText .md5 "abc" = 0x900150983cd24fb0d6963f7d28e17f72 ∧
      ofText .md5 "message digest" = 0xf96b697d7cb7938d525a2f31aaf161d0 ∧
      ofText .md5 "abcdefghijklmnopqrstuvwxyz" = 0xc3fcd3d76192e4007dfb496cca67e13b ∧
      ofText .md5 "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789" = 0xd174ab98d277d9f5a5611c2c9f419d9f ∧
      ofText .md5 "12345678901234567890123456789012345678901234567890123456789012345678901234567890" =
        0x57edf4a22be3c955ac49da2e2107b67a := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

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

set_option maxRecDepth 100000 in
/-- spec 063 FR1: NIST's `SHA3_224ShortMsg` at `Len = 24`. -/
theorem sha3_224_example : Hash.sha3_224.digest (ofNatBE 3 0xbf5831) = ofNatBE 28
    0x1bb36bebde5f3cb6d8e4672acf6eec8728f31a54dacc2560da2a00cc := by decide +kernel

set_option maxRecDepth 100000 in
/-- spec 063 FR1: NIST's `SHA3_256ShortMsg` at `Len = 24`. -/
theorem sha3_256_example : Hash.sha3_256.digest (ofNatBE 3 0xb053fa) = ofNatBE 32
    0x9d0ff086cd0ec06a682c51c094dc73abdc492004292344bd41b82a60498ccfdb := by decide +kernel

set_option maxRecDepth 100000 in
/-- spec 063 FR1: NIST's `SHA3_384ShortMsg` at `Len = 24`. -/
theorem sha3_384_example : Hash.sha3_384.digest (ofNatBE 3 0x6ab7d6) = ofNatBE 48
    0xea12d6d32d69ad2154a57e0e1be481a45add739ee7dd6e2a27e544b6c8b5ad122654bbf95134d567987156295d5e57db := by decide +kernel

set_option maxRecDepth 100000 in
/-- spec 063 FR1: NIST's `SHA3_512ShortMsg` at `Len = 24`. -/
theorem sha3_512_example : Hash.sha3_512.digest (ofNatBE 3 0x37d518) = ofNatBE 64
    0x4aa96b1547e6402c0eee781acaa660797efe26ec00b4f2e0aec4a6d10688dd64cbd7f12b3b6c7f802e2096c041208b9289aec380d1a748fdfcd4128553d781e3 := by decide +kernel

set_option maxRecDepth 100000 in
/-- spec 063 FR1: NIST's `SHA3_256ShortMsg` for bit-oriented implementations at `Len = 5`: the first bits are the low ones here. -/
theorem sha3_256_bits : Sha3.digest 32 (ofNatBE 1 0x1f) 5 = ofNatBE 32
    0x3620b189e194c3ca52f6357aefb4d2473ef4ca23011ca75eccb4cc4cb438d54b := by decide +kernel

set_option maxRecDepth 100000 in
/-- spec 063 FR1: NIST's `SHAKE128ShortMsg` at `Len = 24`. -/
theorem shake128_example : Sha3.shake128 (ofNatBE 3 0x1b3b6e) 128 = ofNatBE 16
    0xd7335497e4cd3666885edbb0824d7a75 := by decide +kernel

set_option maxRecDepth 100000 in
/-- spec 063 FR1: an output of 100 bits, of which the last byte has the first 4 in its low half: NIST's `SHAKE128VariableOut` for
bit-oriented implementations. -/
theorem shake128_bits : Sha3.shake128 (ofNatBE 16 0xfdbdffa5a155f2e2ecb06e020a1a234c) 100 = ofNatBE 13
    0x6b7b3b8fb8b54e942238020806 := by decide +kernel

set_option maxRecDepth 100000 in
/-- spec 063 FR1: NIST's `SHAKE256ShortMsg` at `Len = 24`. -/
theorem shake256_example : Sha3.shake256 (ofNatBE 3 0x21eda6) 256 = ofNatBE 32
    0xf7d02b4512be5ddcc25d148c71664dfd34e16abea26d6e7287f45e08ed6fcd87 := by decide +kernel

end Crypto.Test.Hash
