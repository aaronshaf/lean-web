import Crypto.Kdf.Hkdf
import Crypto.Mac.Hmac

/-!
# Examples of HMAC and HKDF

All that RFC 2202 has for MD5 and SHA-1, RFC 4231 for SHA-2 and RFC 5869 for HKDF. NIST's and Wycheproof's vectors run in the suites `crypto/cavp` and `crypto/wycheproof`.
-/

namespace Crypto.Test.Examples.Hmac

/-- As many bytes of one value. -/
def times (count : Nat) (value : UInt8) : ByteArray := tabulate count fun _ => value

/-- The seven keys and texts of RFC 2202, where the keys of the first and the fifth have as many bytes as the digest. -/
def cases2202 (size : Nat) : List (ByteArray × ByteArray) := [
  (times size 0x0b, "Hi There".toUTF8), ("Jefe".toUTF8, "what do ya want for nothing?".toUTF8), (times size 0xaa, times 50 0xdd),
  (ofNatBE 25 0x0102030405060708090a0b0c0d0e0f10111213141516171819, times 50 0xcd), (times size 0x0c, "Test With Truncation".toUTF8),
  (times 80 0xaa, "Test Using Larger Than Block-Size Key - Hash Key First".toUTF8),
  (times 80 0xaa, "Test Using Larger Than Block-Size Key and Larger Than One Block-Size Data".toUTF8)]

/-- Whether the codes of texts are these, by their numbers. -/
def codesAre (hash : Hash) (cases : List (ByteArray × ByteArray)) (codes : List Nat) : Bool :=
  cases.map (fun (key, text) => hmac hash key text) == codes.map (ofNatBE hash.outputSize)

/-- spec 063 FR1: HMAC with MD5, the seven cases of RFC 2202, 2. -/
def hmac_md5_examples : Bool :=
  codesAre .md5 (cases2202 16) [0x9294727a3638bb1c13f48ef8158bfc9d, 0x750c783e6ab0b503eaa86e310a5db738, 0x56be34521d144c88dbb8c733f0e8b3f6,
    0x697eaf0aca3a3aea3a75164746ffaa79, 0x56461ef2342edc00f9bab995690efd4c, 0x6b1ab7fe4bd7bf8f0b62e6ce61b9d0cd, 0x6f630fad67cda0ee1fb1f562db3aa53e] &&
  (hmacTruncated .md5 96 (times 16 0x0c) "Test With Truncation".toUTF8).map (·.bytes) == some (ofNatBE 12 0x56461ef2342edc00f9bab995)

#guard hmac_md5_examples

/-- spec 063 FR1: HMAC with SHA-1, the seven cases of RFC 2202, 3. -/
def hmac_sha1_examples : Bool :=
  codesAre .sha1 (cases2202 20) [0xb617318655057264e28bc0b6fb378c8ef146be00, 0xeffcdf6ae5eb2fa2d27416d5f184df9c259a7c79,
    0x125d7342b9ac11cd91a39af48aa17b4f63f175d3, 0x4c9007f4026250c6bc8414f9bf50c86c2d7235da, 0x4c1a03424b55e07fe7f27be1d58bb9324a9a5a04,
    0xaa4ae5e15272d00e95705637ce8a3b55ed402112, 0xe8e99d0f45237d786d6bbaa7965c7808bbff1a91] &&
  (hmacTruncated .sha1 96 (times 20 0x0c) "Test With Truncation".toUTF8).map (·.bytes) == some (ofNatBE 12 0x4c1a03424b55e07fe7f27be1)

#guard hmac_sha1_examples

/-- Whether the codes of a text with SHA-224, SHA-256, SHA-384 and SHA-512 are these. -/
def codesOf (key text : ByteArray) (sha224 sha256 sha384 sha512 : Nat) : Bool :=
  codesAre .sha224 [(key, text)] [sha224] && codesAre .sha256 [(key, text)] [sha256] && codesAre .sha384 [(key, text)] [sha384] && codesAre .sha512 [(key, text)] [sha512]

/-- spec 063 FR1: HMAC with SHA-2, test case 1 (see RFC 4231, 4.2). -/
def hmac_sha2_case1 : Bool := codesOf (times 20 0x0b) (ofNatBE 8 0x4869205468657265)
  0x896fb1128abbdf196832107cd49df33f47b4b1169912ba4f53684b22
  0xb0344c61d8db38535ca8afceaf0bf12b881dc200c9833da726e9376c2e32cff7
  0xafd03944d84895626b0825f4ab46907f15f9dadbe4101ec682aa034c7cebc59cfaea9ea9076ede7f4af152e8b2fa9cb6
  0x87aa7cdea5ef619d4ff0b4241a1d6cb02379f4e2ce4ec2787ad0b30545e17cdedaa833b7d6b8a702038b274eaea3f4e4be9d914eeb61f1702e696c203a126854
#guard hmac_sha2_case1

/-- spec 063 FR1: test case 2, with a key shorter than the code (see RFC 4231, 4.3). -/
def hmac_sha2_case2 : Bool := codesOf (ofNatBE 4 0x4a656665) (ofNatBE 28 0x7768617420646f2079612077616e7420666f72206e6f7468696e673f)
  0xa30e01098bc6dbbf45690f3a7e9e6d0f8bbea2a39e6148008fd05e44
  0x5bdcc146bf60754e6a042426089575c75a003f089d2739839dec58b964ec3843
  0xaf45d2e376484031617f78d2b58a6b1b9c7ef464f5a01b47e42ec3736322445e8e2240ca5e69e2c78b3239ecfab21649
  0x164b7a7bfcf819e2e395fbe73b56e0a387bd64222e831fd610270cd7ea2505549758bf75c05a994a6d034f65f8f0e6fdcaeab1a34d4a6b4b636e070a38bce737
#guard hmac_sha2_case2

/-- spec 063 FR1: test case 3, with a key and a text that are longer together than a block (see RFC 4231, 4.4). -/
def hmac_sha2_case3 : Bool := codesOf (times 20 0xaa) (times 50 0xdd)
  0x7fb3cb3588c6c1f6ffa9694d7d6ad2649365b0c1f65d69d1ec8333ea
  0x773ea91e36800e46854db8ebd09181a72959098b3ef8c122d9635514ced565fe
  0x88062608d3e6ad8a0aa2ace014c8a86f0aa635d947ac9febe83ef4e55966144b2a5ab39dc13814b94e3ab6e101a34f27
  0xfa73b0089d56a284efb0f0756c890be9b1b5dbdd8ee81a3655f83e33b2279d39bf3e848279a722c806b485a47e67c807b946a337bee8942674278859e13292fb
#guard hmac_sha2_case3

/-- spec 063 FR1: test case 4 (see RFC 4231, 4.5). -/
def hmac_sha2_case4 : Bool := codesOf (ofNatBE 25 0x0102030405060708090a0b0c0d0e0f10111213141516171819) (times 50 0xcd)
  0x6c11506874013cac6a2abc1bb382627cec6a90d86efc012de7afec5a
  0x82558a389a443c0ea4cc819899f2083a85f0faa3e578f8077a2e3ff46729665b
  0x3e8a69b7783c25851933ab6290af6ca77a9981480850009cc5577c6e1f573b4e6801dd23c4a7d679ccf8a386c674cffb
  0xb0ba465637458c6990e5a8c5f61d4af7e576d97ff94b872de76f8050361ee3dba91ca5c11aa25eb4d679275cc5788063a5f19741120c4f2de2adebeb10a298dd
#guard hmac_sha2_case4

/-- spec 063 FR1: test case 5, the first 128 bits of each code (see RFC 4231, 4.6). -/
def hmac_sha2_case5 : Bool :=
  let code (hash : Hash) (expected : Nat) : Bool :=
    (hmacTruncated hash 128 (times 20 0x0c) (ofNatBE 20 0x546573742057697468205472756e636174696f6e)).map (·.bytes) == some (ofNatBE 16 expected)
  code .sha224 0x0e2aea68a90c8d37c988bcdb9fca6fa8 && code .sha256 0xa3b6167473100ee06e0c796c2955552b &&
    code .sha384 0x3abf34c3503b2a23a46efc619baef897 && code .sha512 0x415fad6271580a531d4179bc891d87a6
#guard hmac_sha2_case5

/-- spec 063 FR1: test case 6, with a key longer than any block (see RFC 4231, 4.7). -/
def hmac_sha2_case6 : Bool := codesOf (times 131 0xaa) "Test Using Larger Than Block-Size Key - Hash Key First".toUTF8
  0x95e9a0db962095adaebe9b2d6f0dbce2d499f112f2d2b7273fa6870e
  0x60e431591ee0b67f0d8a26aacbf5b77f8e0bc6213728c5140546040f0ee37f54
  0x4ece084485813e9088d2c63a041bc5b44f9ef1012a2b588f3cd11f05033ac4c60c2ef6ab4030fe8296248df163f44952
  0x80b24263c7c1a3ebb71493c1dd7be8b49b46d1f41b4aeec1121b013783f8f3526b56d037e05f2598bd0fd2215d6a1e5295e64f73f63f0aec8b915a985d786598
#guard hmac_sha2_case6

/-- spec 063 FR1: test case 7, with a key and a text that are each longer than any block (see RFC 4231, 4.8). -/
def hmac_sha2_case7 : Bool := codesOf (times 131 0xaa)
  "This is a test using a larger than block-size key and a larger than block-size data. The key needs to be hashed before being used by the HMAC algorithm.".toUTF8
  0x3a854166ac5d9f023f54d517d0b39dbd946770db9c2b95c9f6f565d1
  0x9b09ffa71b942fcb27635fbcd5b0e944bfdc63644f0713938a7f51535c3a35e2
  0x6617178e941f020d351e2f254e8fd32c602420feb0b8fb9adccebb82461e99c5a678cc31e799176d3860e6110c46523e
  0xe37b6a775dc87dbaa4dfa9f96e5e3ffddebd71f8867289865df5a32d20cdc944b6022cac3c4982b10d5eeb55c3e4de15134676fb6de0446065c97440fa8c6a58
#guard hmac_sha2_case7

/-! ## HKDF -/

/-- The bytes from one value on. -/
def from_ (first : Nat) (count : Nat) : ByteArray := tabulate count fun i => (first + i).toUInt8

/-- Whether HKDF gives this pseudorandom key and this output, the whole of it and its two steps. -/
def derives (hash : Hash) (ikm salt info : ByteArray) (size prk okm : Nat) : Bool :=
  let key := ofNatBE hash.outputSize prk
  Hkdf.extract hash salt ikm == key && Hkdf.expand hash key info size == some (ofNatBE size okm) && Hkdf.derive hash ikm salt info size == some (ofNatBE size okm)

/-- spec 063 FR1: HKDF with SHA-256 (see RFC 5869, A.1). -/
def hkdf_case1 : Bool := derives .sha256 (times 22 0x0b) (from_ 0 13) (from_ 0xf0 10) 42
  0x077709362c2e32df0ddc3f0dc47bba6390b6c73bb50f9c3122ec844ad7c2b3e5
  0x3cb25f25faacd57a90434f64d0362f2a2d2d0a90cf1a5a4c5db02d56ecc4c5bf34007208d5b887185865
#guard hkdf_case1

/-- spec 063 FR1: with longer inputs and outputs (see RFC 5869, A.2). -/
def hkdf_case2 : Bool := derives .sha256 (from_ 0 80) (from_ 0x60 80) (from_ 0xb0 80) 82
  0x06a6b88c5853361a06104c9ceb35b45cef760014904671014a193f40c15fc244
  0xb11e398dc80327a1c8e7f78c596a49344f012eda2d4efad8a050cc4c19afa97c59045a99cac7827271cb41c65e590e09da3275600c2f09b8367793a9aca3db71cc30c58179ec3e87c14c01d5c1f3434f1d87
#guard hkdf_case2

/-- spec 063 FR1: without a salt and without `info` (see RFC 5869, A.3). -/
def hkdf_case3 : Bool := derives .sha256 (times 22 0x0b) .empty .empty 42
  0x19ef24a32c717b167f33a91d6f648bdf96596776afdb6377ac434c1c293ccb04
  0x8da4e775a563c18f715f802a063c5a31b8a11f5c5ee1879ec3454e5f3c738d2d9d201395faa4b61a96c8
#guard hkdf_case3

/-- spec 063 FR1: HKDF with SHA-1 (see RFC 5869, A.4). -/
def hkdf_case4 : Bool := derives .sha1 (times 11 0x0b) (from_ 0 13) (from_ 0xf0 10) 42
  0x9b6c18c432a7bf8f0e71c8eb88f4b30baa2ba243
  0x085a01ea1b10f36933068b56efa5ad81a4f14b822f5b091568a9cdd4f155fda2c22e422478d305f3f896
#guard hkdf_case4

/-- spec 063 FR1: with longer inputs and outputs (see RFC 5869, A.5). -/
def hkdf_case5 : Bool := derives .sha1 (from_ 0 80) (from_ 0x60 80) (from_ 0xb0 80) 82
  0x8adae09a2a307059478d309b26c4115a224cfaf6
  0x0bd770a74d1160f7c9f12cd5912a06ebff6adcae899d92191fe4305673ba2ffe8fa3f1a4e5ad79f3f334b3b202b2173c486ea37ce3d397ed034c7f9dfeb15c5e927336d0441f4c4300e2cff0d0900b52d3b4
#guard hkdf_case5

/-- spec 063 FR1: without a salt and without `info` (see RFC 5869, A.6). -/
def hkdf_case6 : Bool := derives .sha1 (times 22 0x0b) .empty .empty 42
  0xda8c8a73c7fa77288ec6f5e7c297786aa0d32d01
  0x0ac1af7002b3d761d1e55298da9d0506b9ae52057220a306e07b6b87e8df21d0ea00033de03984d34918
#guard hkdf_case6

/-- spec 063 FR1: a salt that nobody gives is as many zeros as the digest has bytes, which gives the same as none (see RFC 5869, A.7). -/
def hkdf_case7 : Bool := [zeros 20, .empty].all fun salt => derives .sha1 (times 22 0x0c) salt .empty 42
  0x2adccada18779e7c2077ad2eb19d3f3e731385dd
  0x2c91117204d745f3500d636a62f64f0ab3bae548aa53d423b0d1f27ebba6f5e5673a081d70cce7acfc48
#guard hkdf_case7

end Crypto.Test.Examples.Hmac
