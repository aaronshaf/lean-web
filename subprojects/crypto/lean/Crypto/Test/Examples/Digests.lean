import Crypto.Cipher.Aes
import Crypto.Hash.Function
import Crypto.Rsa.Schemes

/-!
# Small examples of digests, of their encodings and of AES's multiplication

The kernel computes them.
-/

namespace Crypto.Test.Examples.Digests

open Crypto

/-- spec 063 FR1: "abc" with its padding to 512 bits: a bit 1, 423 bits 0, and 24 in 64 bits (see FIPS 180-4, 5.1.1). -/
theorem abc_to_512 : paddedMessage 64 8 ⟨ofNatBE 3 0x616263, 0⟩ =
    ofNatBE 3 0b011000010110001001100011 ++ ofNatBE 53 (2 ^ 423) ++ ofNatBE 8 0b011000 := by decide +kernel

/-- spec 063 FR1: "abc" with its padding to 1024 bits: a bit 1, 871 bits 0, and 24 in 128 bits (see FIPS 180-4, 5.1.2). -/
theorem abc_to_1024 : paddedMessage 128 16 ⟨ofNatBE 3 0x616263, 0⟩ =
    ofNatBE 3 0b011000010110001001100011 ++ ofNatBE 109 (2 ^ 871) ++ ofNatBE 16 0b011000 := by decide +kernel

set_option maxRecDepth 100000 in
/-- spec 063 FR3: the digests of nothing, which stand for an empty label (see RFC 8017, 7.1.1, note 2). -/
theorem of_nothing :
    Hash.sha1.digest .empty = ofNatBE 20 0xda39a3ee5e6b4b0d3255bfef95601890afd80709 ∧
      Hash.sha256.digest .empty = ofNatBE 32 0xe3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855 ∧
      Hash.sha384.digest .empty = ofNatBE 48 0x38b060a751ac96384cd9327eb1b1e36a21fdb71114be07434c0cc7bf63f6e1da274edebfe76f65fbd51ad2f14898b95b ∧
      Hash.sha512.digest .empty = ofNatBE 64
        0xcf83e1357eefb8bdf1542850d66d8007d620e4050b5715dc83f4a921d36ce9ce47d0d13c5d85f2b0ff8318d2877eec2f63b931bd47417a81a538327af927da3e := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- What stands before the digest in a DigestInfo. -/
def before (algorithm : Rsa.DigestAlgorithm) : ByteArray :=
  let info := Rsa.digestInfo algorithm .empty
  info.extract 0 (info.size - algorithm.hash.outputSize)

/-- MD2's identifier. Its digests have 16 bytes as those of MD5, which stands for it here: what is before the digest doesn't ask which one it is. -/
def md2 : Rsa.DigestAlgorithm := ⟨.md5, [1, 2, 840, 113549, 2, 2]⟩

set_option maxRecDepth 100000 in
/-- spec 063 FR3, FR8: the nine encodings of DigestInfo without their digests (see RFC 8017, 9.2, note 1). -/
theorem digest_infos :
    before md2 = ofNatBE 18 0x3020300c06082a864886f70d020205000410 ∧ before .md5 = ofNatBE 18 0x3020300c06082a864886f70d020505000410 ∧
      before .sha1 = ofNatBE 15 0x3021300906052b0e03021a05000414 ∧ before .sha224 = ofNatBE 19 0x302d300d06096086480165030402040500041c ∧
      before .sha256 = ofNatBE 19 0x3031300d060960864801650304020105000420 ∧ before .sha384 = ofNatBE 19 0x3041300d060960864801650304020205000430 ∧
      before .sha512 = ofNatBE 19 0x3051300d060960864801650304020305000440 ∧ before .sha512_224 = ofNatBE 19 0x302d300d06096086480165030402050500041c ∧
      before .sha512_256 = ofNatBE 19 0x3031300d060960864801650304020605000420 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- spec 063 FR2: the sum of {57} and {83}, as polynomials, in bits and in hexadecimal digits (see FIPS 197, 4.1). -/
theorem sums :
    let sum (a b : UInt8) := (Aes.Word.xor ⟨a, 0, 0, 0⟩ ⟨b, 0, 0, 0⟩).a0
    let polynomial (powers : List Nat) : UInt8 := (powers.map (2 ^ ·)).sum.toUInt8
    sum (polynomial [6, 4, 2, 1, 0]) (polynomial [7, 1, 0]) = polynomial [7, 6, 4, 2] ∧ sum 0b01010111 0b10000011 = 0b11010100 ∧ sum 0x57 0x83 = 0xd4 := by decide

/-- spec 063 FR2: what the S-box has for {53} (see FIPS 197, 5.1.1). -/
theorem sbox_of_53 : Aes.sbox 0x53 = 0xed := by decide +kernel

/-- spec 063 FR2: the products of {57} with the powers of x, and with {13} (see FIPS 197, 4.2). -/
theorem products :
    Aes.xtimes 0x57 = 0xae ∧ Aes.xtimes 0xae = 0x47 ∧ Aes.xtimes 0x47 = 0x8e ∧ Aes.xtimes 0x8e = 0x07 ∧ Aes.xtimes 0x07 = 0x0e ∧ Aes.xtimes 0x0e = 0x1c ∧
      Aes.xtimes 0x1c = 0x38 ∧ (0x57 : UInt8) ^^^ Aes.xtimes 0x57 ^^^ Aes.xtimes (Aes.xtimes (Aes.xtimes (Aes.xtimes 0x57))) = 0xfe := by decide +kernel

end Crypto.Test.Examples.Digests
