import Crypto.Basic.Bytes

/-!
# Strings of bits

A string of bits that does not have to fill its bytes, as the BIT STRING of ASN.1 (X.690, 8.6) and the messages of FIPS 180-4
are: the first bit of a byte is the most significant one.
-/

namespace Crypto

/-- A string of bits. The bits that are not part of it can be anything. -/
structure Bits where
  /-- The bytes that hold it. -/
  bytes : ByteArray
  /-- How many bits of the last byte are not part of it: at most 7, and 0 when there is no byte. -/
  unused : Nat := 0

namespace Bits

/-- How many bits there are. -/
def length (bits : Bits) : Nat := 8 * bits.bytes.size - bits.unused

/-- The string with a bit 1 after its last bit, and as many bits 0 as fill the last byte. -/
def close (bits : Bits) : ByteArray :=
  match bits.unused, bits.bytes.size with
  | unused + 1, last + 1 =>
    let kept := (bits.bytes.get! last).toNat >>> (unused + 1)
    (bits.bytes.extract 0 last).push ((2 * kept + 1) <<< unused).toUInt8
  | _, _ => bits.bytes.push 0x80

end Bits

end Crypto
