import Crypto.Basic.Bytes

/-!
# Writing DER

X.690, 8 and 10: the encodings of the values that the algorithms here write themselves, as RSA's DigestInfo: a tag, the length
in its definite form with as few bytes as it needs (8.1.3, 10.1), and the contents. Reading, with all that DER refuses, is spec
063 FR8's.
-/

namespace Crypto.Der

/-- The bytes of a number, the first the most significant, with as few as it needs: none for 0. -/
def bytesOf (n : Nat) : ByteArray := ofNatBE ((n.log2 + 8) / 8 - if n = 0 then 1 else 0) n

/-- The length octets (8.1.3): one octet below 128 (8.1.3.4); otherwise 0x80 with the number of octets that follow, and the
length in them, with no zero octet in front (8.1.3.5, 10.1). -/
def length (n : Nat) : ByteArray :=
  if n < 128 then ByteArray.empty.push n.toUInt8
  else let b := bytesOf n; ByteArray.empty.push (0x80 ||| b.size.toUInt8) ++ b

/-- A value: its identifier octet, for a tag number below 31 (8.1.2.3), its length and its contents. -/
def tlv (identifier : UInt8) (contents : ByteArray) : ByteArray := ByteArray.empty.push identifier ++ length contents.size ++ contents

/-- SEQUENCE and SEQUENCE OF (8.9, 8.10): the encodings of the components, one after the other, constructed. -/
def sequence (components : List ByteArray) : ByteArray := tlv 0x30 (components.foldl (· ++ ·) .empty)

/-- NULL (8.8). -/
def null : ByteArray := tlv 0x05 .empty

/-- OCTET STRING (8.7), primitive as DER asks (10.2). -/
def octetString (bytes : ByteArray) : ByteArray := tlv 0x04 bytes

/-- A subidentifier in base 128, the most significant group first, with bit 8 set in all octets but the last (8.19.2). -/
def subidentifier (n : Nat) : ByteArray :=
  let groups := (n.log2 / 7) + 1
  tabulate groups fun i =>
    let group := (n >>> (7 * (groups - 1 - i))) % 128
    (if i + 1 < groups then 0x80 ||| group else group).toUInt8

/-- An OBJECT IDENTIFIER (8.19): the first two arcs as 40 × X + Y (8.19.4), and each arc after them. -/
def objectIdentifier (arcs : List Nat) : ByteArray :=
  match arcs with
  | x :: y :: rest => tlv 0x06 (rest.foldl (fun bytes arc => bytes ++ subidentifier arc) (subidentifier (40 * x + y)))
  | _ => tlv 0x06 .empty

end Crypto.Der
