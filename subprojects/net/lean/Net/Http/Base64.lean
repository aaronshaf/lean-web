import Net.Wire.Codec

/-!
# Base64

Bytes as letters (RFC 4648, 4), as fields of HTTP have them: 24 bits at a time are four letters of six bits each.
-/

namespace Net.Base64

/-- The letter for six bits (RFC 4648, 4, Table 1). -/
def letter (n : Nat) : Char :=
  if n < 26 then Char.ofNat ('A'.toNat + n)
  else if n < 52 then Char.ofNat ('a'.toNat + (n - 26))
  else if n < 62 then Char.ofNat ('0'.toNat + (n - 52))
  else if n = 62 then '+' else '/'

/-- The six bits of a letter, or nothing for one that is not in the alphabet (RFC 4648, 4, Table 1). -/
def value? (c : Char) : Option Nat :=
  if 'A' ≤ c ∧ c ≤ 'Z' then some (c.toNat - 'A'.toNat)
  else if 'a' ≤ c ∧ c ≤ 'z' then some (c.toNat - 'a'.toNat + 26)
  else if '0' ≤ c ∧ c ≤ '9' then some (c.toNat - '0'.toNat + 52)
  else if c = '+' then some 62 else if c = '/' then some 63 else none

/-- Bytes as letters. What is left at the end, one byte or two, has zeros behind it and `=` for each letter that is missing (RFC
4648, 3.2, 3.5 and 4). -/
def write : List UInt8 → List Char
  | a :: b :: c :: more =>
    let n := a.toNat * 65536 + b.toNat * 256 + c.toNat
    letter (n / 262144) :: letter (n / 4096 % 64) :: letter (n / 64 % 64) :: letter (n % 64) :: write more
  | [a, b] =>
    let n := a.toNat * 1024 + b.toNat * 4
    [letter (n / 4096), letter (n / 64 % 64), letter (n % 64), '=']
  | [a] => [letter (a.toNat / 4), letter (a.toNat % 4 * 16), '=', '=']
  | [] => []

/-- The bytes of groups of six bits. Bits at the end that are no whole byte are dropped, whatever they are; a single group at
the end is no byte. -/
def join : List Nat → Option (List UInt8)
  | a :: b :: c :: d :: more => do
    let n := a * 262144 + b * 4096 + c * 64 + d
    return UInt8.ofNat (n / 65536) :: UInt8.ofNat (n / 256 % 256) :: UInt8.ofNat (n % 256) :: (← join more)
  | [a, b, c] => some [UInt8.ofNat (a * 4 + b / 16), UInt8.ofNat (b % 16 * 16 + c / 4)]
  | [a, b] => some [UInt8.ofNat (a * 4 + b / 16)]
  | [_] => none
  | [] => some []

/-- Letters as bytes, for who may not fail where `=` is missing at the end or where the bits behind the last byte are no zeros.
A letter outside of the alphabet is an error, and so is one more `=` than there have to be (RFC 4648, 3.3). -/
def read (letters : List Char) : Option (List UInt8) := do
  let (own, padding) := letters.span (· != '=')
  guard (padding.all (· == '=') && padding.length ≤ (4 - own.length % 4) % 4)
  join (← own.mapM value?)

end Net.Base64
