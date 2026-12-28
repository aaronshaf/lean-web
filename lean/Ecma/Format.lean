import Ecma.Laws
import Ecma.Log2

/-!
# Binary formats

Typed arrays and `Math.fround` go through the binary formats of IEEE 754-2019 (§25.1.3.14, §25.1.3.17, §21.3.2.17). What an
encoding stands for, and which encoding is nearest to a value, does not depend on how a model represents Numbers, so
these are fixed definitions on exact values, as `Ecma.Math` is.

A format has a sign bit, then bits of the exponent, then `precision - 1` bits of the significand. Its finite values are whole
numbers of its smallest positive value. Without the sign bit, encodings are in the order of the magnitudes they stand
for: `e * 2 ^ (precision - 1) + m` is the one of `m * 2 ^ e` units, for a significand `m` with all of its bits and for a
smaller one with `e = 0`, and it is right for `m = 2 ^ precision` too.
-/

namespace Ecma

/-- An interchange format (IEEE 754-2019, 3.6). -/
structure Format where
  /-- How many bits the significand has, with the one that is not written down. -/
  precision : Nat
  /-- How many bits the exponent has. -/
  exponentBits : Nat
deriving DecidableEq, Repr

namespace Format

def binary16 : Format := ⟨11, 5⟩
def binary32 : Format := ⟨24, 8⟩
def binary64 : Format := ⟨53, 11⟩

/-- `2 ^ (precision - 1)`: the first significand that has all of its bits. -/
def hidden (f : Format) : Nat := Nat.pow 2 (f.precision - 1)

/-- The encoding of +∞: all bits of the exponent, and none of the significand. What is above it is a NaN. -/
def infinity (f : Format) : Nat := (Nat.pow 2 f.exponentBits - 1) * f.hidden

/-- The sign bit. -/
def signBit (f : Format) : Nat := Nat.pow 2 (f.exponentBits + f.precision - 1)

/-- The number of the smallest positive value in 1: it is `2 ^ -(units)`, 2^-24 for binary16. -/
def unitBits (f : Format) : Nat := Nat.pow 2 (f.exponentBits - 1) + f.precision - 3

/-- The magnitude of an encoding without its sign bit, in units. -/
def units (f : Format) (n : Nat) : Nat :=
  match Nat.div n f.hidden with
  | 0 => n
  | e + 1 => (Nat.mod n f.hidden + f.hidden) * Nat.pow 2 e

/-- The value that an encoding stands for. -/
def decode (f : Format) (bits : Nat) : NumberView :=
  let negative := Nat.ble f.signBit bits
  let n := Nat.mod bits f.signBit
  match Nat.ble f.infinity n, Nat.beq n f.infinity, negative with
  | true, false, _ => .nan
  | true, true, false => .posInf
  | true, true, true => .negInf
  | false, _, false => .real (mkRat (f.units n) (Nat.pow 2 f.unitBits))
  | false, _, true => match f.units n with
    | 0 => .negZero
    | u + 1 => .real (-(mkRat (u + 1) (Nat.pow 2 f.unitBits)))

/-- The quotient, rounded to the nearest whole number, and to the even one of two (roundTiesToEven). -/
def nearest (N D : Nat) : Nat :=
  let q := Nat.div N D
  let r := Nat.mul 2 (Nat.mod N D)
  match Nat.blt r D, Nat.blt D r with
  | true, _ => q
  | false, true => q + 1
  | false, false => q + Nat.mod q 2

/-- The encoding of the value nearest to the magnitude `N / D`, without a sign bit. `e` is the smallest exponent that leaves
no more bits than the precision. What rounds beyond the largest finite value is +∞. -/
def encodeMagnitude (f : Format) (N D : Nat) : Nat :=
  let N := Nat.mul N (Nat.pow 2 f.unitBits)
  let e := log2 (Nat.div N D) - (f.precision - 1)
  Nat.min (e * f.hidden + nearest N (Nat.mul D (Nat.pow 2 e))) f.infinity

/-- "the result of converting" a value to the format "using roundTiesToEven mode" (§25.1.3.17), as an encoding. *NaN* has
many: this is the one that engines make, quiet and without a payload. -/
def encode (f : Format) : NumberView → Nat
  | .nan => f.infinity + Nat.div f.hidden 2
  | .posInf => f.infinity
  | .negInf => f.signBit + f.infinity
  | .negZero => f.signBit
  | .real q => match q.num with
    | .ofNat n => f.encodeMagnitude n q.den
    | .negSucc n => f.signBit + f.encodeMagnitude (n + 1) q.den

/-- How many bytes an encoding has. -/
def bytes (f : Format) : Nat := Nat.div (f.exponentBits + f.precision) 8

example : binary16.bytes = 2 ∧ binary32.bytes = 4 ∧ binary64.bytes = 8 := by decide
example : binary16.unitBits = 24 ∧ binary32.unitBits = 149 ∧ binary64.unitBits = 1074 := by decide

/-- The format that an enum names. -/
def named? (x : Name) : Option Format :=
  match Nat.beq x n%"binary16", Nat.beq x n%"binary32", Nat.beq x n%"binary64" with
  | true, _, _ => some binary16
  | _, true, _ => some binary32
  | _, _, true => some binary64
  | _, _, _ => none

end Format

end Ecma
