import Raster.Real.Interval

/-!
# Binary floating point formats

The finite numbers of a format of IEEE 754, by the widths of its fields, and for any number its neighbors in the format.
-/

namespace Raster.Real

/-- A format, by the widths of its exponent field and its trailing significand field. -/
structure Format where
  exponentBits : Nat
  fractionBits : Nat
deriving DecidableEq, Repr

def binary16 : Format := ⟨5, 10⟩
def binary32 : Format := ⟨8, 23⟩
def binary64 : Format := ⟨11, 52⟩

namespace Format

/-- The exponent bias, which is the greatest exponent of a finite number as well. -/
def bias (f : Format) : Nat := 2 ^ (f.exponentBits - 1) - 1

/-- The least exponent of a normal number. -/
def least (f : Format) : Int := 1 - f.bias

/-- The greatest finite number: `(2 - 2^(-p)) · 2^bias`. -/
def greatest (f : Format) : Dyadic := scaled (2 ^ (f.fractionBits + 1) - 1) (f.bias - f.fractionBits)

/-- The least positive normal number. -/
def leastNormal (f : Format) : Dyadic := twoTo f.least

/-- The exponent of the distance between the numbers of the format around one. -/
def spacing (f : Format) (x : Dyadic) : Int := match exponent x with
  | some e => max e f.least - f.fractionBits
  | none => f.least - f.fractionBits

/-- The greatest number of the format, as if it had no greatest one, that is not greater than `x`. -/
def down (f : Format) (x : Dyadic) : Dyadic := x.roundDown (-f.spacing x)

/-- The least one that is not less. -/
def up (f : Format) (x : Dyadic) : Dyadic := x.roundUp (-f.spacing x)

/-- Whether a number is a finite one of the format. -/
def has (f : Format) (x : Dyadic) : Bool := abs x ≤ f.greatest ∧ f.down x = x

def isSubnormal (f : Format) (x : Dyadic) : Bool := x ≠ 0 ∧ abs x < f.leastNormal

/-- The number of the format that is nearest to `x`; of two that are as near, the one whose last bit is 0. -/
def nearest (f : Format) (x : Dyadic) : Dyadic :=
  let a := f.down x
  let b := f.up x
  if a = b then a
  else if x - a < b - x then a
  else if b - x < x - a then b
  -- One of the two is a multiple of twice the distance.
  else if a.roundDown (-f.spacing x - 1) = a then a else b

/-- The number that some bits stand for: none if the exponent field is all ones, which stands for an infinity or for no number at all. -/
def ofBits (f : Format) (n : Nat) : Option Dyadic :=
  let fraction := n % 2 ^ f.fractionBits
  let e := n / 2 ^ f.fractionBits % 2 ^ f.exponentBits
  let isNegative := n / 2 ^ (f.fractionBits + f.exponentBits) % 2 = 1
  if e = 2 ^ f.exponentBits - 1 then none
  else
    let x := if e = 0 then scaled fraction (f.least - f.fractionBits)
      else scaled (2 ^ f.fractionBits + fraction) (e - f.bias - f.fractionBits)
    some (if isNegative then -x else x)

/-- The bits of a number of the format, with a sign bit of 0 for zero. -/
def bitsOf (f : Format) (x : Dyadic) : Nat :=
  let sign := if x < 0 then 2 ^ (f.fractionBits + f.exponentBits) else 0
  let a := abs x
  match exponent a with
  | none => 0
  | some e =>
    if e < f.least then sign + (floor (a <<< (f.fractionBits - f.least))).toNat
    else sign + (e + f.bias).toNat * 2 ^ f.fractionBits + ((floor (a <<< (f.fractionBits - e))).toNat - 2 ^ f.fractionBits)

end Format

end Raster.Real
