import Init

/-!
# Conversions of binary floating point

What C++ does with a `float` and a `double`, by Lean's model of them, where Lean's own functions are calls of C that nothing is
known about.
-/

namespace Raster

/-- The conversion of C++ from `float` to `double`, which is exact. -/
def widen (x : Float32) : Float :=
  .ofModel (.pack (match x.toModel.unpack with
    | .finite sign mantissa exponent _ => .round .binary64 sign mantissa exponent
    | x => x))

/-- The conversion of C++ from `double` to `float`, which rounds to the nearest one. -/
def narrow (x : Float) : Float32 :=
  .ofModel (.pack (match x.toModel.unpack with
    | .finite sign mantissa exponent _ => .round .binary32 sign mantissa exponent
    | x => x))

/-- The greatest integer that is not greater than a finite number. -/
def floor (x : Float32) : Int :=
  match x.toModel.unpack with
  | .finite sign mantissa exponent _ =>
    let n : Int := match sign with
      | .positive => mantissa
      | .negative => -mantissa
    if 0 ≤ exponent then n * 2 ^ exponent.toNat else n >>> (-exponent).toNat
  | _ => 0

/-- `fmodf`: what is left of `x` after as many times `y` as fit, with the sign of `x`. It is exact. -/
def fmod (x y : Float32) : Float32 :=
  match x.toModel.unpack, y.toModel.unpack with
  | .finite sign m e _, .finite _ n f _ =>
    let low := min e f
    let rest := (m <<< (e - low).toNat) % (n <<< (f - low).toNat)
    .ofModel (.pack (if rest = 0 then .zero sign else .round .binary32 sign rest low))
  | .finite .., .infinity _ | .zero _, .finite .. | .zero _, .infinity _ => x
  | _, _ => .ofBits 0x7FC00000

/-- `nextafterf(x, 0)`, for a number that is not negative: the next one below. -/
def nextDown (x : Float32) : Float32 := if x == 0 then 0 else .ofBits (x.toBits - 1)

/-- `nextafterf(x, INFINITY)`, for a number that is not negative: the next one above. -/
def nextUp (x : Float32) : Float32 := if x.isFinite then .ofBits (x.toBits + 1) else x

/-- `std::min`: the second number only if it is less. -/
def least (a b : Float32) : Float32 := if b < a then b else a

/-- `std::max`: the second number only if it is greater. -/
def greatest (a b : Float32) : Float32 := if a < b then b else a

/-- `FLT_MAX` -/
def largest : Float32 := .ofBits 0x7F7FFFFF

end Raster
