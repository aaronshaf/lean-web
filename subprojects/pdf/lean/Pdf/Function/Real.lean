import Pdf.Fault
import Raster.Real.Elementary

/-!
# The numbers that functions compute with (ISO 32000-2, 7.10)

A number is a fraction and exact, as long as it is short: neither of its two parts has more than 1,024 binary digits. A longer one, and one
that is no fraction, such as a root or a sine, has 256 digits. The standard doesn't say how exact a reader has to be, and what a viewer
makes of a number with its own arithmetic is the viewer's (spec 070 FR4).
-/

namespace Pdf

/-- Why a function gives no numbers. Those of a program have the names that PostScript has for them. -/
inductive FunctionFailure where
  /-- It is given more or fewer numbers than its domain has pairs. -/
  | arguments
  /-- What a program leaves on the stack are not as many numbers as its range has pairs. -/
  | results
  | stackUnderflow
  | stackOverflow
  | typeCheck
  | rangeCheck
  /-- What has no result, or one that is too great. -/
  | undefinedResult
  /-- An object that should be a function, and why it is none. -/
  | wrong (stop : Stop)
deriving DecidableEq, Repr, Inhabited

namespace Function

open Raster.Real (Interval ofRat)

/-- How many binary digits are worked out of a number that is no fraction, some more than are kept. -/
def digits : Nat := 320

/-- The first 256 binary digits of a number. -/
def cut (x : Rat) : Rat :=
  let places : Int := 256 - ((x.num.natAbs.log2 : Int) - x.den.log2)
  if places ≥ 0 then mkRat (x * 2 ^ places.toNat).floor (2 ^ places.toNat)
  else ((x / 2 ^ (-places).toNat).floor * 2 ^ (-places).toNat : Int)

/-- What is kept of a number: all of it if it is short. One from 2^1024 on is too great, and one below 2^-1024 is 0. -/
def kept (x : Rat) : Except FunctionFailure Rat :=
  let size : Int := (x.num.natAbs.log2 : Int) - x.den.log2
  if size > 1024 then .error .undefinedResult
  else if size < -1024 then .ok 0
  else .ok (if x.num.natAbs.log2 < 1024 && x.den.log2 < 1024 then x else cut x)

/-- The number in the middle of bounds that are very close to each other. -/
def near (bounds : Option Interval) : Except FunctionFailure Rat :=
  match bounds with
  | some bounds => kept bounds.middle.toRat
  | none => .error .undefinedResult

/-- Bounds of the natural logarithm of a positive fraction: that of its numerator without that of its denominator. -/
def logarithm (x : Rat) : Option Interval := do
  return (← Raster.Real.ln digits (x.num : Dyadic)).sub (← Raster.Real.ln digits (x.den : Dyadic))

/-- The natural logarithm. That of 1 is the only one that is a fraction. -/
def ln (x : Rat) : Except FunctionFailure Rat :=
  if x ≤ 0 then .error .rangeCheck else if x = 1 then .ok 0 else near (logarithm x)

/-- The logarithm to the base 10. Only those of the powers of 10 are fractions. -/
def log (x : Rat) : Except FunctionFailure Rat :=
  if x ≤ 0 then .error .rangeCheck
  else
    let great := max x.num.natAbs x.den
    let power := (List.range (great.log2 + 1)).find? fun k => 10 ^ k == great
    match power, min x.num.natAbs x.den with
    | some k, 1 => .ok (if x < 1 then -(k : Rat) else k)
    | _, _ => near do return (← logarithm x).div digits (← logarithm 10)

/-- The number whose power with an exponent is a natural number, if there is one. -/
def root? (exponent n : Nat) : Option Nat := do
  if n ≤ 1 then some n
  else
    let size ← ((← logarithm n).div digits (.point (exponent : Int))).exp digits
    let root := (Raster.Real.roundEven size.middle).toNat
    -- A root of at least 2 has an exponent that is not above the digits of the number.
    if exponent ≤ n.log2 && root ^ exponent == n then some root else none

/-- A power. Of a number below 0 there are only those with an integer (0x5d81a31a), and of 0 none with a number below 0. `0⁰` is 1. A power
with an integer that is not great is exact, and so is a root that is a fraction. -/
def power (x y : Rat) : Except FunctionFailure Rat :=
  if y = 0 then .ok 1
  else if x = 0 then if y < 0 then .error .undefinedResult else .ok 0
  else if y.den ≠ 1 && x < 0 then .error .undefinedResult
  else if y.den = 1 && y.num.natAbs ≤ 64 then kept (x ^ y.num)
  else
    let exact : Option Rat := do
      guard (y.num.natAbs ≤ 64 && y.den ≤ 1024)
      let root : Rat := mkRat (← root? y.den x.num.natAbs) (← root? y.den x.den)
      return root ^ y.num
    match exact with
    | some exact => kept exact
    | none => do
      let size : Rat := if x < 0 then -x else x
      let some own := logarithm size | .error .undefinedResult
      let exponent := own.mul (ofRat digits y)
      if exponent.high < -1024 then .ok 0
      else if exponent.low > 1024 then .error .undefinedResult
      else
        let value ← near (exponent.exp digits)
        return if x < 0 && y.num % 2 ≠ 0 then -value else value

/-- The square root. -/
def squareRoot (x : Rat) : Except FunctionFailure Rat := if x < 0 then .error .rangeCheck else power x (1 / 2)

/-- The square root of a number that is not below 0, for the text's own formulas: that number if it is a fraction, and otherwise its first
256 binary places. -/
def root (x : Rat) : Rat :=
  let square := x.num.toNat * x.den
  let own := square.sqrt
  if own * own = square then mkRat own x.den else mkRat ((square * 4 ^ 256).sqrt / x.den : Nat) (2 ^ 256)

/-- The sine of an angle in degrees. Of angles that are fractions only these have a sine that is one: 0, 30, 90 and 150 degrees, and those
half a turn behind them. -/
def sine (angle : Rat) : Except FunctionFailure Rat :=
  let angle := angle - 360 * (angle / 360).floor
  match [((0 : Rat), (0 : Rat)), (30, 1 / 2), (90, 1), (150, 1 / 2), (180, 0), (210, -1 / 2), (270, -1), (330, -1 / 2)].lookup angle with
  | some value => .ok value
  | none => near (((ofRat digits angle).mul ((Raster.Real.pi digits).interval digits)).div digits (.point 180) |>.sin digits)

/-- The cosine is the sine of a quarter of a turn more. -/
def cosine (angle : Rat) : Except FunctionFailure Rat := sine (angle + 90)

/-- The angle from the positive half of the first axis to a point, in degrees from 0 to 360. Only those on an axis or in the middle between
two have an angle that is a fraction. -/
def angleOf (y x : Rat) : Except FunctionFailure Rat :=
  if x = 0 && y = 0 then .error .undefinedResult
  else if y = 0 then .ok (if x > 0 then 0 else 180)
  else if x = 0 then .ok (if y > 0 then 90 else 270)
  else if x = y then .ok (if x > 0 then 45 else 225)
  else if x = -y then .ok (if x > 0 then 315 else 135)
  else do
    -- The same point further away, with integers.
    let point (a b : Rat) : Dyadic := (a.num * b.den : Int)
    let angle ← near ((Raster.Real.arctan2 digits (point y x) (point x y)).map fun angle =>
      (angle.mul (.point 180)).div digits ((Raster.Real.pi digits).interval digits))
    return if angle < 0 then angle + 360 else angle

end Function
end Pdf
