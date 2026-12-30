import EcmaEngine.Everywhere
import Run.TemporalRunsTest

/-!
# Temporal's rounding modes

What the names of the modes do to a number, against the steps of the program that round. -/

namespace Run.TemporalTest

open Ecma Ecma.Notation Machine EcmaEngine Everywhere EcmaEngine.Test EcmaEngine.StepsTest

/-- What a rounding mode does to a number, by its name. -/
def rounded (mode : Name) (x : Rat) : Int :=
  let below := x.floor
  let rest := x - below
  if rest = 0 then below else
  let up := below + 1
  let towardsZero := if x < 0 then up else below
  let awayFromZero := if x < 0 then below else up
  let nearest (tie : Int) := if rest < 1 / 2 then below else if 1 / 2 < rest then up else tie
  if mode = n%"ceil" then up else if mode = n%"floor" then below else if mode = n%"expand" then awayFromZero else if mode = n%"trunc" then towardsZero
  else if mode = n%"half-ceil" then nearest up else if mode = n%"half-floor" then nearest below else if mode = n%"half-expand" then
    nearest awayFromZero
  else if mode = n%"half-trunc" then nearest towardsZero else nearest (if below % 2 = 0 then below else up)

/-- spec 010 FR10, FR12 (Temporal, `sec-temporal-getroundingmodeoption`): the rounding modes are the nine values in the first column of their table,
and those without a sign the five that GetUnsignedRoundingMode returns. -/
theorem rounding_modes :
    enumsOf (typeOf n%"GetRoundingModeOption" n%"fallback") = column n%"table-temporal-rounding-modes:Rounding Mode" ∧
    (column n%"table-temporal-rounding-modes:Rounding Mode").length = 9 ∧
    ((later.algs.find? n%"GetUnsignedRoundingMode").map fun a => enumsOf a.returns) =
      some [n%"zero", n%"infinity", n%"half-zero", n%"half-infinity", n%"half-even"] := by
  decide +kernel

/-- spec 010 FR10, FR12 (Temporal, `sec-getunsignedroundingmode`): to round the absolute value by what this operation returns, and put the sign back,
is to round the number itself by the mode. What it depends on is the sign, how the rest compares with a half, and whether the integer below is even:
the quarters from -3 to 3 have every case. -/
theorem unsigned_modes_round_the_same : (column n%"table-temporal-rounding-modes:Rounding Mode").all (fun mode =>
    ((List.range 25).map (Int.ofNat · - 12)).all fun q =>
      integerOf (.call n%"RoundNumberToIncrement" [math q 4, math 1, enum mode]) == some (rounded mode (mkRat q 4))) = true := by decide +kernel

end Run.TemporalTest
