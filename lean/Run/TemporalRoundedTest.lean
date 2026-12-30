import EcmaEngine.Everywhere
import Run.TemporalRunsTest

/-!
# What a rounding mode of Temporal does to a number

How `TemporalRoundingTest` holds the steps that round to the name of the mode. The kernel takes stock Lean five seconds for a mode, so three at a time have a module of their own. -/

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

/-- Whether the steps round the quarters from -3 to 3 as the mode with this place in the table says. -/
def isRoundedSo (i : Nat) : Bool := match (column n%"table-temporal-rounding-modes:Rounding Mode")[i]? with
  | some mode => ((List.range 25).map (Int.ofNat · - 12)).all fun q =>
      integerOf (.call n%"RoundNumberToIncrement" [math q 4, math 1, enum mode]) == some (rounded mode (mkRat q 4))
  | none => true

end Run.TemporalTest
