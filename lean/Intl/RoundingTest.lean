import EcmaEngine.StepsTest
import Intl.Gen.Ecma402.NumberformatAbstracts

/-!
# The rounding modes

The table of the rounding modes (§16.4) has five numbers as examples for each of them. The kernel runs the steps that round (§16.5.17, §16.5.18) on all of these.
-/

namespace Intl.RoundingTest

open Ecma Ecma.Notation EcmaEngine EcmaEngine.Test EcmaEngine.StepsTest

/-- What the steps make of `num / den` between the integers around it, as the text has it: the absolute value is rounded, by a mode that goes with the
sign. -/
def rounded (mode : Utf16) (num : Int) (den : Nat) : End :=
  let size := num.natAbs
  let math (n : Nat) (d : Nat := 1) : Expr := .lit (.math n d)
  endOf .test262 [Ecma.Gen.Es2026.AnnexB.Intl.«GetUnsignedRoundingMode», Ecma.Gen.Es2026.AnnexB.Intl.«ApplyUnsignedRoundingMode»]
    (main [] (.call n%"ApplyUnsignedRoundingMode" [math size den, math (size / den), math (size / den + 1),
      .call n%"GetUnsignedRoundingMode" [.lit (.string mode), .lit (.enum (if num < 0 then n%"negative" else n%"positive"))]]))

/-- -1.5, 0.4, 0.5, 0.6 and 1.5. -/
def examples : List (Int × Nat) := [(-3, 2), (2, 5), (1, 2), (3, 5), (3, 2)]

/-- What the modes make of them, by the columns of the table. -/
def table : List (Utf16 × List Int) := [
  (u%"ceil", [-1, 1, 1, 1, 2]), (u%"floor", [-2, 0, 0, 0, 1]), (u%"expand", [-2, 1, 1, 1, 2]), (u%"trunc", [-1, 0, 0, 0, 1]),
  (u%"halfCeil", [-1, 0, 1, 1, 2]), (u%"halfFloor", [-2, 0, 0, 1, 1]), (u%"halfExpand", [-2, 0, 1, 1, 2]), (u%"halfTrunc", [-1, 0, 0, 1, 1]),
  (u%"halfEven", [-2, 0, 0, 1, 2])]

set_option maxRecDepth 100000 in
/-- spec 017 FR2, spec 017 FR17 (§16.4, §16.5.17, §16.5.18): the steps round every example as the table says. -/
theorem modes_round_as_the_table_says : (table.all fun (mode, results) =>
    (examples.zip results).all fun ((num, den), result) => decide (rounded mode num den = .returns (.integer result.natAbs)) &&
      (decide (result ≤ 0) == decide (num < 0) || decide (result = 0))) = true := by decide +kernel

end Intl.RoundingTest
