import Run.TemporalRounded1Test
import Run.TemporalRounded2Test
import Run.TemporalRounded3Test

/-!
# Temporal's rounding modes

What the names of the modes do to a number, against the steps of the program that round. -/

namespace Run.TemporalTest

open Ecma Ecma.Notation Machine EcmaEngine Everywhere EcmaEngine.Test EcmaEngine.StepsTest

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
      integerOf (.call n%"RoundNumberToIncrement" [math q 4, math 1, enum mode]) == some (rounded mode (mkRat q 4))) = true := by
  have hn : (column n%"table-temporal-rounding-modes:Rounding Mode").length = 9 := by decide +kernel
  refine List.all_eq_true.mpr fun mode h => ?_
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem h
  have hr : isRoundedSo i = true := by
    match i, Nat.lt_of_lt_of_eq hi hn with
    | 0, _ => exact rounded0
    | 1, _ => exact rounded1
    | 2, _ => exact rounded2
    | 3, _ => exact rounded3
    | 4, _ => exact rounded4
    | 5, _ => exact rounded5
    | 6, _ => exact rounded6
    | 7, _ => exact rounded7
    | 8, _ => exact rounded8
  simpa only [isRoundedSo, List.getElem?_eq_getElem hi] using hr

end Run.TemporalTest
