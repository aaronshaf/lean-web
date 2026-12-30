import Images.Jpeg.Samples

/-!
# Coefficients that are predicted from the blocks around (T.81, §K.8)

Annex K has a way to hide the edges between blocks where only the DC coefficients are known, as in the first scans of a progressive file: the first five AC coefficients are those of a smooth
surface through the DC values of nine blocks. Browsers do something of this kind with files that are not whole yet, each with its own numbers.
-/

namespace Images.Jpeg.Smoothing

/-- The DC values of nine blocks, `DC1` to `DC9`, row by row: `DC5` is that of the block itself. -/
abbrev Around := Fin 9 → Rat

/-- The five coefficients, each with its `v * 8 + u`, by the unquantized equations (§K.8.1). -/
def predicted (DC : Around) : List (Nat × Rat) :=
  [(1, 1.13885 * (DC 3 - DC 5)), (8, 1.13885 * (DC 1 - DC 7)), (16, 0.27881 * (DC 1 + DC 7 - 2 * DC 4)), (9, 0.16213 * ((DC 0 - DC 2) - (DC 6 - DC 8))),
   (2, 0.27881 * (DC 3 + DC 5 - 2 * DC 4))]

/-- The same with whole numbers (§K.8.2): from the quantized DC values, with the steps of the DC coefficient, `Q00`, and of each other one by `v * 8 + u`. The factors are those above times 32, as the
nearest integers, and the quotient is that by 256 with 128 for its rounding, which has the sign of what is divided. -/
def quantized (QDC : Fin 9 → Int) (Q : Nat → Int) : List (Nat × Int) :=
  let term (place : Nat) (sum : Int) : Nat × Int :=
    let numerator := Q 0 * sum
    let Rd : Int := if numerator < 0 then -128 else 128
    (place, (Rd * Q place + numerator).tdiv (256 * Q place))
  [term 1 (36 * (QDC 3 - QDC 5)), term 8 (36 * (QDC 1 - QDC 7)), term 16 (9 * (QDC 1 + QDC 7 - 2 * QDC 4)), term 9 (5 * ((QDC 0 - QDC 2) - (QDC 6 - QDC 8))),
   term 2 (9 * (QDC 3 + QDC 5 - 2 * QDC 4))]

/-- What a prediction gives for a coefficient that is `value` so far: 0 where that is known already, and never so much that a scan with this many lost bits would have had it (§K.8.2). -/
def allowed (value prediction : Int) (Al : Nat) : Int :=
  if value ≠ 0 then 0 else let most := 2 ^ Al - 1; min (max prediction (-most)) most

end Images.Jpeg.Smoothing
