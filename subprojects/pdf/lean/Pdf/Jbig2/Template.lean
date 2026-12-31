import Pdf.Fax.Decode
import Pdf.Jbig2.Bitmap
import Pdf.Jbig2.Huffman

/-!
# Pictures pixel by pixel (ITU-T T.88, 6.2 and 6.3)

A pixel is decoded in a context: the pixels around it that are known already, and where another picture is refined those of that one, too.
Which ones these are is a template, whose adaptive pixels stand where the segment says.
-/

namespace Pdf.Jbig2

/-! ## Templates (6.2.5.3, 6.2.5.4, 6.3.5.3) -/

/-- A pixel of a template: one with a place of its own, as how far to the right and down it is from the pixel that is decoded, or the
adaptive one with a number, from 1 on. -/
inductive Cell where
  | fixed (x y : Int)
  | adaptive (number : Nat)
deriving Repr, DecidableEq, Inhabited

/-- Some fixed pixels side by side, from the place `x` in the row `y`. -/
def fixedRow (x y : Int) (count : Nat) : List Cell := (List.range count).map fun (i : Nat) => .fixed (x + i) y

/-- The pixels of a template in reading order, as Figures 3 to 6 have them with the adaptive ones at their nominal places. -/
def templateOf (template : Nat) (isExtended : Bool) : List Cell :=
  match template, isExtended with
  | 0, false =>
    .adaptive 4 :: fixedRow (-1) (-2) 3 ++ .adaptive 3 :: .adaptive 2 :: fixedRow (-2) (-1) 5 ++ .adaptive 1 :: fixedRow (-4) 0 4
  | 0, true => [.adaptive 11, .adaptive 4, .adaptive 2, .adaptive 5, .adaptive 9, .adaptive 12, .adaptive 3] ++ fixedRow (-1) (-1) 3 ++
      [.adaptive 6, .adaptive 10, .adaptive 8, .adaptive 7, .adaptive 1, .fixed (-1) 0]
  | 1, _ => fixedRow (-1) (-2) 4 ++ fixedRow (-2) (-1) 5 ++ .adaptive 1 :: fixedRow (-3) 0 3
  | 2, _ => fixedRow (-1) (-2) 3 ++ fixedRow (-2) (-1) 4 ++ .adaptive 1 :: fixedRow (-2) 0 2
  | _, _ => fixedRow (-3) (-1) 5 ++ .adaptive 1 :: fixedRow (-4) 0 4

/-- How many adaptive pixels a template has (7.4.6.3). -/
def adaptiveCount (template : Nat) (isExtended : Bool) : Nat := if template ≠ 0 then 1 else if isExtended then 12 else 4

/-- The nominal places of the adaptive pixels (table 5). -/
def nominal (template : Nat) (isExtended : Bool) : List (Int × Int) :=
  ((Gen.nominal.find? fun (own, extended, _) => own = template && extended = isExtended).map (·.2.2)).getD []

/-- The context for whether a row is as the one above it, in reading order (Figures 8 to 11). -/
def typicalOf (template : Nat) : Nat :=
  match template with
  | 0 => 0b10011_0110010_0101
  | 1 => 0b0011_110010_101
  | 2 => 0b001_11001_01
  | _ => 0b011001_0101

/-- The pixels of the picture that is decoded, and those of the one that it refines, in the two templates for that (Figures 12 and 13). -/
def refinementOf (template : Nat) : List Cell × List Cell :=
  if template = 0 then
    (.adaptive 1 :: fixedRow 0 (-1) 2 ++ [.fixed (-1) 0], .adaptive 2 :: fixedRow 0 (-1) 2 ++ fixedRow (-1) 0 3 ++ fixedRow (-1) 1 3)
  else (fixedRow (-1) (-1) 3 ++ [.fixed (-1) 0], .fixed 0 (-1) :: fixedRow (-1) 0 3 ++ fixedRow 0 1 2)

/-- The nominal places of the two adaptive pixels there. -/
def nominalRefinement : List (Int × Int) := [(-1, -1), (-1, -1)]

/-- The context for whether a row is as the picture that is refined foretells it (Figures 14 and 15). -/
def typicalRefinementOf (template : Nat) : Nat := if template = 0 then 0b000_0_000_010_000 else 0b000_0_0_010_00

/-- A template with its adaptive pixels at their places. -/
def placed (cells : List Cell) (adaptive : List (Int × Int)) : List (Int × Int) :=
  cells.map fun
    | .fixed x y => (x, y)
    | .adaptive number => adaptive[number - 1]?.getD (0, 0)

/-- Whether an adaptive pixel is where it can be: known already, so in a row above or before the pixel itself (Figure 7). -/
def isKnown (place : Int × Int) : Bool := place.2 < 0 || place.2 = 0 && place.1 < 0

end Pdf.Jbig2
