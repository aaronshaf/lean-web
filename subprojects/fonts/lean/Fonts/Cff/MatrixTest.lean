import Fonts.Cff.Test

/-!
# FontMatrix, in the Top DICT and in Font DICTs
-/

namespace Fonts.Cff.Test

open Fonts.FileTest

/-- A CIDFont (Adobe #5176 §18) of three glyphs, each with a Font DICT of its own and all with the line from (0, 0) to
(10, 20). `top` and `fonts` are the numbers of their matrices, each as the bytes of a DICT, and none where there is
nothing. -/
def matrices (unitsPerEm : Int) (top : List UInt8) (fonts : List (List UInt8)) : ByteArray :=
  let matrix (numbers : List UInt8) : List UInt8 := if numbers.isEmpty then [] else numbers ++ [12, 7]
  let offset (n : Nat) : List UInt8 := 28 :: words [n]
  let dict (charStrings fdArray fdSelect charset : Nat) : List UInt8 :=
    [n 0, n 0, n 0, 12, 30] ++ matrix top ++ offset charStrings ++ [17] ++ offset fdArray ++ [12, 36] ++
      offset fdSelect ++ [12, 37] ++ offset charset ++ [15]
  let before (d : List UInt8) := [1, 0, 4, 1] ++ index [[0x41]] ++ index [d] ++ index [] ++ index []
  let charStrings := index (List.replicate 3 [n 0, 22, n 10, n 20, 5, 14])
  let fdArray := index (fonts.map matrix)
  let start := (before (dict 0 0 0 0)).length
  let select := start + charStrings.length + fdArray.length
  fontFile (Tag.of "OTTO").code [
    ("CFF ", before (dict start (start + charStrings.length) select (select + 4)) ++ charStrings ++ fdArray ++
      [0, 0, 1, 2] ++ [0] ++ words [1, 2]),
    ("head", headTable unitsPerEm 10),
    ("maxp", words [0, 0x5000, 3])]

def twoThousandth : List UInt8 := [30, 0xA0, 0x00, 0x5F]

def slanted : List UInt8 := thousandth ++ [n 0] ++ twoThousandth ++ thousandth ++ twoThousandth ++ [n 0]
def small : List UInt8 := twoThousandth ++ [n 0, n 0] ++ twoThousandth ++ [n 0, n 0]
def usual : List UInt8 := thousandth ++ [n 0, n 0] ++ thousandth ++ [n 0, n 0]

/-- spec 064 FR2: a FontMatrix goes from the units of charstrings to ems, and `unitsPerEm` from there to units of the font. A Font
DICT can have one for its glyphs alone. -/
theorem matrices_of_font_dicts :
    ends (matrices 1000 [] [[], slanted, small]) = [some (10, 20), some (20.5, 20), some (5, 10)] ∧
    ends (matrices 2000 [] [[], slanted, small]) = [some (10, 20), some (41, 40), some (10, 20)] := by
  decide +kernel

/-- spec 064 FR2: the scale of a matrix in the Top DICT alone is that of `unitsPerEm`, also when it says another one. With one in the
Font DICT the two count together, as they are: 1000 units are not 1500. -/
theorem matrices_of_top_dicts :
    ends (matrices 1000 usual [[], one, one]) = [some (10, 20), some (10, 20), some (10, 20)] ∧
    ends (matrices 1500 usual [[], one, one]) = [some (10, 20), some (15, 30), some (15, 30)] := by
  decide +kernel

/-- spec 064 FR2: a matrix in the Top DICT that leaves an em an em says nothing about units, and those of the Font DICTs do. -/
theorem matrices_of_both :
    ends (matrices 1000 one [usual, slanted, small]) = [some (10, 20), some (20.5, 20), some (5, 10)] := by
  decide +kernel

/-- A matrix that does nothing but scale both axes, by decimal numbers after their first bytes. -/
def scales (across up : List UInt8) : List UInt8 := 30 :: across ++ [n 0, n 0] ++ 30 :: up ++ [n 0, n 0]

/-- spec 064 FR2: only what the two matrices do together counts, and not which part of the scale is in which: 0.01 and 0.1, 2 and
0.0005, 0.1 and 0.01 are a thousandth each. The one of the Font DICT comes first: its offset is scaled by the other one, and what
the other one moves is not. -/
theorem products_of_matrices :
    let hundredth : List UInt8 := [0xA0, 0x1F]
    let tenth : List UInt8 := [0xA1, 0xFF]
    ends (matrices 1000 (scales hundredth hundredth) [scales tenth tenth, scales tenth tenth, scales tenth hundredth]) =
      [some (10, 20), some (10, 20), some (10, 2)] ∧
    ends (matrices 1000 ([n 2, n 0, n 0, n 2, n 0, n 0]) [small, small, small]) = List.replicate 3 (some (10, 20)) ∧
    ends (matrices 1000 (usual.take 10 ++ [n 1, n 0]) [[n 1, n 0, n 0, n 1, n 0, n 5], one, one]) =
      [some (1010, 25), some (1010, 20), some (1010, 20)] := by
  decide +kernel

/-- spec 064 FR2: a glyph in a Font DICT that is not there has no outline, and the others do. -/
theorem font_dicts_that_are_not_there :
    fault (glyphAt (matrices 1000 [] [one, one]) #[] 2) = some (.broken "a glyph in a Font DICT that is not there") ∧
    fault (glyphAt (matrices 1000 [] [one, one]) #[] 1) = none := by
  decide +kernel

end Fonts.Cff.Test
