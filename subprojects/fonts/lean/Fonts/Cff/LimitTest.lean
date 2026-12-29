import Fonts.Cff.Test

/-!
# What is refused of a CFF font, in the kernel

One charstring or more for each reason why a glyph has no outline, and for each limit: those of the standard and those of this library.
-/

namespace Fonts.Cff.LimitTest

open Fonts.FileTest Fonts.Cff.Test

/-- Why there is no glyph with this charstring. -/
def refused (charString : List UInt8) (top : List UInt8 := []) (options : OutlineOptions := {}) : Option Fault :=
  fault (glyphAt (cff [[14], charString] top) #[] 1 options)

/-- spec 064 FR10: a part of the standard that is not written says its section, and a limit its name. -/
theorem parts_and_limits :
    refused triangle [n 1, 12, 5] =
      some (.unsupported "glyphs that are stroked and not filled (Adobe #5176, Table 9, PaintType)") ∧
    refused triangle [n 0, 12, 5] = none ∧
    refused triangle [n 0, 12, 20] =
      some (.broken "a synthetic font, whose base would have to be another font of the table") ∧
    refused triangle [] { mostOperators := 7 } = none ∧
    refused triangle [] { mostOperators := 6 } = some (.limit "operators of a charstring") := by
  decide +kernel

/-- spec 064 FR10: what breaks the format of charstrings says why. -/
theorem faults_of_charstrings :
    refused [n 9, 6, 14] = some (.broken "a path that does not begin with a move") ∧
    refused [n 0, 22] = some (.broken "a charstring without an end") ∧
    refused [n 1, n 0, 12, 12, 22, 14] = some (.broken "a division by zero") ∧
    refused [n (-1), 12, 26, 22, 14] = some (.broken "the root of a negative number") ∧
    refused [n 3, 12, 21, 22, 14] = some (.broken "get without put") ∧
    refused [n (-107), 10, 14] = some (.broken "an INDEX has no such object") ∧
    refused (List.replicate 49 (n 1) ++ [14]) = some (.broken "too many numbers on the stack") := by
  decide +kernel

/-- A table with this charstring alone, and nothing else. -/
def alone (cff2 : Bool) (charString : List UInt8) : Table := {
  (default : Table) with
  -- an empty Private DICT, which CFF2 has to have
  cff2, select := .one, top := [(18, #[0, 0])]
  charStrings := {
    bytes := window (words [1, charString.length + 1] ++ charString), count := 1, offsetSize := 2, offsets := 0, base := 3 } }

/-- spec 064 FR10: numbers that grow without an end stop at a limit, by their numerators and by their denominators, and so does
the exponent of a decimal number. A larger limit lets them pass. -/
theorem lengths_of_numbers :
    let squares (count : Nat) : List UInt8 := (List.replicate count [12, 27, 12, 24]).flatten
    let limit := some (Fault.limit "digits of a number")
    refused ([n 100] ++ squares 28 ++ [22, 14]) = limit ∧ refused ([n 1, n 3, 12, 12] ++ squares 28 ++ [22, 14]) = limit ∧
    refused ([n 100] ++ squares 7 ++ [22, 14]) = none ∧ refused ([n 100] ++ squares 8 ++ [22, 14]) = limit ∧
    refused ([n 100] ++ squares 8 ++ [22, 14]) [] { mostBits := 2000 } = none ∧
    -- also one that nothing uses
    refused ([n 100] ++ squares 8 ++ [12, 18, n 0, 22, 14]) = limit := by
  decide +kernel

/-- spec 064 FR10: how many digits a decimal number has, its exponent and its value have the same limit: `1E1000000000` has 7 bytes. -/
theorem lengths_of_decimals :
    let limit := some (Fault.limit "digits of a number")
    fault (real false [0x1B, 0x10, 0, 0, 0, 0, 0xFF]) = limit ∧ fault (real true [0x1C, 0x10, 0, 0, 0, 0, 0xFF]) = limit ∧
    -- `0E1000000000` and `0E-1000000000`
    fault (real false [0x0B, 0x10, 0, 0, 0, 0, 0xFF]) = limit ∧ fault (real true [0x0C, 0x10, 0, 0, 0, 0, 0xFF]) = limit ∧
    -- `1E300` and `1E400`, and two digits and three
    (real true [0x1B, 0x30, 0x0F]).toOption.isSome ∧ fault (real true [0x1B, 0x40, 0x0F]) = limit ∧
    (Dict.readReal false (window [0x00, 0xFF]) 0 2).toOption = some (0, 2) ∧ fault (Dict.readReal false (window [0x00, 0x0F]) 0 2) = limit ∧
    refused triangle [30, 0x1B, 0x40, 0x0F, 2] = limit ∧ refused triangle [30, 0x1B, 0x40, 0x0F, 2] { mostBits := 2000 } = none := by
  decide +kernel

/-- spec 064 FR10: numbers that are short can have a sum that is not. These are 1/3, 1/5, 1/7 and so on: each is 1 divided by the last
number and 2, which is kept in the transient array. An operator can add them up, or one after the other the point that is drawn from. -/
theorem sums_of_numbers :
    let next : List UInt8 := [n 0, 12, 21, n 2, 12, 10, 12, 27, n 0, 12, 20, n 1, 12, 28, 12, 12]
    let all (each last : List UInt8) := [n 1, n 0, 12, 20] ++ (List.replicate 12 (next ++ each)).flatten ++ last ++ [14]
    let ends (glyph : List UInt8) (most : Nat) : Bool :=
      let get (most : Nat) := fault (glyphSteps (alone false glyph) 0 1000 none most)
      get most = none ∧ get (most - 1) = some (.limit "digits of a number")
    -- the common denominator of the first twelve has 30 bits after its first one, and so has the numerator of their sum
    ends (all [] [1, n 0, 22]) 30 ∧ ends (all [22] []) 60 ∧ ends (all [4] []) 60 := by
  decide +kernel

/-- spec 064 FR10: CFF2 has no limit for stems, so each mask can have thousands of bytes. All masks have as many as there can be
operators: these are 72 with the end, and the masks have 90 bytes. -/
theorem lengths_of_masks :
    let glyph : List UInt8 := List.replicate 40 (n 1) ++ [18] ++ (List.replicate 30 [19, 0xFF, 0xFF, 0xF0]).flatten
    let get (most : Nat) := glyphSteps (alone true glyph) 0 most
    (get 90).toOption.isSome ∧ fault (get 89) = some (.limit "operators of a charstring") := by
  decide +kernel

/-- spec 064 FR2, FR10: the limits of Adobe #5177, Appendix B: 96 stems and 32 places of the transient array. `blend` needs a store. -/
theorem limits_of_the_standard :
    let refused (cff2 : Bool) (charString : List UInt8) := fault (glyphSteps (alone cff2 charString) 0 200)
    let stems (count : Nat) : List UInt8 := List.replicate (2 * count) (n 1) ++ [1]
    refused false (stems 24 ++ stems 24 ++ stems 24 ++ stems 24 ++ [14]) = none ∧
    refused false (stems 24 ++ stems 24 ++ stems 24 ++ stems 24 ++ stems 1 ++ [14]) = some (.broken "too many stems") ∧
    refused false [n 7, n 31, 12, 20, n 31, 12, 21, 22, 14] = none ∧
    (∀ place ∈ [32, -1], refused false [n 7, n place, 12, 20, 14] = some (.broken "a place that is not in the transient array")) ∧
    refused true [n 5, n 0, 16, 22] = some (.broken "a blend without variations") := by
  decide +kernel

/-- spec 064 FR2, FR10: a charstring has at most 65,535 bytes (Adobe #5177, Appendix B). -/
def longest_charstring : Bool :=
  let bytes (count : Nat) : List UInt8 := [n 0, 22, 14] ++ List.replicate (count - 3) 0
  let table (count : Nat) : Table := {
    (default : Table) with
    select := .one
    charStrings := {
      bytes := window (long 1 ++ long (count + 1) ++ bytes count), count := 1, offsetSize := 4, offsets := 0, base := 7 } }
  let get (count : Nat) := glyphSteps (table count) 0 100
  decide ((get 65535).toOption.isSome = true ∧ fault (get 65536) = some (.broken "a charstring that is too long"))

#guard longest_charstring

end Fonts.Cff.LimitTest
