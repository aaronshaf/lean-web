import Fonts.Cff.LimitTest

/-!
# What is wrong with a CFF font, in the kernel

One font or more for each fault that `CFF ` and `CFF2` have a name for (spec 064 FR10), of those that no other test has.
-/

namespace Fonts.Cff.FaultTest

open Fonts.FileTest Fonts.Cff.Test Fonts.Cff.LimitTest

/-- spec 064 FR10: what is wrong with a charstring is said. #5177 calls the results of some of these undefined. -/
theorem faults_of_charstrings :
    let get (cff2 : Bool) (charString : List UInt8) := fault (glyphSteps (alone cff2 charString) 0 1000)
    let is (cff2 : Bool) (charString : List UInt8) (why : String) := get cff2 charString = some (.broken why)
    -- numbers of an operator
    is false [n 1, 12, 10, 14] "an operator without enough numbers" ∧
    is false [255, 0, 0, 0x80, 0, 10] "a number that has to be an integer" ∧
    is false [n 1, n 2, n 3, 22, 14] "an operator with a wrong number of numbers" ∧
    -- what they are
    is false [n 1, n 0, 12, 12, 22, 14] "a division by zero" ∧ is false [n (-1), 12, 26, 22, 14] "the root of a negative number" ∧
    is false [n 3, 12, 21, 22, 14] "get without put" ∧ is false [n 7, n 2, 12, 20, n 3, 12, 21, 22, 14] "get without put" ∧
    is false [n (-1), 12, 21, 22, 14] "get without put" ∧ is false [n 8, n 1, 12, 29, 22, 14] "index beyond the bottom of the stack" ∧
    (∀ count ∈ [3, -1], is false [n 8, n 9, n count, n 1, 12, 30, 21, 14] "roll of more numbers than there are") ∧
    is false [n 0, n 0, n (-1), n 65, 14] "no character with this code" ∧
    is false [n 0, n 0, n 65, 247, 148, 14] "no character with this code" ∧
    is true [n (-1), 15] "a vsindex that is no natural number" ∧ fault (blend #[1] #[]) = some (.broken "blend without a number") ∧
    -- the order of a charstring
    is false [n 9, 6, 14] "a path that does not begin with a move" ∧
    is false [n 1, n 2, 1, 20, 0x80, n 1, n 2, 19, 0x80, 14] "numbers before a mask that are no stems" ∧
    is false [19, 0x80, 14] "a mask without stems" ∧
    -- subroutines: there are none
    is false [n (-107), 10, 14] "an INDEX has no such object" ∧ is false [251, 0, 29, 14] "no subroutine with this number" := by
  decide +kernel

/-- spec 064 FR2, FR10: how many numbers there can be before an operator: 48 in `CFF ` and 513 in `CFF2`, in a charstring (Adobe #5177,
Appendix B; `cff2#stack-based-cff2-decoding`) and in a DICT (Adobe #5176 §4). -/
def most_numbers : Bool :=
  [(false, 48), (true, 513)].all fun (cff2, most) =>
    let glyph (count : Nat) := fault (glyphSteps (alone cff2 (List.replicate count (n 1) ++ if cff2 then [] else [1, 14])) 0 1000)
    let dict (count : Nat) := fault (Dict.read cff2 (window (List.replicate count (n 1) ++ [6])))
    glyph most == none && glyph (most + 1) == some (.broken "too many numbers on the stack") &&
      dict most == none && dict (most + 1) == some (.broken "too many numbers before an operator")

#guard most_numbers

/-- spec 064 FR10: what is wrong with a glyph beside its charstring. -/
theorem faults_of_glyphs :
    refused triangle [n 1, 12, 6] = some (.broken "charstrings of a type other than 2") ∧ refused triangle [n 2, 12, 6] = none ∧
    fault (glyphAt (cff [[14], triangle] [] [n 1, n 2, 12, 19]) #[] 1) = some (.broken "an initialRandomSeed that is not one number") ∧
    fault (glyphAt (cff [[14], triangle]) #[] 2) = some (.broken "an INDEX has no such object") ∧
    -- two glyphs in one, with CIDs in place of names, and with a part that is two glyphs in one
    let two := [n 5, n 7, n 65, 247, 85, 14]
    fault (glyphSteps { alone false two with top := [(0x0C1E, #[0, 0, 0]), (18, #[0, 0])] } 0 100) =
      some (.broken "a glyph made of two in a font without names") ∧
    ∀ parts ∈ [[two, [14]], [[14], two]], fault (glyphAt (cff ([[14]] ++ parts ++ [two]) (charset? := some [34, 124, 200])) #[] 3) =
      some (.broken "a part of a glyph that has parts of its own") := by
  decide +kernel

/-- spec 064 FR10: what is wrong with an INDEX, a DICT and the numbers of its operators is said. -/
theorem faults_of_dicts :
    let dict (cff2 : Bool) (bytes : List UInt8) := fault (Dict.read cff2 (window bytes))
    (∀ size ∈ [0, 5], fault (Index.read false (window (words [1] ++ [size] ++ words [1, 1, 1, 1, 1, 1])) 0) =
      some (.broken "an INDEX with offsets of a size other than 1 to 4")) ∧
    dict false [n 1, 255] = some (.broken "a byte that is not in a DICT") ∧
    dict false [n 1] = some (.broken "numbers without an operator") ∧
    (∀ x ∈ [-1, (1 / 2 : Rat)], fault (Dict.natural? [(17, #[x])] 17) =
      some (.broken "an operator of a DICT with a number that is not natural")) ∧
    (∀ numbers ∈ [#[], #[(1 : Rat), 2]], fault (Dict.natural? [(17, numbers)] 17) =
      some (.broken "an operator of a DICT without one number")) ∧
    fault (FontMatrix.ofNumbers #[1, 0, 0, 1, 0] false) = some (.broken "a FontMatrix without six numbers") ∧
    (∀ m ∈ [#[(1 : Rat), 0, 0, 2, 0, 0], #[1, 1, 0, 1, 0, 0], #[1, 0, 1, 1, 0, 0], #[1, 0, 0, 1, 1, 0], #[1, 0, 0, 1, 0, 1]],
      fault (FontMatrix.ofNumbers m true) = some (.broken "a FontMatrix that does more than scale") ∧
      fault (FontMatrix.ofNumbers m false) = none) ∧
    let font (cff2 : Bool) (dict : Dict) := fault (Table.readFont .empty cff2 dict (scalars none #[]))
    font true [] = some (.broken "a Font DICT without a Private DICT") ∧ font false [] = none ∧
    font false [(18, #[0])] = some (.broken "a Private DICT without a size and an offset") := by
  decide +kernel

/-- Why a table `CFF ` with so many names and with these Top DICTs is refused, which can use the offset of an INDEX without objects. -/
def refusedTable (names : Nat) (tops : List (Nat → List UInt8)) : Option Fault :=
  let before (at_ : Nat) := [1, 0, 4, 1] ++ index (List.replicate names [0x41]) ++ index (tops.map (· at_))
  fault (Table.read (window (before (before 0).length ++ index [] ++ index [])))

/-- The same of a table `CFF2`. -/
def refusedTable2 (top : Nat → List UInt8) : Option Fault :=
  let before (at_ : Nat) := [2, 0, 5] ++ words [(top at_).length] ++ top at_
  fault (Table.read2 (window (before (before 0).length ++ long 0)) #[] 0)

/-- spec 064 FR1, FR10: what is wrong with a table `CFF ` or `CFF2` is said. -/
theorem faults_of_tables :
    let glyphs (at_ : Nat) : List UInt8 := number at_ ++ [17]
    let fonts (at_ : Nat) := number at_ ++ [12, 36]
    let select (at_ : Nat) := number at_ ++ [12, 37]
    let cid (rest : Nat → List UInt8) (at_ : Nat) := [n 0, n 0, n 0, 12, 30] ++ glyphs at_ ++ rest at_
    refusedTable 1 [glyphs] = none ∧
    fault (Table.read (window [2, 0, 4, 1])) = some (.version "CFF") ∧
    refusedTable 2 [glyphs, glyphs] = some (.broken "a CFF table without one font") ∧
    refusedTable 2 [glyphs] = some (.broken "fonts without a name and a Top DICT for each") ∧
    refusedTable 1 [glyphs, glyphs] = some (.broken "fonts without a name and a Top DICT for each") ∧
    refusedTable 1 [fun _ => []] = some (.broken "no CharStrings INDEX") ∧
    refusedTable 1 [cid fun _ => []] = some (.broken "a CIDFont without an FDArray") ∧
    refusedTable 1 [cid fonts] = some (.broken "a CIDFont without an FDSelect") ∧
    refusedTable 1 [cid fun at_ => fonts at_ ++ select at_] = none ∧
    fault (Table.read2 (window [1, 0, 5, 0, 0]) #[] 0) = some (.version "Cff2Header") ∧
    refusedTable2 (fun _ => []) = some (.broken "no CharStringINDEX") ∧
    refusedTable2 glyphs = some (.broken "no FontDICTINDEX") ∧
    refusedTable2 (fun at_ => glyphs at_ ++ fonts at_) = some (.broken "Font DICTs without a FontDICTSelect") ∧
    refusedTable2 (fun at_ => glyphs at_ ++ fonts at_ ++ select at_) = none := by
  decide +kernel

end Fonts.Cff.FaultTest
