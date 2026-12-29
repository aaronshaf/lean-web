import Fonts.Cff.Test
import Fonts.Run.Tables

/-!
# How much of a table the program of the suites looks at

A font of a hundred bytes can ask for more than anybody waits for, and the program says so (spec 064 FR10). The kernel does not compute its
walk over a table, so these are run.
-/

namespace Fonts.Run.WalkTest

open Protocol

/-- The answer of the program for a table `GPOS` of 52 bytes, whatever it says: one lookup of pairs of classes without values, for so many
classes on each side. -/
def answer (first second most : Nat) : String :=
  let table := FileTest.words <| List.map Int.ofNat (
    -- the header, and one lookup of type 2 with one subtable
    [1, 0, 0, 0, 10] ++ [1, 4] ++ [2, 0, 1, 8] ++
    -- of format 2, for glyph 5, with values that have no fields, and with no glyph in a class
    [2, 20, 0, 0, 26, 26, first, second] ++ [0, 0] ++ [1, 1, 5] ++ [2, 0])
  let font := Font.ofFile (FileTest.fontFile 0x00010000 [("GPOS", table)])
  match font.mapError words >>= (wholeTable · "GPOS" most) with
  | .ok answer => toString answer
  | .error why => why

/-- spec 064 FR10: that table has 24 numbers with bytes, and parts without any: 19 for each pair of classes, and 2 for each class on the first
side. The program looks at as many parts as it is told to, and one more is a limit. -/
def parts_of_a_table : Bool :=
  let isLimit (answer : String) := answer = toString (limit "parts of a table")
  [(0, 0), (1, 0), (1, 1), (3, 4), (4, 3)].all (fun (first, second) =>
      let parts := 37 + 2 * first + 19 * (first * second)
      isLimit (answer first second (parts - 1)) ∧
        (answer first second parts).startsWith "{\"structures\":6,\"numbers\":24,\"faults\":[],\"shared\":0,\"outside\":0") ∧
    isLimit (answer 65535 65535 10000)

#guard parts_of_a_table

/-- spec 064 FR10: what counts as a part: a list and each of its elements, also those before one that is a fault, and 8 bytes of a run. Two
offsets to one structure lead there once. -/
def what_counts_as_a_part : Bool :=
  let ahead (name : String) (tree : Tree) : Ahead := ⟨name, 0, [], fun _ => return tree⟩
  let least (all : List Ahead) : Option Nat :=
    (List.range 100).find? fun most => (walk (fun _ _ => none) all.toArray { left := most }).toOption.isSome
  let nothing : Tree := .list 3 0 fun _ => return .absent
  let broken : Tree := .list 9 0 fun k => if k < 4 then return .absent else throw "a fault"
  let bytes (n : Nat) : Tree := .list n 1 fun _ => return .number "uint8" 1 0
  [[ahead "a" nothing], [ahead "a" broken], [ahead "b" broken, ahead "a" nothing], [ahead "a" nothing, ahead "b" broken],
    [ahead "a" nothing, ahead "a" nothing], [ahead "a" (bytes 7)], [ahead "a" (bytes 80)]].map least =
      [some 4, some 5, some 9, some 9, some 4, some 1, some 11]

#guard what_counts_as_a_part

/-- With how many parts a walk over one structure gets to its end, and whether it is a fault then. -/
def parts (get : Read Tree) : Option (Nat × Bool) :=
  (List.range 1000).findSome? fun most => do
    let w ← (walk (fun _ _ => none) #[⟨"a", 0, [], fun _ => get⟩] { left := most }).toOption
    return (most, w.found.any fun f => match f.fields with | .ok _ => false | .error _ => true)

/-- spec 064 FR10: two bytes of a glyph can stand for 256 points, and each point is a part, before it is read: the second glyph says that it
has fewer than its flags are for, which is a fault, and the third one has none. -/
def points_of_a_glyph : Bool :=
  -- one contour, whose points are all on the curve and at one place
  let glyph (points : Int) := glyph (FileTest.window (FileTest.words [1, 0, 0, 0, 0, points - 1, 0] ++ [0x39, 255]))
  let none := glyph 256 >>= fun _ => Run.glyph (FileTest.window (FileTest.words [0, 0, 0, 0, 0]))
  -- the structure, 2 lists, the glyph in it, 5 numbers of its header, and a list for the 6 bytes after it
  parts (glyph 256) = some (256 + 10, false) ∧ parts (glyph 255) = some (255 + 3, true) ∧ parts none = some (10, false)

#guard points_of_a_glyph

/-- spec 064 FR10: of a table `CFF2` each byte of a Font DICT and its Private DICT is a part, once more for each Font DICT, and each axis of
each region that its `blend` can use. A region of one axis more is 8 parts: this one, 3 coordinates, one more structure for it, a list of its
axes and one more structure for the axis, and the number of the region in the part of the store. One of two axes is 13. Two bytes more in a
Font DICT are 3, for they are one number in it. -/
def work_of_font_dicts : Bool :=
  let least (regions : Nat) (region : List Int) (fontDict privateDict : List UInt8 := []) : Option Nat :=
    let font := Font.ofFile <| Cff.Test.cff2 [[]] (regions := List.replicate regions region) (axisCount := region.length / 3)
      (fontDict := fontDict) (privateDict := privateDict)
    (List.range 1000).find? fun most => match font.mapError words >>= (wholeTable · "CFF2" most) with
      | .ok answer => (toString answer).startsWith "{\"structures\""
      | .error _ => false
  let (one, two) := ([0, 1, 2], [0, 1, 2, 0, 1, 2])
  match least 1 one, least 1 two, least 1 one [Cff.Test.n 5, 4], least 1 one [] [Cff.Test.n 5, 10, Cff.Test.n 5, 11] with
  | some ofOne, some ofTwo, some withFont, some withPrivate =>
    least 2 one = some (ofOne + 8) ∧ least 2 two = some (ofTwo + 13) ∧ withFont = ofOne + 3 ∧ withPrivate = ofOne + 4
  | _, _, _, _ => false

#guard work_of_font_dicts

/-- spec 064 FR10: a line of a structure has each byte of a run, so there each of them is a part. Here a table `meta` has a map of 90 bytes
after 9 numbers. -/
def lines_of_a_table : Bool :=
  let table := FileTest.long 1 ++ FileTest.long 0 ++ FileTest.long 0 ++ FileTest.long 1 ++ FileTest.long (Tag.of "dlng").code ++
    FileTest.long 28 ++ FileTest.long 90 ++ List.replicate 90 0x61
  let answer (most : Nat) := match (Font.ofFile (FileTest.fontFile 0x00010000 [("meta", table)])).mapError words >>= (tableLines · "meta" most) with
    | .ok answer => toString answer
    | .error why => why
  answer 96 = toString (limit "parts of a table") ∧ (answer 97).startsWith "[\"S 0 MetaHeader"

#guard lines_of_a_table

/-- spec 064 FR1: each fault of a table is said once, in the order of the first of each kind. -/
def words_that_are_said_once : Bool := once ["b", "a", "b", "c", "a"] = ["b", "a", "c"] ∧ once [] = []

#guard words_that_are_said_once

end Fonts.Run.WalkTest
