import Fonts.FileTest
import Fonts.Glyph

/-!
# Small CFF fonts, in the kernel

One font or more for each choice that the CFF formats leave to a reader, and for each thing that is refused.
-/

namespace Fonts.Cff.Test

open Fonts.FileTest

/-- What a glyph of a font is, with values for its axes in whole units. -/
def outline (data : ByteArray) (values : List (String × Int)) (glyph : Nat) : Option (Outline Rat) := Except.toOption do
  let f ← Font.ofFile data
  f.outline (← f.instance (values.map fun (tag, value) => (.of tag, value * 0x10000))) glyph

/-- An INDEX (Adobe #5176 §5) of objects that take less than 255 bytes. -/
def index (objects : List (List UInt8)) : List UInt8 :=
  let ends := objects.foldl (init := [1]) fun ends o => ends ++ [ends.getLast! + o.length]
  words [objects.length] ++ if objects.isEmpty then [] else 1 :: ends.map UInt8.ofNat ++ objects.flatten

/-- A number of a charstring or a DICT from -107 to 107. -/
def n (k : Int) : UInt8 := .ofNat (k + 139).toNat

/-- A font of two charstrings: `endchar`, and `10 20 rmoveto 100 hlineto 0 50 -50 50 0 100 rrcurveto endchar`. -/
def charstrings : ByteArray :=
  fontFile (Tag.of "OTTO").code [
    ("CFF ", [1, 0, 4, 1] ++ index [[0x41]] ++ index [[28, 0, 23, 17]] ++ index [] ++ index [] ++
      index [[14], [n 10, n 20, 21, n 100, 6, n 0, n 50, n (-50), n 50, n 0, n 100, 8, 14]]),
    ("head", headTable 1000 110),
    ("maxp", words [0, 0x5000, 2])]

/-- spec 064 FR2, FR24: a line and a cubic curve, relative to the point before each. -/
theorem charstrings_outlines :
    outline charstrings [] 0 = some {} ∧
    outline charstrings [] 1 = some {
      points := #[⟨10, 20, .on⟩, ⟨110, 20, .on⟩, ⟨110, 70, .cubic⟩, ⟨60, 120, .cubic⟩, ⟨60, 220, .on⟩]
      ends := #[4] } := by
  decide +kernel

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

/-- `.001` and `.0005` as real numbers of a DICT (§4). -/
def thousandth : List UInt8 := [30, 0xA0, 0x01, 0xFF]
def twoThousandth : List UInt8 := [30, 0xA0, 0x00, 0x5F]

/-- A matrix that leaves an em an em, one with a slant and an offset, one of 2000 units for an em, and the usual one of 1000. -/
def one : List UInt8 := [n 1, n 0, n 0, n 1, n 0, n 0]
def slanted : List UInt8 := thousandth ++ [n 0] ++ twoThousandth ++ thousandth ++ twoThousandth ++ [n 0]
def small : List UInt8 := twoThousandth ++ [n 0, n 0] ++ twoThousandth ++ [n 0, n 0]
def usual : List UInt8 := thousandth ++ [n 0, n 0] ++ thousandth ++ [n 0, n 0]

/-- Where the line of each of the three glyphs ends. -/
def ends (data : ByteArray) : List (Option (Rat × Rat)) :=
  (List.range 3).map fun g => (outline data [] g).bind (·.points.back?.map fun p => (p.x, p.y))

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

/-! ## Fonts with a Private DICT, and `CFF2` -/

/-- A number of 16 bits, in a DICT or a charstring. -/
def number (k : Int) : List UInt8 := 28 :: words [k]

/-- A font `CFF ` whose Top DICT and Private DICT begin with these bytes, and whose `maxp` says so many glyphs. `charset?` has the
SIDs of the glyphs after the first one, `others` are more tables, and `afterPrivate` is what follows the Private DICT. -/
def cff (charStrings : List (List UInt8)) (top privateDict : List UInt8 := []) (glyphCount : Nat := charStrings.length)
    (charset? : Option (List Int) := none) (others : List (String × List UInt8) := []) (afterPrivate : List UInt8 := []) : ByteArray :=
  let dict (at_ privateAt charsetAt : Nat) :=
    top ++ (if charset?.isSome then number charsetAt ++ [15] else []) ++ number at_ ++ [17] ++
      number privateDict.length ++ number privateAt ++ [18]
  let before (d : List UInt8) := [1, 0, 4, 1] ++ index [[0x41]] ++ index [d] ++ index [] ++ index []
  let start := (before (dict 0 0 0)).length
  let glyphs := index charStrings
  let private_ := start + glyphs.length
  fontFile (Tag.of "OTTO").code ([
    ("CFF ", before (dict start private_ (private_ + privateDict.length + afterPrivate.length)) ++ glyphs ++ privateDict ++
      afterPrivate ++ (charset?.map fun sids => 0 :: words sids).getD []),
    ("head", headTable 1000 200),
    ("maxp", words [0, 0x5000, glyphCount])] ++ others)

/-- A font `CFF2` with an axis, and with one region on it that has this peak and end, unless `regions` has others, each with its
start, peak and end. `length?` is what the store says of its own length, `axisCount` how many axes `fvar` has, `others` are more
tables, and `fontDict` is what the FontDICT begins with. -/
def cff2 (charStrings : List (List UInt8)) (peak : Int := 0x4000) (regions : List (List Int) := [[0, peak, peak]])
    (length? : Option Nat := none) (axisCount : Nat := 1) (others : List (String × List UInt8) := [])
    (privateDict fontDict : List UInt8 := []) : ByteArray :=
  let index2 (objects : List (List UInt8)) : List UInt8 := words [0] ++ index objects
  let count : Int := regions.length
  let length : Int := (length?.map fun n => (n : Int)).getD (22 + 8 * count)
  let store := words [length, 1, 0, 12, 1, 0, 16 + 6 * count] ++ words ([1, count] ++ regions.flatten) ++
    words ([0, 0, count] ++ (List.range regions.length).map fun (k : Nat) => (k : Int))
  let dict (glyphs fonts regions : Nat) := number glyphs ++ [17] ++ number fonts ++ [12, 36] ++ number regions ++ [24]
  let before (d : List UInt8) := [2, 0, 5] ++ words [d.length] ++ d ++ index2 []
  let start := (before (dict 0 0 0)).length
  let glyphs := index2 charStrings
  let fonts (at_ : Nat) := index2 [fontDict ++ number privateDict.length ++ number at_ ++ [18]]
  let regions := start + glyphs.length + (fonts 0).length
  fontFile (Tag.of "OTTO").code ([
    ("CFF2", before (dict start (start + glyphs.length) regions) ++ glyphs ++ fonts (regions + store.length) ++ store ++ privateDict),
    ("fvar", axes axisCount),
    ("head", headTable 1000 200),
    ("maxp", words [0, 0x5000, charStrings.length])] ++ others)

/-- A glyph of a font at normalized coordinates. -/
def glyphAt (data : ByteArray) (instance_ : Coordinates) (glyph : Nat) (options : OutlineOptions := {}) : Read (Outline Rat) := do
  (← Font.ofFile data).outline instance_ glyph options

/-- spec 064 FR2: a glyph in a Font DICT that is not there has no outline, and the others do. -/
theorem font_dicts_that_are_not_there :
    fault (glyphAt (matrices 1000 [] [one, one]) #[] 2) = some (.broken "a glyph in a Font DICT that is not there") ∧
    fault (glyphAt (matrices 1000 [] [one, one]) #[] 1) = none := by
  decide +kernel

/-- The points of a glyph, if there is one. -/
def points (data : ByteArray) (instance_ : Coordinates := #[]) (options : OutlineOptions := {}) : Option (List (Rat × Rat)) :=
  (glyphAt data instance_ 1 options).toOption.map fun o => o.points.toList.map fun p => (p.x, p.y)

/-- A triangle: `0 hmoveto 9 9 -9 hlineto endchar`. -/
def triangle : List UInt8 := [n 0, 22, n 9, n 9, n (-9), 6, 14]

/-! ## Variations -/

/-- `10 20 rmoveto 100 40 1 blend hlineto 50 vlineto`: the line is longer by 40 at the end of the axis. -/
def longer : List UInt8 := [n 10, n 20, 21, n 100, n 40, n 1, 16, 6, n 50, 7]

/-- spec 064 FR2, FR3, FR24: `blend` adds the deltas of a region by its scalar. The default instance has none of them, with a
coordinate of 0 and without coordinates, also where a region has its peak at the default and is everywhere. -/
theorem blended_outlines :
    points (cff2 [[], longer]) = some [(10, 20), (110, 20), (110, 70)] ∧
    points (cff2 [[], longer]) #[0] = some [(10, 20), (110, 20), (110, 70)] ∧
    points (cff2 [[], longer]) #[0x2000] = some [(10, 20), (130, 20), (130, 70)] ∧
    points (cff2 [[], longer]) #[0x4000] = some [(10, 20), (150, 20), (150, 70)] ∧
    points (cff2 [[], longer] (peak := 0)) = some [(10, 20), (110, 20), (110, 70)] ∧
    points (cff2 [[], longer] (peak := 0)) #[0] = some [(10, 20), (110, 20), (110, 70)] ∧
    points (cff2 [[], longer] (peak := 0)) #[1] = some [(10, 20), (150, 20), (150, 70)] := by
  decide +kernel

/-- spec 064 FR2, FR3: the glyph of the standard's example of a table `CFF2`, a rectangle, whose axis goes from the default to -1.
One region has its peak halfway and the other one at the end, so between them both count. -/
theorem rectangle_of_the_standard :
    let blended (value first second : Int) := number value ++ number first ++ number second ++ [n 1, 16]
    let glyph := blended 50 50 100 ++ [n 0, 21] ++ blended 500 (-100) (-200) ++ [6] ++ number 500 ++ [7] ++
      blended (-500) 100 200 ++ [6]
    let font := cff2 [[], glyph] (regions := [[-0x4000, -0x2000, 0], [-0x4000, -0x4000, -0x2000]])
    let get (coordinate : Int) := points font #[coordinate]
    let rectangle (left right : Rat) : Option (List (Rat × Rat)) := some [(left, 0), (right, 0), (right, 500), (left, 500)]
    get 0 = rectangle 50 550 ∧ get (-0x2000) = rectangle 100 500 ∧ get (-0x4000) = rectangle 150 450 ∧
    get (-0x3000) = rectangle 125 475 ∧ get 0x4000 = rectangle 50 550 := by
  decide +kernel

/-- spec 064 FR3: a store that says a length of 65,535 goes as far as its own parts do, as in HarfBuzz. This one has 30 bytes: with
a smaller length a part of it is cut off, and with a larger one there are not so many. -/
theorem lengths_of_stores :
    let get (length : Nat) := points (cff2 [[], longer] (length? := some length)) #[0x2000]
    get 0xFFFF = some [(10, 20), (130, 20), (130, 70)] ∧ get 30 = get 0xFFFF ∧
    ∀ length ∈ [0, 12, 29, 31, 0xFFFE], get length = none := by
  decide +kernel

/-- spec 064 FR3: the Private DICT says which part of the store `blend` uses, unless the charstring does. This store has the part 0
alone. -/
theorem parts_of_the_store :
    let get (privateDict charString : List UInt8) := glyphAt (cff2 [[], charString] (privateDict := privateDict)) #[0x4000] 1
    (get [n 0, 22] longer).toOption.isSome ∧ (get [n 1, 22] ([n 0, 15] ++ longer)).toOption.isSome ∧
    fault (get [n 1, 22] longer) = some (.broken "no such part of an item variation store") ∧
    fault (get [] ([n 1, 15] ++ longer)) = some (.broken "no such part of an item variation store") := by
  decide +kernel

/-- spec 064 FR1: the store has regions for as many axes as `fvar` has, and `maxp` counts as many glyphs as there are charstrings.
A font whose `fvar` has no axes is one without variations. -/
theorem tables_agree :
    fault (glyphAt (cff2 [[], longer] (axisCount := 2)) #[] 1) = some (.broken "a table for another number of axes than fvar has") ∧
    points (cff2 [[], longer] (axisCount := 0)) = some [(10, 20), (110, 20), (110, 70)] ∧
    fault (glyphAt (cff [[14], triangle] (glyphCount := 3)) #[] 1) = some (.broken "CFF has another number of glyphs than maxp") ∧
    fault (glyphAt (cff [[14], triangle]) #[] 1) = none := by
  decide +kernel

/-! ## What depends on a size, and on chance -/

/-- A flex that is 5 units deep and a line where fd, 50, says half a pixel, and then a line up. -/
def bent : List UInt8 :=
  [n 0, 22, n 10, n 0, n 10, n 5, n 10, n 0, n 10, n 0, n 10, n (-5), n 10, n 0, n 50, 12, 35, n 100, 7, 14]

/-- spec 064 FR2: a flex is a line when it is less deep than fd/100 pixels, and two curves at that depth, beyond it, and without a
size (Adobe #5177 §4.1). -/
theorem flexes_by_size :
    let line : Option (List (Rat × Rat)) := some [(0, 0), (60, 0), (60, 100)]
    let curves : Option (List (Rat × Rat)) :=
      some [(0, 0), (10, 0), (20, 5), (30, 5), (40, 5), (50, 0), (60, 0), (60, 100)]
    let at_ (size : Rat) := points (cff [[14], bent]) #[] { size? := some (size, size) }
    at_ 16 = line ∧ at_ 99 = line ∧ at_ 100 = curves ∧ at_ 1000 = curves ∧ points (cff [[14], bent]) = curves := by
  decide +kernel

/-- spec 064 FR2: how deep a flex is, is measured up or down when its last control point is further across than up, and that is
not asked of its last point. A FontMatrix that turns the glyph turns the depth, too: here it is measured across the pixels. -/
theorem directions_of_flexes :
    let count (charString : List UInt8) (size : Rat × Rat) (top : List UInt8 := []) :=
      (points (cff [[14], charString] top) #[] { size? := some size }).map (·.length)
    -- from (0, 0) by (5, 9) to (10, 9) and (5, 14): 5 units deep, and not at all by the other axis
    let bent2 := [n 0, 22, n 0, n 0, n 5, n 9, n 0, n 0, n 0, n 0, n 5, n 0, n (-5), n 5, n 50, 12, 35, 14]
    count bent2 (100, 100) = some 7 ∧ count bent2 (99, 99) = some 2 ∧
    -- one that goes up, and is 5 units deep across
    let up := [n 0, 22, n 0, n 10, n 5, n 10, n 0, n 10, n 0, n 10, n (-5), n 10, n 0, n 10, n 50, 12, 35, 14]
    count up (100, 1000) = some 7 ∧ count up (99, 1000) = some 2 ∧
    let turned := [n 0] ++ thousandth ++ [30, 0xEA, 0x00, 0x1F] ++ [n 0, n 0, n 0, 12, 7]
    count bent (10, 100) = some 8 ∧ count bent (100, 10) = some 3 ∧
    count bent (100, 10) turned = some 8 ∧ count bent (10, 100) turned = some 3 := by
  decide +kernel

/-- `random 100 mul random 100 mul rmoveto 10 hlineto 10 vlineto endchar` -/
def chance : List UInt8 := [12, 23, n 100, 12, 24, 12, 23, n 100, 12, 24, 21, n 10, 6, n 10, 7, 14]

/-- spec 064 FR2: whoever draws a glyph can say what `random` gives, one number after the other. Without that the numbers follow
from the seed in the Private DICT (initialRandomSeed), and are the same each time. -/
theorem random_numbers :
    let first (data : ByteArray) (options : OutlineOptions := {}) := (points data #[] options).bind (·.head?)
    let given (k : Nat) : Fraction := if k = 0 then .of 0x7FFF else .of 0x3FFF
    let seeded (seed : Int) : Option (Rat × Rat) := some ((pseudoRandom seed 0).val * 100, (pseudoRandom seed 1).val * 100)
    first (cff [[14], chance]) { random? := some given } = some (50, 25) ∧
    first (cff [[14], chance]) = seeded 0 ∧
    first (cff [[14], chance] [] [n 7, 12, 19]) = seeded 7 ∧ seeded 0 ≠ seeded 7 := by
  decide +kernel

/-! ## Hints -/

/-- spec 064 FR2: numbers before the first mask are vertical stems, also where no horizontal ones came before (Adobe #5177 §4.3,
hintmask). A mask without any stem is refused. -/
theorem stems_before_a_mask :
    let steps (charString : List UInt8) : Read (List (List Step)) := do
      let f ← Font.ofFile (cff [[14], charString])
      let some t ← f.cff? | throw "no CFF"
      return (← glyphSteps t 1 100).parts.toList.map (·.toList)
    (steps [n 10, n 20, 19, 0x80, n 0, 22, 14]).toOption = some [[.vstem 10 30, .hintmask #[true], .moveTo 0 0]] ∧
    (steps [n 5, n 6, 18, n 10, n 20, 19, 0x40, n 0, 22, 14]).toOption =
      some [[.hstem 5 11, .vstem 10 30, .hintmask #[false, true], .moveTo 0 0]] ∧
    fault (steps [19, 0x80, n 0, 22, 14]) = some (.broken "a mask without stems") := by
  decide +kernel

/-- spec 064 FR2: bits of a mask for stems that are not there "must be zero" (Adobe #5177 §4.3), and mean nothing when they are not:
the glyph is the one with the bits at 0. -/
theorem bits_for_no_stem :
    let steps (mask : UInt8) : Read (List (List Step)) := do
      let f ← Font.ofFile (cff [[14], [n 10, n 20, 19, mask, n 0, 22, 14]])
      let some t ← f.cff? | throw "no CFF"
      return (← glyphSteps t 1 100).parts.toList.map (·.toList)
    (steps 0x80).toOption = some [[.vstem 10 30, .hintmask #[true], .moveTo 0 0]] ∧
    (steps 0xC0).toOption = (steps 0x80).toOption ∧ (steps 0xFF).toOption = (steps 0x80).toOption := by
  decide +kernel

/-! ## DICTs -/

/-- A real number after its first byte, and how many bytes it has. -/
def real (isCff2 : Bool) (bytes : List UInt8) : Read (Rat × Nat) := Dict.readReal isCff2 (.ofFile ⟨bytes.toArray⟩) 0

/-- spec 064 FR2: the two examples of Adobe #5176 (§4), and what CFF2 says of a point alone, of nothing, and of zeros before a
number. -/
theorem decimals :
    (∀ isCff2, (real isCff2 [0xE2, 0xA2, 0x5F]).toOption = some (-2.25, 3) ∧
      (real isCff2 [0x0A, 0x14, 0x05, 0x41, 0xC3, 0xFF]).toOption = some (0.000140541, 6) ∧
      (real isCff2 [0xAF]).toOption = some (0, 1) ∧ (real isCff2 [0xFF]).toOption = some (0, 1) ∧
      (real isCff2 [0x2A, 0xFF]).toOption = some (2, 2) ∧ (real isCff2 [0x1B, 0x2F]).toOption = some (100, 2) ∧
      fault (real isCff2 [0xF5]) = some (.broken "a real number that goes on after its end") ∧
      fault (real isCff2 [0x12]) = some (.broken "a real number without an end") ∧
      fault (real isCff2 [0x1B, 0xFF]) = some (.broken "a real number that is none")) ∧
    -- `05`, `E5` and `1E05`
    fault (real true [0x05, 0xFF]) = some (.broken "a real number with a 0 before it") ∧
    fault (real true [0xB5, 0xFF]) = some (.broken "an exponent without a number") ∧
    fault (real true [0x1B, 0x05, 0xFF]) = some (.broken "a real number that is none") ∧
    (real false [0x05, 0xFF]).toOption = some (5, 2) ∧ (real false [0xB5, 0xFF]).toOption = some (0, 2) ∧
    (real false [0x1B, 0x05, 0xFF]).toOption = some (100000, 3) := by
  decide +kernel

/-- spec 064 FR2: an operator that is twice in a DICT counts the last time in `CFF `, and is refused in CFF2. -/
theorem operators_that_are_twice :
    let twice (operator : UInt8) : Bytes := window [n 1, operator, n 2, operator]
    ((Dict.read false (twice 10)).toOption.bind (·.get? 10)) = some #[2] ∧
    fault (Dict.read true (twice 10)) = some (.broken "an operator that is twice in a DICT") := by
  decide +kernel

/-- spec 064 FR1, FR2: an operator that CFF2 does not have "is ignored", however often it is there (OpenType, CFF2, "DICT data"). -/
theorem operators_that_cff2_does_not_have :
    let read (isCff2 : Bool) := (Dict.read isCff2 (window [n 1, 20, n 2, 20, n 3, 10])).toOption
    (read true).map (·.map (·.1)) = some [10] ∧ (read true).bind (·.get? 10) = some #[3] ∧
    (read false).bind (·.get? 20) = some #[2] ∧ (read false).bind (·.get? 10) = some #[3] := by
  decide +kernel

/-- spec 064 FR1, FR2: an operator of another DICT is ignored where CFF2 does not have it, which the text leaves open: here a FontMatrix
of 0.002 in a FontDICT. It can not be there twice either. -/
theorem operators_of_another_dict :
    let double : List UInt8 := [30, 0xA0, 0x02, 0xFF, n 0, n 0, 30, 0xA0, 0x02, 0xFF, n 0, n 0, 12, 7]
    let get (fontDict : List UInt8) := glyphAt (cff2 [[], longer] (fontDict := fontDict)) #[0] 1
    (get double).toOption = (get []).toOption ∧ (get []).toOption.isSome ∧
    fault (get (double ++ double)) = some (.broken "an operator that is twice in a DICT") := by
  decide +kernel

/-- spec 064 FR2: the ranges of FDSelect begin with glyph 0, are in order, and end where the glyphs do (Adobe #5176 §19). -/
theorem ranges_of_glyphs :
    let read (firsts : List Nat) (sentinel : Nat) := FontSelect.ofRanges firsts.length sentinel 5 fun k => .ok (firsts[k]!, k)
    let select (firsts : List Nat) := (List.range 5).map fun g => ((read firsts 5).bind (·.get g)).toOption
    select [0] = List.replicate 5 (some 0) ∧ select [0, 3] = [some 0, some 0, some 0, some 1, some 1] ∧
    select [0, 1, 2, 3, 4] = [some 0, some 1, some 2, some 3, some 4] ∧
    fault (read [0, 3] 6) = some (.broken "a sentinel that is not the number of glyphs") ∧
    ∀ firsts ∈ [[1, 3], [0, 3, 3], [0, 3, 2], [0, 5], []],
      fault (read firsts 5) = some (.broken "ranges of glyphs that are not in order") := by
  decide +kernel

/-- spec 064 FR2: the predefined charsets, and the two formats with ranges, the last of which can go on beyond the glyphs (Adobe
#5176 §13). A font with CIDs has no predefined one. -/
theorem formats_of_charsets :
    let get (count offset : Nat) (bytes : List UInt8) (others : Dict := []) := Table.charset {
      (default : Table) with
      bytes := window (0 :: 0 :: 0 :: bytes), top := (15, #[(offset : Rat)]) :: others
      charStrings := { (default : Index) with count } }
    (get 5 3 ([1] ++ words [10] ++ [1] ++ words [20] ++ [5])).toOption = some #[0, 10, 11, 20, 21] ∧
    (get 5 3 ([2] ++ words [10, 1, 20, 5])).toOption = some #[0, 10, 11, 20, 21] ∧
    (get 3 3 ([0] ++ words [7, 9])).toOption = some #[0, 7, 9] ∧
    fault (get 3 3 [3]) = some (.broken "an unknown format of a charset") ∧
    (get 3 0 []).toOption = some #[0, 1, 2] ∧ (get 3 1 []).toOption = some #[0, 1, 229] ∧
    (get 3 2 []).toOption = some #[0, 1, 231] ∧
    fault (get 3 0 [] [(0x0C1E, #[1, 2, 0])]) = some (.broken "a CIDFont with a charset of names") := by
  decide +kernel

/-- spec 064 FR1, FR2: the offsets of an INDEX begin with 1 and go up (Adobe #5176 §5). -/
theorem offsets_of_an_index :
    let get (offsets : List UInt8) := do
      let (i, _) ← Index.read false (window (words [1] ++ [1] ++ offsets ++ [7, 8, 9])) 0
      return (← i.get 0).toByteArray.data.toList
    (get [1, 3]).toOption = some [7, 8] ∧ (get [2, 3]).toOption = some [8] ∧ (get [2, 2]).toOption = some [] ∧
    ∀ offsets ∈ [[0, 3], [3, 2]], fault (get offsets) = some (.broken "the offsets of an INDEX are not in order") := by
  decide +kernel

/-! ## Contours and subroutines -/

/-- spec 064 FR2: a contour of one point draws nothing, and a last point that is the first one is there once. -/
theorem ends_of_contours :
    let get (charString : List UInt8) := (glyphAt (cff [[14], charString]) #[] 1).toOption.map fun o =>
      (o.points.toList.map fun p => (p.x, p.y), o.ends.toList)
    get [n 1, 22, n 2, n 3, 21, n 9, 6, n 5, 22, 14] = some ([(3, 3), (12, 3)], [1]) ∧
    -- a line that goes nowhere
    get [n 1, 22, n 0, 6, n 2, n 3, 21, n 9, 6, 14] = some ([(3, 3), (12, 3)], [1]) ∧
    get [n 0, 22, n 9, n 9, n (-9), n (-9), 6, n 4, 22, n 5, 6, 14] = some ([(0, 0), (9, 0), (9, 9), (0, 9), (4, 0), (9, 0)], [3, 5]) := by
  decide +kernel

/-- spec 064 FR2: a contour of one point where the one before it ends takes nothing from that, at the end of a glyph and before another
contour. -/
theorem points_after_a_contour :
    let get (charString : List UInt8) := (glyphAt (cff [[14], charString]) #[] 1).toOption.map fun o =>
      (o.points.toList.map fun p => (p.x, p.y), o.ends.toList)
    get [n 0, 22, n 10, n 0, n 0, n 20, 5, n 0, n 0, 21, 14] = some ([(0, 0), (10, 0), (10, 20)], [2]) ∧
    get [n 0, 22, n 10, n 0, n 0, n 20, 5, n 0, n 0, 21, n 4, 22, n 5, 6, 14] =
      some ([(0, 0), (10, 0), (10, 20), (14, 20), (19, 20)], [2, 4]) := by
  decide +kernel

/-- spec 064 FR2: the subroutines of a font are where its Private DICT says, counted from its own beginning. -/
theorem subroutines_of_a_private_dict :
    points (cff [[14], [n 0, 22, n 9, n (-107), 10, 14]] [] [n 2, 19] (afterPrivate := index [[6, 11]])) =
      some [(0, 0), (9, 0)] := by
  decide +kernel

/-- spec 064 FR1: of `CFF ` and `CFF2` in one font `CFF2` counts, as in engines. One of them counts without `glyf` in a font that says
it is one of version 1.0, too. -/
theorem both_versions :
    points ((((cff [[14], triangle]).set! 0 0).set! 1 1).set! 2 0 |>.set! 3 0) = some [(0, 0), (9, 0), (9, 9), (0, 9)] ∧
    points (cff2 [[], longer] (others := [("CFF ", [])])) = some [(10, 20), (110, 20), (110, 70)] ∧
    fault (glyphAt (cff [[14], triangle] (others := [("CFF2", [])])) #[] 1) = some (.broken "a read beyond the end") := by
  decide +kernel

end Fonts.Cff.Test
