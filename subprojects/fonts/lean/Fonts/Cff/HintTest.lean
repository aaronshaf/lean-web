import Fonts.Cff.Test

/-!
# Hints, and what depends on a size and on chance
-/

namespace Fonts.Cff.Test

open Fonts.FileTest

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

end Fonts.Cff.Test
