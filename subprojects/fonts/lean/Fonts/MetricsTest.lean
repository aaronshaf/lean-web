import Fonts.Rules.Test
import Fonts.Variations.Test

/-!
# What a font says of its lines, its classes and its sizes

Each value of `OS/2`, `hhea`, `MVAR` and `PCLT` that has a meaning of its own (`Fonts.Metrics`), on fonts of a few hundred bytes.
-/

namespace Fonts.MetricsTest

open Fonts.FileTest Fonts.Rules.Test

/-- The lines of a font at an instance. -/
def lines (data : ByteArray) (instance_ : Array Int := #[]) : Option (Rat × Rat × Rat) :=
  (do let m ← (← Font.ofFile data).lineMetrics instance_; return (m.ascender, m.descender, m.gap) : Read _).toOption

/-- spec 064 FR14: a line has the typographic metrics if the font asks for them (`os2#fsselection`, bit 7, from version 4 on), and otherwise those of `hhea`. With nothing in `hhea`, or
without it, it has the typographic ones, and those for Windows, which have no gap, are for nobody else. -/
def lines_of_a_font : Bool :=
  let typo : List Int := [750, -250, 100, 900, 300]
  let own (selection : Int) (version : Int := 0) (hhea : List Int := [800, -200, 90]) : ByteArray :=
    file ((plain.put "OS/2" (os2 (version := version) (selection := selection) (typo := typo))).put "hhea" (line (lines := hhea)))
  lines (own 0xC0) == some (750, -250, 100) && lines (own 0x40) == some (800, -200, 90) && lines (own 0xC0 (version := -1)) == some (800, -200, 90) &&
  lines (own 0x40 (hhea := [0, 0, 0])) == some (750, -250, 100) &&
  lines (file ((plain.put "OS/2" (os2 (selection := 0x40) (typo := typo))).without "hhea")) == some (750, -250, 100) && lines (file (plain.without "OS/2")) == some (800, -200, 90) &&
  lines (file ((plain.without "OS/2").without "hhea")) == some (0, 0, 0) &&
  (Metrics.lines none none (some (900, 300)) false none #[]).toOption == some ⟨900, -300, 0⟩ && (⟨750, -250, 100⟩ : Metrics.LineMetrics).spacing == 1100

#guard lines_of_a_font

/-- spec 064 FR3, FR14: `MVAR` changes the values of its tags at an instance, here the ascender by 10 at the end of the axis, and no other one. -/
def values_that_vary : Bool :=
  let font := varyingWith "MVAR" (mvar ["hasc"])
  lines font #[0x4000] == some (810, -200, 90) && lines font #[0x2000] == some (805, -200, 90) && lines font #[-0x4000] == some (800, -200, 90) &&
  (do let f ← Font.ofFile (varyingWith "MVAR" (mvar ["hcla"])); Metrics.clipping 900 300 (← f.mvar?) #[0x4000] : Read _).toOption == some (910, 300)

#guard values_that_vary

/-- spec 064 FR3: the default place is a named instance also where no record has it, with the names of the font itself, and one name for PostScript can be missing. -/
def named_instances : Bool :=
  let of (instances : List (List Int)) := (do
    let some s ← (← Font.ofFile (varyingWith "fvar" (fvar (instances := instances)))).variationSpace? | throw "no fvar"
    s.namedInstances : Read _).toOption
  of [[2, 400, 6], [258, 700, 259]] == some [⟨2, some 6, [400 * 0x10000]⟩, ⟨258, some 259, [700 * 0x10000]⟩] &&
  of [[258, 700, -1]] == some [⟨2, some 6, [400 * 0x10000]⟩, ⟨258, none, [700 * 0x10000]⟩] && of [] == some [⟨2, some 6, [400 * 0x10000]⟩]

#guard named_instances

/-- spec 064 FR14: a subscript goes down by its offset and a superscript up, both in parts of the em, and a stroke has its upper edge and its lower one. -/
theorem scripts_and_strokes :
    Metrics.scripts 1000 650 600 0 75 true = ⟨65 / 100, 6 / 10, 0, -75⟩ ∧ Metrics.scripts 2000 1300 1200 10 700 false = ⟨65 / 100, 6 / 10, 10, 700⟩ ∧
    Metrics.strikeout 50 300 = (300, 250) := by
  decide +kernel

/-- spec 064 FR14: the mean width is that of the glyphs that have one. Before version 3 it was a sum of the 26 letters and the space by weights, whose sum is 1000. -/
theorem mean_widths :
    Metrics.averageWidth [600, 250, 0, 700] = 1550 / 3 ∧ Metrics.averageWidth [0] = 0 ∧
    Metrics.oldAverageWidth (List.replicate 26 500) 500 = 500 ∧ Metrics.oldAverageWidth (1000 :: List.replicate 25 0) 0 = 64 ∧
    Metrics.oldAverageWidth (List.replicate 26 0) 1000 = 166 := by
  decide +kernel

/-- spec 064 FR14: a place on `wght` is a weight class from 1 to 1000, and one on `wdth` that of the nearest percentage, of which there are nine. -/
theorem classes_of_axes :
    [0, 650, 6505 / 10, 1200].map Metrics.weightOf = [1, 650, 651, 1000] ∧
    [40, 50, 625 / 10, 80, 875 / 10, 100, 108, 125, 150, 200, 300].map Metrics.widthOf = [1, 1, 2, 3, 4, 5, 6, 7, 8, 9, 9] := by
  decide +kernel

/-- spec 064 FR14: the class of a family is the high byte, and its subclass the low one. Fonts are alike by both, or by the first alone, and a number that nobody has says nothing. -/
theorem classes_of_families :
    Metrics.familyClass 0x0805 = (8, 5) ∧ Metrics.familyClass (-1) = (255, 255) ∧
    [0x0805, 0x0807, 0x0600, 0x0D00, 0].map Metrics.isReservedClass = [false, true, true, true, false] ∧
    Metrics.likeness 0x0805 0x0805 = 2 ∧ Metrics.likeness 0x0805 0x0806 = 1 ∧ Metrics.likeness 0x0805 0x0105 = 0 ∧ Metrics.likeness 0 0 = 0 ∧ Metrics.likeness 0x0807 0x0807 = 0 := by
  decide +kernel

/-- spec 064 FR14: bits count through all fields, the lowest one of the first field first. -/
theorem bits_of_fields : Metrics.bitsOf [1, 0, 0x80000000, 5] = [0, 95, 96, 98] := by decide +kernel

/-- spec 064 FR14: what a font lets a document do is the most that it says, and versions 0 and 1 do not have the two bits about all of it and about its bitmaps. -/
theorem documents :
    [0, 2, 4, 8, 6, 12, 14, 1].map Metrics.embedding = [.installable, .restricted, .preview, .editable, .preview, .editable, .editable, .installable] ∧
    Metrics.isWhole 2 0x100 = true ∧ Metrics.isWhole 1 0x100 = false ∧ Metrics.isBitmapsOnly 2 0x200 = true ∧ Metrics.isBitmapsOnly 1 0x200 = false ∧
    Metrics.canBeEmbedded 4 0x200 false = false ∧ Metrics.canBeEmbedded 4 0x200 true = true ∧ Metrics.canBeEmbedded 4 2 true = false ∧ Metrics.canBeEmbedded 4 0 false = true := by
  decide +kernel

/-- spec 064 FR14: a size is one of a font from its lower end on and below its upper one, and 0xFFFF is no end. -/
theorem sizes_of_a_font :
    [119, 120, 239, 240].map (Metrics.isForSize 120 240) = [false, true, true, false] ∧ Metrics.isForSize 120 0xFFFF 0xFFFF = true := by
  decide +kernel

/-- spec 064 FR14: the parts of the numbers in `PCLT`, its strings, and its bits for characters, which are 0 for those that are there. -/
theorem numbers_for_printers :
    Metrics.fontNumber 0x8D000007 = (true, 13, 7) ∧ Metrics.fontNumber 0x4D000007 = (false, 77, 7) ∧ Metrics.pcltStyle 0b0000001011_101_10 = (11, 5, 2) ∧
    Metrics.pcltFamily 0x4005 = (4, 5) ∧ Metrics.symbolSet 629 = (19, some 'U') ∧ Metrics.symbolSet 32 = (1, none) ∧
    Metrics.pcltString [0x54, 0x69, 0x20, 0x20, 0, 0x41] = "Ti" ∧ Metrics.pcltString [0x54, 0x20, 0x69] = "T i" ∧
    [0, 1, 63].map (Metrics.isThereInPclt [-1, -1, -1, -1, -1, -1, -1, -2]) = [true, false, false] := by
  decide +kernel

end Fonts.MetricsTest
