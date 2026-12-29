import Fonts.FileTest
import Fonts.Layout.Glyphs

/-!
# Sets and classes of glyphs, in the kernel

The examples 5 to 8 of the page `chapter2` of the OpenType specification, and tables that are not in order. -/

namespace Fonts.GlyphsTest

open Fonts.Common Fonts.FileTest

def index (table : List Int) (glyph : Nat) : Option (Option Nat) :=
  (do return coverageIndex (← (← Coverage.read (window (words table))).ranges) glyph).toOption

def class_ (table : List Int) (glyph : Nat) : Option Nat :=
  (do return classOf (← (← ClassDef.read (window (words table))).ranges) glyph).toOption

/-- spec 064 FR6: the index of a glyph by a list, of the small letters that reach below the line, and by a range, of the ten digits
(`chapter2#example-5-coverageformat1-table-glyph-id-list`, `chapter2#example-6-coverageformat2-table-glyph-id-ranges`); by two ranges, by
a table without glyphs, and by one that has a glyph twice, which the text does not allow: the first place counts. -/
theorem indexes_of_glyphs :
    ([0x38, 0x3B, 0x41, 0x42, 0x4A, 0x37, 0x39, 0x4B].map (index [1, 5, 0x38, 0x3B, 0x41, 0x42, 0x4A])) =
      [some (some 0), some (some 1), some (some 2), some (some 3), some (some 4), some none, some none, some none] ∧
    ([0x4D, 0x4E, 0x4F, 0x57, 0x58].map (index [2, 1, 0x4E, 0x57, 0])) =
      [some none, some (some 0), some (some 1), some (some 9), some none] ∧
    ([10, 12, 13, 20, 21].map (index [2, 2, 10, 12, 0, 20, 20, 3])) = [some (some 0), some (some 2), some none, some (some 3), some none] ∧
    index [1, 0] 0 = some none ∧ index [2, 0] 0 = some none ∧ index [1, 3, 7, 9, 7] 7 = some (some 0) ∧
    index [2, 2, 10, 12, 0, 11, 13, 9] 12 = some (some 2) ∧ index [3, 0] 0 = none := by
  decide +kernel

/-- spec 064 FR6: which tables are in the order that `coverageIndex_isIndex` is about: those of the examples are, and none of a glyph that is
there twice, of ranges that overlap, of one that is turned around, or of a wrong first index. -/
theorem tables_in_order :
    InOrder [(0x38, 0x38, 0), (0x3B, 0x3B, 1), (0x41, 0x41, 2)] ∧ InOrder [(0x4E, 0x57, 0)] ∧ InOrder [(10, 12, 0), (13, 13, 3)] ∧ InOrder [] ∧
    ¬ InOrder [(7, 7, 0), (7, 7, 1)] ∧ ¬ InOrder [(10, 12, 0), (12, 14, 3)] ∧ ¬ InOrder [(12, 10, 0)] ∧ ¬ InOrder [(10, 12, 1)] ∧
    ¬ InOrder [(10, 12, 0), (20, 20, 4)] ∧ glyphsOf [(10, 12, 0), (20, 20, 3)] = [10, 11, 12, 20] := by
  decide +kernel

/-- spec 064 FR6: the class of a glyph by an array, of the small letters, and by ranges, of four kinds of Arabic glyphs
(`chapter2#example-7-classdefformat1-table-class-array`, `chapter2#example-8-classdefformat2-table-class-ranges`). -/
theorem classes_of_glyphs :
    let letters : List Int := [1, 0x32, 26, 0, 1, 0, 1, 0, 1, 2, 1, 0, 2, 1, 1, 0, 0, 0, 2, 2, 0, 0, 1, 0, 0, 0, 0, 2, 0]
    let arabic : List Int := [2, 3, 0x30, 0x31, 2, 0x40, 0x41, 3, 0xD2, 0xD3, 1]
    ([0x31, 0x32, 0x33, 0x38, 0x4A, 0x4B, 0x4C].map (class_ letters)) = [some 0, some 0, some 1, some 2, some 2, some 0, some 0] ∧
    ([0x2F, 0x30, 0x31, 0x32, 0x40, 0x41, 0xD2, 0xD3, 0xD4].map (class_ arabic)) =
      [some 0, some 2, some 2, some 0, some 3, some 3, some 1, some 1, some 0] ∧
    class_ [1, 5, 0] 5 = some 0 ∧ class_ [2, 0] 5 = some 0 ∧ class_ [2, 2, 5, 7, 1, 6, 8, 2] 6 = some 1 ∧ class_ [3, 0] 5 = none := by
  decide +kernel

end Fonts.GlyphsTest
