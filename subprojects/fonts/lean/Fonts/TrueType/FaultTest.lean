import Fonts.TrueType.Test

/-!
# What is refused, and why
-/

namespace Fonts.TrueType.Test

open Fonts.FileTest Fonts.VariationsTest

/-- spec 064 FR1, FR10: what is wrong with `loca`, and which glyphs a font has. One of bitmaps alone has empty ones. -/
theorem faults_of_locations :
    let get (others : List (String × List UInt8)) (glyph : Nat) := get (font [triangle, triangle] others) glyph
    -- the format of `loca`, which is the last number of `head` but one
    let head (format : Int) := ("head", (headTable 1000 100).take 50 ++ words [format, 0])
    let all := some [(0, 0), (10, 0), (0, 20)]
    points (get [head 0] 1) = all ∧ points (get [head 1, ("loca", long 0 ++ long 20 ++ long 40)] 1) = all ∧
    fault (get [head 2] 1) = some (.broken "an unknown format of loca") ∧
    fault (get [("loca", words [0, 20, 10])] 1) = some (.broken "the locations of glyphs are not in order") ∧
    fault (get [] 2) = some (.broken "an index beyond the end of an array") ∧
    let drawn (tables : List (String × List UInt8)) (glyph : Nat) := do
      (← Font.ofFile (fontFile 0x00010000 (("maxp", words [0, 0x5000, 2]) :: tables))).outline #[] glyph
    fault (drawn [("glyf", triangle)] 0) = some (.broken "no table loca") ∧
    -- bitmaps whose major version is known, and one that counts as missing
    (∀ table ∈ [("CBDT", words [3, 0]), ("EBDT", words [2, 0])],
      points (drawn [table] 1) = some [] ∧ fault (drawn [table] 2) = some (.broken "no glyph with this number")) ∧
    fault (drawn [("CBDT", words [2, 0])] 1) = some (.broken "a font without outlines and bitmaps") ∧
    fault (drawn [] 1) = some (.broken "a font without outlines and bitmaps") := by
  decide +kernel

/-- spec 064 FR1, FR3, FR10: with an unknown version of `gvar` no glyph varies, for the table counts as missing. What is wrong with the
variations of one glyph is a fault of that glyph alone, and not at the default. -/
theorem faults_of_gvar :
    let get (major : Int) (offsets : List Int) (glyph : Nat) (coordinate : Int) := fault <| get (font [triangle, triangle, triangle]
      [("fvar", axes 1), ("gvar", words ([major, 0, 1, 0, 0, 28, 3, 0, 0, 28] ++ offsets))]) glyph #[coordinate]
    get 1 [0, 0, 0, 0] 1 5 = none ∧ get 2 [0, 1, 0, 0] 1 5 = none ∧
    get 1 [0, 1, 0, 0] 1 5 = some (.broken "the offsets of gvar are not in order") ∧ get 1 [0, 1, 0, 0] 1 0 = none ∧
    get 1 [0, 1, 0, 0] 2 5 = none := by
  decide +kernel

/-- spec 064 FR10: a glyph inside of itself is refused, and the limits on work and on nesting are named and can be set. -/
theorem faults_of_composites :
    let inside := font [triangle, composite [(offsets, 2, [0, 0])], composite [(offsets, 1, [0, 0])]]
    fault (get inside 1) = some (.broken "a composite glyph inside of itself") ∧
    fault (get inside 2) = some (.broken "a composite glyph inside of itself") ∧
    -- the glyph, its two components with three points each, and 8 for each of these when it is placed
    points (made [(offsets, 0, [0, 0]), (offsets, 0, [0, 0])] 1 { mostWork := 57 }) =
      some [(0, 0), (10, 0), (0, 20), (0, 0), (10, 0), (0, 20)] ∧
    fault (made [(offsets, 0, [0, 0]), (offsets, 0, [0, 0])] 1 { mostWork := 56 }) = some (.limit "work for a glyph") ∧
    points (made [(offsets, 0, [0, 0])] 1 { mostNesting := 2 }) = some [(0, 0), (10, 0), (0, 20)] ∧
    fault (made [(offsets, 0, [0, 0])] 1 { mostNesting := 1 }) = some (.limit "composite glyphs inside of each other") ∧
    ∀ table ∈ [("GLYF", "beyond-64k.md"), ("VARC", "VARC.md")], fault (get (font [triangle] [(table.1, [])]) 0) =
      some (.unsupported s!"the table {table.1} (boring-expansion-spec, {table.2})") := by
  decide +kernel

end Fonts.TrueType.Test
