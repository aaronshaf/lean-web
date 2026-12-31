import Fonts.Characters
import Fonts.Names
import Fonts.FileTest

/-!
# Characters and names of small fonts

Mappings of characters and lists of names made of bytes, and what they say. The kernel computes each answer.
-/

namespace Fonts.CharactersTest

open FileTest

/-- A table `cmap` with some mappings, each for a platform and an encoding. -/
def cmap (all : List (Int × Int × List UInt8)) : List UInt8 :=
  let start := 4 + 8 * all.length
  let (records, data) := all.foldl (init := (([] : List UInt8), ([] : List UInt8))) fun (records, data) (platform, encoding, table) =>
    (records ++ words [platform, encoding] ++ long (start + data.length), data ++ table)
  words [0, all.length] ++ records ++ data

/-- Format 0: byte 65 has glyph 7. -/
def bytes : List UInt8 := words [0, 262, 0] ++ (List.range 256).map fun c => if c = 65 then 7 else 0
/-- Format 4 with three segments: 0x41 to 0x43 by a difference, 0x61 and 0x62 by an array, and the last one for 0xFFFF. -/
def segments : List UInt8 :=
  words [4, 44, 0, 6, 4, 1, 2, 0x43, 0x62, 0xFFFF, 0, 0x41, 0x61, 0xFFFF, -0x40, 5, 1, 0, 4, 0, 20, 0]
/-- Format 6: one range from 0x30 on. -/
def range : List UInt8 := words [6, 14, 0, 0x30, 2, 8, 9]
/-- Format 10 for characters beyond 65,535, format 12 with one group, and format 13, whose characters have one glyph. -/
def wideRange : List UInt8 := words [10, 0] ++ long 24 ++ long 0 ++ long 0x1F600 ++ long 2 ++ words [11, 12]
def groups (format : Int) : List UInt8 := words [format, 0] ++ long 28 ++ long 0 ++ long 1 ++ long 0x1F600 ++ long 0x1F602 ++ long 20
/-- Format 2: byte 0x20 by itself, and 0x81 as the first one of two. -/
def pairs : List UInt8 :=
  words ([2, 0, 0] ++ (List.range 256).map (fun c => if c = 0x81 then 8 else 0) ++ [0x20, 1, 0, 10, 0x40, 2, 1, 4, 30, 40, 0])
/-- Format 14: with the selector U+FE00 the character 0x41 is the glyph of itself, and 0x42 has glyph 33. -/
def selectors : List UInt8 :=
  words [14] ++ long 43 ++ long 1 ++ [0, 0xFE, 0] ++ long 21 ++ long 29 ++ long 1 ++ [0, 0, 0x41, 0] ++ long 1 ++ [0, 0, 0x42] ++ words [33]

def header (all : List (Int × Int × List UInt8)) : Read Cmap.Header := Cmap.Header.read (window (cmap all))

/-- The glyphs of some characters in the mapping for a platform and an encoding. -/
def glyphs (all : List (Int × Int × List UInt8)) (platform encoding : Nat) (characters : List Nat) : Option (Option (List Nat)) := Except.toOption do
  (← (← header all).subtable? platform encoding).mapM fun t => characters.mapM t.find

/-- spec 064 FR13: a mapping is found by its platform and its encoding, and each format gives the glyph of a character, or 0. In format 4 a glyph is the character with a difference, or stands in an array. -/
theorem glyphs_of_characters :
    let all := [(1, 0, bytes), (3, 1, segments)]
    glyphs all 1 0 [65, 66, 300] = some (some [7, 0, 0]) ∧ glyphs all 3 1 [0x40, 0x41, 0x43, 0x44, 0xFFFF, 0x10000] = some (some [0, 1, 3, 0, 0, 0]) ∧
    glyphs all 3 0 [65] = some none ∧ glyphs [(3, 1, range)] 3 1 [0x2F, 0x30, 0x31, 0x32] = some (some [0, 8, 9, 0]) := by
  decide +kernel

/-- spec 064 FR13: the formats for all characters: a range, groups whose glyphs follow each other, and groups with one glyph for all. -/
theorem glyphs_of_all_characters :
    let characters := [0x1F5FF, 0x1F600, 0x1F601, 0x1F602, 0x1F603]
    glyphs [(3, 10, wideRange)] 3 10 characters = some (some [0, 11, 12, 0, 0]) ∧ glyphs [(3, 10, groups 12)] 3 10 characters = some (some [0, 20, 21, 22, 0]) ∧
    glyphs [(0, 6, groups 13)] 0 6 characters = some (some [0, 20, 20, 20, 0]) := by
  decide +kernel

/-- spec 064 FR13: which mapping is used for Unicode: that of all characters before that of the first 65,536, and one for symbols, whose codes begin with 0xF0, only without any of these. -/
theorem mapping_of_unicode :
    let glyph (all : List (Int × Int × List UInt8)) (c : Nat) : Option Nat := Except.toOption do (← (← header all).mapping).glyph c
    let symbols := words [6, 12, 0, 0xF041, 1, 9]
    glyph [(1, 0, bytes), (3, 1, segments), (3, 10, groups 12)] 0x1F600 = some 20 ∧ glyph [(1, 0, bytes), (3, 1, segments)] 0x41 = some 1 ∧
    glyph [(1, 0, bytes)] 0x41 = some 0 ∧ glyph [(3, 0, symbols)] 0x41 = some 9 ∧ glyph [(3, 0, symbols), (3, 1, segments)] 0x44 = some 0 := by
  decide +kernel

/-- spec 064 FR13: a variation selector gives the glyph of the character itself, or one of its own; for any other character, and after any other selector, the font has no sequence. -/
theorem glyphs_with_selectors :
    let find (c selector : Nat) : Option (Option (Option (Option Nat))) := Except.toOption do
      match ← (← header [(0, 5, selectors)]).subtable? 0 5 with
      | some (.format14 t) => some <$> t.find c selector
      | _ => return none
    -- a mapping for symbols is none for Unicode, so nothing adds to it
    let hasSequences (all : List (Int × Int × List UInt8)) : Option Bool := Except.toOption do return (← (← header all).mapping).variations?.isSome
    hasSequences [(0, 5, selectors), (3, 1, segments)] = some true ∧ hasSequences [(0, 5, selectors), (3, 0, range)] = some false ∧
    find 0x41 0xFE00 = some (some (some none)) ∧ find 0x42 0xFE00 = some (some (some (some 33))) ∧ find 0x43 0xFE00 = some (some none) ∧ find 0x41 0xFE01 = some (some none) := by
  decide +kernel

/-- A table `post` of a version, with what is behind its header. -/
def post (version : Nat) (behind : List UInt8) : List UInt8 := long version ++ List.replicate 28 0 ++ behind

/-- The names of the first glyphs of a font with four glyphs and such a table. -/
def names (table : List UInt8) : Option (List (Option String)) := Except.toOption do
  let f ← Font.ofFile (fontFile 0x00010000 [("maxp", words [0, 0x5000, 4]), ("post", table)])
  return (List.range 4).map (← f.names)

/-- spec 064 FR13: names of glyphs: the standard ones in version 1; in version 2 by their number, or from the strings behind them; in version 2.5 by a difference, and none for one that leads below the first of them or beyond the last; and none in version 3. -/
theorem names_of_glyphs :
    names (post 0x00010000 []) = some [some ".notdef", some ".null", some "nonmarkingreturn", some "space"] ∧
    names (post 0x00020000 (words [4, 0, 36, 258, 259] ++ [2, 0x61, 0x62, 1, 0x63])) = some [some ".notdef", some "A", some "ab", some "c"] ∧
    names (post 0x00025000 (words [4] ++ [0, 1, 34, 253])) = some [some ".notdef", some "nonmarkingreturn", some "A", some ".notdef"] ∧
    names (post 0x00025000 (words [4] ++ [0, 253, 34, 252])) = some [some ".notdef", none, some "A", none] ∧
    names (post 0x00030000 []) = some [none, none, none, none] := by
  decide +kernel

/-- spec 064 FR13: the glyph with a name is the first one that has it. -/
theorem glyph_with_a_name :
    let find (name : String) : Option (Option Nat) := Except.toOption do
      (← Font.ofFile (fontFile 0x00010000 [("maxp", words [0, 0x5000, 4]), ("post", post 0x00020000 (words [4, 0, 36, 36, 258] ++ [2, 0x61, 0x62]))])).glyphNamed? name
    find "A" = some (some 1) ∧ find "ab" = some (some 3) ∧ find "B" = some none := by
  decide +kernel

end Fonts.CharactersTest
