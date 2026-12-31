import Pdf.Graphics.Font

/-!
# From the bytes of a string to glyphs (ISO 32000-2, 9.6.5, 9.7.5 and annex D)

Programs that have what each case is about, and nothing else.
-/

namespace Pdf.FontTest

open Font

/-! ## Names of codes -/

/-- spec 070 FR10: the codes that the notes of annex D.2 say something of, in each of its encodings (0x697d1367): a space at 312 (octal) in
`MacRomanEncoding` and at 240 in `WinAnsiEncoding`, the soft hyphen at 255 there, and a bullet for what nothing has. -/
theorem notes_on_codes :
    nameIn? "MacRomanEncoding" 0o312 = some "space" ∧ nameIn? "MacRomanEncoding" 0o40 = some "space"
      ∧ nameIn? "MacRomanEncoding" 0o255 = none
      ∧ nameIn? "WinAnsiEncoding" 0o240 = some "space" ∧ nameIn? "WinAnsiEncoding" 0o255 = some "hyphen"
      ∧ nameIn? "WinAnsiEncoding" 0o201 = some "bullet" ∧ nameIn? "WinAnsiEncoding" 0o37 = none
      ∧ nameIn? "StandardEncoding" 0o312 = some "ring" := by decide +kernel

/-- spec 070 FR10: Mac OS has its own code for each name (9.6.5.4, 0x5af8e351): those of `MacRomanEncoding`, those of table 113, and at 219
the Euro, so that the sign for any currency has none. -/
theorem codes_of_mac_os :
    macOsCode? "A" = some 65 ∧ macOsCode? "Euro" = some 219 ∧ macOsCode? "currency" = none ∧ macOsCode? "notequal" = some 173
      ∧ macOsCode? "nobody" = none := by decide +kernel

/-! ## Glyphs of a TrueType font (9.6.5.4) -/

/-- A program with these subtables of `cmap`, each with its codes and their glyphs, and these names in `post`. -/
def program (maps : List ((Nat × Nat) × List (Nat × Nat))) (names : List (String × Nat) := []) : Program where
  named? _ := none
  builtIn? _ := none
  mapped? platform encoding code := (maps.lookup (platform, encoding)).bind (·.lookup code)
  hasMap platform encoding := (maps.lookup (platform, encoding)).isSome
  postNamed? name := names.lookup name
  ofCid? _ := none
  hasCids := false
  glyphs := 1000
  outline? _ := none
  width? _ := none
  matrix := {}

/-- Some names of the Adobe Glyph List. -/
def unicode : GlyphList := { named? := fun name => [("A", 0x41), ("Euro", 0x20AC), ("currency", 0xA4)].lookup name }

/-- spec 070 FR10: how a code finds its glyph, by which subtables the program has: with an encoding by Unicode where there is a subtable for
it, by Mac OS only where there is none, and by its name in `post` where neither has it; without one, or in a symbolic font, by the code
itself in the subtable for symbols, from one of its four beginnings, and only without that in the one for Mac OS. -/
def codes_find_their_glyphs : Bool :=
  let win : Encoding := { base := some "WinAnsiEncoding", isGiven := true }
  let mac : Encoding := { base := some "MacRomanEncoding", isGiven := true }
  let glyph (encoding : Encoding) (isSymbolic : Bool) (own : Program) (code : Nat) := trueTypeGlyph? encoding isSymbolic unicode own code
  let names : List (String × Nat) := [("A", 7), ("B", 8), ("currency", 9)]
  glyph win false (program [((3, 1), [(0x41, 1)]), ((1, 0), [(65, 2), (66, 3)])] names) 65 == some 1
    -- `B` is in no list here, so Unicode has nothing of it, and then its name counts and not the other subtable.
    && glyph win false (program [((3, 1), [(0x41, 1)]), ((1, 0), [(65, 2), (66, 3)])] names) 66 == some 8
    && glyph win false (program [((3, 1), [(0x42, 1)])]) 65 == none
    && glyph win false (program [((1, 0), [(65, 2)])] names) 65 == some 2 && glyph win false (program [] names) 65 == some 7
    -- 219 is the sign for any currency in `MacRomanEncoding`, and the Euro on Mac OS.
    && glyph mac false (program [((1, 0), [(219, 4)])] names) 219 == some 9
    && glyph { mac with differences := [(219, "Euro")] } false (program [((1, 0), [(219, 4)])] names) 219 == some 4
    && glyph {} false (program [((3, 0), [(0xF041, 5)]), ((1, 0), [(65, 2), (66, 3)])]) 65 == some 5
    && glyph {} false (program [((3, 0), [(0xF041, 5)]), ((1, 0), [(65, 2), (66, 3)])]) 66 == none
    && glyph win true (program [((3, 0), [(65, 6)]), ((3, 1), [(0x41, 1)])]) 65 == some 6
    && glyph {} false (program [((1, 0), [(66, 3)])]) 66 == some 3

#guard codes_find_their_glyphs

/-! ## CMaps (9.7.5) -/

/-- A CMap in a stream. -/
def cmap (draws : String) (entries : Dictionary := []) : Object :=
  .stream ([("Type", .name "CMap"), ("CMapName", .name "Own")] ++ entries) draws.toUTF8

/-- spec 070 FR10: a CMap that another one stands below has all of that but for what it says itself, whether its data name it, too, or only
its dictionary does (table 118, 0x81515590), and which way its lines go it says itself. -/
def cmaps_go_on_from_others : Bool :=
  let first := cmap "1 begincodespacerange <00> <FF> endcodespacerange 1 begincidrange <41> <43> 10 endcidrange /WMode 1 def"
  let own := "1 begincidchar <42> 99 endcidchar"
  let characters (object : Object) : Option (List Nat × Bool) :=
    (CMap.read { version := ⟨2, 0⟩ } (fun _ => none) {} 10 object).toOption.map fun map =>
      ([0x41, 0x42, 0x43, 0x44].map fun code => map.character [code] (map.next [code]).2, map.isVertical)
  characters first == some ([10, 11, 12, 0], true)
    && characters (cmap own [("UseCMap", first)]) == some ([10, 99, 12, 0], false)
    && characters (cmap ("/First usecmap " ++ own) [("UseCMap", first)]) == some ([10, 99, 12, 0], false)
    && (CMap.read { version := ⟨2, 0⟩ } (fun _ => none) {} 10 (cmap ("/First usecmap " ++ own))).toOption.isNone

#guard cmaps_go_on_from_others

/-- spec 070 FR10, FR11: `cidrange` and `bfrange` match contiguous integer codes across byte boundaries, not only rectangular byte boxes. -/
def cmap_mapping_ranges_are_contiguous : Bool :=
  let src := cmap ("1 begincodespacerange <0000> <FFFF> endcodespacerange "
    ++ "1 begincidrange <1020> <1140> 1 endcidrange "
    ++ "1 beginbfrange <1020> <1140> <0041> endbfrange")
  match (CMap.read { version := ⟨2, 0⟩ } (fun _ => none) {} 10 src).toOption with
  | some map =>
    let code : List UInt8 := [0x10, 0x50]
    map.character code (map.next code).2 == 49 && map.text? code == some "q"
  | none => false

#guard cmap_mapping_ranges_are_contiguous

end Pdf.FontTest
