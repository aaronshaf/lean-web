import Fonts.Sfnt

/-!
# What the standard asks of a directory of tables

The standard (`otff#table-directory`, `otff#calculating-checksums`) has rules for who writes a font. None of them decides here whether one
is read; a browser's sanitizer can refuse a font for some of them (spec 064 FR11). This is what they say, as something that can be asked.
-/

namespace Fonts

/-- The checksum that a directory has for a table. That of `head` is made while `checksumAdjustment`, its third `uint32`, is 0, whatever
the font has there (`otff#calculating-checksums:3`). -/
def tableChecksum (tag : Tag) (b : Bytes) : Nat :=
  let adjustment := if tag = .of "head" then (b.u32 8).toOption.getD 0 else 0
  (checksum b + 0x100000000 - adjustment) % 0x100000000

/-- What `checksumAdjustment` is for a font that has 0 there: 0xB1B0AFBA less the checksum of the whole font
(`otff#calculating-checksums`). With it the font adds up to that constant. -/
def checksumAdjustment (font : Bytes) : Nat := (0xB1B0AFBA + 0x100000000 - checksum font) % 0x100000000

/-- The tags of a list. -/
def tagsOf (tables : List Values) : List Tag := tables.flatMap fun list => list.rows.map fun (code, _, _) => ⟨code.toNat⟩

/-- The tables that the standard has, from its lists of them (`otff#font-tables`). A font can have others, which are none of its business. -/
def standardTables : List Tag :=
  [RequiredTables.tables, TrueTypeTables.tables, CffTables.tables, SvgTables.tables, BitmapTables.tables, LayoutTables.tables,
    VariationTables.tables, ColorTables.tables, OtherTables.tables].flatMap tagsOf

/-- What the standard asks of every font (`otff#required-tables:1`), with `STAT` of one that has variations
(`otff#other-opentype-tables:1`), and this one does not have. Such a font is read all the same, and what needs one of these tables says so. -/
def Font.missingTables (f : Font) : List Tag :=
  let has (tag : Tag) : Bool := f.tables.any (·.tableTag = tag)
  (tagsOf RequiredTables.tables ++ if has VariationTables.fvar then [VariationTables.STAT] else []).filter (!has ·)

/-- A rule for a directory. -/
inductive DirectoryRule where
  /-- The fields that help a binary search are right, for old programs that use them (`otff#table-directory:5`). -/
  | searchFields
  /-- The records are in the order of their tags (`otff#table-directory:6`). -/
  | sorted
  /-- No table of the standard is there twice (`otff#table-directory:7`). Of others the specification that has them says how many a font can
  have (`otff#table-directory`). -/
  | once
  /-- Each tag is one (`otff#data-types:1,2,3`). A font can have tables that the standard does not know, whose tags Microsoft would like
  to hear of (`otff#table-directory:8`). -/
  | tags
  /-- Every table begins at a multiple of four (`otff#table-directory:9`). -/
  | aligned
  /-- What is between tables is 0 (`otff#table-directory:9`). In a collection the tables of all of its fonts count. -/
  | padded
  /-- No two tables have bytes in common (`otff#table-directory:11`), but for one that is there under two tags. -/
  | apart
  /-- The length of a table is that of its data, without what fills it up (`otff#table-directory:10`, `otff#calculating-checksums:1`), so
  that it ends in the file; and the record has the table's checksum, in a collection too (`otff#calculating-checksums:4`). -/
  | checksums
  /-- `checksumAdjustment` of `head` is what `adjustment` says. In a collection it says nothing, and can be 0
  (`otff#calculating-checksums`). -/
  | wholeChecksum
deriving DecidableEq, Repr

/-- A range of bytes: where it begins, and how many there are. -/
abbrev Range := Nat × Nat

/-- Ranges in the order of their places, with one more. Those without bytes are nowhere, and one that is there already is no other one. -/
def insert (r : Range) : List Range → List Range
  | [] => if r.2 = 0 then [] else [r]
  | next :: rest =>
    if r.2 = 0 ∨ r = next then next :: rest
    else if r.1 < next.1 ∨ (r.1 = next.1 ∧ r.2 < next.2) then r :: next :: rest
    else next :: insert r rest

/-- Where the tables of a font are, in their order. -/
def Font.places (f : Font) : List Range := f.tables.toList.foldr (init := []) fun r => insert (r.offset, r.length)

/-- The rules that the directory of a font breaks. In a collection the other fonts have tables between those of this one: `others` is where
they are, and a font that is alone has none. -/
def Font.brokenRules (f : Font) (directory : TableDirectory) (isInCollection : Bool) (others : List Range := []) : List DirectoryRule :=
  let tables := f.tables.toList
  -- the end of each table with the beginning of the next one
  let steps (places : List Range) := (places.map fun (start, size) => start + size).zip ((places.drop 1).map (·.1))
  let isZero (i : Nat) : Bool := (f.file.u8 i).toOption = some 0
  let isRight (r : TableRecord) : Bool :=
    (f.file.sub r.offset r.length).toOption.any fun b => tableChecksum r.tableTag b = r.checksum
  let ofStandard := (tables.map (·.tableTag)).filter standardTables.contains
  let holds : DirectoryRule → Bool
    | .searchFields =>
      (directory.searchRange, directory.entrySelector, directory.rangeShift) = Fonts.searchFields directory.numTables
    | .sorted => (tables.zip (tables.drop 1)).all fun (a, b) => a.tableTag.code ≤ b.tableTag.code
    | .once => ofStandard.Nodup
    | .tags => tables.all (·.tableTag.isValid)
    | .aligned => tables.all (·.offset % 4 = 0)
    | .padded => (steps (others.foldr insert f.places)).all fun (first, next) => (List.range (next - first)).all fun k => isZero (first + k)
    | .apart => (steps f.places).all fun (first, next) => first ≤ next
    | .checksums => tables.all isRight
    | .wholeChecksum => isInCollection || (checksum f.file = 0xB1B0AFBA)
  [.searchFields, .sorted, .once, .tags, .aligned, .padded, .apart, .checksums, .wholeChecksum].filter (!holds ·)

/-- The rules that each font of a file breaks. -/
def brokenRulesOfFile (data : ByteArray) : Read (List (List DirectoryRule)) := do
  let file := Bytes.ofFile data
  let directories ← Font.directories file
  let fonts ← (List.range directories.size).mapM fun index => Font.ofFile data index
  let isInCollection := (← Tag.shape.read file 0) = Tag.of "ttcf"
  (fonts.zip directories.toList).mapM fun (font, offset) => do
    return font.brokenRules (← TableDirectory.read file offset) isInCollection (fonts.flatMap (·.places))

end Fonts
