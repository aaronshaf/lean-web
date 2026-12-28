import Fonts.Record

/-!
# Font files

An OpenType font file is a directory of tables, or a collection of such directories that share tables (OpenType,
"OpenType font file"). A table is found by its tag.
-/

namespace Fonts

/-- Where a table is. The offset is from the beginning of the file, in a collection too. -/
record TableRecord in "otff" "TableRecord" where
  tableTag : Tag
  checksum : uint32
  offset : Offset32
  length : uint32

/-- The table directory. What helps a binary search follows from `numTables` and is not used, as the standard
recommends. -/
record TableDirectory in "otff" "TableDirectory" where
  sfntVersion : uint32
  numTables : uint16
  searchRange : uint16
  entrySelector : uint16
  rangeShift : uint16
  tableRecords : TableRecord[numTables]

/-- The start of a font collection. -/
record TTCHeader in "otff" "TTCHeader Version 1.0" where
  ttcTag : Tag
  majorVersion : uint16
  minorVersion : uint16
  numFonts : uint32
  tableDirectoryOffsets : Offset32[numFonts]

/-- The start of a font collection that can have a digital signature. -/
record TTCHeader2 in "otff" "TTCHeader Version 2.0" where
  ttcTag : Tag
  majorVersion : uint16
  minorVersion : uint16
  numFonts : uint32
  tableDirectoryOffsets : Offset32[numFonts]
  dsigTag : uint32
  dsigLength : uint32
  dsigOffset : uint32

/-- One font of a file. -/
structure Font where
  file : Bytes
  sfntVersion : Nat
  tables : Array TableRecord

namespace Font

/-- The offsets of the table directories in a file: one for a font, and as many as there are fonts for a
collection. -/
def directories (file : Bytes) : Read (Array Nat) := do
  if (← Tag.shape.read file 0) = Tag.of "ttcf" then
    let header ← TTCHeader.read file
    unless header.majorVersion = 1 ∨ header.majorVersion = 2 do throw "an unknown version of the TTC header"
    header.tableDirectoryOffsets.toArray
  else return #[0]

/-- What a font can say its version is: 1.0, 'OTTO', and 'true' in fonts for Apple's systems. -/
def versions : List Nat := [0x00010000, (Tag.of "OTTO").code, (Tag.of "true").code]

/-- The font with an index in a file. -/
def ofFile (data : ByteArray) (index : Nat := 0) : Read Font := do
  let file := Bytes.ofFile data
  let some offset := (← directories file)[index]? | throw "no font with this index"
  let directory ← TableDirectory.read file offset
  unless versions.contains directory.sfntVersion do throw "an unknown version of a font"
  return { file, sfntVersion := directory.sfntVersion, tables := ← directory.tableRecords.toArray }

/-- The bytes of the table with a tag, if the font has one. Of two with the same tag it is the first: the standard
allows one only, and says that applications take any or refuse the font. -/
def table? (f : Font) (tag : Tag) : Read (Option Bytes) :=
  match f.tables.find? (·.tableTag = tag) with
  | none => .ok none
  | some r => match f.file.sub r.offset r.length with
    | .ok b => .ok (some b)
    | .error _ => throw s!"the table {tag} reaches beyond the end of the file"

/-- The bytes of a table the font has to have. -/
def table (f : Font) (tag : Tag) : Read Bytes := do
  let some b ← f.table? tag | throw s!"no table {tag}"
  return b

end Font

/-- The checksum of a table: the sum of its `uint32` units modulo 2^32, as if zeros filled the last one
("Calculating Checksums"). -/
def checksum (b : Bytes) : Nat :=
  let byte (i : Nat) : Nat := if h : i < b.size then (b.get i h).toNat else 0
  (List.range ((b.size + 3) / 4)).foldl (init := 0) fun sum k =>
    (sum + ((byte (4 * k) * 0x100 + byte (4 * k + 1)) * 0x100 + byte (4 * k + 2)) * 0x100 + byte (4 * k + 3))
      % 0x100000000

end Fonts
