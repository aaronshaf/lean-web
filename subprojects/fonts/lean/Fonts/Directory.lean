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

/-- A rule for a directory. -/
inductive DirectoryRule where
  /-- The fields that help a binary search are right, for old programs that use them (`otff#table-directory:5`). -/
  | searchFields
  /-- The records are in the order of their tags (`otff#table-directory:6`). -/
  | sorted
  /-- No tag is there twice (`otff#table-directory:7`). -/
  | once
  /-- Each tag is one (`otff#data-types:1,2,3`). A font can have tables that the standard does not know, whose tags Microsoft would like
  to hear of (`otff#table-directory:8`). -/
  | tags
  /-- Every table begins at a multiple of four (`otff#table-directory:9`). -/
  | aligned
  /-- What is between tables is 0 (`otff#table-directory:9`). -/
  | padded
  /-- No two tables have bytes in common, but for one that is there under two tags (`otff#table-directory:11`). -/
  | apart
  /-- The length of a table is that of its data, without what fills it up (`otff#table-directory:10`, `otff#calculating-checksums:1`), so
  that it ends in the file; and the record has the table's checksum, in a collection too (`otff#calculating-checksums:4`). -/
  | checksums
  /-- `checksumAdjustment` of `head` is what `adjustment` says. In a collection it says nothing, and can be 0
  (`otff#calculating-checksums`). -/
  | wholeChecksum
deriving DecidableEq, Repr

/-- Records in the order of their tables in the file, with one more. -/
def insert (r : TableRecord) : List TableRecord → List TableRecord
  | [] => [r]
  | next :: rest => if r.offset ≤ next.offset then r :: next :: rest else next :: insert r rest

/-- The rules that the directory of a font breaks. -/
def Font.brokenRules (f : Font) (directory : TableDirectory) (isInCollection : Bool) : List DirectoryRule :=
  let tables := f.tables.toList
  let byPlace := tables.foldr (init := []) insert
  -- where each table ends, and where the one after it begins
  let gaps := (byPlace.map fun r => r.offset + r.length).zip ((byPlace.drop 1).map (·.offset))
  let isZero (i : Nat) : Bool := (f.file.u8 i).toOption = some 0
  let isRight (r : TableRecord) : Bool :=
    (f.file.sub r.offset r.length).toOption.any fun b => tableChecksum r.tableTag b = r.checksum
  let holds : DirectoryRule → Bool
    | .searchFields =>
      (directory.searchRange, directory.entrySelector, directory.rangeShift) = Fonts.searchFields directory.numTables
    | .sorted => (tables.zip (tables.drop 1)).all fun (a, b) => a.tableTag.code ≤ b.tableTag.code
    | .once => (tables.map (·.tableTag)).Nodup
    | .tags => tables.all (·.tableTag.isValid)
    | .aligned => tables.all (·.offset % 4 = 0)
    | .padded => gaps.all fun (first, next) => (List.range (next - first)).all fun k => isZero (first + k)
    | .apart => gaps.all fun (first, next) => first ≤ next
    | .checksums => tables.all isRight
    | .wholeChecksum => isInCollection || (checksum f.file = 0xB1B0AFBA)
  [.searchFields, .sorted, .once, .tags, .aligned, .padded, .apart, .checksums, .wholeChecksum].filter (!holds ·)

end Fonts
