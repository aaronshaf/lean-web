import Fonts.Directory
import Fonts.FileTest

/-!
# The rules for a directory, in the kernel
-/

namespace Fonts.DirectoryTest

open Fonts.FileTest

/-- A record: a tag, a checksum, an offset and a length. -/
abbrev Row := String × Nat × Nat × Nat

/-- A file with these tables, and with what helps a search in three. -/
def file (rows : List Row) (data : List UInt8) (search : List Int := [32, 1, 16]) : Read (Font × TableDirectory) := do
  let bytes := long 0x00010000 ++ words (rows.length :: search) ++
    rows.flatMap (fun (tag, checksum, offset, length) => long (Tag.of tag).code ++ long checksum ++ long offset ++ long length) ++ data
  let data : ByteArray := ⟨bytes.toArray⟩
  return (← Font.ofFile data, ← TableDirectory.read (.ofFile data))

/-- The data of three tables from 60 on: 4 bytes, 12 bytes of `head` with `checksumAdjustment` at the end, and 3 bytes. -/
def data (adjustment : Nat) : List UInt8 := long 5 ++ long 1 ++ long 2 ++ long adjustment ++ [7, 7, 7, 0]

def rows : List Row := [("aaaa", 5, 60, 4), ("head", 3, 64, 12), ("zzzz", 0x07070700, 76, 3)]

def broken (rows : List Row) (adjustment : Nat) (search : List Int := [32, 1, 16]) (after : List UInt8 := [])
    (isInCollection : Bool := false) : Option (List DirectoryRule) := do
  let (font, directory) ← (file rows (data adjustment ++ after) search).toOption
  return font.brokenRules directory (if isInCollection then some { header := default, tables := font.places, directories := [] } else none)

/-- What makes the font add up to the constant. -/
def adjusted (rows : List Row) (search : List Int := [32, 1, 16]) (after : List UInt8 := []) : Nat :=
  ((file rows (data 0 ++ after) search).toOption.map fun (font, _) => checksumAdjustment font.file).getD 0

/-- The rules that such a font breaks when it adds up to the constant. -/
def changed (rows : List Row) (search : List Int := [32, 1, 16]) (after : List UInt8 := []) : Option (List DirectoryRule) :=
  broken rows (adjusted rows search after) search after

/-- spec 064 FR1: the checksums of tables that the standard's steps give, with `checksumAdjustment` left out. -/
theorem checksums_of_a_directory :
    (rows.map fun (tag, _, offset, length) =>
      ((file rows (data 9)).toOption.bind fun (font, _) => (font.file.sub offset length).toOption).map (tableChecksum (.of tag))) =
        [some 5, some 3, some 0x07070700] := by
  decide +kernel

/-- spec 064 FR1: a font that keeps every rule. -/
theorem a_font_that_keeps_every_rule : changed rows = some [] := by
  decide +kernel

/-- spec 064 FR1: fonts that break one of the rules for the records. -/
theorem rules_for_records :
    changed rows [48, 1, 0] = some [.searchFields] ∧
    changed [rows[1]!, rows[0]!, rows[2]!] = some [.sorted] ∧
    changed [rows[0]!, rows[1]!, ("head", 0x07070700, 76, 3)] = some [.once] ∧
    changed [rows[0]!, rows[1]!, ("z\x7Fzz", 0x07070700, 76, 3)] = some [.tags] ∧
    changed [rows[0]!, rows[1]!, ("z zz", 0x07070700, 76, 3)] = some [.tags] := by
  decide +kernel

/-- spec 064 FR1: fonts that break one of the rules for the places of tables; one that begins at 77 leaves a byte before it, too. -/
theorem rules_for_places :
    changed [rows[0]!, rows[1]!, ("zzzz", 0x07070000, 77, 2)] = some [.aligned, .padded] ∧
    changed [rows[0]!, rows[1]!, ("zzzz", 9, 80, 4)] [32, 1, 16] (long 9) = some [.padded] ∧
    -- a table that goes on into the next one: 5 and the first number of `head`
    changed [("aaaa", 6, 60, 8), rows[1]!, rows[2]!] = some [.apart] ∧
    -- a table that is far behind the end of the file, and whose place is nowhere near a multiple of four
    changed [rows[0]!, rows[1]!, ("zzzz", 0x07070700, 0xFFFFFFFF, 3)] = some [.aligned, .padded, .checksums] := by
  decide +kernel

/-- spec 064 FR1: what the rules allow. A table that the standard does not have can be there twice (`otff#table-directory`), one table can
have two tags, and one without bytes has none in common with another, wherever it is: where that begins, in either order of the records,
or between its bytes. With four records the data begin at 76. -/
theorem what_a_directory_can_have :
    let four (first second third last : Row) := changed [first, second, third, last] [64, 2, 0]
    let (head, end_) : Row × Row := (("head", 3, 80, 12), ("zzzz", 0x07070700, 92, 3))
    four ("aaaa", 5, 76, 4) head end_ end_ = some [] ∧ four ("aaaa", 5, 76, 4) ("bbbb", 5, 76, 4) head end_ = some [] ∧
    four ("aaaa", 0, 76, 0) ("bbbb", 5, 76, 4) head end_ = some [] ∧ four ("aaaa", 5, 76, 4) ("bbbb", 0, 76, 0) head end_ = some [] ∧
    four ("aaaa", 0, 84, 0) ("bbbb", 5, 76, 4) head end_ = some [] := by
  decide +kernel

/-- spec 064 FR1: which of the tables that every font needs one does not have. A font with variations needs one more. -/
theorem tables_that_are_missing :
    let missing (tags : List String) := ((Font.ofFile (fontFile 0x00010000 (tags.map (·, [1])))).toOption.map (·.missingTables)).map (·.map toString)
    missing ["head", "OS/2", "zzzz"] = some ["cmap", "hhea", "hmtx", "maxp", "name", "post"] ∧
    missing ["cmap", "head", "hhea", "hmtx", "maxp", "name", "OS/2", "post"] = some [] ∧
    missing ["OS/2", "cmap", "fvar", "head", "hhea", "hmtx", "maxp", "name", "post"] = some ["STAT"] ∧
    missing ["OS/2", "STAT", "cmap", "fvar", "head", "hhea", "hmtx", "maxp", "name", "post"] = some [] := by
  decide +kernel

/-- A collection of two fonts with a table each, in numbers of four bytes: its header, the first directory at 32, the numbers `before` from
60 on, the second directory, and the numbers `after`. The tables are given by where they begin and how long they are, and for a signature
there are the three numbers of the header. -/
def collection (first second : Nat × Nat) (before after : List Nat) (signature : List Nat := [0, 0, 0]) : ByteArray :=
  let header := [(Tag.of "ttcf").code, 0x00020000, 2, 32, 60 + 4 * before.length] ++ signature
  let directory (tag : String) (place : Nat × Nat) (checksum : Nat) :=
    [0x00010000, 0x00010010, 0, (Tag.of tag).code, checksum, place.1, place.2]
  let numbers (checksums : Nat × Nat) :=
    header ++ directory "aaaa" first checksums.1 ++ before ++ directory "bbbb" second checksums.2 ++ after
  let sum (place : Nat × Nat) := (((numbers (0, 0)).drop (place.1 / 4)).take (place.2 / 4)).foldl (· + ·) 0
  ⟨((numbers (sum first, sum second)).flatMap long).toArray⟩

/-- spec 064 FR1: what is between the tables of one font of a collection can be a table of another one, or a directory, and is no reason to
say that something is not filled up with zeros. A font that is in a collection has no checksum of the whole file. -/
theorem rules_in_a_collection :
    let broken (first second : Nat × Nat) (before after : List Nat) := (brokenRulesOfFile (collection first second before after)).toOption
    broken (88, 4) (92, 4) [] [1, 2] = some [[], []] ∧ broken (88, 4) (100, 4) [] [1, 0, 0, 4] = some [[], []] ∧
    -- the second directory is between the two tables, with a 0 before it and one behind it, and with a 2
    broken (60, 4) (100, 4) [1, 0] [0, 4] = some [[], []] ∧ broken (60, 4) (100, 4) [1, 2] [0, 4] = some [[.padded], [.padded]] ∧
    broken (60, 4) (100, 4) [1, 0] [2, 4] = some [[.padded], [.padded]] ∧
    -- between the two tables there is a 2, which is of neither
    broken (88, 4) (96, 4) [] [1, 2, 3] = some [[.padded], [.padded]] ∧
    (brokenRulesOfFile (fontFile 0x00010000 [("aaaa", [0, 0, 0, 1])])).toOption = some [[.searchFields, .checksums, .wholeChecksum]] := by
  decide +kernel

/-- spec 064 FR1: a table of a collection that lies in a longer one of another font: at its beginning, in the middle, and at its end. What the
longer one has behind it is not between tables. Fonts can share a table, and one that is in no other one breaks no rule because of those. -/
theorem tables_in_each_other :
    let broken (first second : Nat × Nat) := (brokenRulesOfFile (collection first second [] [1, 2, 3, 4])).toOption
    broken (88, 16) (88, 4) = some [[.apart], [.apart]] ∧ broken (88, 16) (92, 4) = some [[.apart], [.apart]] ∧
    broken (88, 16) (100, 4) = some [[.apart], [.apart]] ∧ broken (92, 4) (88, 16) = some [[.apart], [.apart]] ∧
    broken (88, 16) (88, 16) = some [[], []] := by
  decide +kernel

/-- spec 064 FR1: a signature of a collection is behind the tables, with what is between them and it filled up, and at the end; and the
header says nothing of one that is not there. -/
theorem signature_of_a_collection :
    let of (signature after : List Nat) := (brokenRulesOfFile (collection (88, 4) (92, 4) [] after signature)).toOption
    let broken (place : Nat × Nat) := of [(Tag.of "DSIG").code, place.2, place.1]
    broken (96, 4) [1, 2, 3] = some [[], []] ∧ broken (96, 2) [1, 2, 0x30000] = some [[], []] ∧
    broken (100, 4) [1, 2, 0, 3] = some [[], []] ∧ broken (100, 4) [1, 2, 3, 4] = some [[.padded], [.padded]] ∧
    -- it ends before the file, and after it
    broken (96, 4) [1, 2, 3, 0] = some [[.signature], [.signature]] ∧ broken (96, 8) [1, 2, 3] = some [[.signature], [.signature]] ∧
    -- it begins at 98
    broken (98, 2) [1, 2, 3] = some [[.signature], [.signature]] ∧
    of [0, 4, 0] [1, 2] = some [[.signature], [.signature]] ∧ of [0, 0, 96] [1, 2] = some [[.signature], [.signature]] ∧
    of [5, 0, 0] [1, 2] = some [[.signature], [.signature]] ∧ of [0, 0, 0] [1, 2] = some [[], []] ∧
    -- in the second table, which has bytes in common with it, and before a table
    broken (92, 4) [1, 2] = some [[.signature], [.signature]] ∧ broken (94, 2) [1, 2] = some [[.signature], [.apart, .signature]] := by
  decide +kernel

/-- spec 064 FR1: fonts that break the rules for checksums, of a table and of the whole font. -/
theorem rules_for_checksums :
    changed [rows[0]!, rows[1]!, ("zzzz", 0x07070701, 76, 3)] = some [.checksums] ∧
    changed [rows[0]!, rows[1]!, ("zzzz", 0x07070700, 76, 300)] = some [.checksums] ∧
    broken rows 9 = some [.wholeChecksum] ∧ broken rows 9 (isInCollection := true) = some [] := by
  decide +kernel

/-- spec 064 FR1: what helps a binary search, for as many tables as fonts have (`otff#table-directory`). -/
theorem fields_for_a_search :
    [1, 2, 3, 13, 16, 17].map searchFields =
      [(16, 0, 0), (32, 1, 0), (32, 1, 16), (128, 3, 80), (256, 4, 0), (256, 4, 16)] := by
  decide +kernel

end Fonts.DirectoryTest
