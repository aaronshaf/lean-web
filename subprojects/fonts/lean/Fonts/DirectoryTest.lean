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
  return font.brokenRules directory isInCollection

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
    changed [("aaaa", 6, 60, 8), rows[1]!, rows[2]!] = some [.apart] := by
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
