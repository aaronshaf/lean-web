import Compression.Adler32
import Compression.Crc32

/-!
# Tests of the check values, and checksums that are wrong
-/

namespace Compression.ChecksumTest

/-- spec 062 FR18: the check values of "123456789", which the catalogues of checksums give, and those of nothing. -/
theorem checksums :
    let digits : ByteArray := ⟨#[0x31, 0x32, 0x33, 0x34, 0x35, 0x36, 0x37, 0x38, 0x39]⟩
    Crc32.of digits = 0xCBF43926 ∧ Adler32.of digits = 0x091E01DE ∧ Crc32.of .empty = 0 ∧ Adler32.of .empty = 1 ∧
    Crc32.update (Crc32.of (digits.extract 0 4)) (digits.extract 4 9) = Crc32.of digits ∧
    Adler32.update (Adler32.of (digits.extract 0 4)) (digits.extract 4 9) = Adler32.of digits := by
  decide +kernel

/-! ## Checksums that are wrong (spec 005 FR13) -/

/-- What spec 062 FR18 asks of a checksum that can be updated. -/
def GoesOn (update : UInt32 → ByteArray → UInt32) : Prop := ∀ before a b, update before (a ++ b) = update (update before a) b

/-- CRC-32 without the complement at the beginning, which sees no zeros there; and with one at the end of each piece only. -/
def withoutComplements (crc : UInt32) (data : ByteArray) : UInt32 := Crc32.remainder data data.size 0 crc ^^^ 0xFFFFFFFF

/-- CRC-32 with each byte's highest bit first, where the text has the lowest. -/
def highestFirst (data : ByteArray) : UInt32 :=
  let step (c : UInt32) : UInt32 := if c &&& 0x80000000 == 0 then c <<< 1 else (c <<< 1) ^^^ 0x04C11DB7
  (List.range data.size).foldl (init := 0xFFFFFFFF) fun c i =>
    (List.range 8).foldl (init := c ^^^ (data[i]!.toUInt32 <<< (24 : UInt32))) fun c _ => step c

/-- Adler-32 whose second sum begins again with each piece. -/
def forgetsTheSecondSum (adler : UInt32) (data : ByteArray) : UInt32 := Adler32.sums data data.size 0 (adler &&& 0xFFFF) 0

/-- spec 005 FR13, spec 062 FR18: checksums that do not go on from one piece to the next, and one that is another function,
which the check values refuse. -/
theorem wrong_checksums_are_refused :
    GoesOn Crc32.update ∧ GoesOn Adler32.update ∧ ¬ GoesOn withoutComplements ∧ ¬ GoesOn forgetsTheSecondSum ∧
    highestFirst "123456789".toUTF8 ^^^ 0xFFFFFFFF ≠ 0xCBF43926 := by
  refine ⟨Crc32.update_append, Adler32.update_append, fun h => ?_, fun h => ?_, by decide +kernel⟩
  · exact absurd (h 0 ⟨#[1]⟩ ⟨#[2]⟩) (by decide +kernel)
  · exact absurd (h 1 ⟨#[1]⟩ ⟨#[2]⟩) (by decide +kernel)

end Compression.ChecksumTest
