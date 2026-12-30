import Compression.Crc32
import Images.Gen.Png.Chunk
import Images.Gen.Png.Crc

/-!
# The check value of a chunk (PNG 3 §5.5, annex D)

"CRC fields are calculated using standardized CRC methods with pre and post conditioning, as defined by [ISO-3309] and [ITU-T-V.42]. The CRC polynomial
employed— which is identical to that used in the GZIP file format specification [RFC1952]— is" that of `crcPolynomial` (§5.5). So `Compression.Crc32`
computes it, and `crc_eq_text` says that the code of annex D gives the same: "The following sample code — which is informative — represents a practical
implementation of the CRC (Cyclic Redundancy Check) employed in PNG chunks." (§D)
-/

namespace Images.Png

open Compression Images.Gen.Png

/-- The check value of a chunk: "A four-byte CRC calculated on the preceding bytes in the chunk, including the chunk type field and chunk data fields, but
not including the length field." (§5.3) "In PNG, the 32-bit CRC is initialized to all 1's, and then the data from each byte is processed from the least
significant bit (1) to the most significant bit (128). After all the data bytes are processed, the CRC is inverted (its ones complement is taken). This
value is transmitted (stored in the datastream) MSB first." (§5.5) -/
def crcOf (chunkType chunkData : ByteArray) : Nat := (Crc32.update (Crc32.of chunkType) chunkData).toNat

/-- A chunk of a type with some data, and its check value: "The chunk data field may be empty." (§5.3) "The CRC is always present, even for chunks containing no data." (§5.3) -/
def chunkOf (chunkType chunkData : ByteArray) : Chunk := { chunkType, chunkData, crc := crcOf chunkType chunkData }

/-- spec 066 FR1: the check value is that of the type and the data as one byte string. -/
theorem crcOf_eq (chunkType chunkData : ByteArray) : crcOf chunkType chunkData = (Crc32.of (chunkType ++ chunkData)).toNat := by
  rw [crcOf, Crc32.of_eq, Crc32.of_eq, Crc32.update_append]

/-- The number that the code divides by is the polynomial: "For the purpose of separating into bytes and ordering, the least significant bit of the 32-bit
CRC is defined to be the coefficient of the x^{31} term." (§5.5) -/
theorem polynomial_is_that_of_the_code :
    ((crcPolynomial.filter (· < 32)).map fun n => 2 ^ (31 - n)).sum = 0xEDB88320 ∧ crcPolynomial.head? = some 32 := by decide

private theorem update_eq_text (c : UInt32) (data : ByteArray) :
    (Gen.Png.update_crc c data data.size Crc32.table 1).1 = count (Crc32.round data) data.size 0 c := by
  unfold Gen.Png.update_crc
  exact forIn_range 0 data.size c (Crc32.round data)

/-- spec 066 FR18: the code of annex D gives the check value of RFC 1952, for every byte string. -/
theorem crc_eq_text (data : ByteArray) :
    (Gen.Png.crc data data.size crc_table_at_first crc_table_computed_at_first).1 = Crc32.of data := by
  have table : (Gen.Png.make_crc_table crc_table_at_first crc_table_computed_at_first).1 = Crc32.table := Crc32.table_eq_text
  have first : (Gen.Png.update_crc 0xFFFFFFFF data data.size crc_table_at_first 0).1 =
      (Gen.Png.update_crc 0xFFFFFFFF data data.size (Gen.Png.make_crc_table crc_table_at_first 0).1 1).1 := rfl
  show (Gen.Png.update_crc 0xFFFFFFFF data data.size crc_table_at_first 0).1 ^^^ 0xFFFFFFFF = _
  rw [first, show (Gen.Png.make_crc_table crc_table_at_first 0).1 = Crc32.table from table, update_eq_text, Crc32.of_eq, Crc32.update_eq]
  rfl

end Images.Png
