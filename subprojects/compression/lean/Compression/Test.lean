import Compression.Deflate.Laws
import Compression.Gzip

/-!
# Tests of what the formats share
-/

namespace Compression.Test

/-- The bytes of a stream with these fields, each a number and how many bits it has: "Data elements are packed into bytes in order
of increasing bit number within the byte", and "Data elements other than prefix codes are packed starting with the least
significant bit of the data element" (RFC 7932 §1.5.1). GIF's codes are packed in the same way (GIF89a, appendix F). -/
def stream (fields : List (Nat × Nat)) : ByteArray :=
  let (n, size) := fields.foldr (fun (n, size) (rest, all) => (n + rest * 2 ^ size, size + all)) (0, 0)
  ⟨((List.range ((size + 7) / 8)).map fun i => (n / 2 ^ (8 * i)).toUInt8).toArray⟩

/-- spec 062 FR6: bytes in hexadecimal digits, large or small, with white space between them; half a byte and other signs are
none. -/
theorem bytes_are_written_as_digits :
    hex "1f8B 08\n00" = ⟨#[0x1F, 0x8B, 8, 0]⟩ ∧ hex "" = .empty ∧ hex? "1f8" = none ∧ hex? "1g" = none ∧ hex? "0x1f" = none := by
  decide +kernel

/-- What is shown of a result. -/
def shown (d : Decoded Gzip.Error) : String := (repr d).pretty

/-- spec 062 FR6: a result is shown with its output: as a text when it is one, and as numbers when it has bytes that no line
shows. -/
def results_are_shown : Bool :=
  shown ⟨"Hello".toUTF8, 25, .done⟩ == "{ output := \"Hello\".toUTF8, used := 25, ended := Compression.End.done }" &&
  shown ⟨⟨#[10, 65]⟩, 2, .needsInput⟩ == "{ output := [10, 65], used := 2, ended := Compression.End.needsInput }" &&
  shown ⟨⟨#[0xFF]⟩, 1, .limit .ratio⟩ ==
    "{ output := [255], used := 1, ended := Compression.End.limit (Compression.Limit.ratio) }"

#guard results_are_shown

/-- spec 062 FR2: the limits of a gzip file are those of all of it. After a member of nothing in 20 bytes, one of 1,033 zero
bytes may have 10 for each byte of the file, and not for each of its own; and it may have what fits into the rest of the
output. -/
def limits_are_of_the_whole_file : Bool :=
  let nothing : ByteArray := ⟨#[0x1F, 0x8B, 8, 0, 0, 0, 0, 0, 0, 0xFF, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩
  -- One zero byte, and 258 from one before, four times. Its checksum is not needed: the limits come first.
  let zeros := nothing.extract 0 10 ++ stream [(1, 1), (1, 2), (12, 8), (0xA3, 8), (0, 5), (0xA3, 8), (0, 5), (0xA3, 8), (0, 5),
    (0xA3, 8), (0, 5)]
  let file := nothing ++ nothing ++ zeros
  let whole := Gzip.decodeFile file
  let ratio := Gzip.decodeFile file { ratio := some 10 }
  let output := Gzip.decodeFile file { output := some 1000 }
  whole.ended == .needsInput && whole.output.size == 1033 && whole.output.toList.all (· == 0) &&
  ratio.ended == .limit .ratio && ratio.output.size == 10 * ratio.used && ratio.used > 50 &&
  output.ended == .limit .output && output.output.size == 1000 &&
  (Gzip.decodeFile .empty).ended == .needsInput && (Gzip.decodeFile (nothing ++ nothing)).ended == .done

#guard limits_are_of_the_whole_file

/-- 20,000 zero bytes, in 36. -/
def zeros : ByteArray := ⟨#[0xED, 0xC1, 0x31, 0x01, 0x00, 0x00, 0x00, 0xC2, 0xA0, 0xF5, 0x4F, 0x6D, 0x0D, 0x0F, 0xA0, 0x00, 0x00,
  0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x78, 0x30]⟩

/-- spec 062 FR2: a stream that would give much more than its size stops at a limit by its name, with exactly the output that the
limit allows; and without a limit it gives all of it. -/
def decompression_bombs_stop_at_a_limit : Bool :=
  let all := Deflate.decode zeros
  let few := Deflate.decode zeros { output := some 1000 }
  let ratio := Deflate.decode zeros { ratio := some 100 }
  let exact := Deflate.decode zeros { output := some 20000 }
  all.ended == .done && all.output.size == 20000 && exact == all &&
  few.ended == .limit .output && few.output.size == 1000 && few.output == all.output.extract 0 1000 &&
  ratio.ended == .limit .ratio && ratio.output.size == 100 * ratio.used && ratio.used < 36

#guard decompression_bombs_stop_at_a_limit

end Compression.Test
