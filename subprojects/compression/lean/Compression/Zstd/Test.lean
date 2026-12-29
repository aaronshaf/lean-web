import Compression.Gen.Zstd.Examples
import Compression.Test
import Compression.Zstd.Laws

/-!
# Tests of Zstandard

Small frames that the kernel decodes, written byte for byte, and the examples of RFC 8878.
-/

namespace Compression.Zstd.Test

/-! ## The examples of the text -/

/-- spec 062 FR11: the tables that the default distributions give are those of appendix A. -/
theorem default_tables_are_those_of_the_standard :
    let shown (t : Table) := t.cells.toList.map fun c => (c.symbol, c.bits, c.base)
    shown predefined.literalsLengths = Gen.Zstd.literalsLengthTable ∧
    shown predefined.matchLengths = Gen.Zstd.matchLengthTable ∧
    shown predefined.offsets = Gen.Zstd.offsetTable := by
  decide +kernel

/-- spec 062 FR11: values from 0 to 157, of which "[t]he first 98 values (hence, from 0 to 97) use only 7 bits, and values from
98 to 157 use 8 bits" (RFC 8878 §4.1.1, table 20). -/
theorem small_values_take_a_bit_less :
    let read (n : Nat) := match readValue 157 ⟨#[n.toUInt8]⟩ 0 with | .ok value bits => (value, bits) | _ => (0, 0)
    [0, 97, 98, 127, 128, 225, 226, 255].map read =
      [(0, 7), (97, 7), (98, 8), (127, 8), (0, 7), (97, 7), (128, 8), (157, 8)] := by
  decide +kernel

/-- spec 062 FR11: the five states of a symbol with the probability 5, in a table with an accuracy log of 7 (RFC 8878 §4.1.1,
table 21). -/
theorem states_take_their_width_from_the_baseline :
    ((assign 7 (List.replicate 5 0) #[5] #[]).toList.map fun c => (c.bits, c.base)) =
      [(5, 32), (5, 64), (5, 96), (4, 0), (4, 16)] := by
  decide +kernel

/-- spec 062 FR11: the prefix codes of RFC 8878 §4.2.1, tables 24 and 25: the literal values 0 to 5 have the weights 4, 3, 2, 0,
1, and 1, which is left out, and the codes 1, 01, 001, 0000 and 0001. -/
theorem weights_give_the_codes_of_the_standard :
    let shown (code : Huffman) := (code.depth, code.cells.toList.map fun (s, bits) => (s.toNat, bits))
    (Huffman.of 11 #[4, 3, 2, 0, 1]).toOption.map shown =
      some (4, [(4, 4), (5, 4), (2, 3), (2, 3)] ++ List.replicate 4 (1, 2) ++ List.replicate 8 (0, 1)) := by
  decide +kernel

/-- spec 062 FR11: the literals 0, 1, 4 and 5 in the bits 0000_0001 00001_1_01 (RFC 8878 §4.2.2, table 26, whose codes for 4 and
5 erratum 8195 swaps). Another marker, one symbol less, or one more, does not take all of the bits. -/
theorem symbols_take_all_of_their_stream :
    let read (count : Nat) (stream : List UInt8) := do
      let code ← Huffman.of 11 #[4, 3, 2, 0, 1]
      readStream code ⟨stream.toArray⟩ count .empty
    (read 4 [0x01, 0x0D]).toOption = some ⟨#[0, 1, 4, 5]⟩ ∧ (read 4 [0x01, 0x1D]).toOption = none ∧
    (read 3 [0x01, 0x0D]).toOption = none ∧ (read 5 [0x01, 0x0D]).toOption = none ∧ (read 0 [0x01]).toOption = some .empty ∧
    (read 0 []).toOption = none := by
  decide +kernel

/-- spec 062 FR11: the offsets that repeat, after each sequence of RFC 8878 §3.1.1.5, table 18, with its errata 6442, which
corrects an offset value, and 8085, which corrects an offset. -/
theorem offsets_repeat_as_in_the_standard :
    let sequences := [(1114, 11), (1, 22), (2225, 22), (1114, 111), (3336, 33), (2, 22), (3, 33), (3, 0), (1, 0), (2, 0)]
    let next := fun ((r, seen) : Recent × List Recent) (value, length) =>
      let r := (r.resolve value length).2
      (r, seen ++ [r])
    (sequences.foldl next (.start, [])).2 = [⟨1111, 1, 4⟩, ⟨1111, 1, 4⟩, ⟨2222, 1111, 1⟩, ⟨1111, 2222, 1111⟩, ⟨3333, 1111, 2222⟩,
      ⟨1111, 3333, 2222⟩, ⟨2222, 1111, 3333⟩, ⟨2221, 2222, 1111⟩, ⟨2222, 2221, 1111⟩, ⟨1111, 2222, 2221⟩] := by
  decide +kernel

/-! ## Frames -/

/-- A frame with a window of 1 KiB, without the size of its content, a dictionary or a checksum. -/
def frame (blocks : List UInt8) : ByteArray := ⟨([0x28, 0xB5, 0x2F, 0xFD, 0x00, 0x00] ++ blocks).toArray⟩

/-- A block of a type, whose size is said to be `size`. -/
def block (type size : Nat) (content : List UInt8) (isLast : Bool := true) : List UInt8 :=
  let header := isLast.toNat + 2 * type + 8 * size
  header.toUInt8 :: (header / 256).toUInt8 :: (header / 65536).toUInt8 :: content

/-- A last block that is compressed. -/
def compressed (content : List UInt8) : List UInt8 := block 2 content.length content

/-- What a frame decodes to: how it ends, and the output. -/
def ending (data : ByteArray) (rules : Rules := .standard) (dictionary : Dictionary := .none) : End Error × String :=
  let d := decode data {} rules dictionary
  (d.ended, String.ofList (d.output.toList.map fun b => Char.ofNat b.toNat))

/-- One sequence after a literal "a": a copy of three bytes from an offset of 1, with RLE_Mode for all three codes. -/
def copy (offset : UInt8) : List UInt8 := [0x08, 0x61, 0x01, 0x54, 1, 2, 0, 0x04 + (offset + 3) % 4]

/-- spec 062 FR1, FR11: blocks of the three types, one after the other, and a copy that overlaps itself. -/
theorem blocks_of_every_type :
    ending (frame (block 0 2 [0x68, 0x69] false ++ block 1 3 [0x21] false ++ compressed (copy 1))) = (.done, "hi!!!aaaa") ∧
    ending (frame (block 0 0 [])) = (.done, "") ∧ ending (frame (compressed [0x00, 0x00])) = (.done, "") := by
  decide +kernel

/-- spec 062 FR11: the fields of a header: a checksum, which is the lower half of XXH64, and a content size of one, two, four
and eight bytes, where two have an offset of 256. -/
theorem headers_have_optional_fields :
    let header (fields : List UInt8) : ByteArray := ⟨([0x28, 0xB5, 0x2F, 0xFD] ++ fields).toArray⟩
    ending (header ([0x04, 0x00] ++ compressed (copy 1) ++ [0x32, 0xBF, 0x84, 0xBF])) = (.done, "aaaa") ∧
    ending (header ([0x04, 0x00] ++ compressed (copy 1) ++ [0x33, 0xBF, 0x84, 0xBF])) = (.error .checksum, "aaaa") ∧
    ending (header ([0x20, 0x02] ++ block 0 2 [0x68, 0x69])) = (.done, "hi") ∧
    ending (header ([0x60, 0x00, 0x00] ++ block 1 256 [0x21])) = (.done, "".pushn '!' 256) ∧
    ending (header ([0xA0, 0x02, 0x00, 0x00, 0x00] ++ block 0 2 [0x68, 0x69])) = (.done, "hi") ∧
    ending (header ([0xC0, 0x00, 0x02, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00] ++ block 0 2 [0x68, 0x69])) = (.done, "hi") ∧
    ending (header ([0x03, 0x00, 0x00, 0x00, 0x00, 0x00] ++ block 0 2 [0x68, 0x69])) = (.done, "hi") := by
  decide +kernel

/-- spec 062 FR11: literals of a Huffman code, by weights that are written directly, in one stream and in four. The code is that
of the standard's example: 1, 01, 001, 0000 and 0001 for the values 0, 1, 2, 4 and 5. -/
theorem literals_in_one_stream_and_in_four :
    -- Six literals, 0 1 2 4 5 0, are the bits 1 01 001 0000 0001 1 after the marker: 1101 0010 and 0000 0011.
    let tree : List UInt8 := [0x84, 0x43, 0x20, 0x10]
    let literals (format size : Nat) (streams : List UInt8) : List UInt8 :=
      let header := 2 + 4 * format + 16 * size + 16384 * (4 + streams.length)
      [header.toUInt8, (header / 256).toUInt8, (header / 65536).toUInt8] ++ tree ++ streams ++ [0x00]
    (decode (frame (compressed (literals 0 6 [0x03, 0xD2])))).output = ⟨#[0, 1, 2, 4, 5, 0]⟩ ∧
    -- Eight literals are two in each stream: 0 1, 2 4, 5 0 and 0 0.
    (decode (frame (compressed (literals 1 8 [1, 0, 1, 0, 1, 0, 0x0D, 0x90, 0x23, 0x07])))).output =
      ⟨#[0, 1, 2, 4, 5, 0, 0, 0]⟩ := by
  decide +kernel

/-- spec 062 FR7, FR11: literals whose header, or the byte that they repeat, goes beyond their block are `literalsEnd`, whatever
size the bytes that are there would give: for every first byte of a Raw_Literals_Block and an RLE_Literals_Block (RFC 8878
§3.1.1.3.1.1), and every block of two bytes and more that is too short for it, where Block_Maximum_Size is 10. -/
theorem headers_of_literals_are_in_their_block :
    ∀ format < 64, ∀ kind < 2,
      let first := 4 * format + kind
      let header := match format % 4 with | 1 => 2 | 3 => 3 | _ => 1
      ∀ size < header + kind, 2 ≤ size →
        let block : ByteArray := ⟨(first.toUInt8 :: List.replicate (size - 1) 0xFF).toArray⟩
        (match literalsSection .standard 10 none none block with | .error e => some e | .ok _ => none) = some .literalsEnd := by
  decide +kernel

/-- spec 062 FR1: "Each frame is independent", and skippable ones "simply need to be skipped" (RFC 8878 §3.1). -/
theorem files_have_frames :
    let hi := frame (block 0 2 [0x68, 0x69])
    let skipped : ByteArray := ⟨#[0x5F, 0x2A, 0x4D, 0x18, 0x03, 0x00, 0x00, 0x00, 0x01, 0x02, 0x03]⟩
    let empty : ByteArray := ⟨#[0x50, 0x2A, 0x4D, 0x18, 0x00, 0x00, 0x00, 0x00]⟩
    let file := hi ++ skipped ++ empty ++ frame (compressed (copy 1))
    decode file = ⟨"hi".toUTF8, 11, .done⟩ ∧ decode skipped = ⟨.empty, 11, .done⟩ ∧ decode empty = ⟨.empty, 8, .done⟩ ∧
    decodeFrames file = ⟨"hiaaaa".toUTF8, file.size, .done⟩ ∧
    decodeFrames (file.push 0x28) = ⟨"hiaaaa".toUTF8, file.size, .needsInput⟩ ∧
    decodeFrames (file.push 0x00) = ⟨"hiaaaa".toUTF8, file.size, .error .magic⟩ ∧
    decodeFrames .empty = ⟨.empty, 0, .needsInput⟩ := by
  decide +kernel

/-- spec 062 FR11: the skippable frames of a file, with their magic numbers and data, before, between and after others; and those before
a frame that is not whole (RFC 8878 §3.1.2). -/
theorem skippable_frames_are_found :
    let one : ByteArray := ⟨#[0x5F, 0x2A, 0x4D, 0x18, 0x03, 0x00, 0x00, 0x00, 0x01, 0x02, 0x03]⟩
    let two : ByteArray := ⟨#[0x50, 0x2A, 0x4D, 0x18, 0x00, 0x00, 0x00, 0x00]⟩
    let hi := frame (block 0 2 [0x68, 0x69])
    skippables (one ++ hi ++ two ++ hi ++ one) = [⟨15, ⟨#[1, 2, 3]⟩⟩, ⟨0, .empty⟩, ⟨15, ⟨#[1, 2, 3]⟩⟩] ∧
    skippables (one ++ hi.extract 0 9 ++ two) = [⟨15, ⟨#[1, 2, 3]⟩⟩] ∧ skippables (two ++ one.extract 0 10) = [⟨0, .empty⟩] ∧
    skippables hi = [] ∧ skippables .empty = [] := by
  decide +kernel

/-- spec 062 FR9: the identifiers that are reserved are those up to 32,767 and those from 2³¹ on (RFC 8878 §3.1.1.1.3, §5). -/
theorem reserved_identifiers :
    [1, 32767, 32768, 2 ^ 31 - 1, 2 ^ 31, 2 ^ 32 - 1].map isReservedId = [true, true, false, false, true, true] := by
  decide +kernel

/-! ## Dictionaries (RFC 8878 §5) -/

/-- A dictionary of 44 bytes: its identifier is 1, its Huffman code has two symbols of one bit, its offsets are 4, 4 and 4, and
its content is 16 letters. It is the one of facebook/zstd's `doc/decompressor_permissive.md`, but for its three tables, which
have two symbols here, with 31 points of 32 and with 1. There they have one, by the bytes `F0 03`. -/
def formatted : ByteArray := ⟨#[0x37, 0xA4, 0x30, 0xEC, 0x01, 0x00, 0x00, 0x00, 0x80, 0x10, 0xE0, 0x0F, 0xE0, 0x0F, 0xE0, 0x0F,
  0x04, 0x00, 0x00, 0x00, 0x04, 0x00, 0x00, 0x00, 0x04, 0x00, 0x00, 0x00] ++ Array.replicate 16 0x41⟩

/-- spec 062 FR9: a dictionary's content is before the frame's, its offsets are the first ones to repeat, and its tables can be
used again. The frame that copies from its header is an error, which the reference decoder gives since its version 1.6. -/
theorem dictionaries_of_zstandard :
    let known := (Dictionary.of formatted).toOption.getD .none
    let raw := (Dictionary.raw formatted).toOption.getD .none
    let asks (id : UInt8) (blocks : List UInt8) : ByteArray := ⟨([0x28, 0xB5, 0x2F, 0xFD, 0x01, 0x00, id] ++ blocks).toArray⟩
    (known.id, known.content.size, known.entropy.recent) = (1, 16, ⟨4, 4, 4⟩) ∧
    -- "a", and three bytes from the first offset, which is 4.
    ending (asks 1 (compressed [0x08, 0x61, 0x01, 0x54, 1, 0, 0, 0x01])) .standard known = (.done, "aAAA") ∧
    ending (asks 2 (block 0 0 [])) .standard known = (.error .dictionary, "") ∧
    ending (asks 1 (block 0 0 [])) = (.error .dictionary, "") ∧ ending (asks 0 (block 0 0 [])) = (.done, "") ∧
    ending ⟨#[0x28, 0xB5, 0x2F, 0xFD, 0x03, 0x00, 0x01, 0x00, 0x00, 0x00, 0x3D, 0x00, 0x00, 0x00, 0x01, 0x54, 0x00, 0x05,
      0x01, 0x2F]⟩ .standard known = (.error .offset, "") ∧
    -- The same bytes as raw content have the header too, and no identifier.
    ending (frame (compressed [0x08, 0x61, 0x01, 0x54, 1, 5, 0, 0x30])) .standard raw = (.done, "a7¤0") ∧
    (Dictionary.of (formatted.extract 0 27)).toOption.isNone ∧ (Dictionary.of (formatted.extract 1 40)).toOption.isSome := by
  decide +kernel

/-! ## Limits and errors -/

/-- spec 062 FR2, FR11: the window that a frame asks for (§3.1.1.1.2): "The minimum Window_Size is 1 KB. The maximum Window_Size
is (1<<41) + 7*(1<<38) bytes, which is 3.75 TB", and between them "windowLog = 10 + Exponent", with eighths by the Mantissa; and
"When Single_Segment_Flag is set […] Window_Size is Frame_Content_Size". A skippable frame has none. -/
theorem windows_of_frames :
    let asked (bytes : List UInt8) := (format .standard .none).asked ⟨([0x28, 0xB5, 0x2F, 0xFD] ++ bytes).toArray⟩
    [0x00, 0x01, 0x07, 0x08, 0x51, 0xFF].map (fun descriptor => asked [0x00, descriptor]) =
      [1024, 1024 + 128, 1024 + 7 * 128, 2048, 2 ^ 20 + 2 ^ 17, 2 ^ 41 + 7 * 2 ^ 38] ∧
    asked [0x20, 0x05] = 5 ∧ asked [0x60, 0x05, 0x01] = 0x105 + 256 ∧ asked [0x80, 0x00, 0x05, 0x00, 0x00, 0x00] = 1024 ∧
    (format .standard .none).asked ⟨#[0x50, 0x2A, 0x4D, 0x18, 0x01, 0x00, 0x00, 0x00, 0x00]⟩ = 0 := by
  decide +kernel

/-- spec 062 FR1, FR2: the content coding `zstd` (RFC 9659 §3, §4): a window of 8 MB is taken, and the next larger one is not; what the
two RFCs say of the least and the largest window is the same (RFC 9659 §1, RFC 8878 §3.1.1.1.2). -/
theorem windows_of_the_content_coding :
    let ends (descriptor : UInt8) :=
      (decode ⟨([0x28, 0xB5, 0x2F, 0xFD, 0x00, descriptor] ++ block 0 2 [0x68, 0x69]).toArray⟩ codingLimits).ended
    windowSize 0x68 = Gen.Zstd.mostCodingWindow ∧ ends 0x68 = .done ∧ ends 0x69 = .limit .window ∧
    windowSize 0x00 = Gen.Zstd.leastWindow ∧ windowSize 0xFF = Gen.Zstd.mostWindow ∧ Gen.Zstd.coding = "zstd" := by
  decide +kernel

/-- spec 062 FR2: a frame that asks for 1,025 bytes of window when 1,024 are allowed; and a block of 131,072 bytes that comes
from one, whose output ends where the limit is. -/
theorem windows_and_blocks_stop_at_a_limit :
    let large : ByteArray := ⟨([0x28, 0xB5, 0x2F, 0xFD, 0x00, 0x01] ++ block 1 1152 [0x21]).toArray⟩
    decode large { window := some 1151 } = ⟨.empty, 6, .limit .window⟩ ∧
    decode large { window := some 1152, output := some 5 } = ⟨"!!!!!".toUTF8, 10, .limit .output⟩ ∧
    (decode large).output.size = 1152 := by
  decide +kernel

/-- spec 062 FR7: a frame for each thing that makes one malformed. -/
theorem every_error_of_zstandard_has_a_frame :
    let error (data : ByteArray) := match (decode data).ended with | .error e => some e | _ => none
    let block' (content : List UInt8) := error (frame (compressed content))
    let filled := block 1 1024 [0x78] false ++ block 1 1024 [0x79] false
    error ⟨#[0x28, 0xB5, 0x2F, 0xFC]⟩ = some .magic ∧ error ⟨#[0x5A, 0x2B]⟩ = some .magic ∧
    error ⟨#[0x28, 0xB5, 0x2F, 0xFD, 0x08, 0x00]⟩ = some .reserved ∧
    error ⟨#[0x28, 0xB5, 0x2F, 0xFD, 0x01, 0x00, 0x07]⟩ = some .dictionary ∧
    (match Dictionary.of (formatted.set! 24 0x11) with | .error e => some e | .ok _ => none) = some .dictionaryFormat ∧
    error (frame (block 3 0 [])) = some .blockType ∧
    error (frame (block 0 1025 [])) = some .blockSize ∧ error (frame (block 1 1025 [0x21])) = some .blockSize ∧
    block' [0x00] = some .literalsEnd ∧ block' [0x20, 0x00] = some .literalsEnd ∧
    block' [0x15, 0x40, 0x21, 0x00] = some .literalsSize ∧
    block' [0x56, 0x80, 0x02, 0x84, 0x43] = some .fewLiterals ∧
    block' [0x13, 0x40, 0x00, 0x01, 0x00] = some .noTree ∧
    block' [0x12, 0x80, 0x00, 0x80, 0x00, 0x00] = some .weights ∧
    block' [0x12, 0xC0, 0x00, 0x80, 0xC0, 0x01, 0x00] = some .treeDepth ∧
    block' [0x86, 0x80, 0x03, 0x84, 0x43, 0x20, 0x10, 9, 0, 0, 0, 0, 0, 1, 1, 1, 1, 0x00] = some .jumpTable ∧
    block' [0x62, 0x80, 0x01, 0x84, 0x43, 0x20, 0x10, 0xD2, 0x00, 0x00] = some .literalsStream ∧
    block' [0x52, 0x80, 0x01, 0x84, 0x43, 0x20, 0x10, 0x03, 0xD2, 0x00] = some .literalsStream ∧
    block' [0x00, 0x80] = some .sequencesEnd ∧ block' [0x00, 0x00, 0x00] = some .extraData ∧
    block' [0x00, 0x01, 0x01] = some .reservedModes ∧
    block' [0x00, 0x01, 0x40] = some .tableEnd ∧ block' [0x00, 0x01, 0x40, 36] = some .symbol ∧
    block' [0x00, 0x01, 0xC0] = some .noTable ∧
    block' [0x00, 0x01, 0x80, 0x05] = some .accuracy ∧
    block' [0x00, 0x01, 0x80, 0x10, 0xFE, 0xFF, 0xFF, 0xFF] = some .distribution ∧
    block' [0x00, 0x01, 0x00, 0x00] = some .sequencesStream ∧ block' [0x00, 0x01, 0x54, 0, 2, 0, 0x01] = some .sequencesStream ∧
    block' [0x00, 0x01, 0x54, 1, 2, 0, 0x04] = some .literalsUsed ∧
    block' (copy 2) = some .offset ∧ block' [0x00, 0x01, 0x54, 0, 1, 0, 0x03] = some .offset ∧
    error (frame (filled ++ compressed [0x08, 0x61, 0x01, 0x54, 1, 10, 0, 0x04, 0x04])) = some .windowOffset ∧
    error (frame (filled ++ compressed [0x08, 0x61, 0x01, 0x54, 1, 10, 0, 0x03, 0x04])) = none ∧
    error ⟨([0x28, 0xB5, 0x2F, 0xFD, 0x20, 0x03] ++ block 0 2 [0x68, 0x69]).toArray⟩ = some .contentSize ∧
    error ⟨([0x28, 0xB5, 0x2F, 0xFD, 0x04, 0x00] ++ block 0 0 [0x00, 0x00, 0x00, 0x00]).toArray⟩ = some .checksum := by
  decide +kernel

/-! ## Where the reference decoder parts from the text

`compression/vectors` holds `Rules.reference` to the reference decoder in frames like these. That `Rules.standard` is the text is
shown here alone. The kernel would take long for them. -/

/-- How a frame ends by the text and by the reference decoder. -/
def endings (data : ByteArray) (dictionary : Dictionary := .none) : End Error × End Error :=
  ((decode data {} .standard dictionary).ended, (decode data {} .reference dictionary).ended)

/-- A literal by a code that is written before it: the one whose code has only ones, and a bit that ends the stream. -/
def literal (description : List UInt8) : ByteArray :=
  let size := description.length + 1
  frame (compressed ([0x12, (64 * size).toUInt8, (size / 4).toUInt8] ++ description ++ [0x03, 0x00]))

/-- spec 062 FR13: a tree of 11 bits, by the weights 11, 10 and so on to 1 and another 1; and one of 12 bits, which the text does
not allow (§4.2.1). -/
def trees_of_twelve_bits_by_rules : Bool :=
  endings (literal [0x8A, 0xBA, 0x98, 0x76, 0x54, 0x32, 0x10]) = (.done, .done) &&
  endings (literal [0x8B, 0xCB, 0xA9, 0x87, 0x65, 0x43, 0x21]) = (.error .treeDepth, .done)

#guard trees_of_twelve_bits_by_rules

/-- spec 062 FR13: weights whose distribution has 12 symbols, for the weights from 0 to 11, and one with 13, "not equal to the
expected" (§4.1.1). The weights themselves are only 1 in both. -/
def symbols_of_weights_by_rules : Bool :=
  endings (literal [0x06, 0x10, 0xF0, 0x7B, 0x07, 0x00, 0x04]) = (.done, .done) &&
  endings (literal [0x06, 0x10, 0xF0, 0xFB, 0x19, 0x00, 0x04]) = (.error .distribution, .done)

#guard symbols_of_weights_by_rules

/-- spec 062 FR9, FR13: a dictionary is in reach "[a]s long as the amount of data decoded from this frame is less than or equal to
Window_Size" (§5): here 1,024 bytes. A block of some bytes, some literals, and a copy from two bytes before the frame: by the
text it counts what is decoded before the copy, and by the reference decoder before the block. -/
def dictionaries_are_in_reach_for_a_window : Bool :=
  let ends (bytes literals : Nat) :=
    -- The distance and 3, without its highest bit, are the 10 bits after the one that ends the stream.
    let offset := bytes + literals + 2 + 3
    let copy := [(8 * literals).toUInt8] ++ List.replicate literals 0x65 ++ [0x01, 0x54, literals.toUInt8, 0x0A, 0x00, offset.toUInt8, 0x04]
    endings (frame (block 1 bytes [0x78] false ++ compressed copy))
      ((Dictionary.raw "ABCDEFGHIJKLMNOP".toUTF8).toOption.getD .none)
  ends 1020 3 = (.done, .done) && ends 1020 4 = (.done, .done) && ends 1020 5 = (.error .windowOffset, .done) &&
  ends 1023 1 = (.done, .done) && ends 1023 2 = (.error .windowOffset, .done) &&
  ends 1024 1 = (.error .windowOffset, .error .offset)

#guard dictionaries_are_in_reach_for_a_window

/-- spec 062 FR13: "there must be two or more symbols with nonzero probability" (§4.1.1). A literal and three bytes from one
before, where the table of literals lengths, that of offsets or that of match lengths has two symbols, or one. Weights by a table
of one symbol have no end, because no state of it reads a bit, so the reference decoder refuses them too, for another reason. -/
def distributions_of_one_symbol_by_rules : Bool :=
  let ends (tables : List UInt8) := endings (frame (compressed ([0x08, 0x61, 0x01] ++ tables ++ [0x80])))
  let two := [[0x94, 0x10, 0xF0, 0x07, 0x02, 0x00], [0x64, 0x01, 0x10, 0xF2, 0x07, 0x00], [0x58, 0x01, 0x02, 0xE0, 0x0F]]
  let one := [[0x94, 0x10, 0xF8, 0x01, 0x02, 0x00], [0x64, 0x01, 0x10, 0xFA, 0x01, 0x00], [0x58, 0x01, 0x02, 0xF0, 0x03]]
  two.all (ends · = (.done, .done)) && one.all (ends · = (.error .distribution, .done)) &&
  endings (literal [0x05, 0x10, 0xF8, 0x01, 0x00, 0x04]) = (.error .distribution, .error .weights)

#guard distributions_of_one_symbol_by_rules

/-- spec 062 FR13: "Offset codes are values ranging from 0 to N. A decoder is free to limit its maximum supported value for N"
(§3.1.1.3.2.1.1): a sequence whose offset has the code 31, and one with 32. Both go back further than there is anything. -/
def offset_codes_by_rules : Bool :=
  let ends (code : UInt8) (bits : List UInt8) := endings (frame (compressed ([0x00, 0x01, 0x54, 0, code, 0] ++ bits)))
  ends 31 [0, 0, 0, 0x80] = (.error .offset, .error .offset) && ends 32 [0, 0, 0, 0, 1] = (.error .offset, .error .symbol)

#guard offset_codes_by_rules

/-- spec 062 FR9, FR13: which bytes are a dictionary. Raw ones "must be at least 8 bytes", "Dictionary_ID can be any value, except
0", and a table of a dictionary has two symbols too (§5): the last one here is as in facebook/zstd's document. -/
def dictionaries_by_rules : Bool :=
  let isOne (bytes : ByteArray) := ((Dictionary.of bytes .standard).toOption.isSome, (Dictionary.of bytes .reference).toOption.isSome)
  isOne formatted = (true, true) && isOne (formatted.set! 4 0) = (false, true) &&
  isOne (formatted.extract 28 36) = (true, true) && isOne (formatted.extract 28 35) = (false, true) && isOne .empty = (false, true) &&
  isOne (((formatted.set! 10 0xF0).set! 11 0x03)) = (false, true) && isOne (formatted.set! 24 0x11) = (false, false)

#guard dictionaries_by_rules

end Compression.Zstd.Test
