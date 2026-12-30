import Compression.Gen.Zlib.Format
import Images.Gen.Png.Examples
import Images.Gen.Png.Formulas
import Images.Gen.Png.Order
import Images.Gen.Png.Values
import Images.Gen.Png.Zlib
import Images.Png.Chunks
import Images.Png.Filters

/-!
# The examples that PNG 3 prints for its tables, and tables that say the same twice

The examples are generated from the text (`Images.Gen.Png.Examples`), and the layouts give the same.
-/

namespace Images.PngTablesTest

open Raster Images.Gen.Png
open Images.Png (unheeded)

/-! ## Stored values (§11.3.2.6 to §11.3.2.8) -/

/-- Whether an actual value divided by the divisor is the stored one, and whether that has these bytes and no others. -/
def isStored (divisor : Rat) (layout : Layout .own (List Nat)) (rows : List (List Rat × List Nat × ByteArray)) : Bool :=
  rows.all fun (actual, stored, bytes) =>
    stored.map (fun value : Nat => (value : Rat) * divisor) = actual && layout.write stored = bytes && layout.of bytes = some stored

/-- The two coordinates of a chromaticity as a list. -/
def coordinates : Layout .own (List Nat) :=
  .case mDCV.Chromaticity.layout (fun x => [x.x, x.y]) (fun | [x, y] => some ⟨x, y⟩ | _ => none)
    (to_back := by intro b a h; match b with | [x, y] => cases h; rfl)

/-- A luminance as a list. -/
def luminance : Layout .own (List Nat) :=
  .case (.number 4) (fun x => [x]) (fun | [x] => some x | _ => none) (to_back := by intro b a h; match b with | [x] => cases h; rfl)

/-- spec 066 FR1, FR18: examples 5 to 12: each value divided by the divisor of table 19 is stored, "in the order x and then y" (§11.3.2.7). Two rows
print something else: `two_rows_are_printed_otherwise`. -/
theorem mastering_displays_are_stored_as_printed :
    isStored mDCV.masteringDisplayColorPrimaryChromaticitiesDivisor coordinates
      (mDCV.masteringDisplayColorPrimaryChromaticitiesExample5 ++ mDCV.masteringDisplayColorPrimaryChromaticitiesExample9.eraseIdx 1) ∧
    isStored mDCV.masteringDisplayWhitePointChromaticityDivisor coordinates mDCV.masteringDisplayWhitePointChromaticityExample10 ∧
    isStored mDCV.masteringDisplayMaximumLuminanceDivisor luminance
      (mDCV.masteringDisplayMaximumLuminanceExample7 ++ mDCV.masteringDisplayMaximumLuminanceExample11) ∧
    isStored mDCV.masteringDisplayMinimumLuminanceDivisor luminance
      (mDCV.masteringDisplayMinimumLuminanceExample8 ++ mDCV.masteringDisplayMinimumLuminanceExample12) := by
  decide +kernel

/-- spec 066 FR18: what two rows print, and what is calculated by the rule, which counts: the white point of example 6 has the bytes of another number
(`docs/spec-issues/png-white-point-example.md`), and in example 9 the green of Display P3 has another number and its bytes
(`docs/spec-issues/png-display-p3-example.md`). An edition that prints them otherwise is noticed here. -/
theorem two_rows_are_printed_otherwise :
    let rule (actual : List Rat) : List Nat := actual.map fun value => (value / mDCV.masteringDisplayColorPrimaryChromaticitiesDivisor).num.toNat
    mDCV.masteringDisplayWhitePointChromaticityExample6 = [([3127 / 10000, 329 / 1000], [15635, 16450], ⟨#[0x3C, 0x05, 0x40, 0x42]⟩)] ∧
    rule [3127 / 10000, 329 / 1000] = [15635, 16450] ∧ coordinates.write [15635, 16450] = ⟨#[0x3D, 0x13, 0x40, 0x42]⟩ ∧
    mDCV.masteringDisplayColorPrimaryChromaticitiesExample9[1]? = some ([53 / 200, 69 / 100], [13520, 34500], ⟨#[0x34, 0xD0, 0x86, 0xC4]⟩) ∧
    rule [53 / 200, 69 / 100] = [13250, 34500] ∧ coordinates.write [13250, 34500] = ⟨#[0x33, 0xC2, 0x86, 0xC4]⟩ := by
  decide +kernel

/-- spec 066 FR1, FR18: the chunk as a whole, with the values of examples 5, 10, 7 and 8: 24 bytes, one field after the other. -/
theorem a_mastering_display_is_its_examples :
    let bytes := [mDCV.masteringDisplayColorPrimaryChromaticitiesExample5, mDCV.masteringDisplayWhitePointChromaticityExample10,
      mDCV.masteringDisplayMaximumLuminanceExample7, mDCV.masteringDisplayMinimumLuminanceExample8].flatten.map (·.2.2)
    (ChunkData.layout .mDCV 2).of (bytes.foldl (· ++ ·) .empty) =
      some (.mDCV ⟨#[⟨35400, 14600⟩, ⟨8500, 39850⟩, ⟨6550, 2300⟩], ⟨15635, 16450⟩, 40000000, 5⟩) := by
  decide +kernel

/-- spec 066 FR1, FR18: examples 13 and 14 (§11.3.2.8). -/
theorem light_levels_are_stored_as_printed :
    isStored cLLI.maximumContentLightLevelDivisor luminance cLLI.maximumContentLightLevelExample13 ∧
    isStored cLLI.maximumFrameAverageLightLevelDivisor luminance cLLI.maximumFrameAverageLightLevelExample14 := by
  decide +kernel

/-- spec 066 FR1, FR18: examples 1 to 4 (§11.3.2.6): BT.2020's primaries with PQ and with HLG, BT.709, and Display P3, by the numbers that H.273
gives them. Only the third one is no full-range image. -/
theorem code_points_are_read :
    cICP.examples.map cICP.layout.of = [some ⟨9, 16, 0, 1⟩, some ⟨9, 18, 0, 1⟩, some ⟨1, 1, 0, 0⟩, some ⟨12, 13, 0, 1⟩] := by
  decide +kernel

/-! ## Chunks and their order (§4.9.2, §5.4, §5.6) -/

/-- spec 066 FR1, FR18: the property bits of the type `cHNk` are the ones that the text draws: "this name represents an ancillary, public,
safe-to-copy chunk" (§5.4). And those of the types that it defines: four are critical, and only the three of animations are private: "For Web
compatibility, due to the long time between the development and deployment of this chunk" (§11.3.6.1). -/
theorem property_bits_are_as_drawn :
    [ancillaryBit, privateBit, reservedBit, safeToCopyBit].map (· exampleOfProperties.1) = exampleOfProperties.2 ∧
    (ChunkType.all.filter fun type => !ancillaryBit type.bytes) = [.IHDR, .PLTE, .IDAT, .IEND] ∧
    (ChunkType.all.filter fun type => privateBit type.bytes) = [.acTL, .fcTL, .fdAT] ∧
    (ChunkType.all.all fun type => !reservedBit type.bytes) := by
  decide +kernel

/-- spec 066 FR1: the bytes of every type are letters: "restricted to the hexadecimal values 41 to 5A and 61 to 7A" (§5.3). -/
theorem chunk_types_are_letters :
    ChunkType.all.all fun type => type.bytes.size = 4 &&
      type.bytes.toList.all fun byte => ofChunkType.any fun (first, last) => first ≤ byte.toNat && byte.toNat ≤ last := by
  decide +kernel

/-- The chunks whose rules in table 7 a datastream breaks. -/
def refused : List (Option ChunkType) → List ChunkType := Png.broken (criticalChunks ++ ancillaryChunks)

/-- spec 066 FR1, FR18: tables 3 and 4 have their chunks in an order that table 7 allows, and their sequence numbers go "in ascending order, with no
gaps or duplicates" from 0 (§4.9.2). -/
theorem animations_are_in_order :
    [sequenceOfFirstFrame, sequenceBesides].all fun rows =>
      refused (some .IHDR :: rows.map (fun row => some row.2) ++ [some .IEND]) = [] &&
      rows.filterMap (·.1) = List.range (rows.filterMap (·.1)).length := by
  decide +kernel

/-- spec 066 FR1, FR18: each kind of rule refuses what is against it, and takes a chunk that nobody knows everywhere but at the ends. Only the
palette is no critical chunk that has to be there. -/
theorem rules_refuse_what_is_against_them :
    refused [some .IHDR, none, some .gAMA, some .PLTE, some .tRNS, some .IDAT, some .IDAT, none, some .tEXt, some .IEND] = [] ∧
    refused [] = [.IHDR, .IDAT, .IEND] ∧ refused [none, some .IHDR, some .IDAT, some .IEND] = [.IHDR] ∧
    refused [some .IHDR, some .IDAT, some .IEND, none] = [.IEND] ∧
    refused [some .IHDR, some .IDAT, some .tEXt, some .IDAT, some .IEND] = [.IDAT] ∧
    refused [some .IHDR, some .tRNS, some .PLTE, some .gAMA, some .IDAT, some .IEND] = [.gAMA, .tRNS] ∧
    refused [some .IHDR, some .IDAT, some .gAMA, some .IEND] = [.gAMA] ∧
    refused [some .IHDR, some .fcTL, some .fcTL, some .IDAT, some .fdAT, some .acTL, some .IEND] = [.acTL, .fcTL] := by
  decide +kernel

/-- spec 066 FR1, FR18: what table 7 only recommends is no rule that a datastream can break: that there is not both a profile and sRGB. -/
theorem advice_is_no_rule :
    let advice := unheeded (criticalChunks ++ ancillaryChunks)
    let both := [some ChunkType.IHDR, some .sRGB, some .iCCP, some .PLTE, some .PLTE, some .IDAT, some .IEND]
    refused both = [.PLTE] ∧ advice both = [.iCCP, .sRGB] ∧ advice [some .IHDR, some .sRGB, some .IDAT, some .IEND] = [] ∧
    advice [some .IHDR, some .iCCP, some .IDAT, some .IEND] = [] ∧
    -- What breaks a rule is no matter of advice.
    advice [some .IHDR, some .IDAT, some .gAMA, some .IEND] = [] := by
  decide +kernel

/-! ## What is said in two places -/

/-- spec 066 FR1, FR18: the primaries of sRGB (table 17) are those of CCIR 709 (table 29). For a display with the exponent 2.2 the gamma value of annex
C is 1/2.2, and times 100000 and rounded it is that of sRGB. -/
theorem srgb_is_ccir709 :
    sRGB.cHRM = ccir709 ∧ gamma 1 (display_exponent 1 (22 / 10)) = 10 / 22 ∧ sRGB.gAMA.imageGamma = (100000 * 10 + 11) / 22 := by
  decide +kernel

/-- spec 066 FR1, FR18: a zlib datastream begins and ends with as many bytes as RFC 1950 gives it, and PNG's method and window are its deflate and
largest window. -/
theorem zlib_is_that_of_its_standard :
    zlibBytes = (2, Compression.Gen.Zlib.adler32Bytes) ∧ zlibMethod = Compression.Gen.Zlib.deflate ∧
    mostWindow = 2 ^ (Compression.Gen.Zlib.mostCINFO + 8) := by
  decide

/-! ## Data that are not as their table has them -/

/-- spec 066 FR1, FR18: a file of one gray pixel is read, chunk by chunk, and one byte more or less at the end of a chunk or of the file is none. -/
theorem a_file_is_its_chunks :
    let ihdr : Chunk := ⟨ChunkType.IHDR.bytes, ⟨#[0, 0, 0, 1, 0, 0, 0, 1, 8, 0, 0, 0, 0]⟩, 0x3A7E9B55⟩
    let iend : Chunk := ⟨ChunkType.IEND.bytes, .empty, 0xAE426082⟩
    let file := datastream.write #[ihdr, iend]
    Png.chunks file = some [(ihdr, some (.IHDR ⟨1, 1, 8, 0, 0, 0, 0⟩)), (iend, some (.IEND {}))] ∧
    Png.chunks (file.push 0) = none ∧ Png.chunks (file.extract 0 (file.size - 1)) = none ∧
    Png.chunks (file.extract 1 file.size) = none ∧
    (Png.dataOf 0 { ihdr with chunkData := ihdr.chunkData.push 0 }) = none ∧ (Png.dataOf 0 { iend with chunkData := ⟨#[0]⟩ }) = none ∧
    (Png.dataOf 0 { iend with chunkType := exampleOfProperties.1 }) = none := by
  decide +kernel

/-- spec 066 FR1, FR18: the color type of the header says what the data of the other chunks are, and without a header they are none. -/
theorem a_header_says_what_data_are :
    let chunk (type : ChunkType) (bytes : List UInt8) : Chunk := ⟨type.bytes, ⟨bytes.toArray⟩, 0⟩
    let ihdr := chunk .IHDR [0, 0, 0, 1, 0, 0, 0, 1, 8, 2, 0, 0, 0]
    let trns := chunk .tRNS [0, 1, 0, 2, 0, 3]
    let of (chunks : Array Chunk) := (Png.chunks (datastream.write chunks)).map fun all => all.map (·.2)
    of #[ihdr, trns] = some [some (.IHDR ⟨1, 1, 8, 2, 0, 0, 0⟩), some (.tRNS (.colorType2 1 2 3))] ∧ of #[trns, ihdr] = some [none, some (.IHDR ⟨1, 1, 8, 2, 0, 0, 0⟩)] ∧
    of #[chunk .tRNS [0, 1]] = some [none] := by
  decide +kernel

/-- spec 066 FR1, FR18: data that depend on the color type (§11.3.1.1, §11.3.2.4, §11.3.4.1), and none for the ones that the tables do not
have. -/
theorem data_depend_on_the_color_type :
    let read (type : ChunkType) (bytes : List UInt8) := [0, 2, 3, 4, 6, 1].map fun color => (ChunkData.layout type color).of ⟨bytes.toArray⟩
    read .tRNS [0, 1, 0, 2, 0, 3] =
      [none, some (.tRNS (.colorType2 1 2 3)), some (.tRNS (.colorType3 #[0, 1, 0, 2, 0, 3])), none, none, none] ∧
    read .sBIT [5, 6, 5] =
      [none, some (.sBIT (.colorTypes2And3 5 6 5)), some (.sBIT (.colorTypes2And3 5 6 5)), none, none, none] ∧
    read .bKGD [1, 2] = [some (.bKGD (.colorTypes0And4 258)), none, none, some (.bKGD (.colorTypes0And4 258)), none, none] ∧
    read .bKGD [7] = [none, none, some (.bKGD (.colorType3 7)), none, none, none] := by
  decide +kernel

/-- spec 066 FR1, FR18: texts end at their zero byte and have at most 79 bytes where the table says so, and entries of a palette are whole. -/
theorem texts_and_entries_are_whole :
    let read (type : ChunkType) (bytes : List UInt8) := (ChunkData.layout type 2).of ⟨bytes.toArray⟩
    read .tEXt [65, 0, 66, 0] = some (.tEXt ⟨⟨#[65]⟩, ⟨#[66, 0]⟩⟩) ∧ read .tEXt [0, 66] = none ∧ read .tEXt [65, 66] = none ∧
    (read .tEXt (List.replicate 79 65 ++ [0])).isSome ∧ read .tEXt (List.replicate 80 65 ++ [0]) = none ∧
    read .iTXt [65, 0, 1, 0, 101, 110, 0, 0, 9] = some (.iTXt ⟨⟨#[65]⟩, 1, 0, ⟨#[101, 110]⟩, .empty, ⟨#[9]⟩⟩) ∧
    read .PLTE [1, 2, 3, 4, 5, 6] = some (.PLTE ⟨#[⟨1, 2, 3⟩, ⟨4, 5, 6⟩]⟩) ∧ read .PLTE [1, 2, 3, 4] = none ∧
    read .sPLT [65, 0, 8, 1, 2, 3, 4, 0, 5] = some (.sPLT ⟨⟨#[65]⟩, 8, #[⟨1, 2, 3, 4, 5⟩]⟩) ∧
    read .sPLT [65, 0, 16, 0, 1, 0, 2, 0, 3, 0, 4, 0, 5] = some (.sPLT ⟨⟨#[65]⟩, 16, #[⟨1, 2, 3, 4, 5⟩]⟩) ∧
    read .sPLT [65, 0, 8, 1, 2, 3, 4, 0] = none ∧ read .sPLT [65, 0, 4, 1, 2, 3, 4, 0, 5] = none := by
  decide +kernel

end Images.PngTablesTest
