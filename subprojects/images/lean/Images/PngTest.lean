import Images.Gen.Png.Examples
import Images.Png.Edit
import Images.Png.Laws
import Images.Png.SamplesLaws
import Images.Png.Text
import Images.Png.View
import Images.PngFilesTest

/-!
# PNG by the examples and the rules of its text

The files are those of `PngFilesTest`, changed in one place each.
-/

namespace Images.PngTest

open Raster Images.Png Images.Gen.Png Images.PngFilesTest

/-! ## Passes (§8.1, §13.10) -/

/-- The header of an interlaced image of this size with one byte for each pixel. -/
def interlaced (width height : Nat) : Header := ⟨width, height, .greyscale, 8, true⟩

/-- spec 066 FR1: the examples of §8.1: pass 2 has the pixels 4, 12 and 20 of the scanlines 0, 8 and 16, the last pass has scanlines 1, 3 and 5, and in an image of 16 by 16 pixels the third
pass has two scanlines of four pixels. -/
theorem passes_are_those_of_the_examples :
    ((List.range 24).filter fun x => adam7Passes[1]!.has x 0) = [4, 12, 20] ∧ ((List.range 24).filter fun y => adam7Passes[1]!.has 4 y) = [0, 8, 16] ∧
    ((List.range 7).filter fun y => adam7Passes[6]!.has 0 y) = [1, 3, 5] ∧
    (interlaced 16 16).reduced adam7Passes[2]! = ⟨2, 4⟩ := by decide

/-- spec 066 FR1: an image that is small has empty passes, and these have no bytes, not even one for a filter: one of one pixel has one scanline, and one of four by four has the passes 1, 4, 5, 6
and 7. -/
theorem small_images_have_empty_passes :
    (interlaced 1 1).passes.map (interlaced 1 1).reduced = [⟨1, 1⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 1⟩] ∧
    ((interlaced 4 4).passes.map (interlaced 4 4).reduced).map (·.rows) = [1, 0, 0, 1, 1, 2, 2] ∧ (interlaced 1 1).filteredSize = 2 := by decide

/-- spec 066 FR1, FR8: when all pixels of an interlaced image have arrived, each place shows its own one, and before that the one whose rectangle covers it: after the first pass, the one in the
corner of eight by eight. -/
theorem images_fade_in :
    (∀ size ∈ [(1, 1), (3, 2), (5, 5), (9, 3)], ∀ x < size.1, ∀ y < size.2, paintedBy (visits size.2 size.1) x y = some (x, y)) ∧
    ((List.range 10).map fun x => paintedBy ((visits 10 10).take 4) x 9) = List.replicate 8 (some (0, 8)) ++ List.replicate 2 (some (8, 8)) := by
  decide +kernel

/-! ## Sample depths (§12.4) -/

/-- spec 066 FR1, FR18: the example of left bit replication (§12.4). -/
theorem replication_is_that_of_the_example :
    let (depth, sample, to, replicated) := replicationExample
    replicateBits sample depth to = replicated ∧ scale sample (2 ^ depth - 1) (2 ^ to - 1) = replicated := by
  decide

/-! ## Files -/

/-- What is wrong with a file, and how reading it ended. -/
def problems (file : ByteArray) : List Problem × Stopped := ((read file).1.problems.toList, (read file).2)

/-- spec 066 FR1, FR14: a file is read as it was written, with nothing wrong, and gives its pixels. -/
theorem a_file_has_its_pixels :
    let file := image.encode { compress := store }
    file = fileOf (chunksOf data) ∧ problems file = ([], .atEnd) ∧
    (read file).1.static?.map (fun decoded => ((List.range 3).map (decoded.image.pixel · 0), decoded.isWhole, decoded.problems)) =
      some ([⟨255, 0, 0, 255⟩, ⟨0, 0, 255, 128⟩, ⟨255, 0, 0, 255⟩], true, []) := by
  decide +kernel

/-- What is wrong with the first bytes of a file. -/
def problemsOfFirst (n : Nat) : List Problem × Stopped := problems ((pixel.encode { compress := store }).extract 0 n)

/-- spec 066 FR1, FR9: a file that is cut asks for more, and has nothing else wrong: in its signature, its header, its image data and its end. -/
theorem a_file_that_is_cut_needs_more : ∀ n ∈ [0, 7, 8, 30, 45, 60], problemsOfFirst n = ([.endOfStream], .needsInput) := by
  decide +kernel

-- spec 066 FR9: it does wherever it is cut.
#guard (List.range (pixel.encode { compress := store }).size).all fun n => problemsOfFirst n = ([.endOfStream], .needsInput)

/-- What is wrong with a file that has more chunks before the chunk `i`, or another one in its place. -/
def insert (i : Nat) (more : List Chunk) : List Problem × Stopped := problems (fileOf (chunks.take i ++ more ++ chunks.drop i))
def replace (i : Nat) (own : Chunk) : List Problem × Stopped := problems (fileOf (chunks.set i own))

/-- spec 066 FR1, FR9: what is wrong with a chunk of any type is named by the number of the chunk, and ends the reading when the image needs it: another check value, a letter that is
none, the reserved bit, and a critical chunk that nobody knows. So is a wrong signature, what follows the end, and a length that no chunk may have, before its bytes come. -/
theorem chunks_that_are_wrong_are_named :
    let bad (i : Nat) := { chunk i with crc := (chunk i).crc + 1 }
    let unknown (type : String) := insert 3 [chunkOf type.toUTF8 ⟨#[1, 2, 3]⟩]
    problems (⟨#[0x89, 0x50, 0x4E, 0x47, 0x0A, 0x0A]⟩ ++ (fileOf chunks).extract 8 99) = ([.signature], .fatal) ∧
    problems ((fileOf chunks).push 0) = ([.afterEnd], .atEnd) ∧ problems (signature ++ ⟨#[0x80, 0, 0, 0]⟩) = ([.chunk 0 .length], .fatal) ∧
    replace 3 (bad 3) = ([.chunk 3 .crc], .fatal) ∧ replace 2 (bad 2) = ([.chunk 2 .crc], .atEnd) ∧ replace 1 (bad 1) = ([.chunk 1 .crc], .fatal) ∧
    unknown "abCd" = ([], .atEnd) ∧ unknown "abcd" = ([.chunk 3 .reservedBit], .atEnd) ∧ unknown "abC1" = ([.chunk 3 .chunkType], .atEnd) ∧
    unknown "ABCD" = ([.unknownCritical 3], .fatal) := by
  decide +kernel

/-- spec 066 FR1, FR9: a palette that only suggests colors is no loss: one that is damaged, by its check value or by its size, ends nothing in a truecolor image. -/
theorem suggested_palettes_can_be_damaged :
    let own (palette : Chunk) := problems (fileOf [chunkWith 2 (.IHDR ⟨1, 1, 8, 2, 0, 0, 0⟩), palette, chunkWith 2 (.IDAT ⟨store ⟨#[0, 1, 2, 3]⟩⟩), chunkWith 2 (.IEND {})])
    own (chunk 1) = ([], .atEnd) ∧ own { chunk 1 with crc := (chunk 1).crc + 1 } = ([.chunk 1 .crc], .atEnd) ∧
    own (chunkOf ChunkType.PLTE.bytes ⟨#[1]⟩) = ([.data 1 .PLTE], .atEnd) := by
  decide +kernel

/-- spec 066 FR9: an image that is beyond a limit is none, and which limit it was is told. -/
theorem images_stay_within_limits :
    let r : Reading := { known := some { header := ⟨1000, 2, 8, 0, 0, 0, 0⟩ }, chunks := #[.acTL ⟨3, 0⟩] }
    let of (limits : Limits) := ((r.header? limits).isSome, r.beyond? limits)
    of {} = (true, none) ∧ of { side := some 1000, pixels := some 2000, frames := some 3 } = (true, none) ∧ of { side := some 999 } = (false, some .side) ∧
    of { pixels := some 1999 } = (false, some .pixels) ∧ of { frames := some 2 } = (true, some .frames) := by
  decide

/-- spec 066 FR1, FR8, FR9: the pixels that are there stay when the chunk that has them turns out to be damaged. -/
theorem damaged_image_data_stay :
    let file (i : Nat) := (fileOf (chunks.set 3 { chunk 3 with crc := (chunk 3).crc + 1 })).extract 0 i
    let pixels (i : Nat) := (read (file i)).1.static?.map fun decoded => (decoded.isWhole, decoded.image.pixel 1 0)
    -- The chunk goes from byte 65 up to byte 90.
    problems (file 90) = ([.chunk 3 .crc], .fatal) ∧ pixels 90 = some (true, ⟨0, 0, 255, 128⟩) ∧
    problems (file 89) = ([.endOfStream], .needsInput) ∧ pixels 89 = some (true, ⟨0, 0, 255, 128⟩) ∧ (pixels 80).map (·.1) = some false := by
  decide +kernel

/-- spec 066 FR1, FR9: a chunk that stands where it may not, one that is not there, and data of another size than those of their type. -/
theorem places_and_sizes_are_looked_at :
    problems (fileOf (chunks.drop 1)) = ([.missing .IHDR], .fatal) ∧
    problems (fileOf (chunks.eraseIdx 1)) = ([.value 1 .tRNS .moreAlphasThanColors, .missing .PLTE], .fatal) ∧
    problems (fileOf (chunks.eraseIdx 3)) = ([.missing .IDAT], .atEnd) ∧ insert 4 [chunk 2] = ([.misplaced 4 .tRNS], .atEnd) ∧
    insert 4 (chunksOf [.tEXt ⟨"Title".toUTF8, .empty⟩, .IDAT ⟨.empty⟩]) = ([.misplaced 5 .IDAT], .fatal) ∧
    replace 2 (chunkOf ChunkType.tRNS.bytes .empty) = ([], .atEnd) ∧ insert 1 [chunkOf ChunkType.gAMA.bytes ⟨#[1]⟩] = ([.data 1 .gAMA], .atEnd) ∧
    replace 0 (chunkOf ChunkType.IHDR.bytes ⟨#[1]⟩) = ([.data 0 .IHDR], .fatal) := by
  decide +kernel

/-- spec 066 FR1, FR9: a chunk stands where the lines of table 7 that name it allow it, and not only its own: a suggested palette comes before what is transparent. Of the types that are there,
no more are remembered than can be asked for. -/
theorem places_are_those_of_all_rules :
    hasPlace [some .IHDR, some .tRNS] .PLTE = false ∧ hasPlace [some .IHDR, some .gAMA] .PLTE = true ∧ hasPlace [some .IHDR, some .PLTE] .gAMA = false ∧
    hasPlace [some .IHDR, some .IDAT] .IDAT = true ∧ hasPlace [some .IHDR, some .IDAT, none] .IDAT = false ∧ hasPlace [some .IHDR, some .fcTL] .fcTL = false ∧
    [some .tEXt, none, some .tEXt, none, some .IDAT, none, none, some .tEXt, some .fcTL, some .fdAT, some .fcTL, some .fdAT].foldl remember [some .IHDR] =
      [some .IHDR, some .tEXt, none, some .IDAT, none, some .fcTL, some .fdAT] := by
  decide

/-- spec 066 FR1, FR9: values that the text does not have, and chunks that do not belong together. -/
theorem values_are_looked_at :
    let header (h : IHDR) := replace 0 (chunkWith 3 (.IHDR h))
    header ⟨3, 0, 1, 3, 0, 0, 0⟩ = ([.value 0 .IHDR .noPixels], .fatal) ∧
    header ⟨3, 1, 16, 3, 1, 1, 2⟩ =
      ([.value 0 .IHDR .bitDepth, .value 0 .IHDR .compressionMethod, .value 0 .IHDR .filterMethod, .value 0 .IHDR .interlaceMethod], .fatal) ∧
    header ⟨2 ^ 31, 1, 1, 5, 0, 0, 0⟩ = ([.value 0 .IHDR .integerTooLarge, .value 0 .IHDR .colorType], .fatal) ∧
    replace 1 (chunkOf ChunkType.PLTE.bytes .empty) = ([.value 1 .PLTE .paletteSize], .fatal) ∧
    replace 1 (chunkOf ChunkType.PLTE.bytes ⟨#[1, 2, 3, 4, 5, 6, 7, 8, 9]⟩) = ([.value 1 .PLTE .paletteBeyondDepth], .atEnd) ∧
    replace 2 (chunkOf ChunkType.tRNS.bytes ⟨#[1, 2, 3]⟩) = ([.value 2 .tRNS .moreAlphasThanColors], .atEnd) ∧
    insert 3 (chunksOf [.sPLT ⟨"a".toUTF8, 8, #[]⟩, .sPLT ⟨"b".toUTF8, 8, #[]⟩, .sPLT ⟨"a".toUTF8, 8, #[]⟩]) = ([.samePaletteName 5], .atEnd) ∧
    insert 1 (chunksOf [.iCCP ⟨"a".toUTF8, 0, .empty⟩, .sRGB ⟨0⟩]) = ([.twoProfiles], .atEnd) ∧
    insert 1 (chunksOf [.sRGB ⟨0⟩, .gAMA ⟨50000⟩]) = ([.otherThanSRGB], .atEnd) ∧ insert 1 (chunksOf [.sRGB ⟨0⟩, .gAMA ⟨45455⟩]) = ([], .atEnd) ∧
    insert 1 (chunksOf [.cICP ⟨9, 16, 1, 2⟩]) = ([.value 1 .cICP .matrixCoefficients, .value 1 .cICP .fullRangeFlag], .atEnd) := by
  decide +kernel

/-- spec 066 FR1, FR9: what can be wrong with image data is named, and the scanlines before it are there. The image has two scanlines of two bytes. -/
theorem problems_of_image_data_are_named :
    let header : Header := ⟨2, 2, .greyscale, 8, false⟩
    let of (data : ByteArray) := let (scanlines, isWhole, problems) := header.decompress data; (scanlines.toList, isWhole, problems)
    let good := store ⟨#[0, 1, 2, 1, 3, 4]⟩
    of good = ([1, 2, 3, 7], true, []) ∧ of (good.push 0) = ([1, 2, 3, 7], true, [.unusedBytes]) ∧
    of (good.extract 0 11) = ([1, 2], false, [.needsInput]) ∧ of (good.extract 0 (good.size - 1)) = ([1, 2, 3, 7], true, [.needsInput]) ∧
    of (store ⟨#[0, 1, 2, 1, 3]⟩) = ([1, 2], false, [.tooShort]) ∧ of (store ⟨#[0, 1, 2, 1, 3, 4, 5]⟩) = ([1, 2, 3, 7], true, [.tooLong]) ∧
    of (store ⟨#[0, 1, 2, 5, 3, 4]⟩) = ([1, 2], false, [.filterType 5]) ∧
    (of (good.set! (good.size - 1) 0)).2 = (true, [.compressed .dataCheck]) := by
  decide +kernel

/-! ## Colors (§4.3, §12.1, §13.15) -/

/-- What was read of a color image with these chunks. -/
def reading (chunks : List ChunkData) : Reading := { known := some { header := ⟨1, 1, 8, 2, 0, 0, 0⟩ }, chunks := chunks.toArray }

/-- spec 066 FR1, FR13: of several chunks that say what the colors are the first of table 1 counts that a decoder understands, and a profile counts only when it is one for this type of
image. -/
theorem the_first_color_chunk_counts :
    let profile (space : String) := ChunkData.iCCP ⟨"p".toUTF8, 0, store (⟨#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩ ++ space.toUTF8)⟩
    let all := [ChunkData.gAMA ⟨50000⟩, .sRGB ⟨1⟩, profile "RGB ", .cICP ⟨9, 16, 0, 1⟩]
    let kind : Option ColorSpace → Nat | none => 0 | some (.codePoints _) => 1 | some (.profile ..) => 2 | some (.sRGB _) => 3 | some (.measured ..) => 4
    let of (chunks : List ChunkData) (isUnderstood : ChunkType → Bool) := kind ((reading chunks).colorSpace? isUnderstood)
    of all (fun _ => true) = 1 ∧ of all (· ≠ .cICP) = 2 ∧ of all (fun type => type ≠ .cICP ∧ type ≠ .iCCP) = 3 ∧ of (all.take 1) (fun _ => true) = 4 ∧
    of [] (fun _ => true) = 0 ∧ of [.gAMA ⟨50000⟩, profile "GRAY"] (fun _ => true) = 4 := by
  decide +kernel

/-! ## Texts (§11.3.3, §12.9, §13.7) -/

/-- spec 066 FR7: the three kinds of texts give the same, and a decoder shows control characters by their numbers. -/
theorem texts_are_read :
    let title := "Title".toUTF8
    let r := reading [.tEXt ⟨title, ⟨#[0xE9, 0x0A]⟩⟩, .zTXt ⟨title, 0, store ⟨#[0xE9, 0x0A]⟩⟩, .iTXt ⟨title, 1, 0, "fr".toUTF8, "Titre".toUTF8, store "é\n".toUTF8⟩]
    r.texts = [⟨"Title", "", "", "é\n"⟩, ⟨"Title", "", "", "é\n"⟩, ⟨"Title", "fr", "Titre", "é\n"⟩] ∧ r.text? "Title" = some "é\n" ∧ r.text? "title" = none ∧
    shownLines "a\r\nb\rc\n\td\x1b[" = ["a", "b", "c", "        d\\033["] := by
  decide +kernel

/-- spec 066 FR1, FR7: a text that is not compressed is used whatever its compression method says, and that is noted. A compressed one with a method that nobody knows is not. -/
theorem methods_of_texts_that_are_not_compressed_are_ignored :
    let of (flag : Nat) (text : ByteArray) :=
      let file := fileOf (chunksOf (data.take 3 ++ [.iTXt ⟨"Title".toUTF8, flag, 1, .empty, .empty, text⟩] ++ data.drop 3))
      ((problems file).1, (read file).1.texts.map (·.text))
    of 0 "a".toUTF8 = ([.value 3 .iTXt .methodWithoutCompression], ["a"]) ∧ of 1 (store "a".toUTF8) = ([.value 3 .iTXt .compressionMethod], []) := by
  decide +kernel

/-- spec 066 FR7, FR14: a text becomes a chunk that says it, and an encoder is told what is not as it should be. -/
theorem texts_are_written :
    let text : Text := { keyword := "Comment", language := "de", text := "Grüße" }
    (text.chunk?.bind (textOf? ·)) = some text ∧ text.advice false = [] ∧ text.advice true = [.compression] ∧ ({ text with keyword := " a" } : Text).advice false = [.keyword] ∧
    ({ text with text := "a\r" } : Text).advice false = [.newline] ∧ ({ text with text := "\x01" } : Text).advice false = [.control] ∧
    ({ text with text := .ofList (List.replicate 80 'a') } : Text).advice false = [.longLine] := by
  decide +kernel

/-! ## Viewers (§13.6 to §13.17) -/

/-- spec 066 FR1, FR8, FR13: what else a datastream says to a viewer: the shape of a pixel, a background whose bits beyond the depth do not count, and palettes that are suggested, also on a
background. -/
theorem viewers_are_told :
    let r := reading [.PLTE ⟨#[⟨1, 2, 3⟩, ⟨4, 5, 6⟩]⟩, .hIST ⟨#[7, 9]⟩, .bKGD (.colorTypes2And6 0x105 6 7), .pHYs ⟨2, 1, 0⟩,
      .sPLT ⟨"s".toUTF8, 8, #[⟨255, 0, 0, 0, 0⟩, ⟨0, 0, 0, 128, 0⟩]⟩]
    let exif (start : List UInt8) := (reading [.eXIf ⟨⟨start.toArray⟩⟩]).exif?.map (·.2)
    exif [0x49, 0x49, 42, 0] = some true ∧ exif [0x4D, 0x4D, 0, 42] = some false ∧ exif [0, 0, 0, 42] = none ∧
    r.pixelSize.expansion 1 1 = (1, 2) ∧ r.background? = some ⟨5, 6, 7, 255⟩ ∧ (reading []).pixelSize.expansion 3 3 = (1, 1) ∧ (reading []).background? = none ∧
    r.suggestedPalettes.map (·.colors) =
      [[(⟨1, 2, 3, 255⟩, some 7), (⟨4, 5, 6, 255⟩, some 9)], [(⟨255, 0, 0, 0⟩, none), (⟨0, 0, 0, 128⟩, none)]] ∧
    ((r.suggestedPalettes.drop 1).map fun palette => (palette.on reasonableBackground).colors.map (·.1)) = [[⟨153, 153, 153, 255⟩, ⟨76, 76, 76, 255⟩]] := by
  decide +kernel

-- spec 066 FR1: the colors that are used least are left out first.
#guard (SuggestedPalette.mostUsed ⟨none, 8, [(⟨1, 0, 0, 255⟩, some 7), (⟨2, 0, 0, 255⟩, some 9), (⟨3, 0, 0, 255⟩, none)]⟩ 2).colors =
  [(⟨2, 0, 0, 255⟩, some 9), (⟨1, 0, 0, 255⟩, some 7)]

/-- spec 066 FR1, FR13: a sample goes to the frame buffer as the text's formulas have it. With a gamma that is the inverse of the display's exponent nothing changes but the depth. -/
theorem samples_go_to_the_frame_buffer :
    let pow (x y : Rat) : Rat := if y = 1 then x else if y = 2 then x * x else 0
    (∀ sample < 256, frameBufferSample pow sample 8 (10 / 22) 8 = sample) ∧ frameBufferSample pow 255 8 (10 / 22) 5 = 31 ∧ frameBufferSample pow 128 8 (1 / 4) 8 (2 / 1) = 64 := by
  decide +kernel

/-! ## Editors (§14.2) -/

/-- spec 066 FR14: an editor keeps what it does not know when that is safe or no critical chunk has changed, and stops at a critical chunk that it does not know. -/
theorem editors_keep_what_is_safe :
    let unknown (type : String) : Chunk := chunkOf type.toUTF8 .empty
    let file := chunks.take 3 ++ [unknown "saFe", unknown "unSA"] ++ chunks.drop 3
    let of (hasChanged : Bool) (chunks : List Chunk) := kept (fun _ => true) hasChanged chunks
    of false file = some file ∧ of true file = some (chunks.take 3 ++ [unknown "saFe"] ++ chunks.drop 3) ∧ of false (unknown "CRIT" :: file) = none ∧
    -- A safe one stays before the image data, and an unsafe one between the same critical chunks.
    mayMove file file 3 1 = true ∧ mayMove file file 3 6 = false ∧ mayMove file file 4 2 = true ∧ mayMove file file 4 1 = false := by
  decide +kernel

-- spec 066 FR14: an editor puts the chunks of an animation in the order of their numbers, and leaves the others where they are.
#guard inSequence [.IHDR ⟨2, 1, 8, 4, 0, 0, 0⟩, .fdAT ⟨2, ⟨#[2]⟩⟩, .IDAT ⟨.empty⟩, .fdAT ⟨0, ⟨#[0]⟩⟩, .fdAT ⟨1, ⟨#[1]⟩⟩] =
  [.IHDR ⟨2, 1, 8, 4, 0, 0, 0⟩, .fdAT ⟨0, ⟨#[0]⟩⟩, .IDAT ⟨.empty⟩, .fdAT ⟨1, ⟨#[1]⟩⟩, .fdAT ⟨2, ⟨#[2]⟩⟩]

end Images.PngTest
