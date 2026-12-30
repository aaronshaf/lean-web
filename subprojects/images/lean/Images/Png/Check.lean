import Images.Png.Crc
import Images.Png.Pixels

/-!
# What the text asks of the values in a chunk (PNG 3 §5.8, §11)

A layout says which bytes are a structure of the text. This is what the text asks of its values besides, one name for each thing that can be wrong. "The key
words MAY, MUST, SHALL, SHOULD, and SHOULD NOT in this document are to be interpreted as described in BCP 14" (§15).
-/

namespace Images.Png

open Images.Gen.Png

/-! ## A chunk without its data (§5.3, §5.4) -/

/-- What can be wrong with a chunk of any type. -/
inductive WrongChunk where
  /-- "Although encoders and decoders should treat the length as unsigned, its value shall not exceed 2^{31}-1 bytes." (§5.3) -/
  | length
  /-- "The chunk type can be checked for plausibility by seeing whether all four bytes are in the range codes 41-5A and 61-7A (hexadecimal); note that this need be done only for
  unrecognized chunk types." (§13.2) -/
  | chunkType
  /-- "In this International Standard, all chunk names shall have uppercase third letters." (§5.4) "Decoders should not flag an error if the reserved bit is set to 1, however, as some
  future version of the PNG specification could define a meaning for this bit. It is sufficient to treat a chunk with this bit set in the same way as any other unknown chunk type."
  (§13.5) -/
  | reservedBit
  /-- "A CRC should be checked before processing the chunk data." (§13.1) -/
  | crc
deriving Repr, DecidableEq

/-- What is wrong with a chunk. -/
def wrongsOfChunk (chunk : Chunk) : List WrongChunk :=
  let isLetter (byte : UInt8) := ofChunkType.any fun (first, last) => first ≤ byte.toNat && byte.toNat ≤ last
  (if mostLength < chunk.chunkData.size then [.length] else []) ++ (if chunk.chunkType.toList.all isLetter then [] else [.chunkType]) ++
    (if reservedBit chunk.chunkType then [.reservedBit] else []) ++ if crcOf chunk.chunkType chunk.chunkData = chunk.crc then [] else [.crc]

/-! ## The data of a chunk (§5.8, §11) -/

/-- Whether the text asks for something, or recommends it. -/
inductive Level where
  | must
  | should
deriving Repr, DecidableEq

/-- What can be wrong with the values of a chunk. -/
inductive Wrong where
  /-- A number of four bytes is larger than `mostInteger`. "Each value is encoded as a PNG four-byte unsigned integer" is said of `cHRM` (§11.3.2.1), `gAMA` (§11.3.2.2), `mDCV` (§11.3.2.7), `cLLI`
  (§11.3.2.8), `pHYs` (§11.3.4.3), `acTL` (§11.3.6.1) and `fdAT` (§11.3.6.3), too, and of `fcTL`: "It is encoded as a PNG four-byte unsigned integer." (§11.3.6.2) "They
  are encoded as PNG four-byte unsigned integers." (§11.3.6.2) "Zero is a valid value." (§11.3.6.2) The word is short for "a four-byte unsigned integer limited to the
  range 0 to 2^{31}-1." (§3) -/
  | integerTooLarge
  /-- "They are PNG four-byte unsigned integers. Zero is an invalid value." (§11.2.1), of the width and the height. -/
  | noPixels
  /-- "Bit depth is a single-byte integer giving the number of bits per sample or per palette index (not per pixel). Valid values are 1, 2, 4, 8, and 16,
  although not all values are allowed for all color types." (§11.2.1) "Bit depth restrictions for each color type are imposed to simplify implementations and to
  prohibit combinations that do not compress well. The allowed combinations are defined in Table 12." (§11.2.1) -/
  | bitDepth
  /-- "Color type is a single-byte integer." (§11.2.1) There are five of them. -/
  | colorType
  /-- "Compression method is a single-byte integer that indicates the method used to compress the image data." (§11.2.1) "Only compression method 0 (deflate compression
  with a sliding window of at most 32768 bytes) is defined in this specification. All conforming PNG images
  shall be compressed with this scheme." (§11.2.1) "Only PNG compression method 0 is defined by this International Standard. Other values of compression method
  are reserved for future standardization." (§10.1) "Standard PNG images shall be compressed with compression method 0." (§13.2) "Decoders shall check this byte and report an error if it holds an unrecognized
  code." (§13.2) The chunks with compressed data have it, too: "The only compression method defined in this specification is method 0 (zlib datastream with deflate
  compression, see 10.3 Other uses of compression)." (§11.3.2.3) "The compression method entry defines the compression method used. The only value defined in this
  International Standard is 0 (deflate compression). Other values are reserved for future standardization." (§11.3.3.3) "The compression method entry defines the
  compression method used. The only compression method defined in this specification is 0 (zlib datastream with deflate compression, see 10.3 Other uses of
  compression)." (§11.3.3.4) -/
  | compressionMethod
  /-- "Filter method is a single-byte integer that indicates the preprocessing method applied to the image data before compression. Only filter method 0 (adaptive
  filtering with five basic filter types) is defined in this specification." (§11.2.1) -/
  | filterMethod
  /-- "Interlace method is a single-byte integer that indicates the transmission order of the image data. Two values are defined in this specification: 0 (no interlace)
  or 1 (Adam7 interlace)." (§11.2.1) "Other values of interlace method are reserved for future
  standardization." (§8.1) -/
  | interlaceMethod
  /-- "The PLTE chunk contains from 1 to 256 palette entries" (§11.2.2). "The number of entries is determined from the chunk length." (§11.2.2) -/
  | paletteSize
  /-- "This chunk shall appear for color type 3, and may appear for color types 2 and 6; it shall not appear for color types 0 and 4." (§11.2.2) "For color types 2 and 6 (truecolor and truecolor with alpha), the PLTE chunk is
  optional." (§11.2.2) -/
  | paletteForGrey
  /-- "The number of palette entries shall not exceed the range that can be represented in the image bit depth (for example, 2^{4} = 16 for a bit depth of 4). It
  is permissible to have fewer entries than the bit depth would allow." (§11.2.2) -/
  | paletteBeyondDepth
  /-- "The tRNS chunk shall not contain more alpha values than there are palette entries" (§11.3.1.1). -/
  | moreAlphasThanColors
  /-- "Encoders should set the other bits to 0" (§11.3.1.1, §11.3.4.1), those of a sample that the bit depth has no use for. -/
  | bitsBeyondDepth
  /-- "A gAMA chunk containing zero is meaningless but could appear by mistake." (§13.13) -/
  | noGamma
  /-- "Profile names shall contain only printable Latin-1 characters and spaces (only code points 0x20-7E and 0xA1-FF are allowed). Leading, trailing, and
  consecutive spaces are not permitted." (§11.3.2.3) "Palette names shall contain only printable Latin-1 characters and spaces (only code points 0x20-7E and
  0xA1-FF are allowed). Leading, trailing, and consecutive spaces are not permitted." (§11.3.4.4) "The palette name is case-sensitive, and subject to the same
  restrictions as the keyword parameter for the tEXt chunk." (§11.3.4.4) "Keywords shall contain only printable Latin-1 [ISO_8859-1] characters and spaces; that is, only code points 0x20-7E and
  0xA1-FF are allowed. To reduce the chances for human misreading of a keyword, leading spaces, trailing spaces, and consecutive spaces are not permitted in
  keywords, nor is U+00A0 NON-BREAKING SPACE since it is visually indistinguishable from an ordinary space." (§11.3.3.1) -/
  | name
  /-- "Each depth specified in sBIT shall be greater than zero and less than or equal to the sample depth (which is 8 for indexed-color images, and the bit depth
  given in IHDR for other color types)." (§11.3.2.4) -/
  | significantBits
  /-- "The following values are defined for rendering intent" (§11.3.2.5), and this is another one. -/
  | renderingIntent
  /-- "RGB is currently the only supported color model in PNG, and as such Matrix Coefficients shall be set to 0." (§11.3.2.6) -/
  | matrixCoefficients
  /-- "If Video Full Range Flag value is 1, then the image is a full-range image." (§11.3.2.6) "If Video Full Range Flag value is 0, then the image is a narrow-range image."
  (§11.3.2.6) And this is another value. -/
  | fullRangeFlag
  /-- "They are ordered starting with the primary with the largest x chromaticity, followed by the primary with the largest y chromaticity, followed by the remaining
  primary." (§11.3.2.7) -/
  | primariesOutOfOrder
  /-- "Neither the keyword nor the text string may contain a null character." (§11.3.3.2) "The translated keyword and text both use the UTF-8 encoding [rfc3629], and
  neither shall contain a zero byte (null character)." (§11.3.3.4) -/
  | nullInText
  /-- "The compression flag is 0 for uncompressed text, 1 for compressed text. Only the text field may be compressed." (§11.3.3.4) -/
  | compressionFlag
  /-- "For uncompressed text, encoders shall set the compression method to 0, and decoders shall ignore it." (§11.3.3.4) So the text is used. -/
  | methodWithoutCompression
  /-- "The language tag is a well-formed language tag defined by [BCP47]." (§11.3.3.4) Only its form is looked at here, letters, digits and hyphens: "Subtags must
  appear in the IANA language subtag registry." (§11.3.3.4) -/
  | languageTag
  /-- "The translated keyword and text both use the UTF-8 encoding [rfc3629]" (§11.3.3.4). -/
  | utf8
  /-- "Line breaks should not appear in the translated keyword." (§11.3.3.4) -/
  | lineBreakInKeyword
  /-- "For color type 3 (indexed-color), the value is the palette index of the color to be used as background." (§11.3.4.1) There is no such color. -/
  | backgroundIndex
  /-- "There shall be exactly one entry for each entry in the PLTE chunk." (§11.3.4.2) "A histogram chunk can appear only when a PLTE chunk appears." (§11.3.4.2) -/
  | histogramSize
  /-- "The following values are defined for the unit specifier" (§11.3.4.3), and this is another one. -/
  | unitSpecifier
  /-- "Entries shall appear in decreasing order of frequency." (§11.3.4.4) -/
  | frequenciesOutOfOrder
  /-- "Decoders should check the first four bytes to ensure that they have the following hexadecimal values" (§11.3.4.5.2). "All other values are reserved for possible
  future definition." (§11.3.4.5.2) -/
  | exifByteOrder
  /-- No date and time: table 26 has the range of each number (§11.3.5.1). -/
  | time
  /-- "0 is not a valid value. 1 is a valid value, for a single-frame PNG." (§11.3.6.1), of the number of frames. -/
  | noFrames
  /-- "They must be greater than zero." (§11.3.6.2), of the width and the height of a frame. -/
  | noPixelsInFrame
  /-- "The frame must be rendered within the region defined by x_offset, y_offset, width, and height. This region may not fall outside of the default image; thus
  x_offset plus width must not be greater than the IHDR width; similarly y_offset plus height must not be greater than the IHDR height." (§11.3.6.2) -/
  | frameOutside
  /-- "It is encoded as a one-byte unsigned integer." (§11.3.6.2) "Valid values for dispose_op are" (§11.3.6.2) three others. -/
  | disposeOp
  /-- "Valid values for blend_op are" (§11.3.6.2) two others. -/
  | blendOp
deriving Repr, DecidableEq

/-- How strongly the text asks for it. -/
def Wrong.level : Wrong → Level
  | .bitsBeyondDepth | .lineBreakInKeyword | .exifByteOrder | .noGamma => .should
  | _ => .must

/-- Whether a chunk with such a value is not used. "Decoders should ignore it, and editors may discard it and issue a warning to the user." (§13.13) That is said of a gamma value of
zero. A text that is no UTF-8 is used, since what decodes it says what stands for its bytes (`textOf?`), and so is one with a method that decoders ignore, and a palette with more entries
than the bit depth has indices for: no pixel can have one of those that are too many. -/
def Wrong.dropsChunk : Wrong → Bool
  | .noGamma => true
  | .utf8 | .methodWithoutCompression | .paletteBeyondDepth => false
  | wrong => wrong.level = .must

/-- Whether a value is private (`firstPrivateValue`). "These private field values are neither defined
nor reserved by this specification. Private field values MAY be used for experimental or private semantics. Private field values SHOULD NOT appear in publicly available
software or datastreams since they can result in datastreams that are unreadable by PNG decoders as detailed at 13. PNG decoders and viewers." (§5.8) -/
def isPrivateValue (value : Nat) : Bool := firstPrivateValue ≤ value

/-- Whether a header has private values, in the fields that can have them (`IHDR.privateFields`). "Private field values are used when encoding experimental or private definitions of
values for any of the method or type fields." (§15.3.2) -/
def hasPrivateValue (x : IHDR) : Bool := x.privateFields.any isPrivateValue

/-- What is known of an image where a chunk of it is looked at. -/
structure Known where
  header : IHDR
  /-- How many colors its palette has, 0 without one. -/
  colors : Nat := 0
deriving Repr

/-- What is wrong when something is so. -/
def wrongIf (isWrong : Bool) (wrong : Wrong) : List Wrong := if isWrong then [wrong] else []

/-- Whether numbers of four bytes are "PNG four-byte unsigned integers". "Values are unsigned unless otherwise noted." (§7.1) -/
def integers (numbers : List Nat) : List Wrong := wrongIf (numbers.any (mostInteger < ·)) .integerTooLarge

/-- Whether bytes can be a keyword, or the name of a profile or a palette. They are 1 to 79 by its layout: "Keywords are restricted to 1 to 79 bytes in length."
(§11.3.3.1) -/
def isName (name : ByteArray) : Bool :=
  let bytes := name.toList.map (·.toNat)
  bytes.all (fun b => 0x20 ≤ b && b ≤ 0x7E || 0xA1 ≤ b && b ≤ 0xFF) && bytes.head? != some 0x20 && bytes.getLast? != some 0x20 &&
    (bytes.zip (bytes.drop 1)).all fun two => two != (0x20, 0x20)

/-- Whether bytes have the form of a language tag: "Examples of language tags include: en, en-GB, es-419, zh-Hans, zh-Hans-CN, tlh-Cyrl-AQ, ar-AE-u-nu-latn, and
x-private." (§11.3.3.4) "If the language tag is empty, the language is unspecified." (§11.3.3.4) Between hyphens stand one to eight letters and digits. -/
def isLanguageTag (tag : ByteArray) : Bool := tag.size == 0 || go tag.toList 0
where
  /-- `length` letters and digits stand before these bytes. -/
  go : List UInt8 → (length : Nat) → Bool
    | [], length => 1 ≤ length && length ≤ 8
    | b :: rest, length =>
      if b = 0x2D then 1 ≤ length && length ≤ 8 && go rest 0
      else (0x30 ≤ b && b ≤ 0x39 || 0x41 ≤ b && b ≤ 0x5A || 0x61 ≤ b && b ≤ 0x7A) && go rest (length + 1)

/-- Whether bytes are UTF-8 without a zero byte. -/
def utf8 (text : ByteArray) : List Wrong := wrongIf (String.fromUTF8? text).isNone .utf8 ++ wrongIf (text.toList.contains 0) .nullInText

/-- The type of the image. -/
def Known.type? (known : Known) : Option ImageType := ImageType.of? known.header.colorType

/-- "the sample depth (which is 8 for indexed-color images, and the bit depth given in IHDR for other color types)" (§11.3.2.4) -/
def Known.sampleDepth (known : Known) : Nat := if known.type? = some .indexedColor then 8 else known.header.bitDepth

/-- Samples of two bytes that have more bits than the image. -/
def Known.beyond (known : Known) (samples : List Nat) : List Wrong := wrongIf (samples.any (2 ^ known.header.bitDepth ≤ ·)) .bitsBeyondDepth

/-- spec 066 FR1: "Corresponding to each type is a color type, which is the sum of the following values: 1 (palette used), 2 (truecolor used) and 4 (alpha used). greyscale and
truecolor images may have an explicit alpha channel." (§6.1) -/
theorem colorType_eq_sum (type : ImageType) :
    type.colorType = (if type = .indexedColor then 1 else 0) + (if type = .indexedColor ∨ .red ∈ type.samples then 2 else 0) + (if .alpha ∈ type.samples then 4 else 0) := by
  cases type <;> decide

/-- What is wrong with a header. -/
def ofIHDR (x : IHDR) : List Wrong :=
  integers [x.width, x.height] ++ wrongIf (x.width == 0 || x.height == 0) .noPixels ++
  (match ImageType.of? x.colorType with
    | none => [.colorType]
    | some type => wrongIf (!type.bitDepths.contains x.bitDepth) .bitDepth) ++
  wrongIf (x.compressionMethod != 0) .compressionMethod ++ wrongIf (x.filterMethod != 0) .filterMethod ++
  wrongIf (1 < x.interlaceMethod) .interlaceMethod

/-- What is wrong with the data of a chunk, in the order of its fields. -/
def wrongs (known : Known) : ChunkData → List Wrong
  | .IHDR x => ofIHDR x
  | .PLTE x =>
    wrongIf (x.entries.size == 0 || 256 < x.entries.size) .paletteSize ++
    wrongIf (known.type? = some .greyscale || known.type? = some .greyscaleWithAlpha) .paletteForGrey ++
    wrongIf (known.type? = some .indexedColor && 2 ^ known.header.bitDepth < x.entries.size) .paletteBeyondDepth
  | .IDAT _ | .IEND _ => []
  | .tRNS x => match x with
    | .colorType0 grey => known.beyond [grey]
    | .colorType2 red green blue => known.beyond [red, green, blue]
    | .colorType3 alphas => wrongIf (known.colors < alphas.size) .moreAlphasThanColors
  | .cHRM x => integers [x.whitePointX, x.whitePointY, x.redX, x.redY, x.greenX, x.greenY, x.blueX, x.blueY]
  | .gAMA x => integers [x.imageGamma] ++ wrongIf (x.imageGamma == 0) .noGamma
  | .iCCP x => wrongIf (!isName x.profileName) .name ++ wrongIf (x.compressionMethod != 0) .compressionMethod
  | .sBIT x =>
    let depths := match x with
      | .colorType0 grey => [grey]
      | .colorTypes2And3 red green blue => [red, green, blue]
      | .colorType4 grey alpha => [grey, alpha]
      | .colorType6 red green blue alpha => [red, green, blue, alpha]
    wrongIf (depths.any fun depth => depth == 0 || known.sampleDepth < depth) .significantBits
  | .sRGB x => wrongIf (RenderingIntent.of? x.renderingIntent).isNone .renderingIntent
  | .cICP x => wrongIf (x.matrixCoefficients != 0) .matrixCoefficients ++ wrongIf (1 < x.videoFullRangeFlag) .fullRangeFlag
  | .mDCV x =>
    integers [x.masteringDisplayMaximumLuminance, x.masteringDisplayMinimumLuminance] ++
    wrongIf (match x.masteringDisplayColorPrimaryChromaticities.toList with
      | [first, second, third] => first.x < second.x || first.x < third.x || second.y < third.y
      | _ => true) .primariesOutOfOrder
  | .cLLI x => integers [x.maximumContentLightLevel, x.maximumFrameAverageLightLevel]
  | .tEXt x => wrongIf (!isName x.keyword) .name ++ wrongIf (x.textString.toList.contains 0) .nullInText
  | .zTXt x => wrongIf (!isName x.keyword) .name ++ wrongIf (x.compressionMethod != 0) .compressionMethod
  | .iTXt x =>
    wrongIf (!isName x.keyword) .name ++ wrongIf (1 < x.compressionFlag) .compressionFlag ++
    wrongIf (x.compressionFlag == 0 && x.compressionMethod != 0) .methodWithoutCompression ++
    wrongIf (x.compressionFlag == 1 && x.compressionMethod != 0) .compressionMethod ++
    wrongIf (!isLanguageTag x.languageTag) .languageTag ++ utf8 x.translatedKeyword ++
    wrongIf (x.translatedKeyword.toList.any fun b => b == 0x0A || b == 0x0D) .lineBreakInKeyword ++
    -- "Only the text field may be compressed." (§11.3.3.4) Then `inflated` is what has to be UTF-8.
    (if x.compressionFlag = 0 then utf8 x.text else [])
  | .bKGD x => match x with
    | .colorTypes0And4 grey => known.beyond [grey]
    | .colorTypes2And6 red green blue => known.beyond [red, green, blue]
    | .colorType3 index => wrongIf (known.colors ≤ index) .backgroundIndex
  | .hIST x => wrongIf (known.colors == 0 || x.frequency.size != known.colors) .histogramSize
  | .pHYs x => wrongIf (!x.isInRange) .integerTooLarge ++ wrongIf (UnitSpecifier.of? x.unitSpecifier).isNone .unitSpecifier
  | .sPLT x =>
    wrongIf (!isName x.paletteName) .name ++
    wrongIf ((x.entries.toList.zip (x.entries.toList.drop 1)).any fun two => two.1.frequency < two.2.frequency) .frequenciesOutOfOrder
  | .eXIf x => wrongIf (let start := x.exifProfile.extract 0 4; start != eXIf.littleEndian && start != eXIf.bigEndian) .exifByteOrder
  | .tIME x => wrongIf (!x.isInRange) .time
  | .acTL x => integers [x.num_frames, x.num_plays] ++ wrongIf (x.num_frames == 0) .noFrames
  | .fcTL x =>
    integers [x.sequence_number, x.width, x.height, x.x_offset, x.y_offset] ++ wrongIf (x.width == 0 || x.height == 0) .noPixelsInFrame ++
    wrongIf (known.header.width < x.x_offset + x.width || known.header.height < x.y_offset + x.height) .frameOutside ++
    wrongIf (DisposeOp.of? x.dispose_op).isNone .disposeOp ++ wrongIf (BlendOp.of? x.blend_op).isNone .blendOp
  | .fdAT x => integers [x.sequence_number]

/-- The header of an image that has nothing wrong. -/
def headerOf (x : IHDR) : Option Header :=
  if ofIHDR x = [] then (ImageType.of? x.colorType).map fun type => ⟨x.width, x.height, type, x.bitDepth, x.interlaceMethod == 1⟩ else none

theorem wrongIf_eq_nil {isWrong : Bool} {wrong : Wrong} : wrongIf isWrong wrong = [] ↔ isWrong = false := by
  cases isWrong <;> simp [wrongIf]

/-- spec 066 FR1: a header that is taken has pixels, and one of the pairs of type and bit depth that the text allows. -/
theorem headerOf_some {x : IHDR} {h : Header} (hx : headerOf x = some h) :
    0 < h.width ∧ h.width ≤ mostInteger ∧ 0 < h.height ∧ h.height ≤ mostInteger ∧ h.bitDepth ∈ h.type.bitDepths := by
  unfold headerOf at hx
  split at hx
  · next hw =>
    simp only [ofIHDR, List.append_eq_nil_iff] at hw
    obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := hw
    cases ht : ImageType.of? x.colorType with
    | none => rw [ht] at hx; cases hx
    | some type =>
      rw [ht] at hx h3
      cases hx
      have h1 := wrongIf_eq_nil.1 h1
      have h2 := wrongIf_eq_nil.1 h2
      have h3 := wrongIf_eq_nil.1 h3
      simp only [List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_false_iff, decide_eq_false_iff_not, Nat.not_lt, beq_eq_false_iff_ne,
        Bool.not_eq_false', List.contains_eq_mem, decide_eq_true_eq] at h1 h2 h3
      exact ⟨Nat.pos_of_ne_zero h2.1, h1.1, Nat.pos_of_ne_zero h2.2, h1.2, h3⟩
  · cases hx

end Images.Png
