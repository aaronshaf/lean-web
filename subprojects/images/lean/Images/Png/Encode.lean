import Images.Gen.Png.Zlib
import Images.Png.Chunks
import Images.Png.Order
import Images.Png.Reference

/-!
# Writing a datastream (PNG 3 §4.6, §10, §12)

"A PNG encoder shall produce a PNG datastream from a PNG image that conforms to the format specified in the preceding clauses." (§12) `Image.encode` does, from an image
and what an encoder is free to choose.
-/

namespace Images.Png

open Images.Gen.Png

/-! ## Which filter types (§12.7) -/

/-- How large the bytes of a filtered scanline are: "However, when an exhaustive search is unacceptable, here are some general heuristics which may perform well enough: compute the output
scanline using all five filters, and select the filter that gives the smallest sum of absolute values of outputs. (Consider the output bytes as signed differences for this test.)" (§12.7) -/
def sumOfSizes (row : ByteArray) : Nat := row.foldl (fun sum byte => sum + min byte.toNat (256 - byte.toNat)) 0

/-- The filter type with the smallest sum for a scanline, the first one of several. -/
def smallestFilter (pixelBytes rowBytes : Nat) (isFirst : Bool) (data : ByteArray) (n : Nat) : FilterType :=
  let size (type : FilterType) := sumOfSizes (filterRow type pixelBytes rowBytes isFirst data rowBytes 0 n .empty)
  [FilterType.sub, .up, .average, .paeth].foldl (init := (FilterType.none, size .none)) (fun best type =>
    let own := size type
    if own < best.2 then (type, own) else best) |>.1

/-- Whether the byte `n` of an image begins a scanline that is the first of its pass, and how long that is. -/
def rowAt (passes : List Reduced) (n : Nat) : Bool × Nat :=
  match passes with
  | [] => (true, 0)
  | r :: rest => if n < r.rows * r.rowBytes then (n < r.rowBytes, r.rowBytes) else rowAt rest (n - r.rows * r.rowBytes)

/-- The filter types that the text recommends for the scanlines of an image: "For best compression of truecolor and greyscale images, and if compression efficiency is valued
over speed of compression, the recommended approach is adaptive filtering in which a filter type is chosen for each scanline." (§12.7) "For images of color type 3
(indexed-color), filter type 0 (None) is usually the most effective." (§12.7) "Filter type 0 is also recommended for images of bit depths less than 8." (§12.7) "Filtering
according to these recommendations is effective in conjunction with either of the two interlace methods defined in this specification." (§12.7) -/
def Header.recommended (h : Header) (scanlines : ByteArray) (n : Nat) : FilterType :=
  if h.type = .indexedColor || h.bitDepth < 8 then .none
  else
    let (isFirst, rowBytes) := rowAt (h.passes.map h.reduced) n
    smallestFilter h.pixelBytes rowBytes isFirst scanlines n

/-! ## Compression (§10.1, §12.8) -/

/-- The size of the window that an encoder may ask for: "If the data to be compressed contain 16384 bytes or fewer, the PNG encoder may set the window size by rounding up to a
power of 2 (256 minimum). This decreases the memory required for both encoding and decoding, without adversely affecting the compression ratio." (§10.1) -/
def windowFor (size : Nat) : Nat :=
  if size ≤ 16384 then ((List.range 15).map (2 ^ ·)).find? (fun window => 256 ≤ window && size ≤ window) |>.getD mostWindow else mostWindow

/-- Data in parts of a size: "The encoder may divide the compressed datastream into IDAT chunks however it wishes. (Multiple IDAT chunks are allowed so that encoders may work in
a fixed amount of memory; typically the chunk size will correspond to the encoder's buffer size.) A PNG datastream in which each IDAT chunk contains only one data byte is valid, though
remarkably wasteful of space. (Zero-length IDAT chunks are also valid, though even more wasteful.)" (§12.8) There is always one part, and none has more bytes than a chunk may
have. -/
def split (size : Nat) (data : ByteArray) : List ByteArray :=
  let size := if size = 0 then mostLength else min size mostLength
  (List.range (max 1 ((data.size + size - 1) / size))).map fun i => data.extract (i * size) (min data.size ((i + 1) * size))

/-! ## The chunks (§4.6.5, §12) -/

/-- The type of a chunk with these data. -/
def typeOf : ChunkData → ChunkType
  | .IHDR _ => .IHDR | .PLTE _ => .PLTE | .IDAT _ => .IDAT | .IEND _ => .IEND | .tRNS _ => .tRNS | .cHRM _ => .cHRM | .gAMA _ => .gAMA | .iCCP _ => .iCCP
  | .sBIT _ => .sBIT | .sRGB _ => .sRGB | .cICP _ => .cICP | .mDCV _ => .mDCV | .cLLI _ => .cLLI | .tEXt _ => .tEXt | .zTXt _ => .zTXt | .iTXt _ => .iTXt
  | .bKGD _ => .bKGD | .hIST _ => .hIST | .pHYs _ => .pHYs | .sPLT _ => .sPLT | .eXIf _ => .eXIf | .tIME _ => .tIME | .acTL _ => .acTL | .fcTL _ => .fcTL
  | .fdAT _ => .fdAT

/-- Where an ancillary chunk stands. -/
inductive Place where
  | beforePalette
  | beforeData
  | afterData
deriving Repr, DecidableEq

/-- Whether the image is the first frame of an animation whose chunks are among some others: then the first control chunk has no frame data behind it. "The static image may be included as the
first frame of the animation by the presence of a single fcTL chunk before IDAT. Otherwise, the static image is not part of the animation." (§4.9.1) -/
def isFirstFrame (others : List ChunkData) : Bool :=
  match others.filter fun | .fcTL _ | .fdAT _ => true | _ => false with
  | .fcTL _ :: .fdAT _ :: _ => false
  | .fcTL _ :: _ => true
  | _ => false

/-- A place for a chunk that table 7 allows. "The cICP chunk MUST come before the PLTE and IDAT chunks." (§11.3.2.6) "The mDCV chunk MUST come before the PLTE and IDAT chunks." (§11.3.2.7) "Placing large text chunks after the image data (after the IDAT chunks) can speed up image display in some situations, as the
decoder will decode the image data first. It is recommended that small text chunks, such as the image title, appear before the IDAT chunks." (§12.9) A large one has 1024
bytes here, where the text has compressed ones. The frames of an animation stand behind the image data, but for the one that the image is, whose control chunk has the number 0. -/
def placeOf (isFirstFrame : Bool) (data : ChunkData) : Place :=
  let isBeforePalette (type : ChunkType) : Bool :=
    ancillaryChunks.any fun rule => rule.chunkType = type && rule.constraints.any fun | .before others => others.contains .PLTE | _ => false
  match data with
  | .tEXt x => if x.textString.size < 1024 then .beforeData else .afterData
  | .zTXt x => if x.compressedTextDatastream.size < 1024 then .beforeData else .afterData
  | .iTXt x => if x.text.size < 1024 then .beforeData else .afterData
  | .fcTL x => if isFirstFrame && x.sequence_number = 0 then .beforeData else .afterData
  | .fdAT _ => .afterData
  | data => if isBeforePalette (typeOf data) then .beforePalette else .beforeData

/-- What the header chunk says of an image. -/
def Header.data (h : Header) : IHDR :=
  ⟨h.width, h.height, h.bitDepth, h.type.colorType, 0, 0, if h.interlaced then 1 else 0⟩

/-- The chunk with these data. -/
def chunkWith (colorType : Nat) (data : ChunkData) : Chunk := chunkOf (typeOf data).bytes ((ChunkData.layout (typeOf data) colorType).write data)

/-- What an encoder is free to choose. "All ancillary chunks are optional, encoders need not write them." (§12.10.3) So they are given to it. -/
structure Encoder where
  /-- What makes a zlib datastream of some bytes. -/
  compress : ByteArray → ByteArray
  /-- The filter types for the scanlines of an image. -/
  filters : Header → ByteArray → Nat → FilterType := Header.recommended
  /-- How many bytes a chunk with image data has at most, and 0 for as many as it may have. -/
  part : Nat := 0

/-- The chunks of an image with other data beside it. "Compression: occurs on all the filtered scanlines in the image." (§4.6) "The sequence of filtered scanlines in the pass or passes of the PNG image is compressed (see Figure 9) by one of
the defined compression methods. The concatenated filtered scanlines form the input to the compression stage. The output from the compression stage is a single compressed datastream."
(§4.6.4) "Chunking: the compressed image is divided into
conveniently sized chunks. An error detection code is added to each chunk." (§4.6) "Datastream construction: the chunks are inserted into the datastream." (§4.6) "The palette and alpha table are not encoded in this way." (§4.6)
Those of the others that stand in the same place keep their order, and so do the chunks of an animation, by which the numbers of its frames go. -/
def Image.chunks (image : Image) (encoder : Encoder) (others : List ChunkData := []) : List Chunk :=
  let h := image.header
  let compressed := encoder.compress (h.filter (encoder.filters h image.scanlines) image.scanlines)
  let there (place : Place) := others.filter (placeOf (isFirstFrame others) · = place)
  let palette := if image.palette.isEmpty then [] else [ChunkData.PLTE ⟨image.palette⟩]
  let transparency := (image.transparency.map ChunkData.tRNS).toList
  let parts := (split encoder.part compressed).map fun part => ChunkData.IDAT ⟨part⟩
  ([ChunkData.IHDR h.data] ++ there .beforePalette ++ palette ++ transparency ++ there .beforeData ++ parts ++ there .afterData ++ [ChunkData.IEND ⟨⟩]).map
    (chunkWith h.type.colorType)

/-- The datastream of an image: "The PNG datastream consists of a PNG signature (see 5.2 PNG signature) followed by a sequence of chunks" (§4.8.1). -/
def Image.encode (image : Image) (encoder : Encoder) (others : List ChunkData := []) : ByteArray :=
  datastream.write (image.chunks encoder others).toArray

/-- What records the depths of an image, where it needs that: "the reference image sample depths can be recorded in the PNG datastream" (§4.4.5). -/
def Represented.significant? (r : Represented) : Option sBIT :=
  let h := r.image.header
  let d := r.depths
  if d = ⟨h.sampleDepth, h.sampleDepth, h.sampleDepth, h.sampleDepth⟩ then none
  else match h.type with
    | .greyscale => some (.colorType0 d.red)
    | .truecolor | .indexedColor => some (.colorTypes2And3 d.red d.green d.blue)
    | .greyscaleWithAlpha => some (.colorType4 d.red d.alpha)
    | .truecolorWithAlpha => some (.colorType6 d.red d.green d.blue d.alpha)

/-- The datastream of an image with its depths. -/
def Represented.encode (r : Represented) (encoder : Encoder) : ByteArray := r.image.encode encoder (r.significant?.map ChunkData.sBIT).toList

/-- The chunks for the color space sRGB, with those for decoders that do not know it. "If it is known that the image samples conform to the sRGB specification [SRGB], encoders are strongly encouraged to
write the sRGB chunk without performing additional gamma handling." (§12.1) -/
def srgbChunks (intent : RenderingIntent) : List ChunkData := [.sRGB ⟨intent.value⟩, .gAMA sRGB.gAMA, .cHRM sRGB.cHRM]

end Images.Png
