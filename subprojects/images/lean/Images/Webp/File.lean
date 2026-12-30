import Images.Gen.Webp.Chunks

/-!
# A WebP file as its chunks (RFC 9649 §2)

"The WebP file format is based on the RIFF [RIFF-spec] document format. The basic element of a RIFF file is a _chunk_." (§2.3) `File.layout` is the form of a whole file, whose bytes are exactly those that it writes. `read` takes what other
programs write, too: files that end early, and padding that is not 0.
-/

namespace Images.Webp

open Raster
open Images.Gen.Webp

/-- A chunk. -/
structure Chunk where
  /-- "ASCII four-character code used for chunk identification." -/
  fourCC : ByteArray
  payload : ByteArray
deriving Repr, DecidableEq, Inhabited

/-- The one with a type of the text. "This means 'aaaa' (0x61616161) and 'AAAA' (0x41414141) are treated as different FourCCs." (§2.2) -/
def Chunk.type? (c : Chunk) : Option ChunkType := chunkTypes.find? fun type => type.fourCC.toUTF8 = c.fourCC

def Chunk.of (type : ChunkType) (payload : ByteArray) : Chunk := ⟨type.fourCC.toUTF8, payload⟩

/-- "If _Chunk Size_ is odd, a single padding byte -- which MUST be 0 to conform with RIFF [RIFF-spec] -- is added." -/
def padding (size : Nat) : Layout .own Unit := if size % 2 = 1 then .exactly ⟨#[0]⟩ else .nothing

/-- "Chunk Size: 32 bits (_uint32_) The size of the chunk in bytes, not including this field, the chunk identifier, or padding." -/
def Chunk.layout : Layout .own Chunk :=
  .map (.pair (.bytes 4) <| .counted (.little 4) (fun size => .before (.bytes size) (padding size)) (·.size) fun _ _ h => of_decide_eq_true (Bool.and_eq_true_iff.1 h).1)
    (fun (fourCC, payload) => ⟨fourCC, payload⟩) fun x => (x.fourCC, x.payload)

/-- What stands behind the size of a file: "The ASCII characters 'W', 'E', 'B', 'P'", and the chunks. -/
def chunksLayout : Layout .rest (Array Chunk) := .behind (.exactly "WEBP".toUTF8) (.many Chunk.layout)

/-- A whole file: "A WebP file MUST begin with a RIFF header with the FourCC 'WEBP'. The file size in the header is the total size of the chunks that follow plus 4 bytes for the 'WEBP' FourCC." (§2.4) -/
def chunkFile : Layout .own (Array Chunk) :=
  .behind (.exactly "RIFF".toUTF8) <| .counted (.little 4) (fun size => .sized size chunksLayout) (fun x => (chunksLayout.write x).size)
    fun _ _ h => of_decide_eq_true (Bool.and_eq_true_iff.1 h).2

/-- The chunks from byte `i` on up to `stop`, and whether the last one ends there early. Whatever the padding is, it is passed over. -/
def readChunks (data : ByteArray) (stop : Nat) : (fuel i : Nat) → (out : Array Chunk) → Array Chunk × Bool
  | 0, _, out => (out, false)
  | fuel + 1, i, out =>
    if stop ≤ i then (out, false)
    else match (Layout.pair (.bytes 4) (.little 4)).read data i stop with
      | none => (out, true)
      | some ((fourCC, size), i) =>
        let out := out.push { fourCC, payload := data.extract i (min stop (i + size)) }
        if stop < i + size then (out, true) else readChunks data stop fuel (i + size + size % 2) out

/-- The chunks of a file, and whether it is cut: it ends before the size that its header says, or its last chunk does. "The file SHOULD NOT contain any data after the data specified by _File Size_. Readers MAY parse such files, ignoring the
trailing data." (§2.4) None is no WebP file. -/
def chunksOf? (data : ByteArray) : Option (Array Chunk × Bool) := do
  let ((_, size, _), i) ← (Layout.pair (.exactly "RIFF".toUTF8) <| .pair (.little 4) (.exactly "WEBP".toUTF8)).read data 0 data.size
  let stop := min data.size (8 + size)
  let (chunks, isCut) := readChunks data stop (stop - i + 1) i #[]
  return (chunks, isCut || data.size < 8 + size)

/-! ## What the chunks are (§2.5 to §2.7) -/

/-- What is wrong with the chunks of a file, so that nobody can say what its image is. -/
inductive Unreadable where
  /-- It does not begin with a RIFF header with the FourCC 'WEBP'. -/
  | noWebp
  /-- It has no image data. -/
  | noImage
  /-- A chunk whose data have a form is too short for it. -/
  | short (type : ChunkType)
  /-- "Readers SHOULD fail when chunks necessary for reconstruction and color correction are out of order." (§2.7) -/
  | order
  /-- "The product of _Canvas Width_ and _Canvas Height_ MUST be at most 2^32 - 1." (§2.7) -/
  | canvas
deriving Repr, DecidableEq

/-- The image data of a still image or of a frame: "An optional alpha subchunk", "A bitstream subchunk" (§2.7), and in a frame "An optional list of unknown chunks" (§2.7.1.1). -/
structure ImageData where
  alpha : Option ALPH := none
  /-- Whether the bitstream is a 'VP8L' chunk, and not a 'VP8 ' chunk (§2.7.1.3). -/
  isLossless : Bool
  bitstream : ByteArray
  unknown : Array Chunk := #[]
deriving Repr, DecidableEq, Inhabited

/-- A file by its layouts: the two simple ones, with nothing but image data, and the extended one. -/
structure File where
  /-- "A 'VP8X' Chunk with information about features used in the file", which makes the layout the extended one. -/
  features : Option VP8X := none
  /-- "An optional 'ICCP' Chunk with a color profile." -/
  profile : Option ByteArray := none
  /-- "An optional 'ANIM' Chunk with animation control data." -/
  animation : Option ANIM := none
  /-- The frames of an animated image. -/
  frames : Array (ANMF × ImageData) := #[]
  /-- The image data of a still image. -/
  still : Option ImageData := none
  /-- "An optional 'EXIF' Chunk with Exif metadata." -/
  exif : Option ByteArray := none
  /-- "An optional 'XMP ' Chunk with XMP metadata." -/
  xmp : Option ByteArray := none
  /-- "An optional list of unknown chunks", in their order. -/
  unknown : Array Chunk := #[]
  /-- Chunks that a reader does not look at: a second one where there should be one at most, those of an animation in a file whose flags speak of none, and what stands behind the image of a simple layout or of a frame. -/
  ignored : Array Chunk := #[]
  /-- Whether the file ends early, or a chunk of it before its size. -/
  isCut : Bool := false
deriving Repr, Inhabited

/-- Image data from the first of some chunks on, and the chunks behind them: an alpha chunk that may be there, and a bitstream. -/
def imageData? : List Chunk → Except Unreadable (ImageData × List Chunk)
  | [] => .error .noImage
  | c :: rest => match c.type? with
    | some .VP8 => .ok ({ isLossless := false, bitstream := c.payload }, rest)
    | some .VP8L => .ok ({ isLossless := true, bitstream := c.payload }, rest)
    | some .ALPH => match ALPH.layout.of c.payload with
      | none => .error (.short .ALPH)
      | some alpha =>
        -- Unknown chunks may stand between the two.
        let (unknown, rest) := rest.span (·.type?.isNone)
        match rest with
        | c :: rest => match c.type? with
          | some .VP8 => .ok ({ alpha := some alpha, isLossless := false, bitstream := c.payload, unknown := unknown.toArray }, rest)
          | some .VP8L => .ok ({ alpha := some alpha, isLossless := true, bitstream := c.payload, unknown := unknown.toArray }, rest)
          | _ => .error .order
        | [] => .error .noImage
    | _ => .error .order

/-- The chunks that are needed for reconstruction and color correction. "Metadata (Section 2.7.1.5) and unknown chunks (Section 2.7.1.6) MAY appear out of order." (§2.7) -/
def Chunk.isNeeded (c : Chunk) : Bool := match c.type? with
  | none | some .EXIF | some .XMP => false
  | _ => true

/-- The frame of an 'ANMF' chunk, whose data are chunks with their padding themselves (the last note of §2.7.1.1); and those of them that nobody looks at, and whether the last one is cut. -/
def frame? (c : Chunk) : Except Unreadable ((ANMF × ImageData) × List Chunk × Bool) := do
  let some own := ANMF.layout.of c.payload | throw (.short .ANMF)
  let (chunks, isCut) := readChunks own.frameData own.frameData.size (own.frameData.size + 1) 0 #[]
  -- Unknown chunks may stand in front of the image, too.
  let (first, chunks) := chunks.toList.span (·.type?.isNone)
  let (data, rest) ← imageData? chunks
  let (last, ignored) := rest.partition (·.type?.isNone)
  return ((own, { data with unknown := first.toArray ++ data.unknown ++ last.toArray }), ignored, isCut)

/-- A file from its chunks. "There SHOULD be at most one such chunk. If there are more such chunks, readers MAY ignore all except the first one." (§2.7.1.4, §2.7.1.5) "If the _Animation_ flag is not set and this chunk is present, it MUST be
ignored." (§2.7.1.1, of 'ANIM') What stands behind the chunk of a simple layout is ignored, too. -/
def File.of (chunks : List Chunk) (isCut : Bool := false) : Except Unreadable File := do
  let first :: rest := chunks | throw .noImage
  if first.type? ≠ some .VP8X then
    let (still, _) ← imageData? [first]
    return { still := some still, ignored := rest.toArray, isCut }
  -- "Future specifications may add more fields. Unknown fields MUST be ignored." (§2.7) They would stand behind the others.
  let some (features, _) := VP8X.layout.read first.payload 0 first.payload.size | throw (.short .VP8X)
  if 2 ^ 32 ≤ (features.canvasWidthMinusOne + 1) * (features.canvasHeightMinusOne + 1) then throw .canvas
  let ofType (type : ChunkType) : List Chunk := rest.filter (·.type? = some type)
  let (exif, xmp) := (ofType .EXIF, ofType .XMP)
  let needed := rest.filter fun c => c.isNeeded && (features.animation || c.type? ≠ some .ANIM && c.type? ≠ some .ANMF)
  let (profile, needed) := needed.span (·.type? = some .ICCP)
  let (animation, needed) := needed.span (·.type? = some .ANIM)
  let ignored := exif.drop 1 ++ xmp.drop 1 ++ profile.drop 1 ++ (if features.animation then animation.drop 1 else ofType .ANIM ++ ofType .ANMF)
  let first (chunks : List Chunk) : Option ByteArray := chunks.head?.map Chunk.payload
  let file : File := { features := some features, profile := first profile, exif := first exif, xmp := first xmp, unknown := (rest.filter (·.type?.isNone)).toArray, ignored := ignored.toArray, isCut }
  if features.animation then
    let some control := animation.head? | throw .order
    let some (control, _) := ANIM.layout.read control.payload 0 control.payload.size | throw (.short .ANIM)
    let (frames, needed) := needed.span (·.type? = some .ANMF)
    if !needed.isEmpty then throw .order
    if frames.isEmpty then throw .noImage
    let frames ← frames.mapM frame?
    return { file with
      animation := some control, frames := (frames.map (·.1)).toArray, ignored := file.ignored ++ (frames.flatMap (·.2.1)).toArray, isCut := isCut || frames.any (·.2.2) }
  else
    let (still, needed) ← imageData? needed
    if !needed.isEmpty then throw .order
    return { file with still := some still }

/-- The file that some bytes are. -/
def read (data : ByteArray) : Except Unreadable File := match chunksOf? data with
  | none => .error .noWebp
  | some (chunks, isCut) => File.of chunks.toList isCut

/-- "The actual canvas width is 1 + Canvas Width Minus One." "The actual canvas height is 1 + Canvas Height Minus One." (§2.7) None has a file with a simple layout: its bitstream says how large the canvas is (§2.5, §2.6). -/
def File.canvas? (f : File) : Option (Nat × Nat) := f.features.map fun x => (x.canvasWidthMinusOne + 1, x.canvasHeightMinusOne + 1)

/-! ## Writing -/

/-- The chunks of image data. -/
def ImageData.chunks (d : ImageData) : List Chunk :=
  (d.alpha.map fun alpha => Chunk.of .ALPH (ALPH.layout.write { alpha with reserved := 0 })).toList ++ [.of (if d.isLossless then .VP8L else .VP8) d.bitstream] ++ d.unknown.toList

/-- The chunks of a file: 'VP8X', 'ICCP', 'ANIM', the image data, 'EXIF', 'XMP ' and the unknown ones, in this order. The flags of the 'VP8X' chunk say what is there, all but that for transparency, which the images say, and reserved bits are 0.
"Writers SHOULD preserve them in their original order" (§2.7.1.6), those that nobody knows. -/
def File.chunks (f : File) : List Chunk :=
  let images := f.still.elim [] ImageData.chunks ++ f.frames.toList.map fun (own, data) =>
    .of .ANMF (ANMF.layout.write { own with reserved := 0, frameData := data.chunks.foldl (fun out c => out ++ Chunk.layout.write c) .empty })
  match f.features with
  | none => images
  | some features =>
    let features := { features with
      reserved := 0, iccProfile := f.profile.isSome, exifMetadata := f.exif.isSome, xmpMetadata := f.xmp.isSome, animation := f.animation.isSome, reserved2 := false, reserved3 := 0 }
    let one (type : ChunkType) (payload : Option ByteArray) : List Chunk := (payload.map (Chunk.of type)).toList
    [.of .VP8X (VP8X.layout.write features)] ++ one .ICCP f.profile ++ one .ANIM (f.animation.map ANIM.layout.write) ++ images ++ one .EXIF f.exif ++ one .XMP f.xmp ++ f.unknown.toList

/-- Whether a layout has room for all parts of a file. A simple one is a 'VP8 ' or a 'VP8L' chunk and nothing else (§2.5, §2.6). An extended one has an image, or frames with an 'ANIM' chunk: "This chunk MUST appear if the _Animation_ flag in the
'VP8X' Chunk is set." (§2.7.1.1) -/
def File.hasLayout (f : File) : Bool := match f.features with
  | none => f.still.any (fun d => d.alpha.isNone && d.unknown.isEmpty) && f.frames.isEmpty && f.animation.isNone && f.profile.isNone && f.exif.isNone && f.xmp.isNone && f.unknown.isEmpty
  | some _ => if f.animation.isSome then !f.frames.isEmpty && f.still.isNone else f.frames.isEmpty && f.still.isSome

/-- The bytes of a file, or none when no layout has room for its parts, or when something is too large for its field, or all of it: "The maximum value of this field is 2^32 minus 10 bytes, and thus the size of the whole file is at most 4 GiB minus 2
bytes." (§2.4) -/
def File.write (f : File) : Option ByteArray :=
  let chunks := f.chunks.toArray
  let isRight := f.hasLayout && f.features.all VP8X.layout.fits && f.animation.all ANIM.layout.fits && f.frames.all fun (own, _) => ANMF.layout.fits own
  if isRight && chunkFile.fits chunks && (chunksLayout.write chunks).size ≤ 2 ^ 32 - 10 then some (chunkFile.write chunks) else none

end Images.Webp
