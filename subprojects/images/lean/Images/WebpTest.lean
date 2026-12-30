import Images.Webp.Check
import Images.Webp.Encode

/-!
# WebP files, made and read again (spec 066 FR4)

Lossless images by several plans, alpha values by each filter, files of each layout, animations, and files that break a rule.
-/

namespace Images.WebpTest

open Images.Webp
open Images.Gen.Webp (ANIM ANMF VP8X valueRanges distanceMap)

/-- An image with many colors, runs, and transparency, or with only a few colors. -/
def picture (width height : Nat) (colors : Nat := 0) : Picture :=
  { width, height, pixels := .ofFn fun i : Fin (width * height) =>
    let (x, y) := (i.val % width, i.val / width)
    if colors = 0 then argb (if x < 3 then 0 else 255) (x * 7 + y).toUInt8 (y * 3).toUInt8 (if y % 4 = 0 then 9 else (x * y).toUInt8)
    else let k := (x * x + 3 * y) % colors; argb 255 (k * 40).toUInt8 k.toUInt8 (255 - k).toUInt8 }

/-- Whether an image comes back from its lossless data by a plan. -/
def returns (p : Picture) (plan : Plan) : Bool := match p.lossless plan with
  | some data => match Images.Webp.lossless data with
    | .ok q => q.pixels = p.pixels && q.width = p.width && q.height = p.height && q.stopped.isNone && q.rows = p.height
    | .error _ => false
  | none => false

/-- spec 066 FR4: "The lossless format stores and restores the pixel values exactly" (§3.1), by every transform alone and in several orders, with a color cache of every size, with prefix codes for blocks, and without copies. -/
def images_come_back : Bool :=
  let (p, few) := (picture 21 14, picture 21 14 5)
  let elements : Array ColorTransformElement := .ofFn fun i : Fin 24 => ⟨(i.val * 37).toUInt8, 200, (i.val * 11).toUInt8⟩
  returns p {} && returns p { transforms := [] } && returns p { transforms := [], copies := false } && returns p { transforms := [.predictor 2] } && returns p { transforms := [.color 2 elements] } &&
    returns p { transforms := [.predictor 3, .color 2 elements, .subtractGreen], cacheBits := 6 } && returns p { transforms := [.subtractGreen, .color 2 elements, .predictor 3] } &&
    (List.range 11).all (fun k => returns p { cacheBits := k + 1 } && returns few { transforms := [], cacheBits := k + 1, copies := false }) &&
    returns p { transforms := [], groups := some (3, #[0, 2, 1, 1, 0, 3]), cacheBits := 3 } && returns (picture 1 1) {} && returns (picture 1 9) {} && returns (picture 9 1) {} &&
    [2, 3, 5, 16, 17, 200].all (fun colors => returns (picture 21 14 colors) { transforms := [.colorIndexing] } && returns (picture 21 14 colors) { transforms := [.predictor 2, .colorIndexing] } &&
      returns (picture 21 14 colors) { transforms := [.colorIndexing, .predictor 2] })
#guard images_come_back

/-- spec 066 FR4: each of the 14 modes predicts from the pixels that are known, at the edges, too. -/
def modes_come_back : Bool := (List.range 14).all fun mode => returns (picture 13 9) { transforms := [.predictor 2 (some (.replicate 12 mode))] }
#guard modes_come_back

/-- spec 066 FR4: the functions of §3.5 with numbers that show how they round and where they stop. -/
def functions_are_the_ones_of_the_text : Bool :=
  average2 0x01ff0307 0x02ff0409 = 0x01ff0308 && select 0xff102030 0xff302010 0xff202020 = 0xff302010 && select 0xff102030 0xff112030 0xff112030 = 0xff102030 && select 0 0xff000000 0 = 0xff000000 &&
    clampAddSubtractFull 0xf0100000 0x20100000 0x10300000 = 0xff000000 && clampAddSubtractHalf 0x05000000 0x08000000 = 0x04000000 && clampAddSubtractHalf 0xfe000000 0x00000000 = 0xff000000 &&
    colorTransformDelta 32 5 = 5 && colorTransformDelta 224 5 = 251 && colorTransformDelta 255 1 = 255 && colorTransformDelta 128 128 = 0 && addGreenToBlueAndRed 0xff01ff02 = 0xff00ff01
#guard functions_are_the_ones_of_the_text

/-- spec 066 FR4: a prefix code with its bits has the values that table 4 prints, but for the first one of code 23: 3072 is the last value of code 22 (`docs/spec-issues/rfc9649-value-range.md`). `prefixOf` takes them back. -/
def values_are_those_of_table_4 : Bool :=
  (valueRanges.all fun (first, last, code, bits) =>
    let (extra_bits, offset) := prefixValue code
    extra_bits = bits && offset + 2 ^ bits - 1 = last && (offset = first || code = 23 && first = 3072 && offset = 3073)) &&
    [1, 2, 4, 5, 6, 7, 3072, 3073, 4096, 1048576].all fun value =>
      let (code, bits, extra) := prefixOf value
      let (extra_bits, offset) := prefixValue code
      extra_bits = bits && offset + extra = value && extra < 2 ^ bits
#guard values_are_those_of_table_4

/-- spec 066 FR4: "the distance code 1 indicates an offset of (0, 1) for the neighboring pixel", "the distance code 3 indicates the top-left pixel", and those above 120 are distances. None is less than 1. -/
def distances_name_neighbors : Bool :=
  distanceOf 100 1 = 100 && distanceOf 100 2 = 1 && distanceOf 100 3 = 101 && distanceOf 100 4 = 99 && distanceOf 100 121 = 1 && distanceOf 100 130 = 10 && distanceOf 1 4 = 1 && distanceOf 3 (distanceMap.size) = 29
#guard distances_name_neighbors

/-- spec 066 FR4, FR9: data that are wrong, or that end early, say why, and what is there of an image is there: its whole rows. -/
def wrong_data_say_why : Bool :=
  let p := picture 21 14
  let why (data : ByteArray) : Option Wrong := match Images.Webp.lossless data with | .error (.inl why) => some why | .ok q => q.stopped | _ => none
  match p.lossless { transforms := [] } with
  | none => false
  | some data =>
    let cut := data.extract 0 (data.size - 60)
    why data = none && why ⟨#[0x30]⟩ = some .signature && why ⟨#[0x2f, 0, 0]⟩ = some .end && why ⟨#[0x2f, 0, 0, 0, 0x20]⟩ = some (.version 1) && why cut = some .end &&
      (match Images.Webp.lossless cut with | .ok q => 0 < q.rows && q.rows < 14 && q.pixels.size = p.pixels.size && q.pixels.take (21 * q.rows) = p.pixels.take (21 * q.rows) | .error _ => false) &&
      (match Images.Webp.lossless data { side := some 20 } with | .error (.inr .side) => true | _ => false) &&
      -- Two transforms of one type, and a color cache with 0 bits.
      why (((((({} : Written).number 8 0x2f).number 32 0).number 3 0b101).number 3 0b101).finish) = some .transformTwice && why ((({} : Written).number 8 0x2f).number 32 0 |>.number 6 0b10 |>.finish) = some (.cacheBits 0)
#guard wrong_data_say_why

/-- spec 066 FR4: alpha values come back by each filtering method, compressed or not, and each is predicted as §2.7.1.2 says: from the left, from above, or from both, clipped. -/
def alpha_values_come_back : Bool :=
  let values : ByteArray := ⟨.ofFn fun i : Fin 35 => (i.val * i.val * 5).toUInt8⟩
  ((List.range 4).all fun method => [false, true].all fun isCompressed => match alphaChunk values 7 5 method isCompressed with
    | some alpha => (alphaValues alpha 7 5).toOption = some (values, none)
    | none => false) &&
    unfiltered 1 2 2 ⟨#[1, 2, 3, 4]⟩ = ⟨#[1, 3, 4, 8]⟩ && unfiltered 2 2 2 ⟨#[1, 2, 3, 4]⟩ = ⟨#[1, 3, 4, 7]⟩ && unfiltered 3 2 2 ⟨#[1, 2, 3, 4]⟩ = ⟨#[1, 3, 4, 10]⟩ && unfiltered 3 2 2 ⟨#[1, 200, 200, 4]⟩ = ⟨#[1, 201, 201, 3]⟩ &&
    -- Of three rows only one and a half are there, and the picture has as many.
    (let alpha (method : Nat) : Images.Gen.Webp.ALPH := { reserved := 0, preprocessing := 0, filteringMethod := 1, compressionMethod := method, alphaBitstream := ⟨#[1, 2, 3]⟩ }
    (alphaValues (alpha 0) 2 3).toOption = some (⟨#[1, 3]⟩, some .end) && (match alphaValues (alpha 2) 2 3 with | .error .alpha => true | _ => false) &&
      (let p := Picture.withAlpha { width := 2, height := 3, pixels := .replicate 6 0xff123456 } ⟨#[1, 3]⟩ (some .end); p.rows = 1 && p.pixels = #[0x01123456, 0x03123456, 0, 0, 0, 0]))
#guard alpha_values_come_back

/-- The image data of a picture. -/
def dataOf (p : Picture) : ImageData := { isLossless := true, bitstream := (p.lossless {}).getD .empty }

def features (width height : Nat) : VP8X :=
  { reserved := 0, iccProfile := false, alpha := true, exifMetadata := false, xmpMetadata := false, animation := false, reserved2 := false, reserved3 := 0, canvasWidthMinusOne := width - 1, canvasHeightMinusOne := height - 1 }

/-- A frame of one color. -/
def frameOf (x y width height : Nat) (color : UInt32) (overwrites disposes : Bool) : ANMF × ImageData :=
  ({ frameX := x, frameY := y, frameWidthMinusOne := width - 1, frameHeightMinusOne := height - 1, frameDuration := 10 * (x + 1), reserved := 0, blendingMethod := overwrites, disposalMethod := disposes, frameData := .empty },
    dataOf { width, height, pixels := .replicate (width * height) color })

/-- spec 066 FR4: files of the simple and of the extended layout are read as they were written, with chunks that nobody knows in their places, and show their picture. -/
def files_come_back : Bool :=
  let p := picture 5 4
  let still : File := { features := some (features 5 4), profile := some ⟨#[1, 2, 3]⟩, still := some (dataOf p), exif := some ⟨#[4]⟩, xmp := some .empty, unknown := #[⟨"abcd".toUTF8, ⟨#[5]⟩⟩, ⟨"ABCD".toUTF8, .empty⟩] }
  (p.file.bind fun data => ((read data).toOption.bind (·.picture.toOption)).map (·.pixels)) = some p.pixels &&
    match still.write with
    | none => false
    | some data => match read data with
      | .error _ => false
      | .ok f => f.profile = still.profile && f.exif = still.exif && f.xmp = still.xmp && f.unknown = still.unknown && f.still = still.still && f.problems = [] && data.size % 2 = 0 && f.write = some data &&
        f.features.map (fun x => (x.iccProfile, x.exifMetadata, x.xmpMetadata, x.animation)) = some (true, true, true, false) && (f.picture.toOption.map (·.pixels)) = some p.pixels
#guard files_come_back

/-- spec 066 FR4, FR12: a frame is drawn at twice its place over the canvas or in the place of what is there, and its rectangle is disposed of before the next one. The canvas begins with the background color, or with another one. -/
def animations_are_drawn : Bool :=
  let (red, half) := (0xffff0000, 0x800000ff)
  let f : File := {
    features := some { features 4 2 with animation := true }, animation := some { backgroundColor := 0xff00ff00, loopCount := 3 }
    frames := #[frameOf 0 0 2 2 red true true, frameOf 1 0 1 1 half false false, frameOf 0 0 1 1 half true false] }
  let seen (color : Option UInt32) : Option (Option Nat × List (Nat × List UInt32)) := do
    let a ← (← (read (← f.write)).toOption).play color |>.toOption
    return (a.plays, a.shown.toList.map fun one => (one.duration, one.canvas.pixels.toList.take 4))
  let green := 0xff00ff00
  seen none = some (some 3, [(10, [red, red, green, green]), (20, [green, green, 0xff007f80, green]), (10, [half, green, 0xff007f80, green])]) &&
    seen (some 0) = some (some 3, [(10, [red, red, 0, 0]), (20, [0, 0, half, 0]), (10, [half, 0, half, 0])])
#guard animations_are_drawn

/-- spec 066 FR4: "blend.A = src.A + dst.A * (1 - src.A / 255)", and 0 for the colors where that is 0. -/
def pixels_are_blended : Bool :=
  blend none 0xff123456 0x80ffffff = 0xff123456 && blend none 0 0x80ff0040 = 0x80ff0040 && blend none 0x00123456 0x00ffffff = 0 && blend none 0x80ff0000 0xff0000ff = 0xff80007f && blend none 0x80ff0000 0x800000ff = 0xc0aa0055
#guard pixels_are_blended

/-- spec 066 FR4, FR9: chunks out of their order, without an image, or too short are refused, a file that is cut says so, and what follows the size of the file is not looked at. Metadata may stand anywhere. -/
def files_say_what_is_wrong : Bool :=
  let p := picture 5 4
  let vp8l := Chunk.of .VP8L (dataOf p).bitstream
  let vp8x (animation : Bool := false) := Chunk.of .VP8X (VP8X.layout.write { features 5 4 with animation })
  let (exif, icc) := (Chunk.of .EXIF ⟨#[1]⟩, Chunk.of .ICCP ⟨#[2]⟩)
  let why (chunks : List Chunk) : Option Unreadable := match read (chunkFile.write chunks.toArray) with | .error why => some why | .ok _ => none
  why [vp8x, exif, icc, vp8l] = none && why [vp8x, vp8l, icc] = some .order &&
    -- An 'ANIM' chunk "MUST be ignored" without its flag, wherever it stands.
    (let anim := Chunk.of .ANIM ⟨.replicate 6 0⟩; why [vp8x, vp8l, anim] = none && (read (chunkFile.write #[vp8x, anim, icc, vp8l])).toOption.map (fun f => (f.profile, f.ignored)) = some (some ⟨#[2]⟩, #[anim])) && why [vp8x] = some .noImage && why [] = some .noImage && why [exif] = some .order && why [vp8x true, vp8l] = some .order && why [vp8x true, .of .ANIM ⟨.replicate 6 0⟩] = some .noImage &&
    why [.of .VP8X ⟨#[0]⟩, vp8l] = some (.short .VP8X) && why [vp8x, .of .ANIM ⟨#[0]⟩, vp8l] = none && (match read "RIFF".toUTF8 with | .error .noWebp => true | _ => false) &&
    (match p.file with
    | none => false
    | some data => (read (data ++ ⟨#[1, 2]⟩)).toOption.map (·.isCut) = some false && (read (data.extract 0 (data.size - 9))).toOption.map (·.isCut) = some true)
#guard files_say_what_is_wrong

/-- spec 066 FR4: what breaks a rule of the text, but not so that nobody could read the file, has its name. -/
def files_break_rules : Bool :=
  let p := picture 5 4
  let opaque_ : Picture := { width := 5, height := 4, pixels := .replicate 20 0xff000000 }
  let f : File := { features := some (features 5 4), still := some (dataOf p) }
  let alpha : ImageData := { dataOf p with alpha := alphaChunk ⟨.replicate 20 7⟩ 5 4 }
  f.problems = [] && { f with features := some { features 5 4 with reserved3 := 1, iccProfile := true } }.problems = [.reserved, .flag .ICCP] && { f with isCut := true }.problems = [.cut] &&
    { f with still := some alpha }.problems = [.alphaOfLossless] && { f with still := some (dataOf opaque_) }.problems = [.flag .ALPH] && { f with animation := some { backgroundColor := 0, loopCount := 0 } }.problems = [.flag .ANIM] &&
    { f with features := some (features 6 4) }.problems = [.size] &&
    -- An alpha chunk whose values are all 255: the flag for transparency may be there or not.
    (let data := { dataOf opaque_ with alpha := alphaChunk ⟨.replicate 20 255⟩ 5 4 }; [true, false].all fun flag => { f with features := some { features 5 4 with alpha := flag }, still := some data }.problems = [.alphaOfLossless])
#guard files_break_rules

/-- spec 066 FR4, FR14: a file is only written when its layout has room for all of its parts: a simple one is one chunk, and frames need an 'ANIM' chunk. -/
def files_have_room : Bool :=
  let simple : File := { still := some (dataOf (picture 5 4)) }
  let frames := #[frameOf 0 0 1 1 0xff000000 true true]
  let extended : File := { features := some (features 5 4) }
  simple.write.isSome && { simple with profile := some .empty }.write.isNone && { simple with exif := some .empty }.write.isNone && { simple with unknown := #[default] }.write.isNone && { simple with frames }.write.isNone && ({} : File).write.isNone &&
    { simple with still := simple.still.map fun (d : ImageData) => { d with alpha := alphaChunk ⟨.replicate 20 7⟩ 5 4 } }.write.isNone && extended.write.isNone && { extended with frames }.write.isNone && { extended with animation := some ⟨0, 0⟩ }.write.isNone &&
    { extended with frames, animation := some ⟨0, 0⟩ }.write.isSome && { extended with still := simple.still }.write.isSome
#guard files_have_room

/-- spec 066 FR4: "a single padding byte -- which MUST be 0" (§2.3), "The file SHOULD NOT contain any data after the data specified by _File Size_." (§2.4), "There SHOULD be at most one such chunk." (§2.7.1.5), and chunks of an animation in a
still image: they are read all the same, and named. A chunk within a frame can be cut, too. -/
def bytes_break_rules : Bool :=
  let p := picture 5 4
  let image := Chunk.of .VP8L (dataOf p).bitstream
  let vp8x (animation : Bool := false) := Chunk.of .VP8X (VP8X.layout.write { features 5 4 with animation, exifMetadata := !animation, alpha := !animation })
  let anim := Chunk.of .ANIM (ANIM.layout.write { backgroundColor := 0, loopCount := 0 })
  let bytes (chunks : List Chunk) : ByteArray := chunkFile.write chunks.toArray
  let what (data : ByteArray) : Option (List Problem) := (problems data).toOption
  let still := bytes [vp8x, image, .of .EXIF ⟨#[1]⟩]
  let frame := frameOf 0 0 1 1 0xff000000 true true
  let framed (data : ByteArray) : ByteArray := bytes [vp8x true, anim, .of .ANMF (ANMF.layout.write { frame.1 with frameData := data })]
  let own := Chunk.layout.write (.of .VP8L frame.2.bitstream)
  what still = some [] && what (still ++ ⟨#[0]⟩) = some [.layout] && what (Compression.setByte still (still.size - 1) 7) = some [.layout] &&
    what (bytes [vp8x, anim, image, .of .EXIF ⟨#[1]⟩, .of .EXIF ⟨#[2]⟩]) = some [.ignored "EXIF".toUTF8, .ignored "ANIM".toUTF8] && what (bytes [image, .of .EXIF .empty]) = some [.ignored "EXIF".toUTF8] &&
    what (framed own) = some [] && what (framed (own ++ own)) = some [.ignored "VP8L".toUTF8] && what (framed (own ++ "abcd".toUTF8 ++ ⟨#[9, 0, 0, 0, 1]⟩)) = some [.cut] &&
    -- The padding within a frame, and chunks that nobody knows on both sides of its image: they are written again, in their order.
    what (framed (own ++ "abcd".toUTF8 ++ ⟨#[1, 0, 0, 0, 5, 0]⟩)) = some [] && what (framed (own ++ "abcd".toUTF8 ++ ⟨#[1, 0, 0, 0, 5, 9]⟩)) = some [.layout] &&
    (let one (name : String) : Chunk := ⟨name.toUTF8, ⟨#[1, 2]⟩⟩
    let f := (read (framed (Chunk.layout.write (one "abcd") ++ own ++ Chunk.layout.write (one "efgh")))).toOption
    f.map (·.frames.map (·.2.unknown)) = some #[#[one "abcd", one "efgh"]] && (f.bind (·.write)) = some (framed (own ++ Chunk.layout.write (one "abcd") ++ Chunk.layout.write (one "efgh"))))
#guard bytes_break_rules

end Images.WebpTest
