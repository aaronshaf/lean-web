import Raster.Bitmap

/-!
# Pictures in memory, by hand
-/

namespace Raster.BitmapTest

open Raster

/-- One pixel of a format with these bytes: the channels that it has, with what they stand for. -/
def channels (format : PixelFormat) (bytes : List UInt8) : Option (List (Channel × Option Rat)) :=
  (Plane.of? 1 1 format ⟨bytes.toArray⟩).map fun p => p.format.parts.map fun part => (part.channel, p.value? 0 0 part.channel)

/-- spec 065 FR11: the bytes of `ImageData`: four numbers in the order of red, green, blue and alpha, of 8 bits or as half floats (HTML §8.11.1). -/
theorem image_data_is_read :
    channels .rgba8 [255, 51, 0, 127] = some [(.red, some 1), (.green, some (1 / 5)), (.blue, some 0), (.alpha, some (127 / 255))] ∧
    channels .rgbaFloat16 [0x00, 0x3C, 0x00, 0xC0, 0x01, 0x00, 0x00, 0x38] =
      some [(.red, some 1), (.green, some (-2)), (.blue, some (1 / 16777216)), (.alpha, some (1 / 2))] ∧
    -- An infinity is no number, and one byte more or less no pixel.
    channels .rgbaFloat16 [0, 0x7C, 0, 0, 0, 0, 0, 0] = some [(.red, none), (.green, some 0), (.blue, some 0), (.alpha, some 0)] ∧
    channels .rgba8 [1, 2, 3] = none ∧ channels .rgba8 [1, 2, 3, 4, 5] = none := by
  decide +kernel

/-- Formats of Skia, by its names, each with the bits that `SkColorType.h` gives to its channels, the highest ones first. -/
def skia : List (String × PixelFormat) :=
  let bits (of : List (Channel × Nat)) : PixelFormat := .packed (of.reverse.map fun (channel, bits) => (channel, .unorm bits))
  let wide (of : List (Channel × Nat)) (black white : Nat) : PixelFormat :=
    .packed (of.reverse.map fun (channel, bits) => (channel, if channel = .unused then .unorm bits else .extended bits black white))
  [("RGB_565", bits [(.red, 5), (.green, 6), (.blue, 5)]),
   ("ARGB_4444", bits [(.red, 4), (.green, 4), (.blue, 4), (.alpha, 4)]),
   ("RGBA_1010102", bits [(.alpha, 2), (.blue, 10), (.green, 10), (.red, 10)]),
   ("BGR_101010x", bits [(.unused, 2), (.red, 10), (.green, 10), (.blue, 10)]),
   ("BGR_101010x_XR", wide [(.unused, 2), (.red, 10), (.green, 10), (.blue, 10)] 384 894),
   ("RGBA_10x6", bits [(.alpha, 10), (.unused, 6), (.blue, 10), (.unused, 6), (.green, 10), (.unused, 6), (.red, 10), (.unused, 6)]),
   ("Alpha_8", .single .alpha), ("Gray_8", .single .gray)]

/-- spec 065 FR11: parts of a pixel that are no whole bytes, and a range that goes below 0 and above 1. -/
theorem packed_formats_are_read :
    let read (name : String) (bytes : List UInt8) := (skia.lookup name).bind (channels · bytes)
    read "RGB_565" [0x1F, 0xF8] = some [(.blue, some 1), (.green, some 0), (.red, some 1)] ∧
    read "RGB_565" [0xE0, 0x07] = some [(.blue, some 0), (.green, some 1), (.red, some 0)] ∧
    read "ARGB_4444" [0x3F, 0x05] = some [(.alpha, some 1), (.blue, some (1 / 5)), (.green, some (1 / 3)), (.red, some 0)] ∧
    read "RGBA_1010102" [0xFF, 0x03, 0x00, 0x40] = some [(.red, some 1), (.green, some 0), (.blue, some 0), (.alpha, some (1 / 3))] ∧
    -- 384 is 0 and 894 is 1; the ends are those that `SkColorType.h` names, -0.752941 and 1.25098.
    read "BGR_101010x_XR" [0x80, 0xF9, 0x0D, 0x00] = some [(.blue, some 0), (.green, some 1), (.red, some (-384 / 510)), (.unused, some 0)] ∧
    read "BGR_101010x_XR" [0xFF, 0x03, 0x00, 0xC0] =
      some [(.blue, some (639 / 510)), (.green, some (-384 / 510)), (.red, some (-384 / 510)), (.unused, some 1)] := by
  decide +kernel

/-- spec 065 FR11: no format has two numbers in one place, or one that is not whole. -/
theorem formats_are_valid :
    (skia.all (·.2.isValid) ∧ videoFormats.all fun (_, planes) => planes.all (·.1.isValid)) ∧
    -- Two parts with a bit in common, one beyond the pixel, one without bits, and one whose numbers all stand for the same.
    ¬(PixelFormat.mk 2 [⟨.red, 0, .unorm 8⟩, ⟨.green, 7, .unorm 8⟩]).isValid ∧ ¬(PixelFormat.mk 1 [⟨.red, 1, .unorm 8⟩]).isValid ∧
    ¬(PixelFormat.mk 1 [⟨.red, 1, .unorm 0⟩]).isValid ∧ ¬(PixelFormat.mk 1 [⟨.red, 0, .extended 8 3 3⟩]).isValid ∧
    -- Ink, as some files have it: the largest number is for none.
    (PixelFormat.mk 1 [⟨.cyan, 0, .extended 8 255 0⟩]).isValid := by
  decide +kernel

/-- How many bytes each plane of a video frame has: those that `VideoFrame.allocationSize` adds up when nobody asks for a layout. -/
def sizes (name : String) (width height : Nat) : Option (List Nat) := (videoFormats.lookup name).map fun planes =>
  planes.map fun (format, across, down) => Picture.samples width across * Picture.samples height down * format.bytes

/-- spec 065 FR11: "An image in the NV12 pixel format that is 16 pixels wide and 10 pixels tall will be arranged like so in memory" (WebCodecs §9.9): ten rows of
16 bytes, and five more. Half a sample is a whole one: "rounded up to the nearest integer". Samples of more than 8 bits have two bytes. -/
theorem planes_of_video_frames :
    sizes "NV12" 16 10 = some [160, 80] ∧ sizes "I420" 5 3 = some [15, 6, 6] ∧ sizes "I422" 5 3 = some [15, 9, 9] ∧ sizes "I444" 5 3 = some [15, 15, 15] ∧
    sizes "I420AP10" 5 3 = some [30, 12, 12, 30] ∧ sizes "BGRX" 5 3 = some [60] ∧ sizes "I410" 5 3 = none ∧ videoFormats.length = 23 := by
  decide +kernel

/-- spec 065 FR11: the order in which the numbers of a pixel stand in memory: "the U and V samples, in that order" for the second plane of NV12, "Blue, Green, Red, and
an alpha value, present in this order" for BGRA (WebCodecs §9.9). -/
theorem channels_have_their_order :
    let order (name : String) : Option (List (List Channel)) := (videoFormats.lookup name).map (·.map fun (format, _) => format.parts.map (·.channel))
    order "NV12" = some [[.luma], [.blueChroma, .redChroma]] ∧ order "I420A" = some [[.luma], [.blueChroma], [.redChroma], [.alpha]] ∧
    order "I444" = some [[.luma], [.blueChroma], [.redChroma]] ∧
    order "RGBA" = some [[.red, .green, .blue, .alpha]] ∧ order "RGBX" = some [[.red, .green, .blue, .unused]] ∧
    order "BGRA" = some [[.blue, .green, .red, .alpha]] ∧ order "BGRX" = some [[.blue, .green, .red, .unused]] ∧
    PixelFormat.rgba16.parts.map (·.offset) = [0, 16, 32, 48] := by
  decide +kernel

/-- A picture of three pixels by two in I420, whose luma goes from 0 to 5. -/
def small : Picture :=
  let plane (channel : Channel) (width height : Nat) (first : Nat) : Plane := .build width height (.single channel) fun x y => [first + y * width + x]
  { width := 3, height := 2, alpha := .none, space := .unsaid, matrix := 1, isFull := some false
    planes := [{ plane := plane .luma 3 2 0 }, { plane := plane .blueChroma 2 1 100, across := 2, down := 2, first := none },
      { plane := plane .redChroma 2 1 200, across := 2, down := 2, first := none }] }

/-- spec 065 FR11: a sample of a plane with fewer of them is for several pixels, from the top left on, and there is none outside of the picture. -/
theorem samples_of_a_picture :
    small.isValid ∧ small.value? 2 1 .luma = some (5 / 255) ∧ small.value? 1 1 .blueChroma = some (100 / 255) ∧
    small.value? 2 0 .blueChroma = some (101 / 255) ∧ small.value? 2 1 .redChroma = some (201 / 255) ∧ small.value? 3 0 .luma = none ∧
    small.value? 0 2 .luma = none ∧ small.value? 0 0 .alpha = none ∧
    -- A picture of another size, a channel that is there twice, luma that nobody says how to make, and something shown that is not there.
    ¬{ small with width := 5 }.isValid ∧ ¬{ small with planes := small.planes ++ small.planes.take 1 }.isValid ∧
    ¬{ small with matrix := 0 }.isValid ∧ ¬{ small with shown? := some ⟨1, 0, 3, 2⟩ }.isValid ∧ { small with shown? := some ⟨1, 0, 2, 2⟩ }.isValid := by
  decide +kernel

/-- spec 065 FR11: the two factors are apart from each other. With 4:2:2 every row has its own chroma, and a JPEG file can have 3 samples for 4 pixels. -/
theorem factors_across_and_down :
    let plane (width height : Nat) : Plane := .build width height (.single .blueChroma) fun x y => [10 * y + x]
    let picture (width height : Nat) (own : SampledPlane) : Picture := { width, height, planes := [own], alpha := .none, space := .srgb }
    let half := picture 4 2 { plane := plane 2 2, across := 2 }
    let three := picture 4 1 { plane := plane 3 1, across := 4 / 3 }
    half.isValid ∧ half.value? 3 0 .blueChroma = some (1 / 255) ∧ half.value? 1 1 .blueChroma = some (10 / 255) ∧
    three.isValid ∧ (List.range 4).map (three.value? · 0 .blueChroma) = [some 0, some 0, some (1 / 255), some (2 / 255)] := by
  decide +kernel

/-- Letters of a picture as it is shown, row by row: `abc` above `def`, of which the first column can be left out. -/
def letters (o : Orientation) (shown? : Option Crop := none) : List String :=
  let picture : Picture := { width := 3, height := 2, planes := [], alpha := .none, space := .unsaid, shown?, orientation := o }
  (List.range picture.size.2).map fun y => String.ofList <| (List.range picture.size.1).filterMap fun x =>
    (picture.place? x y).map fun (column, row) => "abcdef".toList.getD (3 * row + column) ' '

/-- spec 065 FR11: "cropping to the visible rectangle, rotating clockwise by rotation degrees, flipping horizontally if flip is true" (WebCodecs §9.4.8), in
this order: after a quarter of a turn the first column is the top row, from the bottom up, and the flip turns that around. -/
theorem pictures_are_turned_and_flipped :
    letters {} = ["abc", "def"] ∧ letters { quarters := 1 } = ["da", "eb", "fc"] ∧ letters { quarters := 2 } = ["fed", "cba"] ∧
    letters { quarters := 3 } = ["cf", "be", "ad"] ∧ letters { isFlipped := true } = ["cba", "fed"] ∧
    letters { quarters := 1, isFlipped := true } = ["ad", "be", "cf"] ∧ letters { quarters := 2, isFlipped := true } = ["def", "abc"] ∧
    letters { quarters := 3, isFlipped := true } = ["fc", "eb", "da"] ∧
    letters { quarters := 1 } (some ⟨1, 0, 2, 2⟩) = ["eb", "fc"] ∧ letters { quarters := 3 } (some ⟨1, 1, 2, 1⟩) = ["f", "e"] := by
  decide +kernel

/-! ## Wrong ones

`Plane.numbers_of_build` refuses a plane that is read by columns, and `PixelFormat.unpack_pack` a pixel whose first number is in the highest byte (spec 005 FR13). -/

/-- The number of a pixel when the columns stand one after the other. -/
def byColumns (p : Plane) (x y : Nat) : Option (List Nat) :=
  if x < p.width ∧ y < p.height then some (p.format.unpack (littleEndian p.bytes ((x * p.height + y) * p.format.bytes) p.format.bytes)) else none

/-- spec 065 FR11: rows come one after the other, and not columns. -/
theorem by_columns_is_wrong : ¬∀ (width height : Nat) (numbers : (x y : Nat) → List Nat) (x y : Nat), PixelFormat.fits (.single .gray) (numbers x y) →
    byColumns (.build width height (.single .gray) numbers) x y = if x < width ∧ y < height then some (numbers x y) else none :=
  fun h => absurd (h 2 2 (fun x _ => [x]) 1 0 (by decide)) (by decide +kernel)

/-- spec 065 FR11: a pixel of 16 bits has its lowest byte first. -/
theorem the_lowest_byte_is_first :
    (Plane.build 1 1 (.single .luma 10) fun _ _ => [0x0102]).bytes.toList = [2, 1] ∧ (Plane.build 1 1 .rgba8 fun _ _ => [1, 2, 3, 4]).bytes.toList = [1, 2, 3, 4] := by
  decide +kernel

end Raster.BitmapTest
