import Images.Jpeg.Libjpeg.Shown
import Images.Png.View

/-!
# Pictures of PNG and JPEG files as pixels with 32 bits

A bitmap can have a JPEG or a PNG file in the place of its pixels (`BI_JPEG`, `BI_PNG`), and an entry of an icon file can be a PNG file.
-/

namespace Images.Bmp

/-- The pixels of a picture row by row from the topmost one on. -/
structure Picture where
  width : Nat
  height : Nat
  /-- Each as alpha, red, green and blue, 8 bits each from the highest ones on. A pixel that the file says nothing of is 0. -/
  pixels : Array UInt32
deriving Repr, Inhabited, DecidableEq

/-- A number, and the largest one that it could be. -/
structure Sample where
  value : Nat
  most : Nat
deriving Repr, DecidableEq, Inhabited

/-- The same share of 255, the nearest whole number. Without any bits it is 0. -/
def Sample.byte (s : Sample) : UInt8 := if s.most = 0 then 0 else ((2 * 255 * s.value + s.most) / (2 * s.most)).toUInt8

/-- Four bytes as a number. -/
def argb (alpha red green blue : UInt8) : UInt32 := alpha.toUInt32 <<< 24 ||| red.toUInt32 <<< 16 ||| green.toUInt32 <<< 8 ||| blue.toUInt32

/-- The picture of a PNG file, its default image; none for bytes that have none, or one that is beyond a limit. -/
def ofPng (data : ByteArray) (limits : Limits := {}) : Option Picture := do
  let decoded ← (Png.read data).1.static? limits
  let image := decoded.image
  let (width, height) := (image.header.width, image.header.height)
  let byte (v : Nat) : UInt8 := (Sample.mk v image.header.most).byte
  return { width, height, pixels := Nat.fold height (init := Array.emptyWithCapacity (width * height)) fun y _ out => Nat.fold width (init := out) fun x _ out =>
    if !image.header.isThere image.scanlines x y then out.push 0 else
      let p := image.pixel x y
      out.push (argb (byte p.alpha) (byte p.red) (byte p.green) (byte p.blue)) }

/-- The picture of a JPEG file with one or three components, as browsers show it: gray, or red, green and blue, also where the file has luminance and chrominance. -/
def ofJpeg (data : ByteArray) (limits : Limits := {}) : Option Picture := do
  let shown ← (Jpeg.Libjpeg.show_ data limits).toOption
  let count ← match shown.colors with
    | .gray => some 1
    | .rgb | .ycc => some 3
    | _ => none
  guard (shown.precision = 8)
  return { width := shown.width, height := shown.height, pixels := shown.lines.foldl (init := Array.emptyWithCapacity (shown.width * shown.height)) fun out line => Nat.fold shown.width (init := out) fun x _ out =>
    let of (k : Nat) : UInt8 := line[count * x + k]?.getD 0
    out.push (if count = 1 then argb 255 (of 0) (of 0) (of 0) else argb 255 (of 0) (of 1) (of 2)) }

end Images.Bmp
