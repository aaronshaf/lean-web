/-!
# Pixels of WebP's lossless format (RFC 9649 §3.2, §3.5)

"A whole ARGB pixel is represented by a type called uint32, which is an unsigned integer consisting of 32 bits. In the code showing the behavior of the transforms, these values are codified in the following bits: alpha in
bits 31..24, red in bits 23..16, green in bits 15..8, and blue in bits 7..0" (§3.2). Here are the functions of the text over one or two pixels, each with the name that it has there.
-/

namespace Images.Webp

/-- "We assume that each color component (that is, alpha, red, blue, and green) is represented using an 8-bit byte." (§3.2) -/
@[inline] def ALPHA (argb : UInt32) : UInt8 := (argb >>> 24).toUInt8
@[inline] def RED (argb : UInt32) : UInt8 := (argb >>> 16).toUInt8
@[inline] def GREEN (argb : UInt32) : UInt8 := (argb >>> 8).toUInt8
@[inline] def BLUE (argb : UInt32) : UInt8 := argb.toUInt8

/-- A pixel from its four components. -/
@[inline] def argb (alpha red green blue : UInt8) : UInt32 := alpha.toUInt32 <<< 24 ||| red.toUInt32 <<< 16 ||| green.toUInt32 <<< 8 ||| blue.toUInt32

/-- "0xff000000 (represents solid black color in ARGB)" (table 2) -/
def black : UInt32 := 0xff000000

/-- A pixel each of whose components is made from the same one of two others. -/
@[inline] def each (f : UInt8 → UInt8 → UInt8) (a b : UInt32) : UInt32 := argb (f (ALPHA a) (ALPHA b)) (f (RED a) (RED b)) (f (GREEN a) (GREEN b)) (f (BLUE a) (BLUE b))

/-! ## The predictor transform (§3.5.1) -/

/-- "Average2 is defined as follows for each ARGB component:" `(a + b) / 2`, whose sum is an `int` and not a byte. -/
@[inline] def average2 (a b : UInt32) : UInt32 := each (fun a b => ((a.toUInt16 + b.toUInt16) / 2).toUInt8) a b

/-- How far two components are from each other. -/
@[inline] def apart (a : Int) (b : UInt8) : Nat := (a - b.toNat).natAbs

/-- "The Select predictor is defined as follows:" the one of `L` and `T` that is closer to `L + T - TL`, by all components together: "Return either left or top, the one closer to the prediction." Where both are as close it is `T`. -/
def select (L T TL : UInt32) : UInt32 :=
  let p (of : UInt32 → UInt8) : Int := (of L).toNat + (of T).toNat - (of TL).toNat
  let (pAlpha, pRed, pGreen, pBlue) := (p ALPHA, p RED, p GREEN, p BLUE)
  let to (x : UInt32) : Nat := apart pAlpha (ALPHA x) + apart pRed (RED x) + apart pGreen (GREEN x) + apart pBlue (BLUE x)
  if to L < to T then L else T

/-- "Clamp the input value between 0 and 255." -/
@[inline] def clamp (a : Int) : UInt8 := if a < 0 then 0 else if 255 < a then 255 else a.toNat.toUInt8

/-- "The functions ClampAddSubtractFull and ClampAddSubtractHalf are performed for each ARGB component as follows:" `Clamp(a + b - c)`. -/
def clampAddSubtractFull (a b c : UInt32) : UInt32 :=
  let of (one : UInt32 → UInt8) : UInt8 := clamp ((one a).toNat + (one b).toNat - (one c).toNat)
  argb (of ALPHA) (of RED) (of GREEN) (of BLUE)

/-- `Clamp(a + (a - b) / 2)`. Division in C goes towards zero. -/
def clampAddSubtractHalf (a b : UInt32) : UInt32 :=
  let of (one : UInt32 → UInt8) : UInt8 :=
    let a : Int := (one a).toNat
    clamp (a + (a - (one b).toNat).tdiv 2)
  argb (of ALPHA) (of RED) (of GREEN) (of BLUE)

/-- `PredictorTransformOutput`: "The final pixel value is obtained by adding each channel of the predicted value to the encoded residual value." Each is a byte, so the sum is taken modulo 256. -/
@[inline] def predictorTransformOutput (residual pred : UInt32) : UInt32 := each (· + ·) residual pred

/-- What is encoded: "only the residual value (actual - predicted) is encoded". -/
@[inline] def residualOf (actual pred : UInt32) : UInt32 := each (· - ·) actual pred

/-! ## The color transform (§3.5.2) -/

/-- "For each block, there are three types of color transform elements." -/
structure ColorTransformElement where
  green_to_red : UInt8
  green_to_blue : UInt8
  red_to_blue : UInt8
deriving Repr, DecidableEq, Inhabited

/-- "Each ColorTransformElement 'cte' is treated as a pixel in a subresolution image whose alpha component is 255, red component is cte.red_to_blue, green component is cte.green_to_blue, and blue component is cte.green_to_red." -/
def ColorTransformElement.pixel (cte : ColorTransformElement) : UInt32 := argb 255 cte.red_to_blue cte.green_to_blue cte.green_to_red
@[inline] def ColorTransformElement.of (pixel : UInt32) : ColorTransformElement := ⟨BLUE pixel, GREEN pixel, RED pixel⟩

/-- "ColorTransformDelta is computed using a signed 8-bit integer representing a 3.5-fixed-point number and a signed 8-bit RGB color channel (c) [-128..127]": `(t * c) >> 5`. "A conversion from the 8-bit unsigned representation (uint8) to
the 8-bit signed one (int8) is required before calling ColorTransformDelta()." "The multiplication is to be done using more precision (with at least 16-bit precision)." "only the lowest 8 bits are used from the result" -/
@[inline] def colorTransformDelta (t c : UInt8) : UInt8 := ((t.toInt8.toInt16 * c.toInt8.toInt16) >>> 5).toInt8.toUInt8

/-- `ColorTransform`: "The color transform keeps the green (G) value as it is, transforms the red (R) value based on the green value, and transforms the blue (B) value based on the green value and then on the red value." The delta of red
is that of the red before the transform. -/
def colorTransform (trans : ColorTransformElement) (pixel : UInt32) : UInt32 :=
  let (red, green) := (RED pixel, GREEN pixel)
  argb (ALPHA pixel) (red - colorTransformDelta trans.green_to_red green) green
    (BLUE pixel - colorTransformDelta trans.green_to_blue green - colorTransformDelta trans.red_to_blue red)

/-- `InverseTransform`: "Applying the inverse transform is just adding the color transform deltas", where that of red is taken of the red that is already right. "The alpha and green channels are left as is." -/
@[inline] def inverseTransform (trans : ColorTransformElement) (pixel : UInt32) : UInt32 :=
  let green := GREEN pixel
  let red := RED pixel + colorTransformDelta trans.green_to_red green
  argb (ALPHA pixel) red green (BLUE pixel + colorTransformDelta trans.green_to_blue green + colorTransformDelta trans.red_to_blue red)

/-! ## The subtract green transform (§3.5.3) -/

/-- `AddGreenToBlueAndRed`: "the decoder needs to add the green value to both the red and blue values." -/
@[inline] def addGreenToBlueAndRed (pixel : UInt32) : UInt32 := argb (ALPHA pixel) (RED pixel + GREEN pixel) (GREEN pixel) (BLUE pixel + GREEN pixel)

/-- "The subtract green transform subtracts green values from red and blue values of each pixel." -/
def subtractGreen (pixel : UInt32) : UInt32 := argb (ALPHA pixel) (RED pixel - GREEN pixel) (GREEN pixel) (BLUE pixel - GREEN pixel)

end Images.Webp
