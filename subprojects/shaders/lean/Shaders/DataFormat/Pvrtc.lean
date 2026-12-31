import Shaders.DataFormat.Block
import Shaders.DataFormat.Gen.Pvrtc

/-!
# PVRTC1

The format of §24.2 and §24.3 of the Khronos Data Format Specification. “Unlike traditional block-based formats, PVRTC uses adjacent data-words to reconstruct the original image”, so what is decoded here is a whole
image: a word of 64 bits has the modulation of 4×4 texels, or of 8×4 where a texel has 2 bits, and a color for each of two small images that all texels around it are between.
-/

namespace Shaders.DataFormat.Pvrtc

/-- The words of an image. -/
structure Words where
  /-- How many texels a word has along x, 4 or 8. Along y it has 4. -/
  width : Nat
  /-- “wordWidth and wordHeight are the image width and height in units of 4×4 areas encoded by words”, and at least 2: “Any mip level of a texture must comprise at least two words of PVRTC data in each dimension”. -/
  columns : Nat
  rows : Nat
  /-- After how many of them the image begins again: “The texture data words are wrapped toroidally”. -/
  period : Nat × Nat
  all : Array Nat

/-- Where a word stands (§24.2.2, “reflected Morton order”): “bits of X and Y are interleaved, with bits from Y in the lower of each interleaved pair. These bits are interleaved up to the number of bits needed to
represent the largest possible X or Y, for whichever of width and height is smaller. Any remaining bits from X or Y, for whichever of width and height is larger, are appended to the offset bit pattern.” -/
def offsetOf (columns rows x y : Nat) : Nat :=
  let shift := Nat.log2 (min columns rows)
  (List.range shift).foldl (fun n i => n ||| (y >>> i % 2 + 2 * (x >>> i % 2)) <<< (2 * i)) 0 ||| ((x ||| y) >>> shift) <<< (2 * shift)

/-- The word at a place, which wraps at the edges. -/
def Words.get (w : Words) (x y : Int) : Nat := w.all.getD (offsetOf w.columns w.rows (x % w.period.1).toNat (y % w.period.2).toNat) 0

/-- One of the two colors of a word, `A` or `B`, “treating each color as an ARGB:4555 format” (§24.2.4): “Any R, G, or B channel in each color with fewer than 5 bits is initially expanded via bit replication”, and “The 3-bit
alpha channel values are expanded to 4 bits by zero padding”. “If Op is 1, then the color is treated as opaque (no alpha data)”, and its alpha is 0b1111. -/
def colorOf (name : String) (word : Nat) : List Nat :=
  let isOpaque := word.testBit (if name = "B" then 63 else 47)
  let fields := (Gen.pvrtcColors.lookup (name, isOpaque)).getD []
  let wide (channel : String) : Nat := replicated (fields.get word channel) (fields.width channel) 5
  [wide "Red", wide "Green", wide "Blue", if isOpaque then 15 else 2 * fields.get word "Alpha"]

/-- A texel of `Image A` or `Image B` with 8 bits for each channel: “bilinearly interpolated by a factor of 4 in both dimensions”, or of 8 along x (§24.3.2). -/
def Words.color (w : Words) (name : String) (x y : Nat) : List Nat :=
  -- “X_Low = ⌊(x − 2) / 4⌋”, “X_Low = ⌊(x − 4) / 8⌋”, “Y_Low = ⌊(y − 2) / 4⌋”, and “relative coordinates” x_r and y_r.
  let (left, top) : Int × Int := ((x : Int) - (w.width / 2 : Nat), (y : Int) - 2)
  let (xr, yr) := ((left % w.width).toNat, (top % 4).toNat)
  let own (i j : Int) : List Nat := colorOf name (w.get (left / w.width + i) (top / 4 + j))
  let sum := [(own 0 0, (w.width - xr) * (4 - yr)), (own 1 0, xr * (4 - yr)), (own 0 1, (w.width - xr) * yr), (own 1 1, xr * yr)].foldl (init := [0, 0, 0, 0]) fun sum (c, weight) =>
    sum.zipWith (fun n c => n + c * weight) c
  -- With 4 texels: “⌊C / 2⌋ + ⌊C / 64⌋” and for the alpha “C + ⌊C / 16⌋”; with 8 “⌊C / 4⌋ + ⌊C / 128⌋” and “⌊C / 2⌋ + ⌊C / 32⌋”.
  let one := w.width / 4
  sum.zipIdx.map fun (c, i) => if i = 3 then c / one + c / (16 * one) else c / (2 * one) + c / (64 * one)

/-- The weight that a word with 2 bits for a texel has for the one at `x`, `y`, if it has one for it (§24.3.3). A single bit “is treated as if the value was duplicated -- so the single-bit 0 encoding becomes 0b00, and 1
becomes 0b11, such that the texels always correspond to Image A or Image B”. -/
def Words.weight? (w : Words) (x y : Int) : Option Nat :=
  let word := w.get (x / w.width) (y / 4)
  let layout := if !word.testBit 32 then Gen.pvrtcDirect else if word.testBit 0 then Gen.pvrtcLines else Gen.pvrtcCheckerboard
  (layout.lookup ((x % w.width).toNat, (y % 4).toNat)).map fun (high, low) => Gen.pvrtcWeights.getD (if high = low then 3 * slice word low low else slice word high low) 0

/-- The weight of `Image B` in eighths, and whether the alpha is 0: “If punch-through mode is selected, and the modulation bits for a given pixel have a value of 0b10, the alpha value of the resulting color is 0x00.” -/
def Words.modulation (w : Words) (x y : Nat) : Nat × Bool :=
  let word := w.get (x / w.width : Nat) (y / 4 : Nat)
  if w.width = 4 then
    let (high, low) := (Gen.pvrtcFour.lookup (x % 4, y % 4)).getD (0, 0)
    let bits := slice word high low
    if word.testBit 32 then Gen.pvrtcPunchThrough.getD bits (0, false) else (Gen.pvrtcWeights.getD bits 0, false)
  else match w.weight? x y with
    | some weight => (weight, false)
    | none =>
      let beside (i j : Int) : Nat := (w.weight? (x + i) (y + j)).getD 0
      -- “the mean of the weights of the four horizontally- and vertically-adjacent pixels, rounded to the nearest integer”, or of two of them.
      (if !word.testBit 0 then (beside (-1) 0 + beside 0 (-1) + beside 1 0 + beside 0 1 + 2) / 4
       else if word.testBit 20 then (beside 0 (-1) + beside 0 1 + 1) / 2 else (beside (-1) 0 + beside 1 0 + 1) / 2, false)

/-- “⌊((Image A × (8 − weight)) + (Image B × weight)) / 8⌋” (§24.2.5) -/
def Words.texel (w : Words) (x y : Nat) : List Component :=
  let (weight, isPunched) := w.modulation x y
  let all := (w.color "A" x y).zipWith (fun a b => (a * (8 - weight) + b * weight) / 8) (w.color "B" x y)
  (if isPunched then all.take 3 ++ [0] else all).map fun (n : Nat) => .byte n

/-- The image of `width`×`height` texels, both powers of two, in the words that stand behind each other in memory. The last sentences of §24.2.3 leave a choice where it is not larger than one word: “In modern decoder
implementations, if the texture width or height is a single texel block or smaller, both "wrapped" color reconstruction samples will come from the same PVRTC word”, and “In older implementations, the color
reconstructions samples are retrieved from the padding PVRTC words.” A format without an alpha has the same words, and its texels are opaque: WebGL's `COMPRESSED_RGB_PVRTC_4BPPV1_IMG` and `COMPRESSED_RGB_PVRTC_2BPPV1_IMG`
(`WEBGL_compressed_texture_pvrtc`). -/
def decode (hasTwoBits hasAlpha : Bool) (width height : Nat) (all : Array Nat) : Texels :=
  let of := if hasTwoBits then 8 else 4
  let own := ((width + of - 1) / of, (height + 3) / 4)
  let whole := (max own.1 2, max own.2 2)
  let image (period : Nat × Nat) : Texels := texelsOf width height ({ width := of, columns := whole.1, rows := whole.2, period, all } : Words).texel
  let texels := if own = whole then image own else (image own).zipWith (List.zipWith .either) (image whole)
  if hasAlpha then texels else texels.map fun all => all.take 3 ++ [.one]

end Shaders.DataFormat.Pvrtc
