import Images.Gen.Png.Formulas
import Images.Png.Samples

/-!
# The colors and the opacity of a pixel (PNG 3 §4.4, §4.5, §6.2, §11.2.2, §11.3.1.1, §13.12)

"The red, green, and blue samples determine the intensities of the red, green, and blue components of the pixel's color; if they are all zero, the pixel is
black, and if they all have their maximum values (2^{sampledepth}-1), the pixel is white." (§4.2) "The alpha sample determines a pixel's degree of opacity,
where zero means fully transparent and the maximum value means fully opaque." (§4.2) An image of any type
gives these four for each pixel, with its palette and its transparency.
-/

namespace Images.Png

open Images.Gen.Png

/-- The four samples of a pixel. "The color values in a pixel are not premultiplied by the alpha value assigned to the pixel. This rule is sometimes
called "unassociated" or "non-premultiplied" alpha. (Another common technique is to store sample values premultiplied by the alpha value; in effect, such an
image is already composited against a black background. PNG does not use premultiplied alpha. In consequence an image editor can take a PNG image and easily
change its transparency.)" (§6.2) -/
structure Pixel where
  red : Nat
  green : Nat
  blue : Nat
  alpha : Nat
deriving Repr, DecidableEq

/-- "pixel where the red, green, blue and alpha components are all equal to zero." (§3) -/
def Pixel.transparentBlack : Pixel := ⟨0, 0, 0, 0⟩

/-- An image as a datastream has it: "Every pixel" of it is found by `Image.pixel`. -/
structure Image where
  header : Header
  /-- "The palette is a list of entries each containing three 8-bit samples (red, green, blue)." (§4.4.2) It is empty where there is none. -/
  palette : Array PLTE.Entry := #[]
  /-- What makes pixels transparent beside an alpha channel, if anything does: "The tRNS chunk specifies either alpha values that are associated with palette
  entries (for indexed-color images) or a single transparent color (for greyscale and truecolor images)." (§11.3.1.1) -/
  transparency : Option tRNS := none
  /-- The scanlines, without filters and uncompressed, one after the other. -/
  scanlines : ByteArray

/-- "The sample depth is the same as the bit depth except in the case of indexed-color PNG images (color type 3), in which the sample depth is always 8
bits (see 4.5 PNG image)." (§11.2.1) "Note that the palette uses 8 bits (1 byte) per sample regardless of the image bit depth." (§11.2.2) "All
channels in the PNG image have the same sample depth." (§4.2) -/
def Header.sampleDepth (h : Header) : Nat := if h.type = .indexedColor then 8 else h.bitDepth

/-- The largest sample: "An alpha value of zero represents full transparency, and a value of 2^{sampledepth} - 1 represents full opacity." (§6.2) -/
def Header.most (h : Header) : Nat := 2 ^ h.sampleDepth - 1

/-- A sample of a chunk that has two bytes for it. "For color types 0 or 2, two bytes per sample are used regardless of the image bit depth (see 7.1
Integers and byte order)." (§11.3.1.1) "If the image bit depth is less than 16, the least significant bits are used. Encoders should set the other bits
to 0, and decoders must mask the other bits to 0 before the value is used." (§11.3.1.1) -/
def Header.masked (h : Header) (value : Nat) : Nat := value % 2 ^ h.bitDepth

/-- The color of a palette index with its alpha value: "The first entry in PLTE is referenced by pixel value 0, the second by pixel value 1, etc."
(§11.2.2) "For color type 3 (indexed-color), the tRNS chunk contains a series of one-byte alpha values, corresponding to entries in the PLTE chunk. Each
entry indicates that pixels of the corresponding palette index shall be treated as having the specified alpha value. Alpha values have the same
interpretation as in an 8-bit full alpha channel: 0 is fully transparent, 255 is fully opaque, regardless of image bit depth." (§11.3.1.1) "The tRNS
chunk shall not contain more alpha values than there are palette entries, but a tRNS chunk may contain fewer values than there are palette entries. In
this case, the alpha value for all remaining palette entries is assumed to be 255. In the common case in which only palette index 0 need be made transparent, only
a one-byte tRNS chunk is needed, and when all palette indices are opaque, the tRNS chunk may be omitted." (§11.3.1.1)

"When decoding an indexed-color PNG, if out-of-range indexes are encountered, decoders have historically varied in their handling of this error.
Displaying the pixel as opaque black is one common error recovery tactic, and is now required by this specification." (§13.1) -/
def Image.colorOf (image : Image) (index : Nat) : Pixel :=
  match image.palette[index]? with
  | none => ⟨0, 0, 0, 255⟩
  | some entry =>
    let alpha := match image.transparency with
      | some (.colorType3 alphas) => alphas[index]?.getD 255
      | _ => 255
    ⟨entry.red, entry.green, entry.blue, alpha⟩

/-- What the samples of a pixel are together. "In a PNG datastream transparency may be represented in one of four ways, depending on the PNG image type (see
4.4.1 Alpha separation and 4.4.4 Alpha compaction)." (§6.2)

- "Truecolor with alpha, greyscale with alpha: an alpha channel is part of the image array." (§6.2) "An alpha channel included in the image array has 8-bit or 16-bit
  samples, the same size as the other samples. The alpha sample for each pixel is stored immediately following the greyscale or RGB samples of the pixel." (§6.2)
  "Intermediate values indicate partially transparent pixels that can be composited against a background image to yield the delivered image." (§6.2)
- "truecolor, greyscale: A tRNS chunk contains a single pixel value distinguishing the fully transparent pixels from the fully opaque pixels." (§6.2)
- "Indexed-color: A tRNS chunk contains the alpha table that associates an alpha sample with each palette entry." (§6.2)
- "truecolor, greyscale, indexed-color: there is no tRNS chunk present and all pixels are fully opaque." (§6.2)

Each type has its samples (§4.5):

- "Each pixel consists of four samples: red, green, blue and alpha." (§4.5) "Each pixel consists of two samples: a grey sample and an alpha sample." (§4.5)
- "Each pixel consists of a triplet of samples: red, green, blue. An optional alpha channel can be specified as a single triplet of red, green, blue
  samples: pixels of the image whose red, green, blue samples are identical to the red, green, blue samples of the alpha channel are fully transparent;
  others are fully opaque. If the alpha channel is not present, all pixels are fully opaque."
- "Each pixel consists of a single grey sample, which represents overall luminance (on a scale from black to white). An optional alpha channel can be
  specified as a single grey sample: pixels of the image whose grey sample is identical to the grey sample of the alpha channel are fully transparent;
  others are fully opaque. If the alpha channel is not present, all pixels are fully opaque."
- "Each pixel consists of an index into a palette (and into an associated table of alpha values, if present)." (§4.5)

"Pixels of the specified grey sample value or RGB sample values are treated as transparent (equivalent to alpha value 0); all other pixels are to be
treated as fully opaque (alpha value 2^{bitdepth}-1)." (§11.3.1.1) "When comparing pixel values to tRNS chunk values to detect transparent pixels, the
comparison shall be done exactly. Therefore, transparent pixel detection shall be done before reducing sample precision." (§13.12) "When processing 16-bit
greyscale or truecolor data in the tRNS chunk, both bytes of the sample values are evaluated to determine whether a pixel is transparent." (§15.3.3) -/
def Image.pixelOf (image : Image) (sample : Nat → Nat) : Pixel :=
  let h := image.header
  let opaqueUnless (isTransparent : Bool) := if isTransparent then 0 else h.most
  match h.type with
  | .greyscale =>
    let grey := sample 0
    ⟨grey, grey, grey, opaqueUnless (match image.transparency with
      | some (.colorType0 own) => grey = h.masked own
      | _ => false)⟩
  | .truecolor =>
    let (red, green, blue) := (sample 0, sample 1, sample 2)
    ⟨red, green, blue, opaqueUnless (match image.transparency with
      | some (.colorType2 r g b) => red = h.masked r ∧ green = h.masked g ∧ blue = h.masked b
      | _ => false)⟩
  | .indexedColor => image.colorOf (sample 0)
  | .greyscaleWithAlpha => ⟨sample 0, sample 0, sample 0, sample 1⟩
  | .truecolorWithAlpha => ⟨sample 0, sample 1, sample 2, sample 3⟩

/-- The pixel in the column `x` and the row `y`. -/
def Image.pixel (image : Image) (x y : Nat) : Pixel := image.pixelOf (image.header.sample image.scanlines x y)

/-! ## Sample depths (§4.4.5, §12.4, §13.12) -/

/-- "The most accurate scaling method is the linear equation:" (§12.4), on natural numbers: a sample from 0 to `mostIn` as one from 0 to `mostOut`, the nearest one.
"where the input samples range from 0 to MAXINSAMPLE and the outputs range from 0 to MAXOUTSAMPLE (which is 2^{sampledepth}-1)." (§12.4) It is the formula of the text
(`scaled_eq`), and that for viewers: "The most accurate scaling is achieved by the linear equation" (§13.12). "In some applications the original source data may have a
range that is not a power of 2. The linear scaling equation still works for this case, although the shifting methods do not." (§12.4) -/
def scale (sample mostIn mostOut : Nat) : Nat := (2 * sample * mostOut + mostIn) / (2 * mostIn)

/-- "A close approximation to the linear scaling method is achieved by "left bit replication", which is shifting the valid bits to begin in the most significant bit and repeating the most significant bits into the open bits." (§12.4) A sample of
`depth` bits as one of `to` bits. "If the decoder needs to scale samples up (for example, if the frame buffer has a greater sample depth than the PNG image), it should use
linear scaling or left-bit-replication as described in 12.4 Sample depth scaling." (§13.12) -/
def replicateBits (sample depth to : Nat) : Nat := go sample depth to
where
  /-- `bits` of the sample are there so far, `value` is all of them. -/
  go (value bits : Nat) : (more : Nat) → Nat
    | 0 => value / 2 ^ (bits - to)
    | more + 1 => if to ≤ bits then value / 2 ^ (bits - to) else go (value * 2 ^ depth + sample) (bits + depth) more

/-- "A slightly less accurate conversion is achieved by simply shifting right by (sampledepth - desired_sampledepth) places. For example, to reduce 16-bit samples to 8-bit,
the low-order byte can be discarded." (§13.12) -/
def shiftDown (sample depth to : Nat) : Nat := sample / 2 ^ (depth - to)

end Images.Png
