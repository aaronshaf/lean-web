import Images.Gen.Png.Interlace
import Images.Gen.Png.Values

/-!
# Where a pixel is in the image data (PNG 3 §4.5, §7.1, §7.2, §8)

An image is stored as reduced images, one for each pass, and each of these as scanlines: a "row of pixels within an image or interlaced PNG
image." (§3) "Each horizontal row of pixels is called a scanline. Pixels are ordered from left to right within each scanline, and scanlines are ordered from top to
bottom." (§4.2) "Pass extraction (see Figure 4.8) splits a PNG image into a sequence of reduced images (the interlaced PNG image) where the first image defines a
coarse view and subsequent images enhance this coarse view until the last image completes the PNG image." (§8) "Pass extraction (see Figure 7) splits a PNG image
into a sequence of reduced images where the first image defines a coarse view and subsequent images enhance this coarse view until the last image completes the PNG
image." (§4.6.1) Here is how large
each of these is, and where the samples of a pixel stand.
-/

namespace Images.Png

open Images.Gen.Png

/-- What a header says of an image, when it says nothing that the text does not allow. -/
structure Header where
  /-- "Width and height give the image dimensions in pixels." (§11.2.1) -/
  width : Nat
  height : Nat
  type : ImageType
  /-- "The format of each pixel depends on the PNG image type and the bit depth. For PNG image types other than indexed-color, the bit depth
  specifies the number of bits per sample, not the total number of bits per pixel. For indexed-color images, the bit depth specifies the number of
  bits in each palette index, not the sample depth of the colors in the palette or alpha table." (§4.5) -/
  bitDepth : Nat
  /-- Whether the interlace method is 1 and not 0: "Two interlace methods are defined in this International Standard, methods 0 and 1." (§8.1) -/
  interlaced : Bool
deriving Repr, DecidableEq

/-- How many samples a pixel has: "Within the pixel the samples appear in the following order, depending on the PNG image type." (§4.5) -/
def Header.channels (h : Header) : Nat := h.type.samples.length

/-- "The size of each pixel is determined by the number of bits per pixel." (§7.2) -/
def Header.bitsPerPixel (h : Header) : Nat := h.bitDepth * h.channels

/-! ## Passes (§8) -/

/-- The pixels of an image that one pass has: every so many rows and columns, from a row and a column on. -/
structure Pass where
  row : Nat
  column : Nat
  rowStep : Nat
  columnStep : Nat
deriving Repr, DecidableEq, Inhabited

/-- "With interlace method 0, the null method, pixels are extracted sequentially from left to right, and scanlines sequentially from top to bottom.
The interlaced PNG image is a single reduced image." (§8.1) "The first method is a null method; pixels are stored sequentially from left to right
and scanlines from top to bottom." (§4.6.1) -/
def nullPass : Pass := ⟨0, 0, 1, 1⟩

/-- "Interlace method 1, known as Adam7, defines seven distinct passes over the image. Each pass transmits a subset of the pixels in the reference
image." (§8.1) "The second method makes multiple scans over the image to produce a sequence of seven reduced images." (§4.6.1) These are the arrays
of the code in §13.10, and `Pass.has_iff` holds them to the pattern of §8.1. -/
def adam7Passes : List Pass :=
  (List.range adam7.length.pred).map fun i => ⟨starting_row[i]!, starting_col[i]!, row_increment[i]!, col_increment[i]!⟩

/-- The passes of an image in their order. "The set of reduced images is also called an interlaced PNG image. Two interlace methods are defined in
this specification." (§4.6.1) "The interlaced PNG image consists of a sequence of seven reduced images." (§8.1) -/
def Header.passes (h : Header) : List Pass := if h.interlaced then adam7Passes else [nullPass]

/-- Whether a pass has a pixel: "For example, pass 2 contains pixels 4, 12, 20, etc. of scanlines 0, 8, 16, etc. (where scanline 0, pixel 0 is the upper left
corner)." (§8.1) -/
def Pass.has (p : Pass) (x y : Nat) : Bool :=
  p.row ≤ y && (y - p.row) % p.rowStep == 0 && p.column ≤ x && (x - p.column) % p.columnStep == 0

/-- How many scanlines a reduced image has. -/
def Pass.height (p : Pass) (height : Nat) : Nat := (height - p.row + p.rowStep - 1) / p.rowStep

/-- How many pixels each of them has: "The last pass contains all of scanlines 1, 3, 5, etc. The transmission order is defined so that all the scanlines transmitted
in a pass will have the same number of pixels; this is necessary for proper application of some of the filters." (§8.1) "For example, if the PNG image is 16 by 16
pixels, then the third pass will be a reduced image of two scanlines, each containing four pixels (see Figure 4.8)." (§8.1) -/
def Pass.width (p : Pass) (width : Nat) : Nat := (width - p.column + p.columnStep - 1) / p.columnStep

/-! ## Scanlines (§7.2) -/

/-- How many bytes a scanline of so many pixels has: "Pixels within a scanline are always packed into a sequence of bytes with no wasted bits between
pixels. Scanlines always begin on byte boundaries." (§7.2) "Each row of pixels, called a scanline, is represented as a sequence of bytes." (§4.6.2)
"Scanlines that do not completely fill an integral number of bytes are padded as defined in 7.2 Scanlines." (§8.1) -/
def Header.rowBytes (h : Header) (pixels : Nat) : Nat := (pixels * h.bitsPerPixel + 7) / 8

/-- A reduced image that has pixels: how many scanlines, and how many bytes each of them has. -/
structure Reduced where
  rows : Nat
  rowBytes : Nat
deriving Repr, DecidableEq

/-- What a pass has. A pass without pixels has no scanlines: "If the reference image contains fewer than five columns or fewer than five rows, some
passes will be empty. Encoders and decoders shall handle this case correctly. In particular, filter type bytes are associated only with nonempty
scanlines; no filter type bytes are present in an empty reduced image." (§13.10) "Filter type bytes are associated only with non-empty scanlines. No
filter type bytes are present in an empty pass." (§9.1) -/
def Header.reduced (h : Header) (p : Pass) : Reduced :=
  let pixels := p.width h.width
  ⟨if pixels = 0 then 0 else p.height h.height, h.rowBytes pixels⟩

/-- How many bytes the scanlines of some passes have, one after the other, without the bytes for their filters. -/
def Header.sizeOf (h : Header) (passes : List Pass) : Nat :=
  (passes.map fun p => (h.reduced p).rows * (h.reduced p).rowBytes).sum

/-- How many the whole image has. -/
def Header.size (h : Header) : Nat := h.sizeOf h.passes

/-! ## Where the samples of a pixel are -/

/-- Where the scanline of a pixel begins among all of them, and which pixel of it it is: the place of the first pass that has the pixel, behind the
scanlines of the passes before that. -/
def Header.placeIn (h : Header) (x y : Nat) : (passes : List Pass) → (start : Nat) → Nat × Nat
  | [], start => (start, 0)
  | p :: rest, start =>
    if p.has x y then (start + (y - p.row) / p.rowStep * (h.reduced p).rowBytes, (x - p.column) / p.columnStep)
    else h.placeIn x y rest (start + (h.reduced p).rows * (h.reduced p).rowBytes)

/-- The same in the whole image. "A PNG image (or pass, see 8. Interlacing and pass extraction) is a rectangular pixel array, with pixels appearing
left-to-right within each scanline, and scanlines appearing top-to-bottom." (§7.2) "Within each pass, the selected pixels are transmitted left to
right within a scanline, and selected scanlines sequentially from top to bottom." (§8.1) -/
def Header.place (h : Header) (x y : Nat) : Nat × Nat := h.placeIn x y h.passes 0

/-- The sample with the number `k` of a scanline that begins at a byte. "In PNG images of color type 0 (greyscale) each pixel is a single sample, which
may have precision less than a byte (1, 2, or 4 bits). These samples are packed into bytes with the leftmost sample in the high-order bits of a byte
followed by the other samples for the scanline. In PNG images of color type 3 (indexed-color) each pixel is a single palette index. These indices are
packed into bytes in the same way as the samples for color type 0." (§7.2) "PNG images that are not indexed-color images may have sample values with a
bit depth of 16. Such sample values are in network byte order (MSB first, LSB second). PNG permits multi-sample pixels only with 8 and 16-bit samples,
so multiple samples of a single pixel are never packed into one byte." (§7.2) "All integers that require more than one byte shall be in network byte order (as
illustrated in Figure 17 ): the most significant byte comes first, then the less significant bytes in descending order of significance (MSB LSB for two-byte
integers, MSB B2 B1 LSB for four-byte integers)." (§7.1) -/
def sampleAt (bitDepth : Nat) (data : ByteArray) (start k : Nat) : Nat :=
  if bitDepth = 16 then 256 * data[start + 2 * k]!.toNat + data[start + 2 * k + 1]!.toNat
  else (data[start + k * bitDepth / 8]!.toNat / 2 ^ (8 - bitDepth - k * bitDepth % 8)) % 2 ^ bitDepth

end Images.Png
