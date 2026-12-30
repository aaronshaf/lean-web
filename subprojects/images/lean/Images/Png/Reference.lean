import Images.Png.Color

/-!
# From a reference image to a PNG image and back (PNG 3 §4.2, §4.4, §12.3, §12.4)

"Every reference image can be represented exactly by a PNG datastream and every PNG datastream can be converted into a reference image." (§4.2) `Reference.represent` is
the first, `Image.reference` the second, and `ReferenceLaws` proves that the image comes back: "The reference image, however, can always be recovered exactly from a PNG datastream." (§4.2)
-/

namespace Images.Png

open Images.Gen.Png

/-! ## Reference images (§4.2) -/

/-- "The reference image, which only exists conceptually, is a rectangular array of rectangular pixels, all having the same width and height, and all containing the
same number of unsigned integer samples, either three (red, green, blue) or four (red, green, blue, alpha)." (§4.2) "Each channel has a sample depth in the range 1 to 16,
which is the number of bits used by every sample in the channel. Different channels may have different sample depths." (§4.2) -/
structure Reference where
  width : Nat
  height : Nat
  /-- The depths of the red, the green and the blue channel. -/
  red : Nat
  green : Nat
  blue : Nat
  /-- The depth of the alpha channel, and `none` for three channels: "In a three-channel reference image all pixels are fully opaque." (§4.2) -/
  alpha : Option Nat
  /-- The pixel in the column `x` and the row `y`. With three channels its alpha sample says nothing. -/
  pixel : (x y : Nat) → Pixel

/-- How opaque a pixel is, from 0 to 1. "(It is also possible for a four-channel reference image to have all pixels fully opaque; the difference is that the latter has a
specific alpha sample depth, whereas the former does not.)" (§4.2) -/
def Reference.opacity (r : Reference) (x y : Nat) : Rat :=
  match r.alpha with
  | none => 1
  | some depth => (r.pixel x y).alpha / (2 ^ depth - 1 : Nat)

/-- Whether two reference images are the same but for how their alpha is written. "When every pixel is either fully transparent or fully opaque, the alpha separation,
alpha compaction, and indexing transformations can cause the recovered reference image to have an alpha sample depth different from the original reference image, or to
have no alpha channel. This has no effect on the degree of opacity of any pixel. The two reference images are considered equivalent, and the transformations are
considered lossless." (§4.4) "Unless the user specifically permits lossy operations or the editor issues a warning, it preserves all information required to reconstruct the reference image
exactly, except that the sample depth of the alpha channel need not be preserved if it contains only zero and maximum values. Operations such as changing the color type or rearranging the
palette in an indexed-color datastream are permitted provided that the new datastream losslessly represents the same reference image." (§15.3.4) -/
def Reference.Equivalent (a b : Reference) : Prop :=
  a.width = b.width ∧ a.height = b.height ∧ a.red = b.red ∧ a.green = b.green ∧ a.blue = b.blue ∧
    ∀ x < a.width, ∀ y < a.height, (a.pixel x y).red = (b.pixel x y).red ∧ (a.pixel x y).green = (b.pixel x y).green ∧
      (a.pixel x y).blue = (b.pixel x y).blue ∧ a.opacity x y = b.opacity x y

/-- The reference image of a PNG image whose samples had these depths. "The delivered image is constructed from the PNG image obtained by decoding a PNG datastream."
(§4.2) "The alpha sample depth" is that of the image, or of its `tRNS`. -/
def Image.reference (image : Image) (depths : Depths) : Reference where
  width := image.header.width
  height := image.header.height
  red := depths.red
  green := depths.green
  blue := depths.blue
  alpha :=
    if image.header.type = .greyscaleWithAlpha || image.header.type = .truecolorWithAlpha then some depths.alpha
    else image.transparency.map fun _ => image.header.sampleDepth
  pixel x y := image.header.original depths (image.pixel x y)

/-! ## How samples get more bits (§4.4.5, §12.4) -/

/-- A way to scale samples up: "When encoding input samples that have a sample depth that cannot be directly represented in PNG, the encoder shall scale the samples up to a
sample depth that is allowed by PNG." (§12.4) -/
inductive Scaling where
  /-- "The most accurate scaling method is the linear equation:" (§12.4) that of `scale`. -/
  | linear
  /-- "A close approximation to the linear scaling method is achieved by "left bit replication", which is shifting the valid bits to begin in the most significant bit and
  repeating the most significant bits into the open bits. This method is often faster to compute than linear scaling." (§12.4) -/
  | replicate
  /-- "A distinctly less accurate approximation is obtained by simply left-shifting the input value and filling the low order bits with zeroes. This scheme cannot reproduce
  white exactly, since it does not generate an all-ones maximum value; the net effect is to darken the image slightly." (§12.4) "Zero-fill shall not be used for alpha
  channel data, however, since many decoders will treat alpha values of all zeroes and all ones as special cases." (§12.4) So `linear` is taken for alpha instead. -/
  | zeroFill
deriving Repr, DecidableEq

/-- A sample of so many bits, with as many as `to` says. "When the encoder writes an sBIT chunk, it is required to do the scaling in such a way that the high-order bits of the stored samples
match the original data. That is, if the sBIT chunk specifies a sample depth of S, the high-order S bits of the stored data shall agree with the original S-bit data values." (§12.4) "The added
low-order bits are not constrained. All the above scaling methods meet this restriction." (§12.4) `Scaling.down_up` proves it. "The data are scaled in such a way that the high-order bits match
the original data." (§15.3.2) -/
def Scaling.up (scaling : Scaling) (sample depth to : Nat) : Nat :=
  match scaling with
  | .linear => scale sample (2 ^ depth - 1) (2 ^ to - 1)
  | .replicate => replicateBits sample depth to
  | .zeroFill => sample * 2 ^ (to - depth)

/-- The scaling for alpha samples: "It is important to represent both those values exactly in the scaled data." (§12.4) -/
def Scaling.forAlpha : Scaling → Scaling
  | .zeroFill => .linear
  | other => other

/-! ## The transformations (§4.4) -/

/-- All places of an image. -/
def Reference.places (r : Reference) : List (Nat × Nat) := (List.range r.height).flatMap fun y => (List.range r.width).map fun x => (x, y)

/-- Whether something holds of every pixel, by its place. -/
def Reference.all (r : Reference) (p : (x y : Nat) → Bool) : Bool := r.places.all fun (x, y) => p x y

/-- Whether a pixel is fully opaque: "If all alpha samples in a reference image have the maximum value, then the alpha channel may be omitted, resulting in an equivalent
image that can be encoded more compactly." (§4.4.1) -/
def Reference.isOpaque (r : Reference) (x y : Nat) : Bool := r.alpha.all fun depth => (r.pixel x y).alpha = 2 ^ depth - 1

/-- Whether a pixel is fully transparent. -/
def Reference.isTransparent (r : Reference) (x y : Nat) : Bool := r.alpha.any fun _ => (r.pixel x y).alpha = 0

/-- The color of a pixel. -/
def Reference.color (r : Reference) (x y : Nat) : Nat × Nat × Nat := let p := r.pixel x y; (p.red, p.green, p.blue)

/-- "If the red, green, and blue channels have the same sample depth, and, for each pixel, the values of the red, green, and blue samples are equal, then these three
channels may be merged into a single greyscale channel." (§4.4.3) -/
def Reference.isGrey (r : Reference) : Bool :=
  r.red = r.green && r.green = r.blue && r.all fun x y => let p := r.pixel x y; p.red = p.green && p.green = p.blue

/-- "For non-indexed images, if there exists an RGB (or greyscale) value such that all pixels with that value are fully transparent while all other pixels are fully opaque,
then the alpha channel can be represented more compactly by merely identifying the RGB (or greyscale) value that is transparent." (§4.4.4) That value, by its color.
`some none` when all pixels are opaque, and `none` when there is no such value. -/
def Reference.key? (r : Reference) : Option (Option (Nat × Nat × Nat)) :=
  match r.places.find? fun (x, y) => !r.isOpaque x y with
  | none => some none
  | some (x, y) =>
    let key := r.color x y
    if r.all fun x y => if r.color x y = key then r.isTransparent x y else r.isOpaque x y then some (some key) else none

/-- The palette entry of a pixel, whose alpha has 8 bits: "The palette is a list of entries each containing three 8-bit samples (red, green, blue). If an alpha channel is
present, there is also a parallel table of 8-bit alpha samples, called the alpha table." (§4.4.2) -/
def Reference.entry (r : Reference) (x y : Nat) : Pixel :=
  { r.pixel x y with alpha := if r.isOpaque x y then 255 else if r.isTransparent x y then 0 else (r.pixel x y).alpha }

/-- The distinct pixels of an image: "In the indexed-color representation, each pixel is replaced by an index into a palette." (§4.4.2) "For indexed-color images, encoders
can rearrange the palette so that the table entries with the maximum alpha value are grouped at the end. In this case the table can be encoded in a shortened form that
does not include these entries." (§4.4.2) -/
def Reference.entries (r : Reference) : List Pixel :=
  let pixels := (r.places.map fun (x, y) => r.entry x y).eraseDups
  pixels.filter (·.alpha != 255) ++ pixels.filter (·.alpha = 255)

/-- "If the number of distinct pixel values is 256 or less, and the RGB sample depths are not greater than 8, and the alpha channel is absent or exactly 8 bits deep or every
pixel is either fully transparent or fully opaque, then the alternative indexed-color representation, achieved through an indexing transformation, may be more efficient
for encoding." (§4.4.2) The number is looked at where the bit depth of the indices is known. -/
def Reference.canIndex (r : Reference) : Bool :=
  r.red ≤ 8 && r.green ≤ 8 && r.blue ≤ 8 && (r.alpha.all (· = 8) || r.all fun x y => r.isTransparent x y || r.isOpaque x y)

/-! ## A PNG image for a reference image -/

/-- What an encoder chooses. "A number of transformations are applied to the reference image to create the PNG image to be encoded (see Figure 3)." (§4.4) "The PNG image is
obtained from the reference image by a series of transformations: alpha separation, indexing, RGB merging, alpha compaction, and sample depth scaling." (§4.2) Which of them
are made follows from the type, by `transformationsOf`. -/
structure Choice where
  type : ImageType
  bitDepth : Nat
  interlaced : Bool := false
  scaling : Scaling := .linear
deriving Repr, DecidableEq

/-- The transformations that lead to a type, in the order of `transformations`: whether the alpha channel is separate from the pixels, whether they are indices, and
whether the three colors are one. `isOpaque` says whether all pixels are. -/
def transformationsOf (type : ImageType) (isOpaque : Bool) : List Transformation :=
  match type with
  | .truecolorWithAlpha => [.sampleDepthScaling]
  | .greyscaleWithAlpha => [.rgbMerging, .sampleDepthScaling]
  | .truecolor => if isOpaque then [.alphaSeparation, .sampleDepthScaling] else [.alphaCompaction, .sampleDepthScaling]
  | .greyscale => if isOpaque then [.alphaSeparation, .rgbMerging, .sampleDepthScaling] else [.rgbMerging, .alphaCompaction, .sampleDepthScaling]
  | .indexedColor => [.indexing, .sampleDepthScaling]

/-- A PNG image, and the depths that its samples had, which `sBIT` records: "Although not all sample depths in the range 1 to 16 bits are explicitly supported in the PNG image,
the number of significant bits in each channel of the reference image may be recorded." (§4.2) "Sample depth scaling is reversible with no loss of data, because the reference image sample
depths can be recorded in the PNG datastream." (§4.4.5) -/
structure Represented where
  image : Image
  depths : Depths

/-- The PNG image for a reference image, or `none` where the choice cannot give one. "In the PNG image, not all sample depths are supported (see 6.1 Color types and
values), and all channels shall have the same sample depth." (§4.4.5) "Encoders that nevertheless wish to preserve the alpha sample depth may elect not to perform
transformations that would alter the alpha sample depth." (§4.4) They choose a type with alpha. -/
def Reference.represent (r : Reference) (c : Choice) : Option Represented :=
  let depth := c.bitDepth
  let header : Header := ⟨r.width, r.height, c.type, depth, c.interlaced⟩
  let red (n : Nat) := c.scaling.up n r.red depth
  let green (n : Nat) := c.scaling.up n r.green depth
  let blue (n : Nat) := c.scaling.up n r.blue depth
  let alpha (n : Nat) := match r.alpha with
    | none => 2 ^ depth - 1
    | some own => c.scaling.forAlpha.up n own depth
  let isDeep := r.red ≤ depth && r.green ≤ depth && r.blue ≤ depth
  let isDeepWithAlpha := isDeep && r.alpha.all (· ≤ depth)
  let of (transparency : Option tRNS) (depths : Depths) (sample : Pixel → List Nat) : Represented :=
    { image := { header, transparency, scanlines := header.scanlines fun x y c => (sample (r.pixel x y))[c]! }, depths }
  if !c.type.bitDepths.contains depth then none
  else match c.type with
  | .truecolorWithAlpha =>
    if isDeepWithAlpha then
      some (of none ⟨r.red, r.green, r.blue, r.alpha.getD depth⟩ fun p => [red p.red, green p.green, blue p.blue, alpha p.alpha])
    else none
  | .greyscaleWithAlpha =>
    if isDeepWithAlpha && r.isGrey then
      some (of none ⟨r.red, r.green, r.blue, r.alpha.getD depth⟩ fun p => [red p.red, alpha p.alpha])
    else none
  | .truecolor =>
    if isDeep then r.key?.map fun key =>
      of (key.map fun (r, g, b) => .colorType2 (red r) (green g) (blue b)) ⟨r.red, r.green, r.blue, depth⟩ fun p => [red p.red, green p.green, blue p.blue]
    else none
  | .greyscale =>
    if isDeep && r.isGrey then r.key?.map fun key =>
      of (key.map fun (r, _, _) => .colorType0 (red r)) ⟨r.red, r.green, r.blue, depth⟩ fun p => [red p.red]
    else none
  | .indexedColor =>
    let entries := r.entries
    if r.canIndex && entries.length ≤ 2 ^ depth then
      let up (sample own : Nat) := c.scaling.up sample own 8
      let alphas := (entries.map (·.alpha)).filter (· != 255)
      some {
        image :=
          { header
            palette := (entries.map fun p => ⟨up p.red r.red, up p.green r.green, up p.blue r.blue⟩).toArray
            transparency := if alphas = [] then none else some (.colorType3 alphas.toArray)
            scanlines := header.scanlines fun x y _ => entries.idxOf (r.entry x y) }
        depths := ⟨r.red, r.green, r.blue, 8⟩ }
    else none

/-- The smallest bit depth for a type: "All channels of the PNG image use the smallest allowable sample depth that is not less than any sample depth in the reference image,
and the possible sample values in the reference image are linearly mapped into the next allowable range for the PNG image." (§4.4.5) "When encoding input samples that have a sample depth that
cannot be directly represented in PNG, the encoder scales the samples up to the next higher sample depth that is allowed by PNG." (§15.3.2) For indices it is the smallest that
has a number for each entry. -/
def Reference.smallestDepth? (r : Reference) (type : ImageType) : Option Nat :=
  let most := [r.red, r.green, r.blue].foldl max 1
  match type with
  | .indexedColor => type.bitDepths.find? fun depth => r.entries.length ≤ 2 ^ depth
  | .greyscaleWithAlpha | .truecolorWithAlpha => type.bitDepths.find? (max most (r.alpha.getD 1) ≤ ·)
  | _ => type.bitDepths.find? (most ≤ ·)

/-- A sample of an image whose colors are multiplied by alpha: "If the original image has premultiplied (also called "associated") alpha data, it can be converted to PNG's
non-premultiplied format by dividing each sample value by the corresponding alpha value, then multiplying by the maximum value for the image bit depth, and rounding to
the nearest integer. In valid premultiplied data, the sample values never exceed their corresponding alpha values, so the result of the division should always be in the
range 0 to 1. If the alpha value is zero, output black (zeroes)." (§12.3) -/
def unpremultiplied (sample alpha most : Nat) : Nat := if alpha = 0 then 0 else (2 * sample * most + alpha) / (2 * alpha)

end Images.Png
