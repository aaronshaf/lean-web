import Images.Png.Decode

/-!
# What the samples of an image mean (PNG 3 §4.3, §6.1, §11.3.2)

"The RGB color space in which color samples are situated may be specified in one of four ways" (§4.3). Here is which of the chunks of a datastream says it, and
what it says in numbers. "Greyscale samples represent luminance if the transfer curve is indicated (by gAMA, sRGB, iCCP) or cICP; or device-dependent greyscale if
not. RGB samples represent calibrated color information if the color space is indicated (by gAMA and cHRM, sRGB, iCCP, or cICP; or uncalibrated device-dependent
color if not. Sample values are not necessarily proportional to light intensity; the gAMA chunk specifies the relationship between sample values and display
output intensity." (§6.1)
-/

namespace Images.Png

open Images.Gen.Png

/-! ## The four ways -/

/-- "pair of x and y values in the xyY space specified at [COLORIMETRY]." (§3) "Chromaticity is a measure of the quality of a color regardless of its
luminance." (§3) -/
structure Chromaticity where
  x : Rat
  y : Rat
deriving Repr, DecidableEq

/-- "the 1931 CIE x,y chromaticities of the red, green, and blue primaries used in the image and the reference white point." (§4.3) -/
structure Primaries where
  white : Chromaticity
  red : Chromaticity
  green : Chromaticity
  blue : Chromaticity
deriving Repr, DecidableEq

/-- What `cHRM` says. "The cHRM chunk may be used to specify the 1931 CIE x,y chromaticities of the red, green, and blue display primaries used in the PNG image,
and the referenced white point." (§11.3.2.1) "A value of 0.3127 would be stored as the integer 31270." (§11.3.2.1) -/
def primariesOf (x : cHRM) : Primaries :=
  let of (x y : Nat) : Chromaticity := ⟨x / cHRM.scale, y / cHRM.scale⟩
  ⟨of x.whitePointX x.whitePointY, of x.redX x.redY, of x.greenX x.greenY, of x.blueX x.blueY⟩

/-- What `gAMA` says: "The gAMA chunk specifies a gamma value." (§11.3.2.2) "A gamma value of 1/2.2 would be stored as the integer 45455." (§11.3.2.2) It is the "value of the exponent of a gamma transfer function."
(§3) "For gAMA these are the reference viewing conditions of the sRGB specification [SRGB]." (§11.3.2.2) -/
def gammaOf (x : gAMA) : Rat := x.imageGamma / gAMA.scale

/-- What says the color space of an image. "For high-end applications the first two methods provides the most flexibility and control. The third method enables one
particular, but extremely common, color space to be indicated. The fourth method, which was standardized before ICC profiles were widely adopted, enables the
exact chromaticities of the RGB data to be specified, along with the gamma correction to be applied (see C. Gamma and chromaticity)." (§4.3) -/
inductive ColorSpace where
  /-- "by CICP image format signaling metadata;" (§4.3) "If present, the cICP chunk specifies the color space (primaries), transfer function, matrix coefficients and
  scaling factor of the image using the code points specified in [ITU-T-H.273]." (§11.3.2.6) "Each of the fields of the cICP chunk corresponds to the parameter of the
  same name in [ITU-T-H.273]." (§11.3.2.6) -/
  | codePoints (points : cICP)
  /-- "by an ICC profile;" (§4.3) "The profile name may be any convenient name for referring to the profile. It is case-sensitive." (§11.3.2.3) "If the iCCP chunk is present, the image samples conform to the color space represented by the embedded ICC profile as defined by the
  International Color Consortium [ICC][ISO_15076-1]." (§11.3.2.3) -/
  | profile (name : ByteArray) (icc : ByteArray)
  /-- "by specifying explicitly that the color space is sRGB when the samples conform to this color space;" (§4.3) "If the sRGB chunk is present, the image samples
  conform to the sRGB color space [SRGB] and should be displayed using the specified rendering intent defined by the International Color Consortium [ICC] or
  [ICC-2]." (§11.3.2.5) -/
  | sRGB (intent : RenderingIntent)
  /-- "by specifying a gamma value and the 1931 CIE x,y chromaticities of the red, green, and blue primaries used in the image and the reference white point." (§4.3)
  One of the two may be there without the other. -/
  | measured (gamma : Option Rat) (primaries : Option Primaries)
deriving DecidableEq

/-- Bytes that a chunk has compressed: "PNG also uses compression method 0 in iTXt, iCCP, and zTXt chunks. Unlike the image data, such datastreams are not split
across chunks; each such chunk contains an independent zlib datastream (see 10.1 Compression method 0)." (§10.3) `none` when it is none. -/
def inflated (data : ByteArray) (limits : Compression.Limits := {}) : Option ByteArray :=
  let whole := Compression.Zlib.decode data limits
  if whole.ended = .done then some whole.output else none

/-- Whether the color space of a profile is one for an image of a type: "The color space of the ICC profile shall be an RGB color space for color images (color types
2, 3, and 6), or a greyscale color space for greyscale images (color types 0 and 4)." (§11.3.2.3) Its name stands at byte 16 of a profile (ICC.1:2022 §7.2.6). -/
def isProfileFor (type : ImageType) (icc : ByteArray) : Bool :=
  icc.extract 16 20 = if type = .greyscale || type = .greyscaleWithAlpha then "GRAY".toUTF8 else "RGB ".toUTF8

/-- What the chunks of some types say of the color space, those of one line of table 1. "The compression method entry is followed by a compressed profile that makes
up the remainder of the chunk. Decompression of this datastream yields the embedded ICC profile." (§11.3.2.3) A profile that is none is an unexpected value, and its
chunk is ignored. -/
def Reading.spaceBy (r : Reading) (types : List ChunkType) (limits : Compression.Limits := {}) : Option ColorSpace :=
  let from? {α : Type} (type : ChunkType) (f : ChunkData → Option α) : Option α := if types.contains type then r.find? f else none
  let gamma := from? .gAMA fun | .gAMA x => some (gammaOf x) | _ => none
  let primaries := from? .cHRM fun | .cHRM x => some (primariesOf x) | _ => none
  (from? .cICP fun | .cICP x => some (.codePoints x) | _ => none) <|>
  (from? .iCCP fun
    | .iCCP x => do
      let icc ← inflated x.compressedProfile limits
      let type ← r.known.bind (·.type?)
      if isProfileFor type icc then some (.profile x.profileName icc) else none
    | _ => none) <|>
  (from? .sRGB fun | .sRGB x => (RenderingIntent.of? x.renderingIntent).map .sRGB | _ => none) <|>
  if gamma.isSome || primaries.isSome then some (.measured gamma primaries) else none

/-- The color space of an image, by the chunks that a decoder understands. "Table 1 is a list of chunk types that provide color space information, each with an
associated Priority number. If a single image contains more than one of these chunk types, the chunk with the lowest Priority number should take precedence and any
higher-numbered chunk types should be ignored." (§4.3) "This chunk is ignored unless it is the highest-precedence color chunk understood by the decoder." (§11.3.2.1,
§11.3.2.2, §11.3.2.3, §11.3.2.5) "This chunk, if understood by the decoder, is the highest-precedence color chunk." (§11.3.2.6) "The video format signaling SHOULD be
used when processing the image, including by a decoder or when rendering the image." (§11.3.2.6)

`none` is an image without any of them: "For consistency, viewers for document formats such as HTML, or vector graphics such as SVG, should treat embedded or linked
PNG images with unknown gamma value in the same way that they treat other untagged images." (§13.13) -/
def Reading.colorSpace? (r : Reading) (isUnderstood : ChunkType → Bool := fun _ => true) (limits : Compression.Limits := {}) : Option ColorSpace :=
  colorChunkPriority.findSome? fun types => r.spaceBy (types.filter isUnderstood) limits

/-- Whether the samples are full-range: "If Video Full Range Flag value is 1, then the image is a full-range image." (§11.3.2.6) "If Video Full Range Flag value is 0,
then the image is a narrow-range image." (§11.3.2.6) An image that says nothing is an "image where reference black and white correspond, respectively, to sample
values 0 and 2^{bit depth} - 1." (§3) This is about the color only: "Gamma correction is not applied to the alpha channel, if present. Alpha samples are always full-range and represent
a linear fraction of full opacity." (§4.3)

"If Video Full Range Flag is 0 (a narrow-range image), recommended practice is to define transfer functions such as EOTF or inverse OETF over the extended range, so as to include
negative values." (§11.3.2.6) `cICP.extended` does it to a transfer function. -/
def ColorSpace.isFullRange : ColorSpace → Bool
  | .codePoints points => points.videoFullRangeFlag != 0
  | _ => true

/-! ## The depths of the original samples (§11.3.2.4) -/

/-- How many bits of each sample come from the reference image. -/
structure Depths where
  red : Nat
  green : Nat
  blue : Nat
  alpha : Nat
deriving Repr, DecidableEq

/-- The depths that a chunk writes down. -/
def significantIn : ChunkData → Option sBIT
  | .sBIT x => some x
  | _ => none

/-- The depths of an image. "The sBIT chunk defines the original number of significant bits (which can be less than or equal to the sample depth)." (§11.3.2.4) "If the
sBIT chunk is not present, then all of the sample bits of all channels are to be treated as significant." (§11.3.2.4) "Note that sBIT does not provide a sample depth
for the alpha channel that is implied by a tRNS chunk; in that case, all of the sample bits of the alpha channel are to be treated as significant." (§11.3.2.4) "In
the absence of recorded sample depths, the reference image sample depth equals the PNG image sample depth." (§4.4.5) -/
def Reading.depths (r : Reading) (header : Header) : Depths :=
  let all := header.sampleDepth
  match r.find? significantIn with
  | some (.colorType0 grey) => ⟨grey, grey, grey, all⟩
  | some (.colorTypes2And3 red green blue) => ⟨red, green, blue, all⟩
  | some (.colorType4 grey alpha) => ⟨grey, grey, grey, alpha⟩
  | some (.colorType6 red green blue alpha) => ⟨red, green, blue, alpha⟩
  | none => ⟨all, all, all, all⟩

/-- A pixel of the reference image: "When an sBIT chunk is present, the reference image data can be recovered by shifting right to the sample depth specified by sBIT."
(§13.12) "This allows decoders to recover the original data by shifting right." (§12.4) "However, the encoder is required to have used a method that preserves the high-order bits, so shifting
always works." (§13.12) "This allows PNG decoders to recover the original data losslessly even if the data had a sample depth not directly supported by PNG." (§11.3.2.4) -/
def Header.original (header : Header) (depths : Depths) (pixel : Pixel) : Pixel :=
  let shift (sample depth : Nat) : Nat := shiftDown sample header.sampleDepth depth
  ⟨shift pixel.red depths.red, shift pixel.green depths.green, shift pixel.blue depths.blue, shift pixel.alpha depths.alpha⟩

/-! ## What the image was made on (§11.3.2.7, §11.3.2.8) -/

/-- What `mDCV` says. "If present, the mDCV chunk characterizes the Mastering Display Color Volume (mDCV) used at the point of content creation, as specified in
[SMPTE-ST-2086]." (§11.3.2.7) The luminances are in cd/m². -/
structure Mastering where
  primaries : Primaries
  maximum : Rat
  minimum : Rat
deriving Repr, DecidableEq

/-- "The color primaries are encoded as three pairs of PNG two-byte unsigned integers, in the order x and then y, each representing the x or y primary chromaticity
value divided by the divisor value." (§11.3.2.7) "The maximum and minimum luminance values are encoded as PNG four-byte unsigned integers, representing the absolute
luminance value in cd/m^{2} divided by the divisor value." (§11.3.2.7) "The divisor maps from actual value to stored value. For example, the unitless divisor of
0.00002 for the primaries and white point would store the chromaticity (0.6800, 0.3200) as {34000, 16000}." (§11.3.2.7) "For RGB color spaces, this
corresponds to the order R, G, B." (§11.3.2.7) -/
def masteringOf (x : mDCV) : Mastering :=
  let primary (i : Nat) : Chromaticity :=
    let own := x.masteringDisplayColorPrimaryChromaticities[i]?.getD ⟨0, 0⟩
    ⟨own.x * mDCV.masteringDisplayColorPrimaryChromaticitiesDivisor, own.y * mDCV.masteringDisplayColorPrimaryChromaticitiesDivisor⟩
  let white := x.masteringDisplayWhitePointChromaticity
  { primaries :=
      { white := ⟨white.x * mDCV.masteringDisplayWhitePointChromaticityDivisor, white.y * mDCV.masteringDisplayWhitePointChromaticityDivisor⟩
        red := primary 0, green := primary 1, blue := primary 2 }
    maximum := x.masteringDisplayMaximumLuminance * mDCV.masteringDisplayMaximumLuminanceDivisor
    minimum := x.masteringDisplayMinimumLuminance * mDCV.masteringDisplayMinimumLuminanceDivisor }

/-- What `cLLI` says, in cd/m². "A value of zero for either MaxCLL or MaxFALL means that the value is unknown or not currently calculable." (§11.3.2.8) Then it is
`none` here. -/
structure LightLevel where
  /-- "MaxCLL (Maximum Content Light Level) uses a static metadata value to indicate the maximum light level of any single pixel (in cd/m^{2}, also known as nits) of
  the entire playback sequence." (§11.3.2.8) -/
  maximum : Option Rat
  /-- "MaxFALL (Maximum Frame Average Light Level) uses a static metadata value to indicate the maximum value of the frame average light level (in cd/m^{2}, also known
  as nits) of the entire playback sequence." (§11.3.2.8) -/
  maximumOfAverages : Option Rat
deriving Repr, DecidableEq

/-- "The MaxCLL and MaxFALL values are encoded as PNG four-byte unsigned integers." (§11.3.2.8) -/
def lightLevelOf (x : cLLI) : LightLevel :=
  let known (value : Nat) (divisor : Rat) : Option Rat := if value = 0 then none else some (value * divisor)
  ⟨known x.maximumContentLightLevel cLLI.maximumContentLightLevelDivisor, known x.maximumFrameAverageLightLevel cLLI.maximumFrameAverageLightLevelDivisor⟩

/-- The light levels of some frames, by the luminance of each pixel: "MaxFALL is calculated by first averaging the decoded luminance values of all the pixels in each
frame, and then using the value for the frame with the highest value." (§11.3.2.8) "Each frame is analyzed." (§11.3.2.8) -/
def lightLevelOfFrames (frames : List (List Rat)) : LightLevel :=
  let most (values : List Rat) : Option Rat := values.max?.bind fun value => if value = 0 then none else some value
  ⟨most frames.flatten, most (frames.filterMap fun pixels => if pixels = [] then none else some (pixels.sum / pixels.length))⟩

/-- What the datastream says of the display that its image was made on. "Mastering metadata may also be provided." (§4.3) -/
def Reading.mastering? (r : Reading) : Option Mastering := r.find? fun | .mDCV x => some (masteringOf x) | _ => none

/-- What the datastream says of its light. -/
def Reading.lightLevel? (r : Reading) : Option LightLevel := r.find? fun | .cLLI x => some (lightLevelOf x) | _ => none

end Images.Png
