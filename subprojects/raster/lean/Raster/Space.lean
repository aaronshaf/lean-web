import Raster.Layout

/-!
# What the numbers of a color mean

"A color space is an organization of colors with respect to an underlying colorimetric model, such that there is a clear, objectively-measurable
meaning for any color in that color space." (CSS Color 4 §2) A picture says it in one of four ways: by a name, by the numbers that ITU-T H.273 gives
to primaries and transfer functions, with an ICC profile, or by what was measured. What a file does not say is missing here, too, and whoever draws
it says what it means then (`Space.unsaid`).

That a picture has luma and chroma in the place of its colors, or leaves out the ends of the range, is no part of it (`Raster.Picture`): a JPEG or a WebP
file has an ICC profile and luma both.
-/

namespace Raster

/-- "A chromaticity is a color measurement where the lightness component has been factored out." (CSS Color 4 §2) These are the x and y of CIE 1931. -/
structure Chromaticity where
  x : Rat
  y : Rat
deriving Repr, DecidableEq, Inhabited

/-- "Thus, once linearized, RGB color spaces are additive, and their gamut is defined by the chromaticities of the red, green and blue primaries, plus the
chromaticity of the white point (the color formed by all three primaries at full intensity)." (CSS Color 4 §2) -/
structure Primaries where
  white : Chromaticity
  red : Chromaticity
  green : Chromaticity
  blue : Chromaticity
deriving Repr, DecidableEq, Inhabited

/-- How much light the numbers of a color stand for, where 1 is that of white. -/
inductive Transfer where
  /-- The light is the number to a power, one for each of red, green and blue. An image that is encoded with the exponent 1/2.2 has 2.2 here. -/
  | powers (red green blue : Rat)
  /-- The function that has this number in ITU-T H.273, 8.2. For the number 13 there are two, and which one it is depends on the matrix too
  (`Picture.matrix`). -/
  | codePoint (number : Nat)
deriving Repr, DecidableEq

/-- The same power for all three. -/
def Transfer.power (exponent : Rat) : Transfer := .powers exponent exponent exponent

/-- A color space that a picture can have. Its colors are red, green and blue, or gray, and with an ICC profile they can also be amounts of ink.

The names are those of CSS: "`<predefined-rgb> = srgb | srgb-linear | display-p3 | display-p3-linear | a98-rgb | prophoto-rgb | rec2020 | rec2100-pq |
rec2100-hlg | rec2100-linear`" (CSS Color HDR §7). A canvas can have the first four of them (HTML §4.12.5.4). -/
inductive Space where
  | srgb
  | srgbLinear
  | displayP3
  | displayP3Linear
  | a98Rgb
  | prophotoRgb
  | rec2020
  | rec2100Pq
  | rec2100Hlg
  | rec2100Linear
  /-- The numbers of ITU-T H.273, 8.1 and 8.2, which videos, AVIF and PNG have. The second one is that of a `Transfer.codePoint`. -/
  | codePoints (primaries transfer : Nat)
  /-- The bytes of an ICC profile. -/
  | profile (icc : ByteArray)
  /-- What a file says in numbers of its own. One of the two can be there without the other. -/
  | measured (transfer : Option Transfer) (primaries : Option Primaries)
deriving Repr, DecidableEq

/-- A picture that says nothing. "For compatibility, colors specified in HTML, and untagged images must be treated as being in the sRGB color space ([SRGB])
unless otherwise specified." (CSS Color 4 §3.5) "This rule does not apply to untagged videos, since untagged video should be presumed to be in an
ITU-defined color space." (CSS Color 4 §3.5) -/
def Space.unsaid : Space := .measured none none

/-- The display that a picture was made on: what it can show, and the luminance of its brightest white and of its darkest black, in cd/m². What a file does not
say is `none`, and some files say each of these alone. -/
structure Mastering where
  white : Option Chromaticity := none
  red : Option Chromaticity := none
  green : Option Chromaticity := none
  blue : Option Chromaticity := none
  maximum : Option Rat := none
  minimum : Option Rat := none
deriving Repr, DecidableEq, Inhabited

/-- How bright a picture is, or all pictures of a sequence, in cd/m². What is not known is `none`. -/
structure LightLevel where
  /-- The luminance of the brightest pixel of all. -/
  maximum : Option Rat := none
  /-- Of the averages of the luminance in each picture, the greatest one. -/
  maximumOfAverages : Option Rat := none
deriving Repr, DecidableEq, Inhabited

end Raster
