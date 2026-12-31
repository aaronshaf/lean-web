import Shaders.Wgsl.Texel

/-!
# The formats of WebGPU's textures

`GPUTextureFormat` (WebGPU §6.3) names more than WGSL's texel formats: those with sRGB conversions, and those with a depth or a stencil aspect. A format whose texels stand in blocks is in `Blocks.lean`.
-/

namespace Shaders.Wgsl

/-- The channels of a `GPUTextureFormat`: those of WGSL's texel format, with the sRGB conversions where its name asks for them, or of a depth or a stencil aspect. “If the format has the `-srgb` suffix, then
sRGB conversions from gamma to linear and vice versa are applied during the reading and writing of color values in the shader” (WebGPU §6.3). “The values are (V, 0, 0, 1)” (§26.1.2.1), and a stencil value is
an unsigned integer. -/
def TexelFormatLayout.named? (format : String) : Option TexelFormatLayout :=
  let aspects := [("depth16unorm", "16unorm"), ("depth32float", "32float"), ("depth24plus", "32float"), ("stencil8", "8uint")]
  let own (format : String) : Option TexelFormatLayout := (Gen.texelFormats.find? (·.format.name = format)).map fun row => .ofFormat row.format
  if format.endsWith "-srgb" then (own (format.dropEnd 5).toString).map (·.withSRGB)
  else match own format with
    | some l => some l
    | none => (aspects.lookup format).bind fun channel => (Gen.channelFormats.find? (·.format.name = channel)).map fun c => .ofAspect c.format

/-- The bytes of a texel, the first one first. -/
def TexelFormatLayout.bytesOf (l : TexelFormatLayout) (texel : Texel) : List Nat :=
  let bits := l.bitsOf texel
  (List.range ((l.bits + 7) / 8)).map fun i => bits / 256 ^ i % 256

end Shaders.Wgsl
