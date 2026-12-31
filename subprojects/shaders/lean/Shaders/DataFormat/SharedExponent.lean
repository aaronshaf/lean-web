import Shaders.DataFormat.Block

/-!
# A shared exponent

The format of 32 bits with three numbers that have one exponent (Khronos Data Format Specification, §5.20.4, and the example `exampledescriptor_e5b9g9r9` of §11).
-/

namespace Shaders.DataFormat

/-- “red = red_shared × 2^(E_shared − B − N)”, and so on, where “N = 9 (= number of mantissa bits per component)” and “B = 15 (= exponent bias)”. The example has the mantissas at the bits 0, 9 and 18, and
the exponent at the bit 27. -/
def rgb9e5 (texel : Nat) : List Component :=
  let exponent : Int := slice texel 31 27
  let channel (first : Nat) : Component := .scaled (slice texel (first + 8) first) (exponent - 15 - 9)
  [channel 0, channel 9, channel 18, .one]

end Shaders.DataFormat
