import Raster.Elementary
import Raster.Libm

/-!
# Elementary functions of Linux, by hand

Numbers with the bits that `sinf`, `cosf`, `powf` and `acosf` of glibc 2.39 have for them, on a processor with FMA: one for each way
through them, and the ones where FMA makes a difference.
-/

namespace Raster.Libm.Test

/-- An angle, and the bits of its sine and of its cosine. -/
def angles : List (Float32 × UInt32 × UInt32) := [
  -- so small that the angle is its sine; without a reduction; with the quick one; with the one for large angles
  (0.0001, 0x38D1B717, 0x3F800000), (0.5, 0x3EF57744, 0x3F60A940), (-0.7, 0xBF24EB73, 0x3F43CCB3), (1, 0x3F576AA4, 0x3F0A5140),
  (-2.5, 0xBF193578, 0xBF4D17BF), (4, 0xBF41BDCF, 0xBF275530), (6, 0xBE8F0F8C, 0x3F75CDB8), (100, 0xBF01A12E, 0x3F5CC0EE),
  (-119, 0x3EBE28AE, 0x3F6DB04C), (121, 0x3F7FB25B, 0xBD47537E), (-1000, 0xBF53AE61, 0x3F0FF813), (1e6, 0xBEB33259, 0x3F6FCEFD),
  (-3e10, 0x3F7E46CB, 0xBDED3E34), (3e38, 0x3F5FF9C4, 0xBEF7F57C)]

/-- spec 065 FR12: every way through `sinf` and `cosf`, and the angles that are none. -/
def known_values : Bool :=
  angles.all (fun (x, s, c) => (sin x).toBits == s && (cos x).toBits == c) &&
    (sin (-0)).toBits == 0x80000000 && (sin (1 / 0)).isNaN && (cos (-1 / 0)).isNaN && (sin (0 / 0)).isNaN && (cos (0 / 0)).isNaN

#guard known_values

/-- spec 065 FR12: where the C library has the number next to the nearest one, so have we. -/
def not_always_the_nearest : Bool :=
  [((0x3F4CF7C8, 0x3F37C295) : UInt32 × UInt32), (0x3F4CFA29, 0x3F37C43D), (0x3F4D084D, 0x3F37CE15), (0x3F4D0A79, 0x3F37CF98)].all
    fun (x, s) => (sin (.ofBits x)).toBits == s && (narrow (Elementary.sin (widen (.ofBits x)))).toBits == s + 1

#guard not_always_the_nearest

/-- spec 065 FR12: the sines that come out differently when products are rounded by themselves, all six from 0 up: the angle,
its sine, and that other one. -/
def sines_with_two_roundings : List (UInt32 × UInt32 × UInt32) := [
  (0x4255B0A9, 0xBC7D08A9, 0xBC7D08A8), (0x42A35C07, 0xBADAA3B4, 0xBADAA3B5), (0x42A35D44, 0x3A44B889, 0x3A44B888),
  (0x42A97360, 0x3DC7B08A, 0x3DC7B089), (0x42CF5854, 0x382EE64E, 0x382EE64F), (0x42E87A55, 0xB5D2257C, 0xB5D2257B)]

/-- The same for nine of the eleven cosines. -/
def cosines_with_two_roundings : List (UInt32 × UInt32 × UInt32) := [
  (0x418A3ADB, 0xB7B4F770, 0xB7B4F76F), (0x418A3ADC, 0xB7A4F770, 0xB7A4F76F), (0x418A3ADD, 0xB794F770, 0xB794F76F),
  (0x418A3ADE, 0xB784F770, 0xB784F76F), (0x41BC76D9, 0xBB803F6B, 0xBB803F6A), (0x4202EB4B, 0x3E821CE2, 0x3E821CE3),
  (0x42687A55, 0xB552257C, 0xB552257B), (0x4280CE28, 0x34FDD672, 0x34FDD671), (0x42D8D23E, 0xBCD25EA8, 0xBCD25EA7)]

/-- spec 065 FR12: both variants of glibc. -/
def variants : Bool :=
  sines_with_two_roundings.all (fun (x, s, t) => (sin (.ofBits x)).toBits == s && (sin (.ofBits x) false).toBits == t) &&
    cosines_with_two_roundings.all fun (x, s, t) => (cos (.ofBits x)).toBits == s && (cos (.ofBits x) false).toBits == t

#guard variants

/-- spec 065 FR12: `powf`: numbers of every size, those too small for their exponent, results that are too large or too small or the
last ones that are neither, numbers below 0 with whole and other powers, and what has a rule of its own. -/
def powers_known : Bool :=
  let (infinite, nan) : Float32 × Float32 := (1 / 0, 0 / 0)
  let values : List (Float32 × Float32 × UInt32) := [
    (2, 0.33333334, 0x3FA14518), (0.001, 0.33333334, 0x3DCCCCCC), (1e-40, 0.33333334, 0x295109BB), (3e38, 0.33333334, 0x54C2D4AF),
    (1.1, -900.5, 0x0190D02A), (0.9999, 7.25, 0x3F7FD07E), (3, 80.7, 0x7F6FEE0C), (16777217, 1.5, 0x51800000),
    (2, 127.99999, 0x7F7FFFA7), (2, 128, 0x7F800000), (1.0000001, 1e9, 0x7F800000), (2, -149, 1), (2, -150, 0), (2, -151, 0),
    (-2, 3, 0xC1000000), (-1.0000001, 8388607, 0xC02DF852), (-2, 2, 0x40800000), (-3, 81, 0xFF800000), (-1.5, 16777216, 0x7F800000),
    (0, 0.33333334, 0), (0, -1, 0x7F800000), (-0, -1, 0xFF800000), (-0, 3, 0x80000000), (infinite, 0.5, 0x7F800000),
    (-infinite, 3, 0xFF800000), (-infinite, -3, 0x80000000), (2, infinite, 0x7F800000), (0.5, infinite, 0), (2, -infinite, 0),
    (-1, infinite, 0x3F800000), (1, nan, 0x3F800000), (nan, 0, 0x3F800000)]
  values.all (fun (x, y, z) => (pow x y).toBits == z) &&
    [(-2, 0.5), (-8, 0.33333334), (-1.0000001, 8388607.5), (nan, 1), (2, nan)].all fun (x, y) => (pow x y).isNaN

#guard powers_known

/-- spec 065 FR12: `acosf`: each part of its range from both sides, the ends, and what is beyond them. -/
def arccosines_known : Bool :=
  let values : List (Float32 × UInt32) := [
    (0, 0x3FC90FDB), (-0, 0x3FC90FDB), (1e-9, 0x3FC90FDB), (0.25, 0x3FA8B807), (-0.25, 0x3FE967AE), (0.4999, 0x3F860E5A),
    (0.5, 0x3F860A92), (0.7, 0x3F4B9F42), (0.999, 0x3D37315A), (1, 0), (-0.5, 0x40060A92), (-0.7, 0x4016280A), (-0.999, 0x40463315),
    (-1, 0x40490FDB)]
  [Arccosine.fdlibm, .fused, .nearest].all fun how =>
    values.all (fun (x, z) => (acos x how).toBits == z) && [1.0000001, -1.5, 1 / 0, 0 / 0].all fun x => (acos x how).isNaN

#guard arccosines_known

/-- spec 065 FR12: the three ways to an arccosine have three answers for some numbers: glibc 2.39 has the first or the second one,
as it was compiled, and from 2.41 on the third one, which is the nearest. -/
def arccosines_that_differ : Bool :=
  let ask (bits : UInt32) : List UInt32 := [Arccosine.fdlibm, .fused, .nearest].map fun how => (acos (.ofBits bits) how).toBits
  ask 0x3D72D1ED == [0x3FC17828, 0x3FC17827, 0x3FC17827] && ask 0x3D4A7584 == [0x3FC2BB85, 0x3FC2BB86, 0x3FC2BB85] &&
    ask 0x3C00063C == [0x3FC80FCE, 0x3FC80FCE, 0x3FC80FCD]

#guard arccosines_that_differ

/-- spec 065 FR12: `fmodf`, `nextafterf` and the conversions between binary32 and binary64. -/
def numbers : Bool :=
  (fmod (-7.5) 2).toBits == 0xBFC00000 && (fmod 1e10 6.2831855).toBits == 0x407D5C64 && (fmod 4 2).toBits == 0 &&
    (fmod (-4) 2).toBits == 0x80000000 && fmod 3 (1 / 0) == 3 && (fmod 3 0).isNaN && (fmod (1 / 0) 3).isNaN &&
    (nextUp 0).toBits == 1 && nextDown 1 == 0.99999994 && nextUp 1 == 1.0000001 && nextDown 0 == 0 &&
    nextUp largest == 1 / 0 && nextUp (1 / 0) == 1 / 0 && narrow 1e39 == 1 / 0 && narrow 0.1 == 0.1 &&
    widen 0.1 == 0.100000001490116119384765625 &&
    (least 0 (-0)).toBits == 0 && (greatest (-0) 0).toBits == 0x80000000 && floor (-1.5) == -2 && floor 16777216 == 16777216

#guard numbers

end Raster.Libm.Test
