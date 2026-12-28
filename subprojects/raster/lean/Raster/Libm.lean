import Raster.Binary

/-!
# Sines and cosines of Linux

`sinf` and `cosf` as glibc has them from 2.29 on, which programs on Linux call: they come from Arm's Optimized Routines
(`math/sinf.c`, `math/cosf.c`, `math/sincosf.h` and `math/sincosf_data.c`). An angle is brought to within π/4 of 0, and a
polynomial gives the value in binary64, which is then rounded. It misses the nearest number for one angle in eighty or so, by one
unit in the last place.

glibc has these files as `sysdeps/ieee754/flt-32/s_sinf.c` and `s_cosf.c`, compiled more than once. On a processor with AVX2 and
FMA, as nearly all have now, the loader takes the variant in which every product that is added to something is not rounded by
itself (`sysdeps/x86_64/fpu/multiarch/s_sinf-fma.c`). That changes what comes out for 6 sines and 11 cosines of the
2,139,095,040 angles from 0 up. `isFused` says which variant it is.
-/

namespace Raster.Libm

/-- A binary64 number by its bits. -/
private def bits (n : UInt64) : Float := .ofBits n

/-- a·b + c, with one rounding or with two. -/
@[inline] def add (isFused : Bool) (a b c : Float) : Float := if isFused then a.fma b c else a * b + c

/-- `sinf_poly`: the sine of an angle between −π/4 and π/4 whose square is `x2`, or its cosine if `isCos`, whose sign `isNegative`
turns around. -/
def poly (isFused : Bool) (x x2 : Float) (isNegative isCos : Bool) : Float32 :=
  let add := add isFused
  if isCos then
    -- the polynomial with every coefficient negated is what the second table has
    let sign (c : Float) : Float := if isNegative then -c else c
    let (c0, c1, c2) := (sign 1, sign (bits 0xBFDFFFFFFD0C621C), sign (bits 0x3FA55553E1068F19))
    let (c3, c4) := (sign (bits 0xBF56C087E89A359D), sign (bits 0x3EF99343027BF8C3))
    let x4 := x2 * x2
    let high := add x2 c4 c3
    let low := add x2 c1 c0
    let x6 := x4 * x2
    narrow (add x6 high (add x4 c2 low))
  else
    let (s1, s2, s3) := (bits 0xBFC555545995A603, bits 0x3F81107605230BC4, bits 0xBF2994EB3774CF24)
    let x3 := x * x2
    let high := add x2 s3 s2
    let x7 := x3 * x2
    narrow (add x7 high (add x3 s1 x))

/-- The first 192 bits of 4/π after the binary point, 32 from each byte on: `__inv_pio4`. -/
def inversePi : Array UInt32 := #[
  0xa2, 0xa2f9, 0xa2f983, 0xa2f9836e, 0xf9836e4e, 0x836e4e44, 0x6e4e4415, 0x4e441529,
  0x441529fc, 0x1529fc27, 0x29fc2757, 0xfc2757d1, 0x2757d1f5, 0x57d1f534, 0xd1f534dd, 0xf534ddc0,
  0x34ddc0db, 0xddc0db62, 0xc0db6295, 0xdb629599, 0x6295993c, 0x95993c43, 0x993c4390, 0x3c439041]

/-- `reduce_fast`: what an angle up to 120 is beyond a multiple of π/2, between −π/4 and π/4, and which multiple. -/
def reduceSmall (isFused : Bool) (x : Float) : Float × Int :=
  -- 2/π, times 2²⁴
  let r := x * bits 0x41645F306DC9C883
  let n := (r.toInt32 + 0x800000) >>> 24
  (add isFused (-Float.ofInt n.toInt) (bits 0x3FF921FB54442D18) x, n.toInt)

/-- `reduce_large`: the same for any other angle, without its sign, by the bits of 4/π that matter for it. -/
def reduceLarge (x : UInt32) : Float × Int :=
  let first := ((x >>> 26) &&& 15).toNat
  let part (i : Nat) : UInt64 := (inversePi[first + i]?.getD 0).toUInt64
  let m := ((x &&& 0xffffff) ||| 0x800000) <<< ((x >>> 23) &&& 7)
  -- only 32 bits of the first product count
  let high := (m * (inversePi[first]?.getD 0)).toUInt64
  let sum := ((m.toUInt64 * part 8) >>> 32 ||| (high <<< 32)) + m.toUInt64 * part 4
  let n := (sum + ((1 : UInt64) <<< 61)) >>> 62
  (Float.ofInt (sum - (n <<< 62)).toInt64.toInt * bits 0x3C1921FB54442D18, n.toNat)

/-- `sinf` and `cosf`, for angles that are not near 0. -/
def far (isFused : Bool) (y : Float32) (isCos : Bool) : Float32 :=
  let top := (y.toBits >>> 20) &&& 0x7ff
  if 0x7F8 ≤ top then .ofBits 0x7FC00000
  else
    let isSmall := top < 0x42F
    let (x, n) := if isSmall then reduceSmall isFused (widen y) else reduceLarge y.toBits
    -- in which quarter the signs are looked up; a large angle has lost its own sign
    let quarter := ((if isSmall then n else n + (y.toBits >>> 31).toNat).emod 4).toNat
    let s : Float := if quarter == 0 || quarter == 3 then 1 else -1
    poly isFused (x * s) (x * x) (2 ≤ quarter) ((n.emod 2 == 1) != isCos)

/-- `sinf` -/
def sin (y : Float32) (isFused : Bool := true) : Float32 :=
  let top := (y.toBits >>> 20) &&& 0x7ff
  if top < 0x398 then y
  else if top < 0x3F4 then let x := widen y; poly isFused x (x * x) false false
  else far isFused y false

/-- `cosf` -/
def cos (y : Float32) (isFused : Bool := true) : Float32 :=
  let top := (y.toBits >>> 20) &&& 0x7ff
  if top < 0x398 then 1
  else if top < 0x3F4 then let x := widen y; poly isFused x (x * x) false true
  else far isFused y true

end Raster.Libm
