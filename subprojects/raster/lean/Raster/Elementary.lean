import Init

/-!
# Elementary functions

Programs that draw compute angles and roots, whose values are no rational numbers. Here they are computed with 256 bits after
the binary point and rounded once: what comes out is the binary64 number nearest to the value.

That is also what a C library aims at. It misses by one unit in the last place now and then, each version of each library in
other places, so nothing can be said about those that every browser keeps to.
-/

namespace Raster.Elementary

/-- How many bits after the binary point the computations keep. -/
def precision : Nat := 256

/-- A real number, by its product with 2²⁵⁶ without what is after the point. -/
abbrev Wide := Int

namespace Wide

def one : Wide := 2 ^ precision

@[inline] def mul (x y : Wide) : Wide := (x * y) >>> precision

@[inline] def div (x y : Wide) : Wide := (x <<< precision) / y

/-- The square root of a number that is not negative. -/
def sqrt (x : Wide) : Wide := (x.toNat <<< precision).sqrt

/-- 2ᵖ arccot n = 2ᵖ (1/n - 1/(3n³) + 1/(5n⁵) - …). -/
def arccot (n p : Nat) : Nat :=
  go p 0 (2 ^ p / n)
where
  go : (fuel k power : Nat) → Nat
    | 0, _, _ => 0
    | fuel + 1, k, power => if power == 0 then 0 else power / (2 * k + 1) - go fuel (k + 1) (power / n ^ 2)

/-- 2ᵖ π, by Machin's formula. -/
def piWith (p : Nat) : Nat :=
  4 * (4 * arccot 5 (p + 32) - arccot 239 (p + 32)) >>> 32

def pi : Wide := piWith precision

/-- The sum of a series whose terms go down like the ones of sin and cos: `term` is the one of the power `k` of x, and `square`
is x². -/
def alternate (square : Wide) : (fuel k : Nat) → (term sum : Wide) → Wide
  | 0, _, _, sum => sum
  | fuel + 1, k, term, sum =>
    if term == 0 || term == -1 then sum
    else alternate square fuel (k + 2) (-(mul term square) / ((k + 1) * (k + 2) : Nat)) (sum + term)

/-- cos x and sin x, for x from 0 to π/2. -/
def cosSin (x : Wide) : Wide × Wide :=
  let square := mul x x
  (alternate square precision 0 one 0, alternate square precision 1 x 0)

/-- arctan x, for x from 0 to 1: the arctangent of x is twice that of x / (1 + √(1 + x²)). -/
def arctan (x : Wide) : Wide :=
  let halve (x : Wide) : Wide := div x (one + sqrt (one + mul x x))
  let small := halve (halve (halve (halve x)))
  16 * series (mul small small) precision 0 small 0
where
  series (square : Wide) : (fuel k : Nat) → (power sum : Wide) → Wide
    | 0, _, _, sum => sum
    | fuel + 1, k, power, sum =>
      if power == 0 || power == -1 then sum
      else series square fuel (k + 1) (-(mul power square)) (sum + power / (2 * k + 1 : Nat))

/-- arccos x, for x from -1 to 1. -/
def arccos (x : Wide) : Wide :=
  let far := sqrt (one - mul x x)
  let near := if x < 0 then -x else x
  let angle := if far ≤ near then arctan (div far near) else pi / 2 - arctan (div near far)
  if x < 0 then pi - angle else angle

end Wide

open Float.Model (UnpackedFloat)

/-- The binary64 number that is nearest to n · 2ᵉ. -/
def nearest (n e : Int) : Float :=
  .ofModel (.pack (if n = 0 then .zero .positive
    else .round .binary64 (if n < 0 then .negative else .positive) n.natAbs e))

/-- The cosine and the sine of m · 2ᵉ. -/
def cosSin (m : Nat) (e : Int) : Wide × Wide :=
  -- how often π/2 goes into the angle, and what is left, with as many bits of π as its size asks for
  let p := precision + 64 + (e + 64).toNat
  let half := Wide.piWith p / 2
  let x := if 0 ≤ e + p then m <<< (e + p).toNat else m >>> (-(e + p)).toNat
  let (c, s) := Wide.cosSin ((x % half) >>> (p - precision) : Nat)
  match x / half % 4 with | 0 => (c, s) | 1 => (-s, c) | 2 => (-c, -s) | _ => (s, -c)

/-- cos x -/
def cos (x : Float) : Float :=
  match x.toModel.unpack with
  | .finite _ m e _ => nearest (cosSin m e).1 (-precision)
  | .zero _ => 1
  | _ => .nan

/-- sin x -/
def sin (x : Float) : Float :=
  match x.toModel.unpack with
  | .finite sign m e _ =>
    let s := (cosSin m e).2
    -- a number this small is its own sine
    if e < -120 then x else nearest (match sign with | .positive => s | .negative => -s) (-precision)
  | .zero _ => x
  | _ => .nan

/-- arccos x -/
def acos (x : Float) : Float :=
  if x == 1 then 0
  else if -1 ≤ x && x < 1 then
    match x.toModel.unpack with
    | .finite sign m e _ =>
      let x : Int := if 0 ≤ e + precision then m <<< (e + precision).toNat else m >>> (-(e + precision)).toNat
      nearest (Wide.arccos (match sign with | .positive => x | .negative => -x)) (-precision)
    | _ => nearest (Wide.pi / 2) (-precision)
  else .nan

/-- The integer part of a cube root, below 2ᵇ. -/
def cubeRoot (n : Nat) : (b : Nat) → Nat :=
  go 0
where
  go (root : Nat) : (b : Nat) → Nat
    | 0 => root
    | b + 1 => if (root + 2 ^ b) ^ 3 ≤ n then go (root + 2 ^ b) b else go root b

/-- ∛x -/
def cbrt (x : Float) : Float :=
  match x.toModel.unpack with
  | .finite sign m e _ =>
    -- m 2ᵉ = n 2³ᶠ, where the root of n has 64 bits at least
    let f := (e - 192) / 3
    let n := m <<< (e - 3 * f).toNat
    let root := cubeRoot n 100
    -- one more bit, which says that the root is not exact
    let root := 2 * root + if root ^ 3 == n then 0 else 1
    nearest (match sign with | .positive => root | .negative => -root) (f - 1)
  | _ => x

end Raster.Elementary
