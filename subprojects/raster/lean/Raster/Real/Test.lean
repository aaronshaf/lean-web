import Raster.Elementary
import Raster.Real.Elementary
import Raster.Real.Format

/-!
# Bounds of real numbers, by hand

Values whose digits are known, and those that `Raster.Elementary` has with 256 bits.
-/

namespace Raster.Real.Test

open Raster.Real

/-- `n / d`, between two numbers. -/
def fraction (n : Int) (d : Nat) : Interval := ofRat 300 (mkRat n d)

/-- Whether bounds have a number with 50 digits in the last of which it can be wrong by one, and are not further apart than `2^(-200)`. -/
def isNear (i : Option Interval) (n : Int) (digits : Nat := 50) : Bool := match i with
  | some i => i.meets ⟨(fraction (n - 1) (10 ^ digits)).low, (fraction (n + 1) (10 ^ digits)).high⟩ && i.high - i.low ≤ twoTo (-200)
  | none => false

/-- spec 065 FR5: 50 digits of numbers that are in every table. -/
def known_values : Bool :=
  isNear (some ((pi 256).interval 256)) 314159265358979323846264338327950288419716939937510 &&
  isNear (exp 256 1) 271828182845904523536028747135266249775724709369996 &&
  isNear (exp 256 (-1)) 36787944117144232159552377016146086744581113103177 &&
  isNear (exp2 256 (twoTo (-1))) 141421356237309504880168872420969807856967187537694 &&
  isNear (ln 256 2) 69314718055994530941723212145817656807550013436026 &&
  isNear (ln 256 10) 230258509299404568401799145468436420760110148862877 &&
  isNear (log2 256 10) 332192809488736234787031942948939017586483139302458 &&
  isNear (sqrt 256 2) 141421356237309504880168872420969807856967187537694 &&
  isNear ((sinCos 256 1).map (·.1)) 84147098480789650665250232163029899962256306079837 &&
  isNear ((sinCos 256 1).map (·.2)) 54030230586813971740093660744297660373231042061792 &&
  isNear (some (arctan 256 1)) 78539816339744830961566084581987572104929234984378 &&
  isNear (some (arctan 256 (-2))) (-110714871779409050301706546017853704007004764540143)

#guard known_values

/-- spec 065 FR5: what is exact is one number, and what is outside of a domain has no bounds. -/
def exact_values : Bool :=
  exp2 64 10 = some (.point 1024) && log2 64 (twoTo (-3)) = some (.point (-3)) && sqrt 64 144 = some (.point 12) && sqrt 64 0 = some (.point 0) &&
  arctan 64 0 = .point 0 && quotient 20 6 3 = .point 2 && ofRat 4 (mkRat 3 16) = .point (scaled 3 (-4)) && ofRat 3 (mkRat 3 16) = ⟨scaled 1 (-3), scaled 2 (-3)⟩ &&
  ln 64 0 = none && ln 64 (-1) = none && sqrt 64 (-1) = none && exp 64 (twoTo 21) = none && (sinCos 64 (twoTo 33)) = none &&
  Interval.arctan2 64 (.point 0) (.point 0) = none

#guard exact_values

/-- The numbers `n / 7` for some `n`, as binary64 has them. -/
def arguments : List Dyadic := (List.range 60).map fun (n : Nat) => binary64.nearest (ofRat 80 (mkRat (13 * (n : Int) - 390) 7)).low

def toFloat (x : Dyadic) : Float := .ofBits (binary64.bitsOf x).toUInt64

/-- Whether both bounds have the same nearest number in binary64, which is this one. -/
def isNearest (i : Option Interval) (x : Float) : Bool := match i with
  | some i => toFloat (binary64.nearest i.low) == x && toFloat (binary64.nearest i.high) == x
  | none => false

/-- spec 065 FR5, FR12: both bounds have the same nearest number, and it is the one of `Raster.Elementary`. -/
def nearest_numbers_agree : Bool := arguments.all fun x =>
  isNearest ((sinCos 128 x).map (·.1)) (Elementary.sin (toFloat x)) && isNearest ((sinCos 128 x).map (·.2)) (Elementary.cos (toFloat x))

#guard nearest_numbers_agree

/-- spec 065 FR5: bounds of all numbers of an interval, for angles in degrees: they are close where the function has no greatest or least value in
between, and have it where it does. -/
def intervals_have_their_values : Bool :=
  let degrees (n : Int) : Interval := (((pi 200).timesInt n).overNat 180).interval 200
  let isAt (i : Option Interval) (q : Rat) : Bool := i.any fun i => i.low.toRat ≤ q && q ≤ i.high.toRat && i.high - i.low ≤ twoTo (-170)
  isAt ((degrees 270).sin 200) (-1) && isAt ((degrees 270).cos 200) 0 && isAt ((degrees 390).sin 200) (mkRat 1 2) && isAt ((degrees (-120)).cos 200) (mkRat (-1) 2) &&
  isAt ((degrees 3600).cos 200) 1 && isAt ((degrees 90).sin 200) 1 && isAt ((degrees (-90)).sin 200) (-1) && isAt ((degrees 36180).cos 200) (-1) &&
  ((Interval.mk 1 2).sin 64).any (fun i => i.high = 1 && i.meets ⟨(fraction 84147 100000).low, (fraction 84148 100000).high⟩ && !i.meets ⟨0, (fraction 84146 100000).low⟩) && (Interval.mk 0 6).cos 64 = some ⟨-1, 1⟩ && (Interval.mk 0 7).sin 64 = some ⟨-1, 1⟩ &&
  ((Interval.mk 2 3).pow 64 (.mk 2 3)).any (fun i => i.has 4 && i.has 27 && 3 ≤ i.low && i.high ≤ 28) &&
  ((Interval.point 1).pow 64 (.point 5)) = some (.point 1) && (Interval.mk 0 1).pow 64 (.point 2) = none &&
  ((Interval.point 2).sqrt 64).any (fun i => i.has (scaled 1414213562 0 * twoTo (-30)) || (i.mul i).has 2) && (Interval.mk (-1) 1).sqrt 64 = none

#guard intervals_have_their_values

/-- spec 065 FR5: the angles of a box, by the quadrants that it is in: with an axis in it, with the jump of the angle in it, and with the origin. -/
def boxes_have_their_angles : Bool :=
  let isFrom (y x : Interval) (first last : Int) : Bool := (Interval.arctan2 100 y x).any fun i =>
    let near (x : Dyadic) (eighths : Int) : Bool := ((((pi 100).timesInt eighths).overNat 8).interval 100).widen (twoTo (-90)) |>.has x
    near i.low first && near i.high last
  isFrom (.point 1) (.point 1) 2 2 && isFrom (.point 1) ⟨-1, 1⟩ 2 6 && isFrom (.point (-1)) ⟨-1, 1⟩ (-6) (-2) && isFrom ⟨-1, 1⟩ (.point 1) (-2) 2 &&
  isFrom ⟨-1, 1⟩ (.point (-1)) (-8) 8 && isFrom ⟨0, 1⟩ (.point (-1)) (-8) 8 && isFrom (.point 0) (.point (-1)) 8 8 && isFrom (.point 0) ⟨-2, -1⟩ 8 8 &&
  isFrom (.point 0) ⟨1, 2⟩ 0 0 && isFrom ⟨1, 2⟩ (.point 0) 4 4 && isFrom ⟨-1, 1⟩ ⟨-1, 1⟩ (-8) 8 && isFrom ⟨1, 2⟩ ⟨-2, -1⟩ 5 7 = false &&
  isFrom (.point 0) ⟨-1, 1⟩ (-8) 8 && isFrom (.point 0) ⟨-1, 0⟩ (-8) 8 && isFrom ⟨0, 1⟩ (.point 1) 0 2 && isFrom ⟨0, 1⟩ (.point 0) (-8) 8 && Interval.arctan2 100 (.point 0) (.point 0) = none

#guard boxes_have_their_angles

/-- spec 065 FR5: a comparison is decided when it is the same for all numbers between the bounds. -/
def comparisons_say_when_they_know : Bool :=
  Interval.less ⟨1, 2⟩ ⟨3, 4⟩ = some true && Interval.less ⟨3, 4⟩ ⟨1, 3⟩ = some false && Interval.less ⟨1, 3⟩ ⟨3, 4⟩ = none &&
  Interval.same ⟨1, 2⟩ ⟨3, 4⟩ = some false && Interval.same (.point 3) (.point 3) = some true && Interval.same ⟨1, 3⟩ ⟨3, 4⟩ = none

#guard comparisons_say_when_they_know

/-- Numbers of every size and both signs, some of them next to multiples of `ln 2` and of `π / 2`, where an argument is brought to the end of what a
series is good for. -/
def hardArguments : List Dyadic :=
  let near (c : Fixed) : List Dyadic := [-3000, -200, -7, -5, -2, -1, 1, 2, 3, 10, 400, 5000].flatMap fun n =>
    let i := (c.timesInt n).interval 300
    [40, 60, 90].flatMap fun digits => [i.low.roundDown digits, i.high.roundUp digits]
  near (ln2 300) ++ near ((pi 300).overNat 2) ++ [-20, -3, -1, 1, 2, 9].map fun n => scaled n (-60)

/-- spec 065 FR5: what is known with few digits and what is known with many have numbers in common. -/
def digits_agree : Bool := hardArguments.all fun x =>
  let agree (f : Nat → Option Interval) : Bool := [30, 60, 90].all fun p => match f p, f 300 with
    | some coarse, some fine => coarse.meets fine && fine.high - fine.low ≤ coarse.high - coarse.low
    | none, _ => true
    | _, none => false
  agree (exp · x) && agree (exp2 · x) && agree (fun p => (sinCos p x).map (·.1)) && agree (fun p => (sinCos p x).map (·.2)) && agree (fun p => some (arctan p x)) &&
    (x ≤ 0 || agree (ln · x) && agree (log2 · x) && agree (sqrt · x))

#guard digits_agree

/-- spec 065 FR5: next to the multiples of `ln 2`, where the number of whole ones changes, in steps of half a unit of the last digit. With few digits
there may be no bounds, and there are for the numbers that such digits are for. -/
def exponentials_keep_the_number : Bool := [16, 30, 60, 128].all fun (p : Nat) =>
  let isRight (x : Dyadic) (isThere : Bool) : Bool := match exp p x, exp (p + 200) x with
    | some coarse, some fine => coarse.low ≤ fine.low && fine.high ≤ coarse.high
    | none, _ => !isThere
    | _, none => false
  [-100000, -3000, -101, -7, -2, -1, 1, 2, 5, 90, 3001, 100000].all fun (n : Int) =>
    let multiple := (((ln2 (p + 200)).timesInt n).interval (p + 200)).low.roundDown (p + 1)
    (List.range 121).all fun steps => isRight (multiple + scaled ((steps : Int) - 60) (-1 - (p : Int))) (30 ≤ p)

#guard exponentials_keep_the_number

/-- spec 065 FR5: numbers of all sizes with few digits, and large angles among them. -/
def few_digits_are_enough : Bool := [2, 7, 16, 24, 48].all fun (p : Nat) => (List.range 60).all fun (n : Nat) =>
  let x := scaled ((n * 7919 + 1 : Nat) * (if n % 2 = 0 then 1 else -1)) ((n % 40 : Nat) - 24)
  let isIn (coarse fine : Option Interval) : Bool := match coarse, fine with
    | some coarse, some fine => coarse.low ≤ fine.low && fine.high ≤ coarse.high
    | none, _ => true
    | _, none => false
  isIn (exp p x) (exp 400 x) && isIn (exp2 p x) (exp2 400 x) && isIn ((Interval.point x).sin p) ((Interval.point x).sin 400) &&
    isIn ((Interval.point x).cos p) ((Interval.point x).cos 400) && ((Interval.point x).sin p).isSome && ((Interval.point x).sin 48).all (fun i => i.high - i.low ≤ twoTo (-40))

#guard few_digits_are_enough

/-- spec 065 FR5: a quotient of integers that stand for multiples is rounded away from the number, whatever its sign is. -/
def quotients_have_both_signs : Bool :=
  let isRight (a b : Fixed) (q : Rat) : Bool := let i := (a.div 8 b).interval 8; i.low.toRat ≤ q && q ≤ i.high.toRat && i.high - i.low ≤ twoTo (-6)
  isRight ⟨-256, -256⟩ ⟨768, 768⟩ (mkRat (-1) 3) && isRight ⟨256, 256⟩ ⟨768, 768⟩ (mkRat 1 3) &&
  -- -1 / b and 1 / b for every b from 1 to 2.
  (Fixed.div 8 ⟨-256, -256⟩ ⟨256, 512⟩).low = -256 && (Fixed.div 8 ⟨-256, -256⟩ ⟨256, 512⟩).high = -128 &&
  (Fixed.div 8 ⟨256, 256⟩ ⟨256, 512⟩).low = 128 && (Fixed.div 8 ⟨256, 256⟩ ⟨256, 512⟩).high = 256 &&
  (Fixed.div 8 ⟨-256, 256⟩ ⟨256, 512⟩).low = -256 && (Fixed.div 8 ⟨-256, 256⟩ ⟨256, 512⟩).high = 256

#guard quotients_have_both_signs

/-- spec 065 FR5: the sine and the cosine have their greatest and least value in an interval after many turns, too. -/
def turns_are_counted : Bool := [-1000000, -1001, 3, 1000, 123456789].all fun turns =>
  let around (eighths : Int) : Interval := ((((pi 200).timesInt (8 * turns + eighths)).overNat 4).interval 200).widen (twoTo (-3))
  let ends (i : Option Interval) (low high : Bool) : Bool := i.any fun i => (i.low = -1) = low && (i.high = 1) = high
  ends ((around 0).cos 80) false true && ends ((around 4).cos 80) true false && ends ((around 2).cos 80) false false &&
  ends ((around 2).sin 80) false true && ends ((around 6).sin 80) true false && ends ((around 5).sin 80) false false

#guard turns_are_counted

/-- spec 065 FR5: rounded outwards the ends have no more digits than asked for, and the interval has all that it had. -/
def rounding_goes_outwards : Bool :=
  let i := (fraction 1 3).mul (fraction (-1) 7)
  let r := i.round 20
  i ≠ r && r.low ≤ i.low && i.high ≤ r.high && r.high - r.low ≤ twoTo (-20) && r.round 20 = r && (Interval.mk 0 5).round 1 = ⟨0, 8⟩ && (Interval.mk (-5) 0).round 2 = ⟨-6, 0⟩

#guard rounding_goes_outwards

/-- spec 065 FR5: numbers of the formats and their bits. -/
def formats_have_their_bits : Bool :=
  binary32.greatest = scaled (2 ^ 24 - 1) 104 && binary16.greatest = 65504 && binary32.leastNormal = twoTo (-126) &&
  binary16.bitsOf 1 = 0x3C00 && binary16.bitsOf (-2) = 0xC000 && binary16.bitsOf (twoTo (-24)) = 1 && binary16.ofBits 0x3555 = some (scaled 1365 (-12)) &&
  binary16.ofBits 0x7C00 = none && binary16.ofBits 0x8001 = some (-twoTo (-24)) && (List.range 0x7C00).all (fun n => (binary16.ofBits n).map binary16.bitsOf = some n) &&
  binary32.down (ofRat 60 (mkRat 1 3)).low < (ofRat 60 (mkRat 1 3)).low && binary32.nearest 16777217 = 16777216 && binary32.nearest 16777219 = 16777220 &&
  binary16.spacing (twoTo (-20)) = -24 && binary16.down (scaled 5 (-25)) = twoTo (-23) && binary16.up (scaled 5 (-25)) = scaled 3 (-24) &&
  binary16.nearest (scaled 5 (-26)) = twoTo (-24) && binary16.down (twoTo (-30)) = 0 && binary16.up (twoTo (-30)) = twoTo (-24) &&
  binary32.up 1 = 1 && binary32.up (1 + twoTo (-30)) = 1 + twoTo (-23) && binary32.spacing 3 = -22 && binary32.isSubnormal (twoTo (-130)) && !binary32.isSubnormal 0 && !binary16.has 65505

#guard formats_have_their_bits

end Raster.Real.Test
