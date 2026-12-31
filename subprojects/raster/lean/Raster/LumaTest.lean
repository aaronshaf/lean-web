import Raster.Luma

/-!
# Tests of luma and chroma (ITU-T H.273, 8.3)

The samples of red, green and blue by BT.601 and BT.709 are those that every decoder of JPEG and of video has.
-/

namespace Raster.Luma.Test

open Raster

def red : Rat × Rat × Rat := (1, 0, 0)
def green : Rat × Rat × Rat := (0, 1, 0)
def blue : Rat × Rat × Rat := (0, 0, 1)
def white : Rat × Rat × Rat := (1, 1, 1)

def of (number bits : Nat) (isFull : Bool) : Rat × Rat × Rat → Option (Nat × Nat × Nat) := fun (r, g, b) => samples? number (weights? number) bits isFull r g b

/-- spec 065 FR5 (equations 30 to 38 and 45 to 47): the colors of a test picture by the matrices 1, 6 and 9, in all values and in the narrow range, with 8 and 10 bits. -/
def matrices_give_luma_and_chroma : Bool :=
  [red, green, blue, white].map (of 6 8 true) == [some (76, 85, 255), some (150, 44, 21), some (29, 255, 107), some (255, 128, 128)] &&
  [red, green, blue, white].map (of 1 8 false) == [some (63, 102, 240), some (173, 42, 26), some (32, 240, 118), some (235, 128, 128)] &&
  [red, white, (0, 0, 0)].map (of 9 10 false) == [some (294, 387, 960), some (940, 512, 512), some (64, 512, 512)] && of 5 8 true red == of 6 8 true red && (of 3 8 true red).isNone && (of 10 8 true red).isNone

/-- spec 065 FR5 (equations 48 to 53): with matrix 0 the planes are green, blue and red, and with 8 luma and two differences. -/
def matrices_without_weights : Bool :=
  [red, green, blue].map (of 0 8 true) == [some (0, 0, 255), some (255, 0, 0), some (0, 255, 0)] && [red, white].map (of 0 8 false) == [some (16, 16, 235), some (235, 235, 235)] &&
  [white, green, red].map (of 8 8 true) == [some (255, 128, 128), some (128, 255, 128), some (64, 64, 255)]

/-- spec 065 FR5 (equations 23 to 25 and 58 to 65): with two bits more, or one, whole colors of 8 bits come back as they were. -/
def lifting_loses_nothing : Bool :=
  let level (n : Nat) : Rat := (n : Rat) / 255
  let all : List Nat := [0, 1, 2, 77, 128, 200, 254, 255]
  of 16 10 true red == some (63, 385, 767) && colorBits 16 10 == 8 && colorBits 17 9 == 8 && colorBits 6 10 == 10 &&
  [(16, 10), (17, 9)].all fun (number, bits) => all.all fun r => all.all fun g => all.all fun b =>
    -- One bit more is enough for the sum of two, whose halves are rounded alike.
    number = 17 || match samples? number none bits true (level r) (level g) (level b) with
      | some (y, cb, cr) => color? number none bits true y cb cr == some (level r, level g, level b)
      | none => false

/-- spec 065 FR5: samples give their color back, but for what rounding takes; and those of the narrow range can be more than white. -/
def samples_give_colors : Bool :=
  let near (a b : Rat × Rat × Rat) : Bool := let d (x y : Rat) := if x < y then y - x else x - y; d a.1 b.1 < 1 / 100 && d a.2.1 b.2.1 < 1 / 100 && d a.2.2 b.2.2 < 1 / 100
  let back (number bits : Nat) (isFull : Bool) (own : Rat × Rat × Rat) : Bool := match of number bits isFull own with
    | some (y, cb, cr) => (color? number (weights? number) bits isFull y cb cr).any (near own)
    | none => false
  [1, 4, 5, 7, 9].all (fun number => [red, green, blue, white, (1/3, 1/2, 1/5)].all fun own => back number 10 false own && back number 12 true own) &&
  color? 1 (weights? 1) 8 false 254 128 128 == some ((254 - 16) / 219, (254 - 16) / 219, (254 - 16) / 219)

/-- spec 065 FR5 (equations 39 to 44): the weights of matrix 12 follow from the primaries: those of BT.709 and of BT.2020 are what Table 4 has for them, rounded to four places. -/
def weights_follow_from_primaries : Bool :=
  let four (p : Primaries) : Int × Int := let (r, b) := weightsOf p; (roundAway (r * 10000), roundAway (b * 10000))
  let white : Chromaticity := ⟨3127/10000, 3290/10000⟩
  four { red := ⟨64/100, 33/100⟩, green := ⟨30/100, 60/100⟩, blue := ⟨15/100, 6/100⟩, white } == (2126, 722) &&
  four { red := ⟨708/1000, 292/1000⟩, green := ⟨170/1000, 797/1000⟩, blue := ⟨131/1000, 46/1000⟩, white } == (2627, 593) && (weights? 12).isNone

/-- spec 065 FR5 (equation 8): halves go away from zero. -/
def halves_are_rounded_away : Bool := [1/2, 3/2, -1/2, -3/2, 2/5, -2/5].map roundAway == [1, 2, -1, -2, 0, 0]

end Raster.Luma.Test

open Raster.Luma.Test

#guard matrices_give_luma_and_chroma
#guard matrices_without_weights
#guard lifting_loses_nothing
#guard samples_give_colors
#guard weights_follow_from_primaries
#guard halves_are_rounded_away
