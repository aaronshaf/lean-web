import Shaders.Wgsl.Numeric

/-!
# Tests of the bounds of what operators and functions can give
-/

namespace Shaders.Test.Wgsl.Accuracy

open Shaders.Wgsl Raster.Real

/-! ## The order of operations (§15.7.5) -/

/-- What an operator makes of some numbers from left to right. -/
def folded (s : Scalar) (operator : String) (all : List Dyadic) : Approx :=
  match all.map fun x => Value.scalar s (.ofFloat x) with
  | [] => .any s
  | first :: rest => match rest.foldlM (fun sum v => evaluate { isEarly := false } operator [sum, v]) first with
    | .ok (.scalar _ x) => x
    | _ => .any s

/-- Numbers of `f16` and `f32`, some with many digits, some far from each other, and some that are nearly each other's negation. -/
def numbers : List (List Dyadic) :=
  let third := binary16.nearest (scaled 0x5555 (-16))
  let long := binary16.nearest (scaled 0x1FFD (-9))
  [[third, long, 7], [long, -long, third], [1, 2, 3, 4], [third, 100, -long, 3], [2048, 1, 1, -2048], [third, third, third, third, third],
    [long, -third, 1000, -1000, twoTo (-9)], [twoTo (-14), third, twoTo (-14)], [0, long, third], [1000, 60, twoTo (-10), third], [long, -7, third, 1, -third]]

/-- Whether bounds have others between them. -/
def contains : Option Interval → Option Interval → Bool
  | some i, some tried => i.low ≤ tried.low ∧ tried.high ≤ i.high
  | none, _ => true
  | _, none => false

/-- spec 067 FR2, FR13: the bounds of sums and products have what every order gives, which is tried here. For four numbers and less they are no other ones, and those for
any count of numbers are not more than eight times as far apart where no number is close to 0 or has another sign. -/
def bounds_have_every_order : Bool :=
  [(Scalar.f16, binary16), (.f32, binary32)].all fun (s, f) => numbers.all fun all => ["+", "*"].all fun operator =>
    let tried := everyOrder f (if operator = "+" then Interval.add else Interval.mul) all.length (all.map .point)
    match folded s operator all with
    | .float _ range (some made) =>
      let many := made.rangeOfMany f
      let isClose : Bool := match many, tried with
        | some i, some j => i.high - i.low ≤ 8 * (j.high - j.low + i.high * twoTo (1 - f.fractionBits))
        | _, _ => false
      contains range tried ∧ contains many tried ∧ (all.length > 4 ∨ range = tried ∨ range.any (·.isPoint)) ∧ (all.any (· < twoTo (-2)) ∨ isClose)
    | .float _ none none => tried.isNone
    | _ => false

#guard bounds_have_every_order

/-- spec 067 FR2, FR13: a product that is just above the least normal number can be below it on the way, for each rounding can go down, and is flushed to zero then. -/
def small_products_can_vanish : Bool :=
  let all : List Dyadic := [twoTo 6, twoTo 6, scaled 0x557 (-11), scaled 0x7bf (-15), scaled 0x6cd (-15), scaled 0x6e9 (-11), scaled 0x4ad (-14), scaled 0x737 (-12)]
  match folded .f16 "*" all with
  | .float _ (some i) _ => i.has 0
  | _ => false

#guard small_products_can_vanish

/-- spec 067 FR2, FR13: a product of matrices has the results of `(AB)v` and of `A(Bv)`, and one of small integers has a single one. -/
def matrices_have_every_order : Bool :=
  let x (n : Int) : Dyadic := binary32.nearest (scaled (0x5555555 * n) (-26))
  let mat (all : List (List Dyadic)) : Value := .mat .f32 (all.map (·.map .ofFloat))
  let vec (all : List Dyadic) : Value := .vec .f32 (all.map .ofFloat)
  let times (a b : Value) : Evaluated Value := evaluate { isEarly := false } "*" [a, b]
  let ranges (v : Evaluated Value) : List (Option Interval) := match v with
    | .ok (.vec _ all) => all.map fun | .float _ range _ => range | _ => none
    | _ => []
  let isInside (a b v : Value) : Bool :=
    let left := ranges (do times (← times a b) v)
    let right := ranges (do times a (← times b v))
    let alone := ranges (do times (← times a b).settled v)
    left.length = 2 ∧ (left.zip right).all (fun (i, j) => contains i j ∧ contains j i) ∧ (left.zip alone).all fun (i, j) => contains i j
  isInside (mat [[x 1, x 2], [x (-3), x 5]]) (mat [[x 7, x 1], [x (-1), x 2]]) (vec [x 3, x (-2)]) ∧
  isInside (mat [[x 1, x 2], [x 3, x 4], [x 5, x (-6)]]) (mat [[x 7, x 1, x 1], [x (-1), x 2, x 9]]) (vec [x 3, 0]) ∧
  ranges (do times (← times (mat [[1, 2], [3, 4]]) (mat [[0, 1], [1, 0]])) (vec [5, 6])) = [some (.point 21), some (.point 32)]

#guard matrices_have_every_order

end Shaders.Test.Wgsl.Accuracy
