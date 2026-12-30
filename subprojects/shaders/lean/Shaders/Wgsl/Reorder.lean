import Shaders.Wgsl.Float

/-!
# Operations in another order

WGSL §15.7.5: “An implementation may reassociate operations.” “Reassociation is the reordering of operations in an expression such that the answer is the same if
computed exactly.” So `(a + b) + c` can be the result of `a + (b + c)`, which is another number when a sum is rounded. Every number that an operator gives says here
what it was made of, and its bounds are those of its results in every order and with every grouping.

“An implementation may fuse operations if the transformed expression is at least as accurate as the original formulation.” That asks for nothing more: the bounds of a
result always have the exact result between them.
-/

namespace Shaders.Wgsl

open Raster.Real

/-! ## Every order of a few numbers -/

/-- The ways to put the elements of a list into two parts. -/
private def divided {α : Type} : List α → List (List α × List α)
  | [] => [([], [])]
  | a :: rest => (divided rest).flatMap fun (left, right) => [(a :: left, right), (left, a :: right)]

/-- Bounds of what an operation makes of some numbers in every order and with every grouping, where each result is rounded up or down. The operation is one where the
order of two operands does not matter, so the first number is always in the left part. `fuel` is as much as there are numbers. -/
def everyOrder (f : Format) (operation : Interval → Interval → Interval) : (fuel : Nat) → List Interval → Option Interval
  | 0, _ | _, [] => none
  | _, [i] => some (flushed f i)
  | fuel + 1, i :: rest => do
    let all ← (divided rest).mapM fun (left, right) =>
      if right.isEmpty then some none
      else return some (← roundedRange f (operation (← everyOrder f operation fuel (i :: left)) (← everyOrder f operation fuel right)))
    all.foldl (init := none) fun found i => match found, i with
      | some i, some j => some (i.hull j)
      | found, i => found.or i

/-! ## What a number is made of -/

namespace Operations

/-- What a number is at the ends of an expression: no operation yet. Zero is a multiple of every power of two. -/
def leaf (isSum : Bool) (i : Interval) : Operations :=
  let size := i.abs.high
  let isZero := size = 0
  { isSum, exact := i, size, most := if isSum then size else greatest 1 size, least := if isSum then 0 else if isZero then 1 else Raster.Real.least 1 i.abs.low
    roundings := 0
    unit := match i.isPoint, i.low with
      | false, _ => none
      | true, .zero => some (10 ^ 6, 0)
      | true, .ofOdd _ k _ => some (-k, min 0 (-k))
    numbers := some [i] }

/-- What a scalar is as an operand of an addition or of a multiplication, if it is not any value. -/
def of (isSum : Bool) : Approx → Option Operations
  | .float _ (some i) (some made) => some (if made.isSum = isSum then made else leaf isSum i)
  | .float _ (some i) none => some (leaf isSum i)
  | _ => none

def neg (a : Operations) : Operations :=
  { a with exact := a.exact.neg, numbers := a.numbers.map fun
    | [] => []
    | i :: rest => i.neg :: if a.isSum then rest.map (·.neg) else rest }

/-- The numbers of both, if they are not more than four. -/
private def both (a b : Operations) : Option (List Interval) := do
  let all := (← a.numbers) ++ (← b.numbers)
  if all.length ≤ 4 then some all else none

def add (a b : Operations) : Operations :=
  { isSum := true, exact := a.exact.add b.exact, size := a.size + b.size, most := a.most + b.most, least := 0, roundings := a.roundings + b.roundings + 1
    unit := do let (m, low) ← a.unit; let (n, low') ← b.unit; return (min m n, min low low')
    numbers := both a b }

def mul (a b : Operations) : Operations :=
  { isSum := false, exact := a.exact.mul b.exact, size := a.size * b.size, most := a.most * b.most, least := a.least * b.least
    roundings := a.roundings + b.roundings + 1
    unit := do let (m, low) ← a.unit; let (n, low') ← b.unit; return (m + n, low + low')
    numbers := both a b }

/-- A quotient. Its error is as great as that of three roundings: §15.7.4.1 has “2.5 ULP”. What it is divided by stays what it is divided by in every order. -/
def div (count : Nat) (a : Operations) (b : Interval) : Option Operations :=
  if b.has 0 then none
  else
    let inverse := (Interval.point 1).div count b.abs
    some { isSum := false, exact := a.exact.div count b, size := a.size * inverse.high, most := a.most * greatest 1 inverse.high
           least := a.least * Raster.Real.least 1 inverse.low, roundings := a.roundings + 3, unit := none, numbers := none }

/-- A component of a product of matrices, which is a sum of products. (AB)C and A(BC) are the same if they are computed exactly, and their numbers go through as many
roundings: one for each product, and those of the sums. -/
def dot (a b : List Approx) : Option Operations := do
  let terms ← (a.zip b).mapM fun (x, y) => return (← of false x).mul (← of false y)
  let first :: rest := terms | none
  let sum := rest.foldl add first
  return { sum with isSum := false, roundings := (terms.map (·.roundings)).foldl max 0 + rest.length, numbers := none }

/-- Bounds of the results in every order for any count of numbers. For `n` roundings, up or down, of numbers with `p` digits behind the first one, a result is at most
`(1 + 2^-p)^n - 1` of the size away from the exact one, and that is at most `n 2^-p + (n 2^-p)^2`. What is flushed to zero on the way changes it by less than the least
normal number each time, for three numbers of each operation, and if there is a multiplication behind it, by as many times more. -/
def rangeOfMany (f : Format) (o : Operations) : Option Interval :=
  let n : Dyadic := (o.roundings : Int)
  let part := n * twoTo (-f.fractionBits)
  let part := part + part * part
  -- A result on the way is above the least normal number if it still is after all roundings, which can all go down.
  let isNormal := f.leastNormal + part * o.least ≤ o.least ∨ o.unit.any (f.least ≤ ·.2)
  let small := if isNormal then 0 else 6 * n * f.leastNormal * if o.isSum then 1 else o.most
  if part > 1 ∨ o.most + part * o.most + small > f.greatest then none
  else withinError f (part * o.size + small) o.exact

/-- Bounds of the results in every order. Where every number is known and no result on the way has more digits than the format, all of them are the exact one; and so they
are if one of the factors is 0. -/
def range (f : Format) (o : Operations) : Option Interval :=
  let isExact : Bool := o.size = 0 || match o.unit with
    | some (unit, low) => o.size ≤ twoTo (unit + f.fractionBits + 1) && f.least ≤ low
    | none => false
  if isExact ∧ o.most ≤ f.greatest then some o.exact
  else match o.numbers with
    | some all => everyOrder f (if o.isSum then Interval.add else Interval.mul) all.length all
    | none => o.rangeOfMany f

end Operations

/-- A scalar outside of the expression that made it. -/
def Approx.settled : Approx → Approx
  | .float x range _ => .float x range none
  | x => x

/-- The result of an operation, with bounds that have its results in every other order: `operands` are what its operands were made of, and `made` is what it is made of. -/
def Approx.reordered (f : Format) (x : Approx) (isNested : Bool) (made : Option Operations) : Approx := match x, made with
  | .float x (some i) _, some made =>
    .float x (if isNested then (made.range f).map i.hull else some i) (some made)
  | .float x range _, _ => .float x range none
  | x, _ => x

/-- What `+`, `-`, `*`, `/` and `neg` give for some operands. -/
def Approx.madeBy (f : Format) (operator : String) (operands : List Approx) (result : Approx) : Approx :=
  let of (isSum : Bool) : List (Option Operations) := operands.map (Operations.of isSum)
  let isNested (all : List (Option Operations)) : Bool := all.any fun o => o.any (·.roundings > 0)
  match operator, operands with
  | "neg", [.float _ _ made] => match result with
    | .float x range _ => .float x range (made.map (·.neg))
    | x => x
  | "+", _ | "-", _ => match of true with
    | [some a, some b] => result.reordered f (isNested [some a, some b]) (some (a.add (if operator = "-" then b.neg else b)))
    | _ => result.settled
  | "*", _ => match of false with
    | [some a, some b] => result.reordered f (isNested [some a, some b]) (some (a.mul b))
    | _ => result.settled
  | "/", [a, .float _ (some b) _] => match Operations.of false a with
    | some a => result.reordered f (a.roundings > 0) (a.div (f.fractionBits + 40) b)
    | none => result.settled
  | _, _ => result.settled

mutual
/-- A value outside of the expression that made it. -/
def Value.settled : Value → Value
  | .scalar s x => .scalar s x.settled
  | .vec s all => .vec s (all.map Approx.settled)
  | .mat s columns => .mat s (columns.map (·.map Approx.settled))
  | .array all => .array (settledAll all)
  | .struct members => .struct (settledMembers members)

def Value.settledAll : List Value → List Value
  | [] => []
  | v :: rest => v.settled :: settledAll rest

def Value.settledMembers : List (String × Value) → List (String × Value)
  | [] => []
  | (name, v) :: rest => (name, v.settled) :: settledMembers rest
end

end Shaders.Wgsl
