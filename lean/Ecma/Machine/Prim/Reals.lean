import Ecma.Machine.Prim.Basic

/-!
# Real numbers and integral Numbers

The primitives of the Math object (§21.3).
-/

namespace Ecma.Machine.Prim

open Notation

variable {M : Model}

/-- The real number that a value is. -/
def real? : Value M → Option RealTerm
  | .real x => some x
  | .math x => x.rat?.map .rational
  | _ => none

/-- An operator on real numbers, one of which is not rational. -/
def realArith (f : RealTerm → RealTerm → RealTerm) (args : List (Value M)) (σ : M.Store) : Res M (Value M) :=
  match args with
  | [a, b] => match real? a, real? b with
    | some x, some y => pure (.real (f x y)) σ
    | _, _ => badArgs σ
  | _ => badArgs σ

def pi (_ : Env M) (args : List (Value M)) (σ : M.Store) : Res M (Value M) :=
  match args with
  | [] => pure (.real .pi) σ
  | _ => badArgs σ

def realFunction (_ : Env M) (args : List (Value M)) (σ : M.Store) : Res M (Value M) :=
  match args with
  | [.enum f, x] => match real? x with
    | some x => pure (.real (.apply f x)) σ
    | none => badArgs σ
  | _ => badArgs σ

/-- The Numbers that a List holds. -/
def numbersOf : List (Value M) → Option (List M.Number)
  | [] => some []
  | .num x :: vs => (numbersOf vs).map (x :: ·)
  | _ => none

/-- The mathematical values of finite Numbers. -/
def rationalsOf : List M.Number → Option (List Rat)
  | [] => some []
  | x :: xs => match (M.numMath x).bind Math.rat?, rationalsOf xs with
    | some q, some qs => some (q :: qs)
    | _, _ => none

def sumOfSquares (_ : Env M) (args : List (Value M)) (σ : M.Store) : Res M (Value M) :=
  match args with
  | [.list r] => match (numbersOf (M.elems σ r)).bind rationalsOf with
    | some qs => pure (.real (.sumOfSquares qs)) σ
    | none => badArgs σ
  | _ => badArgs σ

/-- The Numbers among some values, those in Lists too. -/
def givenNumbers (σ : M.Store) : List (Value M) → List M.Number
  | [] => []
  | .num x :: vs => x :: givenNumbers σ vs
  | .list r :: vs => (numbersOf (M.elems σ r)).getD [] ++ givenNumbers σ vs
  | _ :: vs => givenNumbers σ vs

/-- Lowering adds the function that asks and the Numbers it has: an implementation computes with these. -/
def approximate (_ : Env M) (args : List (Value M)) (σ : M.Store) : Res M (Value M) :=
  match args with
  | x :: .enum f :: given => match real? x with
    | some x => match M.approximate f (givenNumbers σ given) x with
      | some y => pure (.num y) σ
      | none => .fail (.unsupported f) σ
    | none => badArgs σ
  | _ => badArgs σ

/-- 𝔽 of a real number: the text asks for it only for the square root of a Number (§21.3.2.33). -/
def nearestToReal (x : RealTerm) (σ : M.Store) : Res M (Value M) :=
  match x with
  | .apply f (.rational q) => match Nat.beq f n%"square root", decide (0 ≤ q) with
    | true, true => pure (.num (M.numSqrt (M.numOf (.ofRat q)))) σ
    | _, _ => badArgs σ
  | _ => badArgs σ

def integral (_ : Env M) (args : List (Value M)) (σ : M.Store) : Res M (Value M) :=
  match args with
  | [.enum how, .num x] => match (M.numMath x).bind Math.rat? with
    | none => badArgs σ
    | some q =>
      let n : Option Int := match Nat.beq how n%"not less", Nat.beq how n%"not greater", Nat.beq how n%"closest",
          Nat.beq how n%"toward zero" with
        | true, _, _, _ => some q.ceil
        | _, true, _, _ => some q.floor
        | _, _, true, _ => some (q + mkRat 1 2).floor
        | _, _, _, true => some (Int.tdiv q.num q.den)
        | _, _, _, _ => none
      match n with
      | some n => pure (.num (M.numOf (.int n))) σ
      | none => badArgs σ
  | _ => badArgs σ

def leadingZeros (_ : Env M) (args : List (Value M)) (σ : M.Store) : Res M (Value M) :=
  match args with
  | [.num x] => match M.numMath x with
    | some (.int 0) => pure (nat 32) σ
    | some (.int (.ofNat n)) => match Nat.blt n 4294967296 with
      | true => pure (nat (31 - log2 n)) σ
      | false => badArgs σ
    | _ => badArgs σ
  | _ => badArgs σ

end Ecma.Machine.Prim
