import Ecma.Digits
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

/-- `numbersOf` in a loop. -/
def numbersOfLoop (vs : List (Value M)) : Option (List M.Number) := eachOnto (fun | .num x => some x | _ => none) [] vs

@[csimp] theorem numbersOf_eq : @numbersOf = @numbersOfLoop := by
  funext M vs
  refine eq_eachOnto _ (numbersOf (M := M)) rfl (fun v vs => ?_) vs
  cases h : numbersOf vs <;> cases v <;> simp [numbersOf, h]

/-- The mathematical values of finite Numbers. -/
def rationalsOf : List M.Number → Option (List Rat)
  | [] => some []
  | x :: xs => match (M.numMath x).bind Math.rat?, rationalsOf xs with
    | some q, some qs => some (q :: qs)
    | _, _ => none

/-- `rationalsOf` in a loop. -/
def rationalsOfLoop (xs : List M.Number) : Option (List Rat) := eachOnto (fun x => (M.numMath x).bind Math.rat?) [] xs

@[csimp] theorem rationalsOf_eq : @rationalsOf = @rationalsOfLoop := by
  funext M xs
  refine eq_eachOnto _ (rationalsOf (M := M)) rfl (fun x xs => ?_) xs
  rw [rationalsOf]
  cases (M.numMath x).bind Math.rat? <;> cases rationalsOf xs <;> rfl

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

/-- `givenNumbers` in a loop. -/
def givenLoop (σ : M.Store) : (done : List M.Number) → List (Value M) → List M.Number
  | done, [] => done.reverse
  | done, .num x :: vs => givenLoop σ (x :: done) vs
  | done, .list r :: vs => givenLoop σ (((numbersOf (M.elems σ r)).getD []).reverseAux done) vs
  | done, _ :: vs => givenLoop σ done vs

theorem givenLoop_eq (σ : M.Store) : ∀ (vs : List (Value M)) (done : List M.Number), givenLoop σ done vs = done.reverse ++ givenNumbers σ vs
  | [], done => by simp [givenLoop, givenNumbers]
  | v :: vs, done => by
    cases v <;> simp [givenLoop, givenNumbers, givenLoop_eq σ vs, List.reverseAux_eq]

def givenByLoop (σ : M.Store) (vs : List (Value M)) : List M.Number := givenLoop σ [] vs

@[csimp] theorem givenNumbers_eq : @givenNumbers = @givenByLoop := by
  funext M σ vs; rw [givenByLoop, givenLoop_eq]; rfl

/-- Lowering adds the function that asks and the Numbers it has: an implementation computes with these. -/
def approximate (_ : Env M) (args : List (Value M)) (σ : M.Store) : Res M (Value M) :=
  match args with
  | x :: .enum f :: given => match real? x with
    | some x => match M.approximate f (givenNumbers σ given) x with
      | some y => pure (.num y) σ
      | none => .fail (.unsupported f) σ
    | none => badArgs σ
  | _ => badArgs σ

/-! ## Decimal numbers with any exponent

The MV of `1e1000000000` is 1 × 10^1000000000 (§7.1.4.1.2), and nobody needs its digits: it is beyond all Numbers. So such a power is
kept with its factor. `EcmaEngine.Binary64.numOfDecimal_spec` and the theorems beside it say that the steps of RoundMVResult
(§7.1.4.1.3) give what they give for the number that is written out. -/

/-- The powers of 10 that are written out: up to this exponent on both sides, so all that are near a Number. -/
def writtenTens : Nat := 1024

/-- `q` × 10 ^ `e` -/
def scaledTen (q : Rat) (e : Int) : Value M :=
  match decide (q = 0) with
  | true => int 0
  | false => .real (.decimal q e)

/-- `n` for which 10 ^ (`n` - 1) ≤ |`q`| < 10 ^ `n`: where its first digit is. -/
def place (q : Rat) : Int := scale 10 q.num.natAbs q.den

/-- 𝔽(`q` × 10 ^ `e`), for a `q` that is not 0. Where the first digit is says whether the number is beyond all Numbers, or nearer to 0
than to any other. If neither, `q` has about as many digits as the power, and the number is written out. -/
def numOfDecimal (q : Rat) (e : Int) : M.Number :=
  match decide (310 ≤ place q + e), decide (place q + e ≤ -324), decide (q < 0) with
  | true, _, false => M.numOf .posInf
  | true, _, true => M.numOf .negInf
  | false, true, false => M.numOf (.int 0)
  | false, true, true => M.numNegZero
  | false, false, _ => M.numOf (.ofRat (q * 10 ^ e))

/-- 𝔽 of a real number: the text asks for it only for the square root of a Number (§21.3.2.33), and for the MV of a literal. -/
def nearestToReal (x : RealTerm) (σ : M.Store) : Res M (Value M) :=
  match x with
  | .decimal q e => pure (.num (numOfDecimal q e)) σ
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
