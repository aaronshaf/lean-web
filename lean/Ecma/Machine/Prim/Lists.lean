import Ecma.Machine.Prim.Quantities
import Ecma.Machine.Prim.Basic

/-!
# Lists

The primitives on Lists (§6.2.2).
-/

namespace Ecma.Machine.Prim

open Notation

variable {M : Model}

def listLength (_ : Env M) (args : List (Value M)) (σ : M.Store) : Res M (Value M) :=
  match args with
  | [.list r] => pure (nat (M.length σ r)) σ
  | [.interval _ n _] => pure (nat n) σ
  | _ => badArgs σ

/-- The elements of the Lists `args`, one after the other. -/
def allElems (σ : M.Store) : List (Value M) → Option (List (Value M))
  | [] => some []
  | .list r :: args => match allElems σ args with
    | some vs => some (M.elems σ r ++ vs)
    | none => none
  | _ => none

/-- A new List with the elements of `r`, and then `vs`. -/
def extended (r : Ref) (vs : List (Value M)) (σ : M.Store) : Res M (Value M) :=
  match M.alloc σ n%"List" [] with
  | (r', σ) => .ok (.list r') (M.extend σ r' r vs)

/-- The rules for the lists of the grammar say "the list-concatenation of" what the members before give and what the last one gives. So the first
List is the long one, and what it has in common with the new one is there once. -/
def listConcat (_ : Env M) (args : List (Value M)) (σ : M.Store) : Res M (Value M) :=
  match args with
  | [] => newList [] σ
  | .list r :: more => match allElems σ more with
    | some vs => extended r vs σ
    | none => badArgs σ
  | _ => badArgs σ

def copy (_ : Env M) (args : List (Value M)) (σ : M.Store) : Res M (Value M) :=
  match args with
  | [.list r] => extended r [] σ
  | [.record r] => match M.kind σ r with
    | some k => match M.alloc σ k (M.fields σ r) with
      | (r', σ) => .ok (.record r') σ
    | none => badArgs σ
  | _ => badArgs σ

def first (_ : Env M) (args : List (Value M)) (σ : M.Store) : Res M (Value M) :=
  match args with
  | [.list r] => match M.elem σ r 0 with
    | some v => pure v σ
    | none => .fail (.stuck n%"empty List") σ
  | _ => badArgs σ

def last (_ : Env M) (args : List (Value M)) (σ : M.Store) : Res M (Value M) :=
  match args with
  | [.list r] => match M.elem σ r (M.length σ r - 1) with
    | some v => pure v σ
    | none => .fail (.stuck n%"empty List") σ
  | _ => badArgs σ

def take (_ : Env M) (args : List (Value M)) (σ : M.Store) : Res M (Value M) :=
  match args with
  | [.list r, .math (.int (.ofNat n))] => newList ((M.elems σ r).take n) σ
  | _ => badArgs σ

def drop (_ : Env M) (args : List (Value M)) (σ : M.Store) : Res M (Value M) :=
  match args with
  | [.list r, .math (.int (.ofNat n))] => newList ((M.elems σ r).drop n) σ
  | _ => badArgs σ

def reverse (_ : Env M) (args : List (Value M)) (σ : M.Store) : Res M (Value M) :=
  match args with
  | [.list r] => newList (M.elems σ r).reverse σ
  -- `Val.reverse_integers`
  | [.interval a n d] => pure (Val.reversed a n d) σ
  | _ => badArgs σ

def replicate (_ : Env M) (args : List (Value M)) (σ : M.Store) : Res M (Value M) :=
  match args with
  | [v, .math (.int (.ofNat n))] => match Nat.ble n intervalLimit with
    | true => newList (List.replicate n v) σ
    | false => .fail (.limit n%"List length") σ
  | _ => badArgs σ

def integersFromTo (_ : Env M) (args : List (Value M)) (σ : M.Store) : Res M (Value M) :=
  match args with
  | [.math (.int a), .math (.int b)] => pure (.interval a (b - a + 1).toNat false) σ
  | _ => badArgs σ

def listOf (_ : Env M) (args : List (Value M)) (σ : M.Store) : Res M (Value M) :=
  match args with
  | [.math (.int (.ofNat n)), v] => match Nat.ble n intervalLimit with
    | true => newList (List.replicate n v) σ
    | false => .fail (.limit n%"List length") σ
  | _ => badArgs σ

def allButLast (_ : Env M) (args : List (Value M)) (σ : M.Store) : Res M (Value M) :=
  match args with
  | [.list r] => match M.elems σ r with
    | [] => .fail (.stuck n%"empty List") σ
    | vs => newList vs.dropLast σ
  | _ => badArgs σ

/-- A Record put into a List that is sorted by an integer field, after those with the same integer. -/
def insertBy (σ : M.Store) (f : Name) (k : Int) (v : Value M) : List (Value M) → Option (List (Value M))
  | [] => some [v]
  | .record s :: vs => match M.field σ s f with
    | .math (.int m) => match decide (k < m) with
      | true => some (v :: .record s :: vs)
      | false => match insertBy σ f k v vs with
        | some vs => some (.record s :: vs)
        | none => none
    | _ => none
  | _ => none

/-- Records sorted by an integer field, among those of `sorted`. -/
def sortRecords (σ : M.Store) (f : Name) : List (Value M) → (sorted : List (Value M)) → Option (List (Value M))
  | [], sorted => some sorted
  | .record r :: vs, sorted => match M.field σ r f with
    | .math (.int k) => match insertBy σ f k (.record r) sorted with
      | some sorted => sortRecords σ f vs sorted
      | none => none
    | _ => none
  | _, _ => none

def sortedBy (_ : Env M) (args : List (Value M)) (σ : M.Store) : Res M (Value M) :=
  match args with
  | [.list r, .enum f] => match sortRecords σ f (M.elems σ r) [] with
    | some vs => newList vs σ
    | none => badArgs σ
  | _ => badArgs σ

/-- The position of the first element that `is` says yes to, counted from `i`. -/
@[specialize] def position (is : Value M → Bool) : (i : Nat) → List (Value M) → Option Nat
  | _, [] => none
  | i, w :: ws => match is w with
    | true => some i
    | false => position is (i + 1) ws

def indexOf (_ : Env M) (args : List (Value M)) (σ : M.Store) : Res M (Value M) :=
  match args with
  | .list r :: v :: more => match position (sameIn (!more.isEmpty) v) 0 (M.elems σ r) with
    | some i => pure (nat i) σ
    | none => .fail (.stuck n%"not in the List") σ
  | _ => badArgs σ

/-- How many of the values `is` says yes to. -/
@[specialize] def count (is : Value M → Bool) : List (Value M) → Nat
  | [] => 0
  | w :: ws => match is w with
    | true => count is ws + 1
    | false => count is ws

def occurrences (_ : Env M) (args : List (Value M)) (σ : M.Store) : Res M (Value M) :=
  match args with
  | .list r :: v :: more => pure (nat (count (sameIn (!more.isEmpty) v) (M.elems σ r))) σ
  | _ => badArgs σ

/-- A new List of the name and the value of each field. -/
def pairs : List (Name × Value M) → M.Store → List (Value M) × M.Store
  | [], σ => ([], σ)
  | (f, v) :: fs, σ => match M.alloc σ n%"List" [] with
    | (r, σ) => match pairs fs (M.setElems σ r [.enum f, v]) with
      | (vs, σ) => (.list r :: vs, σ)

def entries (_ : Env M) (args : List (Value M)) (σ : M.Store) : Res M (Value M) :=
  match args with
  | [.record r] => match pairs (M.fields σ r) σ with
    | (vs, σ) => newList vs σ
  | _ => badArgs σ

end Ecma.Machine.Prim
