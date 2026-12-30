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

/-- `allElems` in a loop. -/
def allElemsLoop (σ : M.Store) : (done : List (Value M)) → List (Value M) → Option (List (Value M))
  | done, [] => some done.reverse
  | done, .list r :: args => allElemsLoop σ ((M.elems σ r).reverseAux done) args
  | _, _ => none

theorem allElemsLoop_eq (σ : M.Store) : ∀ (args done : List (Value M)), allElemsLoop σ done args = (allElems σ args).map (done.reverse ++ ·)
  | [], done => by simp [allElemsLoop, allElems]
  | v :: args, done => by
    cases v <;> first
      | rfl
      | (rw [allElemsLoop, allElems, allElemsLoop_eq]; cases allElems σ args <;> simp [List.reverseAux_eq])

def allElemsByLoop (σ : M.Store) (args : List (Value M)) : Option (List (Value M)) := allElemsLoop σ [] args

@[csimp] theorem allElems_eq : @allElems = @allElemsByLoop := by
  funext M σ args; rw [allElemsByLoop, allElemsLoop_eq]; cases allElems σ args <;> rfl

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

/-- `insertBy` in a loop. -/
def insertByLoop (σ : M.Store) (f : Name) (k : Int) (v : Value M) : (done vs : List (Value M)) → Option (List (Value M))
  | done, [] => some (v :: done).reverse
  | done, .record s :: vs => match M.field σ s f with
    | .math (.int m) => match decide (k < m) with
      | true => some (done.reverseAux (v :: .record s :: vs))
      | false => insertByLoop σ f k v (.record s :: done) vs
    | _ => none
  | _, _ => none

theorem insertByLoop_eq (σ : M.Store) (f : Name) (k : Int) (v : Value M) : ∀ (vs done : List (Value M)),
    insertByLoop σ f k v done vs = (insertBy σ f k v vs).map (done.reverse ++ ·)
  | [], done => by simp [insertByLoop, insertBy]
  | w :: vs, done => by
    cases w <;> first
      | rfl
      | (rw [insertByLoop, insertBy]
         split
         · split
           · simp [List.reverseAux_eq]
           · rw [insertByLoop_eq σ f k v vs]; cases insertBy σ f k v vs <;> simp
         · rfl)

def insertByByLoop (σ : M.Store) (f : Name) (k : Int) (v : Value M) (vs : List (Value M)) : Option (List (Value M)) := insertByLoop σ f k v [] vs

@[csimp] theorem insertBy_eq : @insertBy = @insertByByLoop := by
  funext M σ f k v vs; rw [insertByByLoop, insertByLoop_eq]; cases insertBy σ f k v vs <;> rfl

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

/-- `count` in a loop. -/
@[specialize] def countLoop (is : Value M → Bool) (ws : List (Value M)) : Nat :=
  ws.foldl (fun n w => match is w with | true => n + 1 | false => n) 0

@[csimp] theorem count_eq : @count = @countLoop := by
  funext M is ws
  suffices h : ∀ n, ws.foldl (fun n w => match is w with | true => n + 1 | false => n) n = n + count is ws by
    rw [countLoop, h 0, Nat.zero_add]
  induction ws with
  | nil => intro n; rfl
  | cons w ws ih =>
    intro n
    rw [List.foldl_cons, ih, count]
    cases is w
    · rfl
    · exact Nat.add_right_comm n 1 (count is ws)

def occurrences (_ : Env M) (args : List (Value M)) (σ : M.Store) : Res M (Value M) :=
  match args with
  | .list r :: v :: more => pure (nat (count (sameIn (!more.isEmpty) v) (M.elems σ r))) σ
  | _ => badArgs σ

/-- The field of a Record that says that the implementation has the others: the text calls them implementation-defined, and all of them would be too
much for the store. Its value is the name that the implementation is asked by, with the name of the field. Only steps that compute the name of a field
get to them. Any other question about the fields of such a Record that it cannot answer stops the run (`allFieldsOf`). -/
def askedBy : Name := n%"#fields"

/-- The fields of a Record, all of them; a stop where the implementation has some of them. -/
def allFieldsOf (σ : M.Store) (r : Ref) : Except Fault (List (Name × Value M)) :=
  match M.field σ r askedBy with
  | .enum record => .error (.unsupported record)
  | _ => .ok (M.fields σ r)

/-- Whether a Record or an object has the field `f`; a stop where only the implementation knows. -/
def hasField (σ : M.Store) (r : Ref) (f : Name) : Except Fault Bool :=
  match M.field σ r f with
  | .absent => match M.field σ r askedBy with
    | .enum record => .error (.unsupported record)
    | _ => .ok false
  | _ => .ok true

/-- A new List of the name and the value of each field. -/
def pairs : List (Name × Value M) → M.Store → List (Value M) × M.Store
  | [], σ => ([], σ)
  | (f, v) :: fs, σ => match M.alloc σ n%"List" [] with
    | (r, σ) => match pairs fs (M.setElems σ r [.enum f, v]) with
      | (vs, σ) => (.list r :: vs, σ)

/-- `pairs` in a loop. -/
def pairsLoop : (done : List (Value M)) → List (Name × Value M) → M.Store → List (Value M) × M.Store
  | done, [], σ => (done.reverse, σ)
  | done, (f, v) :: fs, σ => match M.alloc σ n%"List" [] with
    | (r, σ) => pairsLoop (.list r :: done) fs (M.setElems σ r [.enum f, v])

theorem pairsLoop_eq : ∀ (fs : List (Name × Value M)) (done : List (Value M)) (σ : M.Store),
    pairsLoop done fs σ = (done.reverse ++ (pairs fs σ).1, (pairs fs σ).2)
  | [], done, σ => by simp [pairsLoop, pairs]
  | (f, v) :: fs, done, σ => by simp [pairsLoop, pairs, pairsLoop_eq fs]

def pairsByLoop (fs : List (Name × Value M)) (σ : M.Store) : List (Value M) × M.Store := pairsLoop [] fs σ

@[csimp] theorem pairs_eq : @pairs = @pairsByLoop := by
  funext M fs σ; rw [pairsByLoop, pairsLoop_eq]; rfl

def entries (_ : Env M) (args : List (Value M)) (σ : M.Store) : Res M (Value M) :=
  match args with
  | [.record r] => match allFieldsOf σ r with
    | .ok fs => match pairs fs σ with
      | (vs, σ) => newList vs σ
    | .error why => .fail why σ
  | _ => badArgs σ

end Ecma.Machine.Prim
