import Ecma.Lower.Program
import Ecma.Machine.Eval
import EcmaEngine.Model

/-!
# What a primitive gives

For the tests of primitives (spec 011 FR2): one primitive is evaluated in an empty store, with nothing running. Its arguments
are values, or Lists that are made first, and a List or a block that it gives is shown by its elements.
-/

namespace EcmaEngine.PrimResult

open Ecma Ecma.Machine

/-- An argument: a value, or the elements of a new List. -/
inductive Arg (M : Model) where
  | val (v : Value M)
  | list (vs : List (Value M))

/-- What came of the evaluation: a value, the elements of a List or of a block, or why there is none. -/
inductive Given (M : Model) where
  | value (v : Value M)
  | elements (vs : List (Value M))
  | fault (why : Fault)

variable {M : Model}

instance [DecidableEq (Value M)] : DecidableEq (Given M)
  | .value v, .value w => decidable_of_iff (v = w) (by simp)
  | .elements v, .elements w => decidable_of_iff (v = w) (by simp)
  | .fault v, .fault w => decidable_of_iff (v = w) (by simp)
  | .value _, .elements _ | .value _, .fault _ | .elements _, .value _ | .elements _, .fault _ | .fault _, .value _
  | .fault _, .elements _ => isFalse (by simp)

/-- The arguments as values, and the store with their Lists. -/
def make (σ : M.Store) : List (Arg M) → List (Value M) × M.Store
  | [] => ([], σ)
  | .val v :: args => match make σ args with
    | (vs, σ) => (v :: vs, σ)
  | .list xs :: args => match M.alloc σ n%"List" [] with
    | (r, σ) => match make (M.setElems σ r xs) args with
      | (vs, σ) => (.list r :: vs, σ)

/-- An environment without a program, in which nothing runs. -/
def env : Env M where
  prog := lower {} { parse := fun _ _ _ _ => .error .limit }
  callers := []
  context := []
  agent := 0

/-- What a primitive gives for some arguments. -/
def given (p : Notation.Prim) (args : List (Arg M)) : Given M :=
  match make M.empty args with
  | (vs, σ) => match Prim.run p env vs σ with
    | .ok (.list r) σ | .ok (.record r) σ => .elements (M.elems σ r)
    | .ok v _ => .value v
    | .fail why _ => .fault why

/-- Whether a condition holds for some arguments. -/
def holds (p : Notation.Pred) (args : List (Arg M)) : Option Bool :=
  match make M.empty args with
  | (vs, σ) => match predicate env σ p vs with
    | .ok b => some b
    | .error _ => none

end EcmaEngine.PrimResult
