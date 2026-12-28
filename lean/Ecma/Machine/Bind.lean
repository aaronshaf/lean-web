import Ecma.Machine.Eval

/-!
# Parameters

How an algorithm's locals start: its arguments bound to its parameters, and no value for the others.
-/

namespace Ecma.Machine

open Notation

variable {M : Model}

/-- The values of the parameters (§5.2): an optional one that is not given is not present, and a rest
parameter "captures all of the arguments provided following the required and optional parameters into a
List". -/
def bindArgs (lenient : Bool) : List ParamMode → List (Value M) → M.Store → Res M (List (Value M))
  | [], [], σ => .ok [] σ
  | [], _ :: _, σ => match lenient with
    | true => .ok [] σ
    | false => .fail (.stuck n%"too many arguments") σ
  | .rest :: _, args, σ => match Prim.newList args σ with
    | .ok v σ => .ok [v] σ
    | .fail why σ => .fail why σ
  | .required :: ps, [], σ => match lenient with
    | true => prependTo .undefined (bindArgs lenient ps [] σ)
    | false => .fail (.stuck n%"missing argument") σ
  | .optional :: ps, [], σ => prependTo .absent (bindArgs lenient ps [] σ)
  | _ :: ps, v :: args, σ => prependTo v (bindArgs lenient ps args σ)

/-- The locals of an algorithm when it starts: its parameters, then locals without a value. -/
def initialLocals (vs : List (Value M)) (size : Nat) : Locals M :=
  ⟨pad vs size⟩
where
  /-- The values, then as many `absent` as it takes to have `n` in all. -/
  pad : List (Value M) → Nat → List (Value M)
    | [], n => List.replicate n .absent
    | v :: vs, n => v :: pad vs (n - 1)

end Ecma.Machine
