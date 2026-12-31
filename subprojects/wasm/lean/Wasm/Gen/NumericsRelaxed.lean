import Wasm.Gen.ValidationModules

/-!
Generated from `specification/wasm-latest/3.0-numerics.relaxed.spectec` of the WebAssembly specification. Do not edit.
-/

set_option linter.unusedVariables false

namespace Wasm

abbrev Relaxed2.mk_ok (i : Nat) : Prop :=
  i = 0 ∨ i = 1

/-- `relaxed2` -/
structure Relaxed2 : Type where
  mk ::
  i : Nat
  h : Relaxed2.mk_ok i
deriving DecidableEq

abbrev Relaxed4.mk_ok (i : Nat) : Prop :=
  ((i = 0 ∨ i = 1) ∨ i = 2) ∨ i = 3

/-- `relaxed4` -/
structure Relaxed4 : Type where
  mk ::
  i : Nat
  h : Relaxed4.mk_ok i
deriving DecidableEq

/-- What the specification leaves to whoever runs a module, the same at every step: whether operations may give any of the
results that are allowed (`ND`), and which of its results each relaxed operation gives. -/
structure Choices where
  ND : Bool
  R_fmadd : Relaxed2
  R_fmax : Relaxed4
  R_fmin : Relaxed4
  R_idot : Relaxed2
  R_idot_add : Relaxed2
  R_iq15mulr : Relaxed2
  R_laneselect : Relaxed2
  R_swizzle : Relaxed2
  R_trunc_s : Relaxed2
  R_trunc_u : Relaxed2
  dots : Unit
deriving DecidableEq

def Spec.relaxed2 (P : Choices) {X : Type} (i : Relaxed2) (X_1 : X) (X_2 : X) : Option X :=
  if P.ND = true then [X_1, X_2][i.i]?
  else [X_1, X_2][0]?

def Spec.relaxed4 (P : Choices) {X : Type} (i : Relaxed4) (X_1 : X) (X_2 : X) (X_3 : X) (X_4 : X) : Option X :=
  if P.ND = true then [X_1, X_2, X_3, X_4][i.i]?
  else [X_1, X_2, X_3, X_4][0]?

end Wasm
