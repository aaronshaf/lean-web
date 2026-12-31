import Wasm.Base

/-!
Generated from `specification/wasm-latest/0.2-aux.num.spectec` of the WebAssembly specification. Do not edit.
-/

set_option linter.unusedVariables false

namespace Wasm

def Spec.min (i : Nat) (j : Nat) : Nat :=
  if i ≤ j then i
  else j

def Spec.sum : List Nat → Nat
  | [] => 0
  | n :: n's => n + Spec.sum n's
termination_by structural x => x

def Spec.prod : List Nat → Nat
  | [] => 1
  | n :: n's => n * Spec.prod n's
termination_by structural x => x

end Wasm
