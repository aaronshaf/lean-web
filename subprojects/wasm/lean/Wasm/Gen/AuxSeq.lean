import Wasm.Gen.AuxNum

/-!
Generated from `specification/wasm-latest/0.3-aux.seq.spectec` of the WebAssembly specification. Do not edit.
-/

set_option linter.unusedVariables false

namespace Wasm

def Spec.opt_ {X : Type} : List X → Option (Option X)
  | [] => some none
  | [w] => some (some w)
  | _ => none

def Spec.concat_ {X : Type} : List (List X) → List X
  | [] => []
  | ws :: w'ss => ws ++ Spec.concat_ w'ss
termination_by structural x => x

def Spec.concatn_ {X : Type} : List (List X) → Nat → Option (List X)
  | [], n => some []
  | ws :: w'ss, v => do
    if v = ws.length ∧ (∀ xs ∈ w'ss, xs.length = ws.length) then
      let vs ← Spec.concatn_ w'ss ws.length
      some (ws ++ vs)
    else none
termination_by structural x => x

def Spec.concatopt_ {X : Type} : List (Option X) → List X
  | [] => []
  | w? :: w'?s => w?.toList ++ Spec.concat_ (w'?s.map fun w'? => w'?.toList)

def Spec.inv_concatn_ {X : Type} (n : Nat) (ws : List X) : Option (List (List X)) := do
  if n ≠ 0 then
    let n_1 ← Rat.toNat? ((ws.length : Rat) / (n : Rat))
    (List.range n_1).mapM fun j => if j * n + n ≤ ws.length then some ((ws.drop (j * n)).take n) else none
  else none

def Spec.inv_concat_ {X : Type} (ws : List X) : Option (List (List X)) :=
  Spec.inv_concatn_ 2 ws

def Spec.disjoint_ {X : Type} [DecidableEq X] : List X → Bool
  | [] => true
  | w :: w's => decide (¬ w ∈ w's ∧ Spec.disjoint_ w's = true)
termination_by structural x => x

def Spec.setminus1_ {X : Type} [DecidableEq X] : X → List X → List X
  | w, [] => [w]
  | w, w_1 :: w's =>
    if w = w_1 then []
    else Spec.setminus1_ w w's
termination_by structural _ x => x

def Spec.setminus_ {X : Type} [DecidableEq X] : List X → List X → List X
  | [], ws => []
  | w_1 :: w's, ws => Spec.setminus1_ w_1 ws ++ Spec.setminus_ w's ws
termination_by structural x => x

def Spec.setproduct2_ {X : Type} : X → List (List X) → List (List X)
  | w_1, [] => []
  | w_1, w's :: wss => [[w_1] ++ w's] ++ Spec.setproduct2_ w_1 wss
termination_by structural _ x => x

def Spec.setproduct1_ {X : Type} : List X → List (List X) → List (List X)
  | [], wss => []
  | w_1 :: w's, wss => Spec.setproduct2_ w_1 wss ++ Spec.setproduct1_ w's wss
termination_by structural x => x

def Spec.setproduct_ {X : Type} : List (List X) → List (List X)
  | [] => [[]]
  | w_1s :: wss => Spec.setproduct1_ w_1s (Spec.setproduct_ wss)
termination_by structural x => x

end Wasm
