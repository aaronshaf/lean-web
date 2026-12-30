import Lean.Elab.Tactic.Basic

/-!
# Equations that hold by computing

`compute` closes `a = b` where the kernel finds the same value for both. `rfl` asks the elaborator first, which goes through
numbers in unary and takes all the memory there is, and `decide +kernel` needs equality of the type to be decidable.
-/

namespace Wasm

open Lean Elab Tactic Meta in
/-- Closes `a = b` where both are the same by computing, which the kernel alone checks. -/
elab "compute" : tactic => do
  let goal ← getMainGoal
  goal.withContext do
    let some (type, a, _) := (← goal.getType').eq? | throwError "the goal is not an equation"
    goal.assign (mkApp2 (mkConst ``Eq.refl [← getLevel type]) type a)

end Wasm
