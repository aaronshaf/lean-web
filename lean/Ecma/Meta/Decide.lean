import Lean.Elab.Tactic.Meta
import Lean.Meta.Tactic.AuxLemma

/-!
# The tactics `kernel_decides` and `kernel_computes`

`kernel_decides` proves a closed statement as `decide +kernel` does, by the kernel's evaluation of its `Decidable` instance. When
the kernel does not accept that, the error says what it evaluates the statement to. `decide +kernel` has the elaborator look for the
reason then, and for a statement about a run of a large program that takes all the memory there is (spec 011 FR14).

`kernel_computes` proves an equality as `rfl` does, by computing both sides, and has the kernel alone do it. `rfl` has the elaborator compute them first, which takes longer than the kernel does for a
large program, and in two ways, one after the other; the kernel then does it once more. It can have variables, as long as nothing hangs on them.
-/

namespace Ecma.Meta

open Lean Meta Elab Tactic

/-- Why the kernel does not accept a statement by evaluating this `Bool`. -/
def whyNot (decision : Expr) : MetaM MessageData := do
  match Kernel.whnf (← getEnv) {} decision with
  | .ok (.const ``Bool.false _) => return "the kernel evaluates the statement to false"
  | _ => return "the kernel does not evaluate the statement"

elab "kernel_decides" : tactic => liftMetaFinishingTactic fun goal => do
  let statement ← instantiateMVars (← goal.getType)
  if statement.hasMVar || statement.hasFVar || statement.hasLevelParam then throwError "expected a statement without variables"
  let inst ← instantiateMVars (← synthInstance (mkApp (mkConst ``Decidable) statement))
  let decided := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true)
  let proof := mkApp3 (mkConst ``of_decide_eq_true) statement inst decided
  -- The kernel checks the lemma at once, so that its error comes here.
  let name ← withOptions (Elab.async.set · false) do
    try mkAuxLemma [] statement proof
    catch _ => throwError (← whyNot (mkApp2 (mkConst ``Decidable.decide) statement inst))
  goal.assign (mkConst name)

elab "kernel_computes" : tactic => liftMetaFinishingTactic fun goal => do
  let some (type, one, other) := (← instantiateMVars (← goal.getType)).eq? | throwError "expected an equality"
  if one.hasMVar || other.hasMVar then throwError "expected an equality without open parts"
  -- What nobody has computed yet: the kernel does when it checks the theorem, and refuses it when the sides are not the same.
  goal.assign (mkApp2 (mkConst ``Eq.refl [← getLevel type]) type other)

end Ecma.Meta
