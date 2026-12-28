import Lean
import Check.Certificate

/-!
# The `model_check` tactic

Turns a finished search into a theorem (spec 050 FR10). The tactic runs the search with compiled
code, writes the certificate it gives into the proof, and leaves the kernel to check it:
`Check.certificate_sound` applied to `Check.certOk … = true`, which the kernel evaluates. Nothing the
search did is trusted.
-/

namespace Check.Tactic

open Lean Meta Elab Tactic

private def targetExpr : Target → Expr
  | .new => mkConst ``Target.new
  | .old n => mkApp (mkConst ``Target.old) (mkRawNatLit n)

private def listExpr (type : Expr) : List Expr → Expr
  | [] => mkApp (mkConst ``List.nil [0]) type
  | e :: es => mkApp3 (mkConst ``List.cons [0]) type e (listExpr type es)

/-- A certificate as a term. -/
def certificateExpr (cert : Certificate) : Expr :=
  let target := mkConst ``Target
  listExpr (mkApp (mkConst ``List [0]) target) (cert.map fun ts => listExpr target (ts.map targetExpr))

private unsafe def evalCertifyUnsafe (e : Expr) : MetaM (Except String Certificate) := do
  evalExpr (Except String Certificate) (← mkAppM ``Except #[mkConst ``String, mkConst ``Certificate]) e

@[implemented_by evalCertifyUnsafe]
private opaque evalCertify (e : Expr) : MetaM (Except String Certificate)

/-- `model_check h depth` proves a goal

`∀ s, sys.Reachable start s → sys.bad s = false ∧ ∀ ch ∈ sys.choices s, ∃ t, sys.next s ch = .state t`

(no run from `start` breaks the property or gets stuck), given `h : sys.Canonical key`, when a search
at most `depth` choices deep finishes. The kernel checks the search's certificate. -/
syntax (name := modelCheck) "model_check " term:max ppSpace num : tactic

elab_rules : tactic
  | `(tactic| model_check $h $depth) => withMainContext do
    let goal ← getMainGoal
    let hkey ← elabTerm h none
    let hkeyType ← whnfR (← instantiateMVars (← inferType hkey))
    unless hkeyType.isAppOfArity ``System.Canonical 3 do
      throwError "model_check: expected a proof of System.Canonical, got{indentExpr hkeyType}"
    let #[form, sys, key] := hkeyType.getAppArgs | unreachable!
    -- the start is in the goal
    let start ← mkFreshExprMVar (mkApp (mkConst ``System.State) sys)
    let cert ← mkFreshExprMVar (mkConst ``Certificate)
    let check ← mkAppOptM ``certOk #[some sys, some form, none, some key, some start, some cert]
    let hok ← mkFreshExprMVar (← mkEq check (mkConst ``Bool.true))
    let proof ← mkAppOptM ``certificate_sound
      #[some sys, some form, none, some key, some start, some cert, some hkey, some hok]
    unless ← isDefEq (← goal.getType) (← inferType proof) do
      throwError "model_check: the goal is not what a certificate proves:{indentExpr (← inferType proof)}"
    let certifyExpr ← instantiateMVars (← mkAppOptM ``certify
      #[some sys, some form, none, none, some key, some (mkRawNatLit depth.getNat), some start])
    if certifyExpr.hasFVar || certifyExpr.hasMVar then
      throwError "model_check: the system and its start must be closed terms:{indentExpr certifyExpr}"
    match ← evalCertify certifyExpr with
    | .error why => throwError "model_check: no certificate: {why}"
    | .ok c =>
      cert.mvarId!.assign (certificateExpr c)
      let type ← instantiateMVars (← mkEq check (mkConst ``Bool.true))
      -- a separate lemma, so the kernel evaluates the check once and the elaborator never does
      let lemmaName ← mkAuxLemma [] type (← mkEqRefl (mkConst ``Bool.true))
      hok.mvarId!.assign (mkConst lemmaName)
      goal.assign (← instantiateMVars proof)
      replaceMainGoal []

end Check.Tactic
