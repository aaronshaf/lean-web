import EcmaEngine.PrimTest

/-!
# What the machine does for texts that came after ES2026

How a direct `eval` is known, whose parameter the draft changes under the steps of ES2026.
-/

namespace Run.ProposalStepsTest

open Ecma Ecma.Notation Ecma.Machine EcmaEngine EcmaEngine.Test EcmaEngine.PrimTest

/-- PerformEval and ParseText with the parameters of ES2026 that matter here, and with no steps. -/
def evaluators : Machine.Program :=
  lower { algs := .ofEntries ([alg n%"PerformEval" [n%"strictCaller", n%"direct"] [.return_ 1 none_], alg n%"ParseText" [n%"sourceText"] [.return_ 1 none_]].map fun (a : Alg) => (a.id, a)) } parser

/-- The activations when ParseText is called by an activation of `caller` with these arguments, and whether the text is that of a direct eval, or in strict code. -/
def asked (caller : AlgId) (strictCaller direct : Val (model .v8).toSorts) : Bool × Bool :=
  let frame (id : AlgId) (locals : List (Val (model .v8).toSorts)) : Frame (model .v8).toSorts := .alg id 0 locals.toArray 0
  (isDirectEval evaluators [frame n%"ParseText" [.undefined], frame caller [strictCaller, direct]], isStrictEval evaluators [frame caller [strictCaller, direct]])

/-- spec 010 FR10, spec 015 FR3 (§16.1.1, §11.2.2): a text "is eval code that is being processed by a direct eval" when ParseText runs for a PerformEval whose parameter _direct_ is *true*,
as in ES2026, or ~direct-eval~, as in the draft after it. No other value says that, no other algorithm's parameter does, and _strictCaller_ is a Boolean in both editions. -/
theorem direct_evals_of_both_editions :
    asked n%"PerformEval" (.bool false) (.bool true) = (true, false) ∧ asked n%"PerformEval" (.bool false) (.enum n%"direct-eval") = (true, false) ∧
      asked n%"PerformEval" (.bool true) (.enum n%"indirect-eval") = (false, true) ∧ asked n%"PerformEval" (.enum n%"direct-eval") (.bool false) = (false, false) ∧
      asked n%"PerformEval" .undefined .undefined = (false, false) ∧ asked n%"ParseText" (.bool true) (.bool true) = (false, false) := by decide +kernel

end Run.ProposalStepsTest
