import Ecma.Gen.Es2026.AnnexB.Program
import EcmaEngine.FieldOfTest

/-!
# Fields that no step changes

Of some fields the text says that they stay as they are: [[HasTLA]] "must not change after the module is parsed" (§16.2.1.6), the steps of a
Synthetic Module Record "must not modify [[ExportNames]]" (§16.2.1.8), and ResolveExport "must return the same result" each time (§16.2.1.5),
which it finds in the entries for the exports of modules. The kernel looks through every step of ES2026, those of its closures as well.
-/

namespace EcmaEngine.FieldTest

open Ecma Ecma.Notation Everywhere

/-- ES2026 leaves them: its operations, functions and methods, and the rules of its syntax-directed operations. -/
theorem es2026 : ∀ a ∈ algs Ecma.Gen.Es2026.program, keeps a = true := by
  refine forall_algs (of_parts keeps 3 _ (by decide +kernel) ?_) (by decide +kernel)
  refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> · change all _ _ = true; decide +kernel

/-- So does ES2026 with Annex B. -/
theorem annexB : ∀ a ∈ algs Ecma.Gen.Es2026.AnnexB.program, keeps a = true := by
  refine forall_algs (of_parts keeps 3 _ (by decide +kernel) ?_) (by decide +kernel)
  refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> · change all _ _ = true; decide +kernel

/-- spec 010 FR12 (§9.6, §16.2.1.5, §16.2.1.6, §16.2.1.8): no step sets one of them or changes the List in it, with Annex B or without. -/
theorem fields_that_no_step_sets : (∀ a ∈ algs Ecma.Gen.Es2026.program, keeps a = true) ∧
    ∀ a ∈ algs Ecma.Gen.Es2026.AnnexB.program, keeps a = true :=
  ⟨es2026, annexB⟩

/-- spec 005 FR13: the fields that steps do change are found, [[Status]] by "Set", and the Lists in [[AsyncParentModules]] and [[Visited]]
by "Append". -/
theorem changes_are_found : [n%"Status", n%"AsyncParentModules"].all (ofAlg Ecma.Gen.Es2026.InnerModuleEvaluation).contains = true ∧
    (ofAlg Ecma.Gen.Es2026.InnerModuleLoading).contains n%"Visited" = true := by decide +kernel

/-- An algorithm with one step: "Set _module_.[[HasTLA]] to *false*." -/
def wrong : Alg :=
  { id := n%"Wrong", clause := n%"test", body := .steps [.set 0x01 (.field (.var n%"module") n%"HasTLA") (.lit (.bool false))] }

/-- spec 005 FR13: a program that has it is refused, wherever it stands: as an operation, as the rule of a syntax-directed operation, and as
the default definition of one. -/
theorem wrong_programs_are_refused : [({ algs := .ofSorted [(n%"Wrong", wrong)] } : Notation.Program),
    { sdos := .ofSorted [(n%"Op", { id := n%"Op", clause := n%"test", rules := .ofSorted [(n%"A.1", [{ alg := wrong }])] })] },
    { sdos := .ofSorted [(n%"Op", { id := n%"Op", clause := n%"test", rules := .leaf, otherwise := some wrong })] }].all
      (fun p => (algs p).length == 1 && !(algs p).all keeps) = true := by decide +kernel

end EcmaEngine.FieldTest
