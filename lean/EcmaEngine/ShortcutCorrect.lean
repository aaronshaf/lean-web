import EcmaEngine.NameCorrect
import EcmaEngine.TailCorrect

/-!
# What is known without the steps is what the steps return

A call can have its result from a function in place of the steps of the text (`Ecma.Machine.Shortcut.answer`). `EcmaEngine.NameCorrect` and `EcmaEngine.TailCorrect` run the
steps, in every model, with every host and store: they return what the function answers, and everything that was in the store is there unchanged.
-/

namespace EcmaEngine.ShortcutCorrect

open Ecma Ecma.Machine KernelTest

variable {M : Model} {H : HostOps M}

/-- A program has the steps of ES2026 for all algorithms that lowering puts a shortcut in, and for what the proofs read of the ones that they call. -/
structure HasShortcuts (P : Machine.Program) : Prop where
  names : HasNames P.plain
  tails : HasTails P.plain

theorem shortcuts_are {a : AlgId} {s : Shortcut} (h : find? a Lower.shortcuts = some s) :
    ((a = n%"StringValue@IdentifierName.1" ∨ a = n%"StringValue@Identifier.1") ∧ s = .identifierName) ∨ (a = n%"IsInTailPosition" ∧ s = .tailPosition) := by
  unfold Lower.shortcuts at h
  simp only [find?] at h
  split at h
  · next e => cases h; exact .inl ⟨.inl (Nat.eq_of_beq_eq_true e), rfl⟩
  split at h
  · next e => cases h; exact .inl ⟨.inr (Nat.eq_of_beq_eq_true e), rfl⟩
  split at h
  · next e => cases h; exact .inr ⟨Nat.eq_of_beq_eq_true e, rfl⟩
  · cases h

/-- spec 011 FR4, spec 002 FR3: where lowering puts something in place of the steps of an algorithm, and that has an answer, the steps that the standard writes return the
same, in every model, with every host and store, for all arguments. `P` is the program that runs, and `P.plain` the same with the steps alone. -/
theorem answers_are_the_steps {P : Machine.Program} (has : HasShortcuts P) {a : AlgId} {s : Shortcut} (h : find? a Lower.shortcuts = some s)
    {q : Proc} (hq : Es2026.def? a = some (.proc q)) {cx : List Ref} {vs : List (Value M)} (hv : vs.length = q.params.length) {σ σ' : M.Store} {v : Value M}
    (ha : s.answer P cx vs σ = (some v, σ')) :
    σ' = σ ∧ StepsGive P.plain H σ a vs v := by
  rcases shortcuts_are h with ⟨which, rfl⟩ | ⟨rfl, rfl⟩
  · exact names_are_the_steps has.names which hq hv ha
  · cases hq
    exact tails_are_the_steps (reads_plain P) has.tails hv ha

/-- spec 011 FR4, spec 005 FR3: ES2026 as a whole has these steps, as the notation has them and as lowering makes them. What the runner makes of it with a host and
with the later texts has them, too (`Run.ShortcutsTest`). -/
theorem the_standard_has_shortcuts : HasShortcuts es2026 where
  names := the_standard_has_names
  tails a _ := by rw [def?_plain, show es2026 = Es2026 from Es2026.eq_lower]

end EcmaEngine.ShortcutCorrect
