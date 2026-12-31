import EcmaEngine.NameCorrect
import EcmaEngine.PropertyCorrect
import EcmaEngine.TailCorrect
import EcmaEngine.UntilCorrect
import EcmaEngine.VariableCorrect

/-!
# What is known without the steps is what the steps return

A call can have its result from a function in place of the steps of the text (`Ecma.Machine.Shortcut.answer`). `EcmaEngine.NameCorrect`, `EcmaEngine.TailCorrect`,
`EcmaEngine.UntilCorrect`, `EcmaEngine.VariableCorrect` and `EcmaEngine.PropertyCorrect` run the steps, in every model, with every host and store: they return what the function
answers, and what was in the store is afterwards as the function leaves it.
-/

namespace EcmaEngine.ShortcutCorrect

open Ecma Ecma.Machine KernelTest
open Dates (HasDates dates_are_the_steps)
open Properties (HasProperties)
open Variables (HasVariables)

variable {M : Model} {H : HostOps M}

/-- A program has the steps of the texts for all algorithms that lowering puts a shortcut in, and for what the proofs read of the ones that they call. Those about dates
are in no edition yet, and a program without them has nothing to say here. -/
structure HasShortcuts (P : Machine.Program) : Prop where
  names : HasNames P.plain
  tails : HasTails P.plain
  variables : HasVariables P.plain
  properties : HasProperties P.plain
  dates : P.def? n%"CalendarDateUntil" ≠ none → HasDates P.plain

theorem shortcuts_are {a : AlgId} {s : Shortcut} (h : find? a Lower.shortcuts = some s) :
    ((a = n%"StringValue@IdentifierName.1" ∨ a = n%"StringValue@Identifier.1") ∧ s = .identifierName) ∨ (a = n%"IsInTailPosition" ∧ s = .tailPosition) ∨
      (a = n%"CalendarDateUntil" ∧ s = .dateUntil) ∨ (a = n%"Evaluation@IdentifierReference.1" ∧ s = .evaluateIdentifier) ∨
      (a = n%"GetIdentifierReference" ∧ s = .identifierReference) ∨ (a = n%"GetValue" ∧ s = .getValue) ∨ (a = n%"PutValue" ∧ s = .putValue) ∨
      (a = n%"ordinary object.[[Set]]" ∧ s = .setProperty) := by
  unfold Lower.shortcuts at h
  simp only [find?] at h
  split at h
  · next e => cases h; exact .inl ⟨.inl (Nat.eq_of_beq_eq_true e), rfl⟩
  split at h
  · next e => cases h; exact .inl ⟨.inr (Nat.eq_of_beq_eq_true e), rfl⟩
  split at h
  · next e => cases h; exact .inr (.inl ⟨Nat.eq_of_beq_eq_true e, rfl⟩)
  split at h
  · next e => cases h; exact .inr (.inr (.inl ⟨Nat.eq_of_beq_eq_true e, rfl⟩))
  split at h
  · next e => cases h; exact .inr (.inr (.inr (.inl ⟨Nat.eq_of_beq_eq_true e, rfl⟩)))
  split at h
  · next e => cases h; exact .inr (.inr (.inr (.inr (.inl ⟨Nat.eq_of_beq_eq_true e, rfl⟩))))
  split at h
  · next e => cases h; exact .inr (.inr (.inr (.inr (.inr (.inl ⟨Nat.eq_of_beq_eq_true e, rfl⟩)))))
  split at h
  · next e => cases h; exact .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨Nat.eq_of_beq_eq_true e, rfl⟩))))))
  split at h
  · next e => cases h; exact .inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨Nat.eq_of_beq_eq_true e, rfl⟩))))))
  · cases h

/-- spec 011 FR4, spec 002 FR3: where lowering puts something in place of the steps of an algorithm, and that has an answer, the steps that the standard writes return the
same, in every model, with every host and store, for all arguments. `P` is the program that runs, `P.plain` the same with the steps alone, and `q` the algorithm in it. -/
theorem answers_are_the_steps {P : Machine.Program} (has : HasShortcuts P) {a : AlgId} {s : Shortcut} (h : find? a Lower.shortcuts = some s)
    {q : Proc} (hq : P.def? a = some (.proc q)) {cx : List Ref} {vs : List (Value M)} (hv : vs.length = q.params.length) {σ σ' : M.Store} {v : Value M}
    (ha : s.answer P cx vs σ = (some v, σ')) :
    StepsGive P.plain H cx σ a vs v σ' := by
  -- its parameters are those of the text
  have params {d : Machine.Program} {q' : Proc} (hd : P.plain.def? a = (d.def? a).map Def.plain) (hq' : d.def? a = some (.proc q')) : q.params = q'.params := by
    rw [def?_plain, hq, hq'] at hd
    exact congrArg (fun | some (Def.proc q) => q.params | _ => []) hd
  rcases shortcuts_are h with ⟨which, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · obtain ⟨q', hq'⟩ : ∃ q', Es2026.def? a = some (.proc q') := by rcases which with rfl | rfl <;> exact ⟨_, rfl⟩
    have hd : P.plain.def? a = (Es2026.def? a).map Def.plain := by rcases which with rfl | rfl <;> exact has.names.steps _ (by decide)
    exact names_are_the_steps has.names which hq' (by rw [hv, params hd hq']) ha
  · rw [params (has.tails n%"IsInTailPosition" (by decide)) rfl] at hv
    exact tails_are_the_steps (reads_plain P) has.tails hv ha
  · exact dates_are_the_steps (has.dates (by rw [hq]; exact nofun)) ha
  · exact Variables.evaluations_are_the_steps has.variables has.names has.tails ha
  · exact Variables.references_are_the_steps has.variables ha
  · exact Variables.values_are_the_steps has.variables ha
  · exact Properties.writes_are_the_steps has.properties rfl ha
  · exact Properties.sets_are_the_steps has.properties rfl ha

theorem the_standard_has_variables : HasVariables es2026.plain where
  steps a _ := by rw [def?_plain, show es2026 = Es2026 from Es2026.eq_lower]
  methods := by decide +kernel
  above := by decide +kernel

theorem the_standard_has_properties : HasProperties es2026.plain where
  steps a _ := by rw [def?_plain, show es2026 = Es2026 from Es2026.eq_lower]
  objects := congrArg (·.objects.find? n%"ordinary object") (show es2026 = Es2026 from Es2026.eq_lower)
  variables := the_standard_has_variables
  keys := {
    steps := fun a _ => by rw [def?_plain, show es2026 = Es2026 from Es2026.eq_lower]
    names := the_standard_has_names
    early := by rw [show es2026.plain.earlyErrors = es2026.earlyErrors from rfl, show es2026 = Es2026 from Es2026.eq_lower]; decide +kernel }

/-- spec 011 FR4, spec 005 FR3: ES2026 as a whole has these steps, as the notation has them and as lowering makes them. What the runner makes of it with a host and
with the later texts has them, too (`Run.ShortcutsTest`). -/
theorem the_standard_has_shortcuts : HasShortcuts es2026 where
  names := the_standard_has_names
  tails a _ := by rw [def?_plain, show es2026 = Es2026 from Es2026.eq_lower]
  variables := the_standard_has_variables
  properties := the_standard_has_properties
  dates h := absurd (by rw [show es2026 = Es2026 from Es2026.eq_lower]; decide +kernel) h

/-- spec 011 FR4, spec 005 FR3: the texts after ES2026 have those about dates, too. -/
theorem the_later_texts_have_dates : HasDates later.plain := fun a _ => by rw [def?_plain, show later = Later from Later.eq_lower]

end EcmaEngine.ShortcutCorrect
