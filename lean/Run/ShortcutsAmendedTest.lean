import Ecma.Meta.Decide
import Run.ShortcutsTest

/-!
# A text that amends one of the steps is noticed

What `what_runs_has_the_steps` says is false of a program in which one of the algorithms has another step (`ShortcutsTest`). -/

namespace Run.ShortcutsTest
open Ecma EcmaEngine EcmaEngine.KernelTest
open EcmaEngine.ShortcutCorrect (HasNames)

/-- How many instructions a definition has. -/
def lengthOf : Machine.Def → Nat
  | .proc q => q.code.size
  | .host => 0

/-- An algorithm with one more assertion at its start, as a later text could have it. -/
def amend (a : Notation.Alg) : Notation.Alg :=
  match a.body with
  | .steps ds => { a with body := .steps (.assert 0 (.not (.is (.lit .null) (.lit .undefined))) :: ds) }
  | _ => a

/-- ES2026 with that in CodePointsToString (§11.1.2). -/
def amended : Notation.Program :=
  let algs := Ecma.Gen.Es2026.program.algs.modify amend n%"CodePointsToString"
  { Ecma.Gen.Es2026.program with algs }

theorem amended_length : (Test262.withHost amended KernelTest.parser).toOption.map (fun P => (P.def? n%"CodePointsToString").map lengthOf) = some (some 8) ∧
    (Es2026.def? n%"CodePointsToString").map lengthOf = some 7 := by
  constructor <;> kernel_computes

/-- spec 011 FR4, spec 005 FR13: when a text amends one of these algorithms, the program doesn't have the steps that the proof speaks of. So
`what_runs_has_the_steps` is false for it, and the build says so. -/
theorem an_amendment_is_noticed (P : Machine.Program) (h : Test262.withHost amended KernelTest.parser = .ok P) : ¬HasNames P.plain := by
  intro has
  have steps := has.steps n%"CodePointsToString" (by decide)
  have long := amended_length.1
  rw [h] at long
  rw [ShortcutCorrect.def?_plain] at steps
  have same : ∀ d : Option Machine.Def, (d.map Machine.Def.plain).map lengthOf = d.map lengthOf := by
    intro d; cases d with
    | none => rfl
    | some d => cases d <;> rfl
  have := congrArg (Option.map lengthOf) steps
  rw [same, same, amended_length.2] at this
  rw [show (P.def? n%"CodePointsToString").map lengthOf = some 8 from Option.some.inj long] at this
  cases this


end Run.ShortcutsTest
