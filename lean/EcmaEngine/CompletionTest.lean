import Ecma.Gen.Es2026.AnnexB.Program
import EcmaEngine.Everywhere

/-!
# Where a Completion Record is returned without a word

In an operation that returns a Completion Record, "the returned value is first passed to NormalCompletion", but not "when the value being returned is
clearly marked as a Completion Record in that step", by a call of Completion, NormalCompletion, ThrowCompletion or ReturnCompletion, or as a
Record that the step makes. "It is an editorial error if a Completion Record is returned from such an abstract operation through any other means."
(§5.2.4.4) The kernel looks for the aliases that are given such a Record, and returned as they are. The algorithms of the text have four of them
(`docs/spec-issues/returned-completion-records.md`). The machine passes a Completion Record on as it is, so they do what is meant.
-/

namespace EcmaEngine.CompletionTest

open Ecma Ecma.Notation Everywhere

/-- Whether an expression is "clearly marked as a Completion Record". -/
def isMarked : Expr → Bool
  | .call f _ => [n%"Completion", n%"NormalCompletion", n%"ThrowCompletion", n%"ReturnCompletion"].contains f
  | .record schema _ _ => Nat.beq schema n%"Completion Record"
  | _ => false

mutual
/-- The places of the steps that return an alias which has been given a marked Completion Record; `k` are those that have one before the step. The
second part has them after it. -/
def step (k : List Name) : Step → List StepPath × List Name
  | .let_ _ x e | .set _ (.var x) e => ([], if isMarked e then x :: k else k.filter (!Nat.beq x ·))
  | .return_ p (.var x) => (if k.contains x then [p] else [], k)
  | .if_ _ _ yes no => match steps k yes, steps k no with
    | (ps, k₁), (qs, k₂) => (ps ++ qs, k₁ ++ k₂)
  | .while_ _ _ body | .until_ _ _ body | .repeat_ _ body | .forEach _ _ _ body => steps k body
  | _ => ([], k)
def steps (k : List Name) : List Step → List StepPath × List Name
  | [] => ([], k)
  | s :: ss => match step k s with
    | (ps, k) => match steps k ss with
      | (qs, k) => (ps ++ qs, k)
end

/-- The steps of an algorithm that return a Completion Record in such a way. -/
def found (a : Alg) : List StepPath :=
  match a.body with
  | .steps ss | .hostDefault ss => (steps [] ss).1
  | .hostDefined | .untranscribed => []

/-- What the text has: the operation, its definition for an alternative, and the step. -/
def known : List (Name × Name × StepPath) := [
  (n%"Evaluation", n%"Evaluation@SwitchStatement.1", 0x09),
  (n%"DestructuringAssignmentEvaluation", n%"DestructuringAssignmentEvaluation@ArrayAssignmentPattern.1+1-2", 0x04),
  (n%"DestructuringAssignmentEvaluation", n%"DestructuringAssignmentEvaluation@ArrayAssignmentPattern.1+2", 0x05),
  (n%"DestructuringAssignmentEvaluation", n%"DestructuringAssignmentEvaluation@ArrayAssignmentPattern.2", 0x04)]

/-- Whether an algorithm has nothing but what is known. -/
def isKnown (a : Alg) : Bool := (found a).all fun p => known.any fun (_, id, q) => Nat.beq id a.id && Nat.beq p q

/-- ES2026 has no other. -/
theorem es2026 : ∀ a ∈ algs Ecma.Gen.Es2026.program, isKnown a = true := by
  refine forall_algs (of_parts isKnown 3 _ (by decide +kernel) ?_) (by decide +kernel)
  refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> · change all _ _ = true; decide +kernel

/-- Nor does ES2026 with Annex B. -/
theorem annexB : ∀ a ∈ algs Ecma.Gen.Es2026.AnnexB.program, isKnown a = true := by
  refine forall_algs (of_parts isKnown 3 _ (by decide +kernel) ?_) (by decide +kernel)
  refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> · change all _ _ = true; decide +kernel

/-- spec 010 FR7, FR12 (§5.2.4.4): the four places where ES2026 returns a Completion Record without saying so in the step, by an alias, are the ones
of the page; and all four are there. -/
theorem returned_completion_records : ((∀ a ∈ algs Ecma.Gen.Es2026.program, isKnown a = true) ∧
      ∀ a ∈ algs Ecma.Gen.Es2026.AnnexB.program, isKnown a = true) ∧
    known.all (fun (operation, id, p) => match Ecma.Gen.Es2026.program.sdos.find? operation with
      | some op => op.completion && (algsOf op).any fun a => Nat.beq a.id id && (found a).contains p
      | none => false) = true := ⟨⟨es2026, annexB⟩, by decide +kernel⟩

/-- spec 010 FR7, spec 005 FR13: one is found whichever way its alias gets the Record and wherever the step is, and none where the step marks it, or where the alias
has something else by then. -/
theorem what_is_found :
    let c : Expr := .var n%"c"; let marked : Expr := .call n%"Completion" [c]
    let alg (body : List Notation.Step) : Alg := { id := n%"A", clause := n%"test", params := [{ name := n%"c" }], body := .steps body }
    [[.let_ 1 n%"x" marked, .return_ 2 (.var n%"x")], [.let_ 1 n%"x" c, .set 2 (.var n%"x") marked, .if_ 3 (.is c c) [.return_ 4 (.var n%"x")] []],
      [.if_ 1 (.is c c) [.let_ 2 n%"x" (.record n%"Completion Record" [] [])] [.let_ 3 n%"x" c], .return_ 4 (.var n%"x")]].all
      (fun body => (found (alg body)).length == 1) = true ∧
    [[.let_ 1 n%"x" marked, .return_ 2 (.call n%"Completion" [.var n%"x"])], [.let_ 1 n%"x" marked, .return_ 2 (.returnIfAbrupt (.var n%"x"))],
      [.let_ 1 n%"x" marked, .set 2 (.var n%"x") c, .return_ 3 (.var n%"x")], [.return_ 1 marked], [.return_ 1 c]].all
      (fun body => (found (alg body)).isEmpty) = true := by decide +kernel

end EcmaEngine.CompletionTest
