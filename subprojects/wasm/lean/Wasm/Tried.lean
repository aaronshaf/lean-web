import Wasm.Base

/-!
# How a function goes from clause to clause

A function of the source has clauses with premises. Those whose patterns match are tried in order (`il/eval.ml` of the official
tool, `reduce_exp_call`): one applies where all its premises hold, and gives the result; one with a premise that does not hold, or
that is undefined, leads to the next one. The generated functions are written as `if` and `else`; for each that has a premise before
another clause, `Wasm.Gen.Clauses` also has what becomes of its clauses one by one, and proves that the function is `firstTaken` of
that (spec 016 FR1).

The formal semantics of SpecTec reads an undefined premise in another way: the whole call is undefined. That is `firstStrict`, and
`Wasm.Undefined` proves that no module can tell the two apart (`docs/spec-issues/spectec-undefined-premise.md`).
-/

namespace Wasm

/-- What becomes of a clause whose patterns match. -/
inductive Tried (α : Type) where
  /-- Its premises hold. Its result can be undefined all the same. -/
  | taken (result : Option α)
  /-- A premise does not hold. -/
  | no
  /-- A premise is undefined. -/
  | undefined

variable {α : Type}

/-- What the first clause gives that applies. -/
def firstTaken : List (Tried α) → Option α
  | [] => none
  | .taken result :: _ => result
  | .no :: rest => firstTaken rest
  | .undefined :: rest => firstTaken rest

/-- What the first clause gives that applies, if no premise before it is undefined. -/
def firstStrict : List (Tried α) → Option α
  | [] => none
  | .taken result :: _ => result
  | .no :: rest => firstStrict rest
  | .undefined :: _ => none

/-- Proves that a function is `firstTaken` of its clauses, which say each way that the conditions can go. -/
macro "tried " f:ident g:ident : tactic =>
  `(tactic| first
    | ((symm; unfold $g; repeat' split) <;>
        simp_all [firstTaken, $f:ident, -Int.not_le, -Int.not_lt, -Nat.not_le, -Nat.not_lt, -ge_iff_le, -gt_iff_lt]); done
    -- A result with a side condition of its own.
    | ((symm; unfold $g; split) <;> (try simp only [$f:ident, firstTaken]) <;> (repeat' split) <;>
        first | rfl | (simp only [Option.mem_def] at *; grind [firstTaken]) | grind [firstTaken]))

end Wasm
