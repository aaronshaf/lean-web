import EcmaEngine.GarbageTest

/-!
# Tests of a store that lets go of cells

What a run can't reach goes out of memory (`Store.forget`), and the store is the same one (`Store.forget_eq`, a law of every model). The kernel
counts what stays, and the laws refuse a model in which something is lost.
-/

namespace EcmaEngine.ForgetTest

open Ecma EcmaEngine.GarbageTest

/-- Look at a value, and remember nothing. -/
def look (been : Unit) (v : Val sorts) (acc : List Ref) : Unit × List Ref := (been, v.addRefs acc)

/-- How much of a store stays in memory for some roots: 1 for each cell, and 1 more for 32 elements. -/
def stays (σ : Store) (roots : List Ref) : Nat := (σ.forget look () (.pure σ) roots).1.2

/-- spec 011 FR15: what stays can be reached from the roots, and references that keep nothing alive count too: a WeakRef can still give its
target. In a chain of 40 keys, the WeakMap leads to everything: 83 cells, one of them with 40 elements. The last value leads to itself only. -/
theorem forgets_what_nothing_reaches :
    stays (chain 40) [0] = 84 ∧ stays (chain 40) [82] = 1 ∧ stays (chain 40) [] = 0 ∧ stays (chain 40) [1000] = 0 := by decide +kernel

/-- spec 011 FR15: what is gone is computed again when it is asked for, and it is what it was. Here nothing stays, and a cell that is changed
then is the only one in memory. -/
theorem what_is_gone_is_still_there :
    let σ := ((chain 3).forget look () (.pure (chain 3)) []).2
    M.elems σ 1 = [.record 2, .record 3, .record 4] ∧ M.field σ 2 n%"Value" = .obj 8 ∧
      M.field (M.setField σ 2 n%"Value" .null) 2 n%"Value" = .null ∧ M.field (M.setField σ 2 n%"Value" .null) 3 n%"Value" = .obj 7 ∧
      stays σ [3] = 3 := by decide +kernel

/-- spec 005 FR13, spec 011 FR3, FR15: the laws of a model refuse a store that loses what it lets go of. -/
theorem laws_refuse_a_lost_cell : ¬ Laws { ops .v8 with forget := fun _ been _ _ _ => ((been, 0), (ops .v8).empty) } := by
  intro h
  have lost : (ops .v8).empty = ((ops .v8).alloc (ops .v8).empty n%"List" []).2 := h.forget_eq look () _ (.pure _) [] rfl
  have there : (ops .v8).kind ((ops .v8).alloc (ops .v8).empty n%"List" []).2 0 = some n%"List" := by decide +kernel
  have gone : (ops .v8).kind (ops .v8).empty 0 = none := by decide +kernel
  rw [← lost, gone] at there
  cases there

/-- spec 005 FR13, spec 011 FR15: it matters what computes the store again. With another run than the one that made it, a cell comes back as
another one. -/
theorem not_forget_eq : ∃ σ again : Store, (σ.forget look () (.pure again) []).2 ≠ σ := by
  refine ⟨chain 3, chain 4, fun h => ?_⟩
  have h := congrArg (fun σ => M.field σ 2 n%"Value") h
  revert h
  decide +kernel

end EcmaEngine.ForgetTest
