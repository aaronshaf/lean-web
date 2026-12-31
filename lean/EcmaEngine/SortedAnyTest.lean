import EcmaEngine.SortedStepsTest

/-!
# Comparators that contradict themselves

What comes of up to four values whatever the comparator says (`EcmaEngine.SortedStepsTest`).
-/

namespace EcmaEngine.SortedTest

open Ecma

/-- Whether a List has each integer below `n` once. -/
def hasAll (n : Nat) (new : List Nat) : Bool := Nat.beq new.length n && (List.range n).all (new.contains ·)

/-- Whether a run gives the integers below `n`, whatever its questions get for an answer. -/
def allKeptFrom (n : Nat) : (questions : Nat) → At → Bool
  | q + 1, .needsChoice c => (asked c).isSome && [0, 1, 2].all fun k => allKeptFrom n q (next c k)
  | _, r => (returned r).any (hasAll n)

theorem allKeptFrom_spec {n : Nat} {answer : Nat → Nat → Nat → Nat} (ha : ∀ q x y, answer q x y ∈ [0, 1, 2]) : ∀ {q : Nat} {r : At}, allKeptFrom n q r = true →
    ∃ new, sortedFrom answer q r = some new ∧ hasAll n new = true
  | q + 1, .needsChoice c, h => by
    simp only [allKeptFrom, Bool.and_eq_true] at h
    obtain ⟨⟨x, y⟩, hxy⟩ := Option.isSome_iff_exists.mp h.1
    simp only [sortedFrom, hxy]
    exact allKeptFrom_spec ha (List.all_eq_true.mp h.2 _ (ha q x y))
  | 0, .needsChoice c, h => by simp [allKeptFrom, returned] at h
  | q, .done v c cs, h => by
    have h : (returned (.done v c cs)).any (hasAll n) = true := by cases q <;> exact h
    have e : sortedFrom answer q (.done v c cs) = returned (.done v c cs) := by cases q <;> rfl
    rw [e]
    cases hr : returned (.done v c cs) with
    | none => rw [hr] at h; cases h
    | some new => rw [hr] at h; exact ⟨new, rfl, h⟩
  | q, .stop _ _ _, h => by cases q <;> simp [allKeptFrom, returned] at h
  | q, .outOfSteps _ _, h => by cases q <;> simp [allKeptFrom, returned] at h

theorem array_kept : [0, 1, 2, 3].all (fun n => (begin_ n%"Array" n).any (allKeptFrom n (most n))) = true := by decide +kernel
theorem four_kept : (begin_ n%"Array" 4).any (allKeptFrom 4 (most 4)) = true := by decide +kernel
theorem typed_kept : [0, 1, 2, 3].all (fun n => (begin_ n%"Typed" n).any (allKeptFrom n (most n))) = true := by decide +kernel
theorem four_typed_kept : (begin_ n%"Typed" 4).any (allKeptFrom 4 (most 4)) = true := by decide +kernel

/-- spec 012 FR8 (§23.1.3.30.1): "The sort order is implementation-defined if _SortCompare_ is not a consistent comparator": the steps come to an end, and give the values that were there, each once, also
when the comparator says something else each time that it is asked. This is checked for up to four values. -/
theorem inconsistent_comparators_lose_nothing {n : Nat} (hn : n ≤ 4) {main : Name} (hm : main = n%"Array" ∨ main = n%"Typed") {answer : Nat → Nat → Nat → Nat} (ha : ∀ q x y, answer q x y ∈ [0, 1, 2]) :
    ∃ new, sorted main n answer = some new ∧ hasAll n new = true := by
  have kept : (begin_ main n).any (allKeptFrom n (most n)) = true := by
    rcases Nat.lt_or_ge n 4 with h | h
    · have mem : n ∈ [0, 1, 2, 3] := by simp; omega
      rcases hm with rfl | rfl
      · exact List.all_eq_true.mp array_kept n mem
      · exact List.all_eq_true.mp typed_kept n mem
    · obtain rfl : n = 4 := by omega
      rcases hm with rfl | rfl
      · exact four_kept
      · exact four_typed_kept
  unfold sorted
  cases h : begin_ main n with
  | none => rw [h] at kept; cases kept
  | some r => rw [h] at kept; exact allKeptFrom_spec ha kept

end EcmaEngine.SortedTest
