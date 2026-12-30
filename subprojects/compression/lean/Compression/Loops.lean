/-!
# Loops that count

The code that the texts have in C is generated as loops of Lean (`Compression/Gen/`), and proofs about it go by recursion.
-/

namespace Compression

/-- What a loop does to its state from `i` on, `left` times. -/
def count {β : Type} (f : Nat → β → β) : (left i : Nat) → (state : β) → β
  | 0, _, b => b
  | left + 1, i, b => count f left (i + 1) (f i b)

/-- `for i in [first:last] do`, without a `break`. -/
theorem forIn_range {β : Type} (first last : Nat) (state : β) (f : Nat → β → β) :
    (forIn (m := Id) [first:last] state fun i b => pure (ForInStep.yield (f i b))) = count f (last - first) first state := by
  have foldl (left i : Nat) (b : β) : (List.range' i left 1).foldl (fun b i => f i b) b = count f left i b := by
    induction left generalizing i b with
    | zero => rfl
    | succ left ih => rw [List.range'_succ, List.foldl_cons]; exact ih _ _
  have size : ([first:last] : Std.Legacy.Range).size = last - first := by simp [Std.Legacy.Range.size]
  rw [Std.Legacy.Range.forIn_eq_forIn_range', size, ← foldl]
  exact List.idRun_forIn_yield_eq_foldl _ _ _

theorem count_add {β : Type} (f : Nat → β → β) (left more i : Nat) (b : β) :
    count f (left + more) i b = count f more (i + left) (count f left i b) := by
  induction left generalizing i b with
  | zero => rw [Nat.zero_add]; rfl
  | succ left ih =>
    rw [show left + 1 + more = (left + more) + 1 by omega, count, count, ih, show i + 1 + left = i + (left + 1) by omega]

/-- Two loops do the same when each round does, wherever they begin to count. -/
theorem count_congr {β : Type} {f g : Nat → β → β} (left i j : Nat) (b : β) (h : ∀ k < left, ∀ b, f (i + k) b = g (j + k) b) :
    count f left i b = count g left j b := by
  induction left generalizing i j b with
  | zero => rfl
  | succ left ih =>
    rw [count, count, show f i b = g j b from h 0 (Nat.succ_pos _) b]
    refine ih _ _ _ fun k hk b => ?_
    rw [show i + 1 + k = i + (k + 1) by omega, show j + 1 + k = j + (k + 1) by omega]
    exact h (k + 1) (Nat.succ_lt_succ hk) b

/-- What holds at the beginning and after each round holds at the end. -/
theorem count_induction {β : Type} {f : Nat → β → β} {P : β → Prop} (left i : Nat) {b : β} (hb : P b)
    (h : ∀ i b, P b → P (f i b)) : P (count f left i b) := by
  induction left generalizing i b with
  | zero => exact hb
  | succ left ih => exact ih _ (h _ _ hb)

/-- A loop that writes `f i` at each place `i`, with a variable for it, leaves all of these in the array. -/
theorem count_set! {α : Type} (f : Nat → α) (left i : Nat) (a : Array α) (b : α) (h : i + left ≤ a.size) (k : Nat) :
    (count (fun i (s : Array α × α) => (s.1.set! i (f i), f i)) left i (a, b)).1[k]? =
      if i ≤ k ∧ k < i + left then some (f k) else a[k]? := by
  induction left generalizing i a b with
  | zero => rw [ite_eq_right (by omega)]; rfl
  | succ left ih =>
    show (count _ left (i + 1) (a.set! i (f i), f i)).1[k]? = _
    rw [Array.set!_eq_setIfInBounds, ih _ _ _ (by rw [Array.size_setIfInBounds]; omega), Array.getElem?_setIfInBounds]
    by_cases hk : i = k
    · subst hk
      rw [ite_eq_right (by omega), ite_eq_left rfl, ite_eq_left (by omega), ite_eq_left (by omega)]
    · rw [ite_eq_right hk]
      by_cases hr : i + 1 ≤ k ∧ k < i + 1 + left
      · rw [ite_eq_left hr, ite_eq_left (by omega)]
      · rw [ite_eq_right hr, ite_eq_right (by omega)]

/-- What a loop does that stops when a condition does not hold any more, and after `n` rounds. -/
def whileUpTo {β : Type} (holds : β → Prop) [DecidablePred holds] (f : β → β) : (n : Nat) → β → β
  | 0, b => b
  | n + 1, b => if holds b then whileUpTo holds f n (f b) else b

/-- `for _ in [0:n] do`, with a `break` at its beginning: how a `while` of C with a bound is generated. -/
theorem forIn_while {β : Type} (n : Nat) (state : β) (holds : β → Prop) [DecidablePred holds] (f : β → β) :
    (forIn (m := Id) [0:n] state fun _ b => if ¬ holds b then pure (ForInStep.done b) else pure (ForInStep.yield (f b))) =
      whileUpTo holds f n state := by
  have list (n i : Nat) (b : β) : (forIn (m := Id) (List.range' i n 1) b fun _ b =>
      if ¬ holds b then pure (ForInStep.done b) else pure (ForInStep.yield (f b))) = whileUpTo holds f n b := by
    induction n generalizing i b with
    | zero => rfl
    | succ n ih =>
      rw [List.range'_succ, List.forIn_cons, whileUpTo]
      by_cases h : holds b
      · rw [ite_eq_right (fun hn => hn h), ite_eq_left h]; exact ih _ _
      · rw [ite_eq_left h, ite_eq_right h]; rfl
  have size : ([0:n] : Std.Legacy.Range).size = n := by simp [Std.Legacy.Range.size]
  rw [Std.Legacy.Range.forIn_eq_forIn_range', size]
  exact list n 0 state

end Compression
