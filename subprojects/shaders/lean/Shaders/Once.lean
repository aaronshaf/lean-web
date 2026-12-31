import Std.Data.HashMap

/-!
# A function of all elements of an array, computed once for each different one

A texture that nothing has written has the same texel everywhere, and one in a compressed format the same block. What such an element stands for takes a long decoding or an exact division, so it is kept the first
time that it is asked for. `mapOnce_eq_map` says that nobody can tell.
-/

namespace Shaders

variable {α β : Type}

/-- One more element. `known` has what the function gives for the keys that were there before. -/
private def mapOnceStep (key : α → Option Nat) (f : α → β) : Array β × Std.HashMap Nat β → α → Array β × Std.HashMap Nat β
  | (out, known), x => match key x with
    | none => (out.push (f x), known)
    | some n => match known[n]? with
      | some y => (out.push y, known)
      | none =>
        let y := f x
        (out.push y, known.insert n y)

/-- `all.map f`, where `f` is computed once for all elements with the same key. An element without a key has its own value. -/
def mapOnce (key : α → Option Nat) (f : α → β) (all : Array α) : Array β :=
  (all.foldl (mapOnceStep key f) (Array.emptyWithCapacity all.size, ∅)).1

/-- What is kept is the value of some element with that key. -/
private def AreKnown (key : α → Option Nat) (f : α → β) (known : Std.HashMap Nat β) : Prop :=
  ∀ n y, known[n]? = some y → ∃ x, key x = some n ∧ f x = y

private theorem foldl_mapOnceStep (key : α → Option Nat) (f : α → β) (h : ∀ x y n, key x = some n → key y = some n → f x = f y) (all : List α) :
    ∀ (out : Array β) (known : Std.HashMap Nat β), AreKnown key f known → (all.foldl (mapOnceStep key f) (out, known)).1 = out ++ (all.map f).toArray := by
  induction all with
  | nil => intro out known _; simp
  | cons x rest ih =>
    intro out known hk
    rw [List.foldl_cons, List.map_cons]
    have push (y : β) : out.push y ++ (rest.map f).toArray = out ++ (y :: rest.map f).toArray := by
      apply Array.toList_inj.mp; simp
    cases hx : key x with
    | none =>
      have : mapOnceStep key f (out, known) x = (out.push (f x), known) := by simp [mapOnceStep, hx]
      rw [this, ih _ _ hk, push]
    | some n =>
      cases hn : known[n]? with
      | some y =>
        have : mapOnceStep key f (out, known) x = (out.push y, known) := by simp [mapOnceStep, hx, hn]
        obtain ⟨x', hx', hy⟩ := hk n y hn
        rw [this, ih _ _ hk, push, ← hy, h x' x n hx' hx]
      | none =>
        have : mapOnceStep key f (out, known) x = (out.push (f x), known.insert n (f x)) := by simp [mapOnceStep, hx, hn]
        rw [this, ih _ _ ?_, push]
        intro m y hm
        rw [Std.HashMap.getElem?_insert] at hm
        split at hm
        · next e => exact ⟨x, by rw [hx]; simpa using e, Option.some.inj hm⟩
        · exact hk m y hm

/-- Nobody can tell that the function was not computed for each element, if it gives the same for all with one key. -/
theorem mapOnce_eq_map (key : α → Option Nat) (f : α → β) (h : ∀ x y n, key x = some n → key y = some n → f x = f y) (all : Array α) : mapOnce key f all = all.map f := by
  have := foldl_mapOnceStep key f h all.toList (Array.emptyWithCapacity all.size) ∅ (by intro n y hn; simp at hn)
  rw [mapOnce, ← Array.foldl_toList, this]
  apply Array.toList_inj.mp; simp

end Shaders
