import Ecma.Ops

/-!
# The locals of an activation

Reading and writing one local. The definitions recurse on lists, which is what the kernel computes best
(spec 011 FR14); compiled code uses the array operations they are proved equal to.
-/

namespace Ecma.Machine

/-- The element at an index of a list, or `d` beyond its end. -/
def nth {α : Type} (d : α) : List α → Nat → α
  | [], _ => d
  | a :: as, i => match i with
    | 0 => a
    | i + 1 => nth d as i

/-- The list with the element at an index replaced; the same list beyond its end. -/
def setNth {α : Type} (a : α) : List α → Nat → List α
  | [], _ => []
  | b :: bs, i => match i with
    | 0 => a :: bs
    | i + 1 => b :: setNth a bs i

theorem nth_eq {α : Type} (d : α) (l : List α) (i : Nat) : nth d l i = l.getD i d := by
  induction l generalizing i with
  | nil => rfl
  | cons a as ih => cases i with
    | zero => rfl
    | succ i => simp only [nth, ih, List.getD_cons_succ]

theorem setNth_eq {α : Type} (a : α) (l : List α) (i : Nat) : setNth a l i = l.set i a := by
  induction l generalizing i with
  | nil => rfl
  | cons b bs ih => cases i with
    | zero => rfl
    | succ i => simp only [setNth, ih, List.set_cons_succ]

variable {S : Sorts}

/-- The value of a local; `absent` when it has none yet. -/
def local? (L : Array (Val S)) (i : Nat) : Val S := nth .absent L.toList i

/-- The locals after one is set. -/
def setLocal (L : Array (Val S)) (i : Nat) (v : Val S) : Array (Val S) := ⟨setNth v L.toList i⟩

/-- `local?` on an array. -/
@[inline] def localAt (L : Array (Val S)) (i : Nat) : Val S := L.getD i .absent

/-- `setLocal` on an array. -/
@[inline] def setLocalAt (L : Array (Val S)) (i : Nat) (v : Val S) : Array (Val S) := L.setIfInBounds i v

@[csimp] theorem local?_eq : @local? = @localAt := by
  funext S L i
  simp [local?, localAt, nth_eq, Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD]

@[csimp] theorem setLocal_eq : @setLocal = @setLocalAt := by
  funext S L i v
  apply Array.ext'
  simp [setLocal, setLocalAt, setNth_eq]

theorem local?_setLocal (L : Array (Val S)) (i j : Nat) (v : Val S) (hi : i < L.size) :
    local? (setLocal L i v) j = if i = j then v else local? L j := by
  rw [local?_eq, setLocal_eq]
  simp only [localAt, setLocalAt, Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds]
  by_cases h : i = j
  · subst h; simp [hi]
  · simp [h]

theorem local?_same {L : Array (Val S)} {i : Nat} (v : Val S) (hi : i < L.size) : local? (setLocal L i v) i = v := by
  rw [local?_setLocal L i i v hi]; simp

/-- Setting one local leaves the others. -/
theorem local?_apart {L : Array (Val S)} {i j : Nat} (v : Val S) (h : i ≠ j) : local? (setLocal L i v) j = local? L j := by
  rw [local?_eq, setLocal_eq]
  simp only [localAt, setLocalAt, Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds]
  simp [h]

theorem local?_other {L : Array (Val S)} {i j : Nat} (v : Val S) (_ : i < L.size) (h : i ≠ j) : local? (setLocal L i v) j = local? L j :=
  local?_apart v h

theorem size_setLocal (L : Array (Val S)) (i : Nat) (v : Val S) : (setLocal L i v).size = L.size := by
  rw [setLocal_eq]; simp [setLocalAt]

theorem setLocal_again (L : Array (Val S)) (x : Nat) (v w : Val S) : setLocal (setLocal L x v) x w = setLocal L x w := by
  simp only [setLocal_eq, setLocalAt, Array.setIfInBounds_setIfInBounds]

/-- The element at an index of a list, if there is one. -/
def nth? {α : Type} : List α → Nat → Option α
  | [], _ => none
  | a :: as, i => match i with
    | 0 => some a
    | i + 1 => nth? as i

theorem nth?_eq {α : Type} (l : List α) (i : Nat) : nth? l i = l[i]? := by
  induction l generalizing i with
  | nil => rfl
  | cons a as ih => cases i with
    | zero => rfl
    | succ i => simp only [nth?, ih, List.getElem?_cons_succ]

/-- The element at an index of an array, if there is one. -/
def item? {α : Type} (a : Array α) (i : Nat) : Option α := nth? a.toList i

/-- `item?` on an array. -/
@[inline] def itemAt? {α : Type} (a : Array α) (i : Nat) : Option α := a[i]?

@[csimp] theorem item?_eq : @item? = @itemAt? := by
  funext α a i
  simp [item?, itemAt?, nth?_eq]

end Ecma.Machine
