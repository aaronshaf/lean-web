/-!
# Maps from natural numbers

A binary trie: key 0 is at the root, and `k + 1` is `k / 2` in the left subtree when `k` is even and in the
right one when it is odd. Reading and writing take a number of steps that grows with the logarithm of the
key, in compiled code and in the kernel alike (spec 011 FR14).
-/

namespace EcmaEngine

/-- A finite map from natural numbers. -/
inductive Trie (α : Type) where
  | leaf
  | node (value : Option α) (left right : Trie α)
deriving DecidableEq, Inhabited

namespace Trie

variable {α : Type}

/-- The value at a key. -/
def get? : Trie α → Nat → Option α
  | leaf, _ => none
  | node v l r, k => match k with
    | 0 => v
    | k + 1 => match Nat.beq (Nat.mod k 2) 0 with
      | true => l.get? (Nat.div k 2)
      | false => r.get? (Nat.div k 2)

/-- The map with one key. `fuel` is more than the key. -/
def single (a : α) : (fuel k : Nat) → Trie α
  | 0, _ => leaf
  | fuel + 1, k => match k with
    | 0 => node (some a) leaf leaf
    | k + 1 => match Nat.beq (Nat.mod k 2) 0 with
      | true => node none (single a fuel (Nat.div k 2)) leaf
      | false => node none leaf (single a fuel (Nat.div k 2))

/-- The map with the value `a` at a key. -/
def insert (a : α) : Trie α → Nat → Trie α
  | leaf, k => single a (k + 1) k
  | node v l r, k => match k with
    | 0 => node (some a) l r
    | k + 1 => match Nat.beq (Nat.mod k 2) 0 with
      | true => node v (l.insert a (Nat.div k 2)) r
      | false => node v l (r.insert a (Nat.div k 2))

/-- The map with the value at a key changed by `f`, if there is one. -/
def modify (f : α → α) : Trie α → Nat → Trie α
  | leaf, _ => leaf
  | node v l r, k => match k with
    | 0 => node (v.map f) l r
    | k + 1 => match Nat.beq (Nat.mod k 2) 0 with
      | true => node v (l.modify f (Nat.div k 2)) r
      | false => node v l (r.modify f (Nat.div k 2))

theorem mod_two (k : Nat) :
    (Nat.beq (Nat.mod k 2) 0 = true ∧ k = 2 * (Nat.div k 2)) ∨
      (Nat.beq (Nat.mod k 2) 0 = false ∧ k = 2 * (Nat.div k 2) + 1) := by
  have h1 : Nat.mod k 2 = k % 2 := rfl
  have h2 : Nat.div k 2 = k / 2 := rfl
  rw [h1, h2]
  rcases Nat.mod_two_eq_zero_or_one k with h | h
  · exact .inl ⟨by rw [h]; rfl, by omega⟩
  · exact .inr ⟨by rw [h]; rfl, by omega⟩

theorem get?_single (a : α) : ∀ (fuel k j : Nat), k < fuel →
    (single a fuel k).get? j = if j = k then some a else none
  | 0, k, _, h => by omega
  | fuel + 1, 0, j, _ => by
    cases j with
    | zero => rfl
    | succ j => simp only [single, get?]; split <;> simp
  | fuel + 1, k + 1, j, h => by
    have hk : Nat.div k 2 < fuel := by
      have : Nat.div k 2 = k / 2 := rfl
      omega
    have ih := fun j => get?_single a fuel (Nat.div k 2) j hk
    cases j with
    | zero => simp only [single]; split <;> simp [get?]
    | succ j =>
      rcases mod_two k with ⟨ek, dk⟩ | ⟨ek, dk⟩ <;> rcases mod_two j with ⟨ej, dj⟩ | ⟨ej, dj⟩ <;>
        simp only [single, ek, get?, ej, ih]
      all_goals ((repeat' split) <;> first | rfl | (exfalso; omega))

/-- Reading after a write. -/
theorem get?_insert (a : α) (t : Trie α) (k j : Nat) :
    (t.insert a k).get? j = if j = k then some a else t.get? j := by
  induction t generalizing k j with
  | leaf => exact get?_single a (k + 1) k j (Nat.lt_succ_self k)
  | node v l r ihl ihr =>
    cases k with
    | zero => cases j <;> simp [insert, get?]
    | succ k =>
      cases j with
      | zero => simp only [insert]; split <;> simp [get?]
      | succ j =>
        rcases mod_two k with ⟨ek, dk⟩ | ⟨ek, dk⟩ <;> rcases mod_two j with ⟨ej, dj⟩ | ⟨ej, dj⟩ <;>
          simp only [insert, ek, get?, ej, ihl, ihr]
        all_goals ((repeat' split) <;> first | rfl | (exfalso; omega))

/-- Reading after a change. -/
theorem get?_modify (f : α → α) (t : Trie α) (k j : Nat) :
    (t.modify f k).get? j = if j = k then (t.get? j).map f else t.get? j := by
  induction t generalizing k j with
  | leaf => simp [modify, get?]
  | node v l r ihl ihr =>
    cases k with
    | zero => cases j <;> simp [modify, get?]
    | succ k =>
      cases j with
      | zero => simp only [modify]; split <;> simp [get?]
      | succ j =>
        rcases mod_two k with ⟨ek, dk⟩ | ⟨ek, dk⟩ <;> rcases mod_two j with ⟨ej, dj⟩ | ⟨ej, dj⟩ <;>
          simp only [modify, ek, get?, ej, ihl, ihr]
        all_goals ((repeat' split) <;> first | rfl | (exfalso; omega))

/-- One change is two, when its function is theirs one after the other. -/
theorem modify_modify (f g : α → α) (t : Trie α) (k : Nat) :
    (t.modify f k).modify g k = t.modify (fun a => g (f a)) k := by
  induction t generalizing k with
  | leaf => rfl
  | node v l r ihl ihr =>
    cases k with
    | zero => cases v <;> rfl
    | succ k =>
      rcases mod_two k with ⟨ek, _⟩ | ⟨ek, _⟩
      · simp only [modify, ek, ihl]
      · simp only [modify, ek, ihr]

theorem modify_id (t : Trie α) (k : Nat) : t.modify (fun a => a) k = t := by
  induction t generalizing k with
  | leaf => rfl
  | node v l r ihl ihr =>
    cases k with
    | zero => cases v <;> rfl
    | succ k => simp only [modify]; split <;> simp only [ihl, ihr]

end Trie

end EcmaEngine
