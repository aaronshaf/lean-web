/-!
# Tables indexed by natural numbers

A binary trie on the bits of the index: a lookup is a few steps in compiled code and in the kernel
(spec 011 FR14), where an array would be walked as a list.
-/

namespace EcmaParse

/-- A finite map from `Nat` to `α`. The root holds index 0; index `2n + 1` is index `n` of the left
subtree and `2n + 2` index `n` of the right one. -/
inductive Tab (α : Type) where
  | nil
  | node (v : Option α) (l r : Tab α)
deriving Repr

instance {α : Type} : Inhabited (Tab α) := ⟨.nil⟩

namespace Tab
variable {α : Type}

/-- Lookup, with fuel for the depth of the trie. -/
def look : Nat → Tab α → Nat → Option α
  | 0, _, _ => none
  | _ + 1, .nil, _ => none
  | f + 1, .node v l r, n =>
    match n with
    | 0 => v
    | m + 1 => if (m % 2).beq 0 then look f l (m / 2) else look f r (m / 2)

/-- Every table here is at most this deep: it holds indices below `2 ^ 64`. -/
def depth : Nat := 64

/-- The value at index `n`. -/
def get? (t : Tab α) (n : Nat) : Option α := look depth t n

/-- Store with fuel for the depth of the trie; an index that is too deep is dropped, which `set`'s
lemmas exclude. -/
def store : Nat → Tab α → Nat → α → Tab α
  | 0, t, _, _ => t
  | f + 1, .nil, n, a =>
    match n with
    | 0 => .node (some a) .nil .nil
    | m + 1 =>
      if (m % 2).beq 0 then .node none (store f .nil (m / 2) a) .nil
      else .node none .nil (store f .nil (m / 2) a)
  | f + 1, .node v l r, n, a =>
    match n with
    | 0 => .node (some a) l r
    | m + 1 =>
      if (m % 2).beq 0 then .node v (store f l (m / 2) a) r
      else .node v l (store f r (m / 2) a)

/-- The table with `a` at index `n`. -/
def set (t : Tab α) (n : Nat) (a : α) : Tab α := store depth t n a

/-- The table of a list: element `i` at index `i`. -/
def ofList (as : List α) : Tab α :=
  (as.foldl (fun (t, i) a => (t.set i a, i + 1)) ((.nil : Tab α), 0)).1

theorem look_nil (f n : Nat) : look f (.nil : Tab α) n = none := by
  cases f <;> rfl

theorem look_store (f : Nat) (t : Tab α) (n m : Nat) (a : α) (h : n + 1 < 2 ^ f) :
    look f (store f t n a) m = if m = n then some a else look f t m := by
  induction f generalizing t n m with
  | zero => omega
  | succ f ih =>
    have hd : ∀ k, k + 1 + 1 < 2 ^ (f + 1) → k / 2 + 1 < 2 ^ f := by
      intro k hk; rw [Nat.pow_succ] at hk; omega
    cases t <;> cases n with
    | zero => cases m <;> simp [store, look, look_nil]
    | succ n =>
      have h' := hd n h
      by_cases hn : n % 2 = 0 <;> cases m with
      | zero => simp [store, look, hn]
      | succ m =>
        by_cases hm : m % 2 = 0 <;> simp [store, look, hn, hm, ih _ _ _ h', look_nil] <;>
          first
          | (have e : m / 2 = n / 2 ↔ m = n := by omega
             simp [e])
          | omega
          | (intro e; omega)

/-- What a table holds after a store. -/
theorem get?_set (t : Tab α) (n m : Nat) (a : α) (h : n + 1 < 2 ^ depth) :
    (t.set n a).get? m = if m = n then some a else t.get? m :=
  look_store depth t n m a h

theorem get?_nil (n : Nat) : (.nil : Tab α).get? n = none := look_nil _ _

/-- What the table of a list holds. -/
theorem get?_ofList {as : List α} (h : as.length < 2 ^ 63) (n : Nat) : (ofList as).get? n = as[n]? := by
  have key : ∀ (as : List α) (t : Tab α) (i : Nat), i + as.length < 2 ^ 63 →
      (as.foldl (fun (t, i) a => (t.set i a, i + 1)) (t, i)).1.get? n =
        if i ≤ n ∧ n < i + as.length then as[n - i]? else t.get? n := by
    intro as
    induction as with
    | nil => intro t i _; simp; omega
    | cons a as ih =>
      intro t i hi
      simp only [List.length_cons] at hi ⊢
      have fit : i + 1 < 2 ^ depth := by simp only [depth]; omega
      rw [List.foldl_cons, ih _ _ (by omega), get?_set _ _ _ _ fit]
      by_cases e : n = i
      · subst e; simp; intro h; omega
      · by_cases hl : i + 1 ≤ n ∧ n < i + 1 + as.length
        · have h' : i ≤ n ∧ n < i + (as.length + 1) := by omega
          rw [ite_eq_left hl, ite_eq_left h', show n - i = n - (i + 1) + 1 by omega, List.getElem?_cons_succ]
        · have h' : ¬ (i ≤ n ∧ n < i + (as.length + 1)) := by omega
          rw [ite_eq_right hl, ite_eq_right h', ite_eq_right e]
  rw [ofList, key as .nil 0 (by omega)]
  simp only [Nat.zero_le, true_and, Nat.zero_add, Nat.sub_zero, get?_nil]
  split
  · rfl
  · rename_i hn; exact (List.getElem?_eq_none (by omega)).symm

/-- Does `p` hold of every index of the table with its value? Index `n` of the subtree is index
`n * m + a` of the whole. -/
def allFrom (p : Nat → α → Bool) : Tab α → (m a : Nat) → Bool
  | .nil, _, _ => true
  | .node v l r, m, a =>
    (match v with | none => true | some x => p a x) &&
      allFrom p l (2 * m) (a + m) && allFrom p r (2 * m) (a + 2 * m)

/-- Does `p` hold of every index of the table with its value? -/
def all (p : Nat → α → Bool) (t : Tab α) : Bool := allFrom p t 1 0

theorem allFrom_look {p : Nat → α → Bool} : ∀ (f : Nat) {t : Tab α} {m a n : Nat} {x : α},
    allFrom p t m a = true → look f t n = some x → p (n * m + a) x = true := by
  intro f
  induction f with
  | zero => intro t m a n x _ h; cases h
  | succ f ih =>
    intro t m a n x hp h
    cases t with
    | nil => cases h
    | node v l r =>
      simp only [allFrom, Bool.and_eq_true] at hp
      obtain ⟨⟨h₀, h₁⟩, h₂⟩ := hp
      cases n with
      | zero =>
        simp only [look] at h
        rw [h] at h₀; simpa using h₀
      | succ n =>
        simp only [look] at h
        split at h
        · rename_i hn
          have hn : n % 2 = 0 := by simpa using hn
          have := ih h₁ h
          rwa [show n / 2 * (2 * m) + (a + m) = (n + 1) * m + a by
            have : n / 2 * (2 * m) = (n / 2 * 2) * m := by rw [Nat.mul_assoc]
            rw [this, show n / 2 * 2 = n by omega, Nat.add_mul]; omega] at this
        · rename_i hn
          have hn : n % 2 = 1 := by
            have : ¬ n % 2 = 0 := by simpa using hn
            omega
          have := ih h₂ h
          rwa [show n / 2 * (2 * m) + (a + 2 * m) = (n + 1) * m + a by
            have : n / 2 * (2 * m) = (n / 2 * 2) * m := by rw [Nat.mul_assoc]
            rw [this, show a + 2 * m = m + m + a by omega, show n / 2 * 2 = n - 1 by omega]
            have : n * m = (n - 1) * m + m := by
              conv => lhs; rw [show n = n - 1 + 1 by omega, Nat.add_mul]
              omega
            rw [Nat.add_mul]; omega] at this

/-- What `all` says about a lookup. -/
theorem all_get? {p : Nat → α → Bool} {t : Tab α} (h : t.all p = true) {n : Nat} {x : α}
    (hx : t.get? n = some x) : p n x = true := by
  have := allFrom_look depth h hx
  simpa using this

end Tab
end EcmaParse
