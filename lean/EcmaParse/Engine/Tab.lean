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

end Tab
end EcmaParse
