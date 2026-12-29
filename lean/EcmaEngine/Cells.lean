import EcmaEngine.Trie

/-!
# Cells of which some are not in memory

A binary trie like `Trie`, in which a value can also be *gone*: there is only a function that computes all values again. That is the last
resort, since it takes as long as the run did until then. But it gives the same values, so what a map says at a key doesn't depend on
what is in memory.
-/

namespace EcmaEngine

/-- A map from natural numbers. The keys are where `Trie` has them. -/
inductive Cells (α : Type) where
  | leaf
  | node (value : Option α) (left right : Cells α)
  /-- The value here is what `all` has for the key. -/
  | gone (all : Thunk (Nat → Option α)) (left right : Cells α)
  /-- So is every value from here on. -/
  | allGone (all : Thunk (Nat → Option α))

namespace Cells

variable {α β : Type}

/-- The value at a key. `k` is what is left of `key` on the way from the root. -/
def get? (key : Nat) : Cells α → (k : Nat) → Option α
  | leaf, _ => none
  | node v l r, k => match k with
    | 0 => v
    | k + 1 => match Nat.beq (Nat.mod k 2) 0 with
      | true => l.get? key (Nat.div k 2)
      | false => r.get? key (Nat.div k 2)
  | gone all l r, k => match k with
    | 0 => all.get key
    | k + 1 => match Nat.beq (Nat.mod k 2) 0 with
      | true => l.get? key (Nat.div k 2)
      | false => r.get? key (Nat.div k 2)
  | allGone all, _ => all.get key

/-- `below` with the value `a` at the key that `k` is left of. `fuel` is more than `k`. -/
def onlyAt (here : Cells α → Cells α → Cells α) (below : Cells α) (a : α) : (fuel k : Nat) → Cells α
  | 0, _ => below
  | fuel + 1, k => match k with
    | 0 => node (some a) below below
    | k + 1 => match Nat.beq (Nat.mod k 2) 0 with
      | true => here (onlyAt here below a fuel (Nat.div k 2)) below
      | false => here below (onlyAt here below a fuel (Nat.div k 2))

/-- The map with the value `a` at a key. -/
def insert (a : α) : Cells α → (k : Nat) → Cells α
  | leaf, k => onlyAt (node none) leaf a (k + 1) k
  | node v l r, k => match k with
    | 0 => node (some a) l r
    | k + 1 => match Nat.beq (Nat.mod k 2) 0 with
      | true => node v (l.insert a (Nat.div k 2)) r
      | false => node v l (r.insert a (Nat.div k 2))
  | gone all l r, k => match k with
    | 0 => node (some a) l r
    | k + 1 => match Nat.beq (Nat.mod k 2) 0 with
      | true => gone all (l.insert a (Nat.div k 2)) r
      | false => gone all l (r.insert a (Nat.div k 2))
  | allGone all, k => onlyAt (gone all) (allGone all) a (k + 1) k

/-- The map with the value at a key changed by `f`, if there is one. -/
def modify (f : α → α) (key : Nat) : Cells α → (k : Nat) → Cells α
  | leaf, _ => leaf
  | node v l r, k => match k with
    | 0 => node (v.map f) l r
    | k + 1 => match Nat.beq (Nat.mod k 2) 0 with
      | true => node v (l.modify f key (Nat.div k 2)) r
      | false => node v l (r.modify f key (Nat.div k 2))
  | gone all l r, k => match k with
    | 0 => node ((all.get key).map f) l r
    | k + 1 => match Nat.beq (Nat.mod k 2) 0 with
      | true => gone all (l.modify f key (Nat.div k 2)) r
      | false => gone all l (r.modify f key (Nat.div k 2))
  | allGone all, k => match all.get key with
    | some a => onlyAt (gone all) (allGone all) (f a) (k + 1) k
    | none => allGone all

/-- Whether the value at a key is in memory. -/
def isHere : Cells α → (k : Nat) → Bool
  | leaf, _ | allGone _, _ => false
  | node v l r, k => match k with
    | 0 => v.isSome
    | k + 1 => match Nat.beq (Nat.mod k 2) 0 with
      | true => l.isHere (Nat.div k 2)
      | false => r.isHere (Nat.div k 2)
  | gone _ l r, k => match k with
    | 0 => false
    | k + 1 => match Nat.beq (Nat.mod k 2) 0 with
      | true => l.isHere (Nat.div k 2)
      | false => r.isHere (Nat.div k 2)

/-- The step from a key to what is left of it: where `Trie` goes. -/
theorem down (k j : Nat) :
    (Nat.beq (Nat.mod k 2) 0 = Nat.beq (Nat.mod j 2) 0 ∧ (Nat.div j 2 = Nat.div k 2 ↔ j = k)) ∨
      (Nat.beq (Nat.mod k 2) 0 ≠ Nat.beq (Nat.mod j 2) 0 ∧ j ≠ k) := by
  rcases Trie.mod_two k with ⟨ek, dk⟩ | ⟨ek, dk⟩ <;> rcases Trie.mod_two j with ⟨ej, dj⟩ | ⟨ej, dj⟩ <;>
    simp only [ek, ej, true_and, ne_eq, not_true_eq_false, false_and, or_false, not_false_eq_true, reduceCtorEq, false_or] <;>
    omega

theorem get?_onlyAt {here : Cells α → Cells α → Cells α} {below : Cells α} (a : α) {key : Nat}
    (h₀ : ∀ l r, (here l r).get? key 0 = below.get? key 0)
    (h₁ : ∀ l r j, (here l r).get? key (j + 1) = match Nat.beq (Nat.mod j 2) 0 with
      | true => l.get? key (Nat.div j 2)
      | false => r.get? key (Nat.div j 2))
    (hb : ∀ i j, below.get? key i = below.get? key j) : ∀ (fuel k j : Nat), k < fuel →
      (onlyAt here below a fuel k).get? key j = if j = k then some a else below.get? key j
  | 0, _, _, h => by omega
  | fuel + 1, 0, j, _ => by
    cases j with
    | zero => rfl
    | succ j =>
      simp only [onlyAt, get?, Nat.add_one_ne_zero, ↓reduceIte]
      split <;> exact hb _ _
  | fuel + 1, k + 1, j, h => by
    have hk : Nat.div k 2 < fuel := by
      have : Nat.div k 2 = k / 2 := rfl
      omega
    have ih := fun j => get?_onlyAt a h₀ h₁ hb fuel (Nat.div k 2) j hk
    cases j with
    | zero => simp only [onlyAt]; split <;> simp [h₀]
    | succ j =>
      have hd := down k j
      simp only [onlyAt, Nat.add_right_cancel_iff]
      cases hkb : Nat.beq (Nat.mod k 2) 0 <;> cases hjb : Nat.beq (Nat.mod j 2) 0 <;>
        simp only [hkb, hjb, true_and, ne_eq, not_true_eq_false, false_and, or_false, not_false_eq_true, reduceCtorEq, false_or] at hd <;>
        simp only [h₁, hjb, ih, hd, ↓reduceIte] <;> first | (split <;> first | rfl | exact hb _ _) | exact hb _ _

/-- Reading after a write. -/
theorem get?_insert (a : α) (t : Cells α) (k key j : Nat) :
    (t.insert a k).get? key j = if j = k then some a else t.get? key j := by
  have next : ∀ {l r : Cells α} {k j : Nat} (here : Cells α → Cells α → Cells α)
      (_ : ∀ l r j, (here l r).get? key (j + 1) = match Nat.beq (Nat.mod j 2) 0 with
        | true => l.get? key (Nat.div j 2)
        | false => r.get? key (Nat.div j 2))
      (_ : ∀ k j, (l.insert a k).get? key j = if j = k then some a else l.get? key j)
      (_ : ∀ k j, (r.insert a k).get? key j = if j = k then some a else r.get? key j),
      (match Nat.beq (Nat.mod k 2) 0 with
        | true => here (l.insert a (Nat.div k 2)) r
        | false => here l (r.insert a (Nat.div k 2))).get? key (j + 1) =
      if j + 1 = k + 1 then some a else (here l r).get? key (j + 1) := by
    intro l r k j here h₁ hl hr
    have hd := down k j
    simp only [Nat.add_right_cancel_iff, h₁]
    cases hkb : Nat.beq (Nat.mod k 2) 0 <;> cases hjb : Nat.beq (Nat.mod j 2) 0 <;>
      simp only [hkb, hjb, true_and, ne_eq, not_true_eq_false, false_and, or_false, not_false_eq_true, reduceCtorEq, false_or] at hd <;>
      simp only [h₁, hjb, hl, hr, hd, ↓reduceIte]
  induction t generalizing k j with
  | leaf => exact get?_onlyAt (here := node none) (below := leaf) a (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ => rfl) _ _ _ (Nat.lt_succ_self k)
  | allGone all =>
    exact get?_onlyAt (here := gone all) (below := allGone all) a (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ => rfl) _ _ _ (Nat.lt_succ_self k)
  | node v l r ihl ihr =>
    cases k with
    | zero => cases j <;> simp [insert, get?]
    | succ k =>
      cases j with
      | zero => simp only [insert]; split <;> simp [get?]
      | succ j => exact next (node v) (fun _ _ _ => rfl) ihl ihr
  | gone all l r ihl ihr =>
    cases k with
    | zero => cases j <;> simp [insert, get?]
    | succ k =>
      cases j with
      | zero => simp only [insert]; split <;> simp [get?]
      | succ j => exact next (gone all) (fun _ _ _ => rfl) ihl ihr

/-- Reading after a change: `j` is what is left of the key `key'`, and it is the same key when what is left of both is the same. -/
theorem get?_modify (f : α → α) (t : Cells α) (key key' : Nat) : ∀ (k j : Nat), (j = k ↔ key' = key) →
    (t.modify f key k).get? key' j = if j = k then (t.get? key' j).map f else t.get? key' j := by
  have next : ∀ {l r : Cells α} {k j : Nat} (here : Cells α → Cells α → Cells α)
      (_ : ∀ l r j, (here l r).get? key' (j + 1) = match Nat.beq (Nat.mod j 2) 0 with
        | true => l.get? key' (Nat.div j 2)
        | false => r.get? key' (Nat.div j 2))
      (_ : ∀ k j, (j = k ↔ key' = key) → (l.modify f key k).get? key' j = if j = k then (l.get? key' j).map f else l.get? key' j)
      (_ : ∀ k j, (j = k ↔ key' = key) → (r.modify f key k).get? key' j = if j = k then (r.get? key' j).map f else r.get? key' j)
      (_ : j + 1 = k + 1 ↔ key' = key),
      (match Nat.beq (Nat.mod k 2) 0 with
        | true => here (l.modify f key (Nat.div k 2)) r
        | false => here l (r.modify f key (Nat.div k 2))).get? key' (j + 1) =
      if j + 1 = k + 1 then ((here l r).get? key' (j + 1)).map f else (here l r).get? key' (j + 1) := by
    intro l r k j here h₁ hl hr hk
    rw [Nat.add_right_cancel_iff] at hk
    have hd := down k j
    simp only [Nat.add_right_cancel_iff, h₁]
    cases hkb : Nat.beq (Nat.mod k 2) 0 <;> cases hjb : Nat.beq (Nat.mod j 2) 0 <;>
      simp only [hkb, hjb, true_and, ne_eq, not_true_eq_false, false_and, or_false, not_false_eq_true, reduceCtorEq, false_or] at hd
    · simp only [h₁, hjb, hr _ _ (hd.trans hk), hd]
    · simp only [h₁, hjb, hd, ↓reduceIte]
    · simp only [h₁, hjb, hd, ↓reduceIte]
    · simp only [h₁, hjb, hl _ _ (hd.trans hk), hd]
  induction t with
  | leaf => intro k j _; simp [modify, get?]
  | allGone all =>
    intro k j hk
    unfold modify
    split
    · next a ha =>
      rw [get?_onlyAt (here := gone all) (below := allGone all) (f a) (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ => rfl) _ _ _
        (Nat.lt_succ_self k)]
      split
      · next h => rw [hk.1 h]; simp only [get?, ha, Option.map_some]
      · rfl
    · next ha =>
      split
      · next h => rw [hk.1 h]; simp only [get?, ha, Option.map_none]
      · rfl
  | node v l r ihl ihr =>
    intro k j hk
    cases k with
    | zero => cases j <;> simp [modify, get?]
    | succ k =>
      cases j with
      | zero => simp only [modify]; split <;> simp [get?]
      | succ j => exact next (node v) (fun _ _ _ => rfl) ihl ihr hk
  | gone all l r ihl ihr =>
    intro k j hk
    cases k with
    | zero => cases j with
      | zero => simp only [modify, get?, ↓reduceIte, hk.1 rfl]
      | succ j => simp [modify, get?]
    | succ k =>
      cases j with
      | zero => simp only [modify]; split <;> simp [get?]
      | succ j => exact next (gone all) (fun _ _ _ => rfl) ihl ihr hk

/-! ## What stays in memory -/

/-- The values that can be reached from `todo`, among those at the keys below `n`, put into `new`, and the sum of their sizes with the `count`
before them. `refs` puts the keys that a value refers to in front of a list, and what it remembers comes first. `fuel` bounds how many references are
followed. -/
@[specialize] def keep (refs : α → β × List Nat → β × List Nat) (size : α → Nat) (old : Cells α) (n : Nat) :
    (fuel : Nat) → (todo : β × List Nat) → (count : Nat) → (new : Cells α) → (β × Nat) × Cells α
  | 0, (been, _), count, new | _, (been, []), count, new => ((been, count), new)
  | fuel + 1, (been, k :: todo), count, new => match Nat.blt k n && !new.isHere k with
    | false => keep refs size old n fuel (been, todo) count new
    | true => match old.get? k k with
      | some a => keep refs size old n fuel (refs a (been, todo)) (count + size a) (new.insert a k)
      | none => keep refs size old n fuel (been, todo) count new

/-- What stays and how much it is depends only on what the map says. -/
theorem keep_congr {refs : α → β × List Nat → β × List Nat} {size : α → Nat} {old old' : Cells α} {n : Nat}
    (h : ∀ k, k < n → old.get? k k = old'.get? k k) : ∀ (fuel : Nat) (todo : β × List Nat) (count : Nat) (new : Cells α),
      keep refs size old n fuel todo count new = keep refs size old' n fuel todo count new
  | 0, _, _, _ => by simp only [keep]
  | _ + 1, (_, []), _, _ => by simp only [keep]
  | fuel + 1, (been, k :: todo), count, new => by
    unfold keep
    split
    · exact keep_congr h fuel ..
    · next hk =>
      rw [Bool.and_eq_true, Nat.blt_eq] at hk
      rw [h k hk.1]
      split <;> exact keep_congr h fuel ..

/-- Values that are put into a map which says the same don't change what it says. -/
theorem get?_keep {refs : α → β × List Nat → β × List Nat} {size : α → Nat} {old : Cells α} {n : Nat} {says : Nat → Option α}
    (h : ∀ k, k < n → old.get? k k = says k) :
    ∀ (fuel : Nat) (todo : β × List Nat) (count : Nat) (new : Cells α), (∀ k, k < n → new.get? k k = says k) →
      ∀ k, k < n → (keep refs size old n fuel todo count new).2.get? k k = says k
  | 0, _, _, _, hn => by simpa only [keep] using hn
  | _ + 1, (_, []), _, _, hn => by simpa only [keep] using hn
  | fuel + 1, (been, j :: todo), count, new, hn => by
    unfold keep
    split
    · exact get?_keep h fuel _ _ _ hn
    · next hj =>
      rw [Bool.and_eq_true, Nat.blt_eq] at hj
      split
      · next a ha =>
        refine get?_keep h fuel _ _ _ fun k hk => ?_
        rw [get?_insert]
        split
        · next e => rw [e, ← h j hj.1, ha]
        · exact hn k hk
      · exact get?_keep h fuel _ _ _ hn

/-- Two maps that say the same at every key below `n`, whatever of it is in memory. -/
def agreeing (α : Type) (n : Nat) : Setoid (Cells α) where
  r s t := ∀ k, k < n → s.get? k k = t.get? k k
  iseqv := ⟨fun _ _ _ => rfl, fun h k hk => (h k hk).symm, fun h h' k hk => (h k hk).trans (h' k hk)⟩

end Cells

/-- The values at the keys below `n`. Which of them are in memory is not part of it: two that say the same are equal. -/
def Memory (α : Type) (n : Nat) : Type := Quotient (Cells.agreeing α n)

namespace Memory

variable {α β : Type} {n : Nat}

/-- The values that a map has. -/
def of (t : Cells α) : Memory α n := Quotient.mk (Cells.agreeing α n) t

/-- The value at a key. -/
def get? (m : Memory α n) (k : Nat) : Option α :=
  Quotient.lift (s := Cells.agreeing α n) (fun t => match Nat.blt k n with
    | true => t.get? k k
    | false => none) (fun s t h => by
      cases hk : Nat.blt k n with
      | true => exact h k (Nat.blt_eq.mp hk)
      | false => rfl) m

theorem get?_of (t : Cells α) (k : Nat) : (of t : Memory α n).get? k = if k < n then t.get? k k else none := by
  show (match Nat.blt k n with | true => t.get? k k | false => none) = _
  cases hk : Nat.blt k n with
  | true => rw [ite_eq_left (Nat.blt_eq.mp hk)]
  | false => rw [ite_eq_right (fun h => by rw [Nat.blt_eq.mpr h] at hk; cases hk)]

theorem get?_none (m : Memory α n) {k : Nat} (h : n ≤ k) : m.get? k = none := by
  induction m using Quotient.ind with | _ t =>
  exact (get?_of t k).trans (ite_eq_right (by omega))

/-- spec 011 FR13, FR15: two are equal when they say the same, whatever of each is in memory. -/
theorem ext {m m' : Memory α n} (h : ∀ k, k < n → m.get? k = m'.get? k) : m = m' := by
  induction m using Quotient.ind with | _ t =>
  induction m' using Quotient.ind with | _ t' =>
  refine Quotient.sound (s := Cells.agreeing α n) fun k hk => ?_
  have := h k hk
  rwa [show Memory.get? (Quotient.mk _ t) k = _ from get?_of t k, show Memory.get? (Quotient.mk _ t') k = _ from get?_of t' k,
    ite_eq_left hk, ite_eq_left hk] at this

/-- One value more, at the key `n`. -/
def push (m : Memory α n) (a : α) : Memory α (n + 1) :=
  Quotient.lift (s := Cells.agreeing α n) (fun t => of (t.insert a n)) (fun s t h => Quotient.sound (s := Cells.agreeing α (n + 1))
    fun k hk => by
      rw [Cells.get?_insert, Cells.get?_insert]
      split
      · rfl
      · exact h k (by omega)) m

/-- The values with the one at a key changed. -/
def modify (f : α → α) (m : Memory α n) (k : Nat) : Memory α n :=
  Quotient.lift (s := Cells.agreeing α n) (fun t => of (t.modify f k k)) (fun s t h => Quotient.sound (s := Cells.agreeing α n)
    fun j hj => by
      rw [Cells.get?_modify f s k j k j Iff.rfl, Cells.get?_modify f t k j k j Iff.rfl, h j hj]) m

theorem get?_push (m : Memory α n) (a : α) (k : Nat) : (m.push a).get? k = if k = n then some a else m.get? k := by
  induction m using Quotient.ind with | _ t =>
  show (of (t.insert a n) : Memory α (n + 1)).get? k = if k = n then some a else (of t : Memory α n).get? k
  rw [get?_of, get?_of, Cells.get?_insert]
  split <;> split <;> first | rfl | omega | (split <;> first | rfl | omega)

theorem get?_modify (f : α → α) (m : Memory α n) (k j : Nat) :
    (m.modify f k).get? j = if j = k then (m.get? j).map f else m.get? j := by
  induction m using Quotient.ind with | _ t =>
  show (of (t.modify f k k) : Memory α n).get? j = if j = k then ((of t : Memory α n).get? j).map f else (of t : Memory α n).get? j
  rw [get?_of, get?_of, Cells.get?_modify f t k j k j Iff.rfl]
  split <;> split <;> rfl

/-- The values, of which only those that can be reached from `roots` are in memory, and the sum of the sizes of these, after what `refs` remembers.
`says` computes them all again. -/
@[specialize] def forget (refs : α → β × List Nat → β × List Nat) (size : α → Nat) (m : Memory α n) (says : Thunk (Nat → Option α)) (fuel : Nat)
    (roots : β × List Nat) : (β × Nat) × Memory α n :=
  Quotient.lift (s := Cells.agreeing α n) (fun t => match t.keep refs size n fuel roots 0 (.allGone says) with
    | (looked, t) => (looked, of t)) (fun s t h => by simp only [Cells.keep_congr h]) m

/-- What is in memory makes no difference, when `says` says what the values are. -/
theorem forget_eq {refs : α → β × List Nat → β × List Nat} {size : α → Nat} {m : Memory α n} {says : Thunk (Nat → Option α)} {fuel : Nat}
    {roots : β × List Nat} (h : ∀ k, k < n → says.get k = m.get? k) : (m.forget refs size says fuel roots).2 = m := by
  induction m using Quotient.ind with | _ t =>
  refine Quotient.sound (s := Cells.agreeing α n) (Cells.get?_keep (fun _ _ => rfl) fuel roots 0 (.allGone says) fun k hk => ?_)
  have := h k hk
  rwa [show Memory.get? (Quotient.mk _ t) k = _ from get?_of t k, ite_eq_left hk] at this

instance [DecidableEq α] : DecidableEq (Memory α n) :=
  @Quotient.decidableEq _ (Cells.agreeing α n) fun s t => Nat.decidableBallLT n fun k _ => s.get? k k = t.get? k k

end Memory
end EcmaEngine
