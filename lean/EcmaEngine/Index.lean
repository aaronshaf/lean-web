import Ecma.Keys
import EcmaEngine.Trie

/-!
# Where a List has an element with a given key

"For each Record { [[Key]], [[Value]] } _p_ of _M_.[[MapData]], do" goes through all entries of a Map for each question about one. An `Index` of a
List says for a hash which positions can have a key with it, so that only these are looked at (spec 011 FR18). A key is an element itself or what a
field of it has, and it can change: an entry that is deleted gets the key ~empty~. So an index only has to be *complete*: every position with a key
that has a hash is among those of that hash. Whether the key at a position is the one that is looked for is asked of the List each time. A key without a
hash can come and go, and nobody looks for one.
-/

namespace EcmaEngine

open Ecma (IsFirst)

/-- The positions of a List by the hash of their keys. -/
structure Index where
  /-- How many places there are. -/
  room : Nat
  /-- How many positions it has: those of all elements. -/
  count : Nat := 0
  places : Trie (List Nat) := .leaf

namespace Index

variable {κ : Type} (hash : κ → Option Nat)

/-- The place of a hash. A loop that makes the keys gives them addresses at the same distance from each other, or numbers, so the hashes are strewn
first: both factors are primes, and a product of theirs is less than 2^62. -/
def place (x : Index) (h : Nat) : Nat := Nat.mod (Nat.mod (Nat.mul (Nat.mod h 2147483647) 1327217909) 2147483647) x.room

/-- The positions at the place of a hash. -/
def positions (x : Index) (h : Nat) : List Nat :=
  match x.places.get? (x.place h) with
  | some is => is
  | none => []

/-- Whether the key at a position belongs to a place. -/
@[specialize] def isAt (x : Index) (key : Nat → Option κ) (place i : Nat) : Bool :=
  match key i with
  | some k => match hash k with
    | some h => Nat.beq (x.place h) place
    | none => false
  | none => false

/-- How many positions a place can have. A List in which more keys fall together, such as one that has an element many times, has no index: to look
through a place would take longer than to look through the List. -/
def mostAtAPlace : Nat := 64

/-- Whether a list has more than `n` elements. -/
def isOver {α : Type} : (n : Nat) → List α → Bool
  | _, [] => false
  | 0, _ :: _ => true
  | n + 1, _ :: l => isOver n l

/-- The index when the key at the position `i` is `k`, and `count` positions are there. What does not belong to the place of `k` any more goes. -/
@[specialize] def put (x : Index) (key : Nat → Option κ) (k : κ) (i count : Nat) : Option Index :=
  match hash k with
  | none => some { x with count }
  | some h =>
    let is := (x.positions h).filter fun j => !Nat.beq j i && x.isAt hash key (x.place h) j
    match isOver mostAtAPlace is with
    | true => none
    | false => some { x with count, places := x.places.insert (i :: is) (x.place h) }

/-- `n` positions more; `none` when one of them has no key, or a place gets too many. -/
@[specialize] def addAll (key : Nat → Option κ) : (n : Nat) → Index → Option Index
  | 0, x => some x
  | n + 1, x => match key x.count with
    | some k => match x.put hash key k x.count (x.count + 1) with
      | some x => addAll key n x
      | none => none
    | none => none

/-- The index of `n` elements, with room for as many more. -/
@[specialize] def build (key : Nat → Option κ) (n : Nat) : Option Index := addAll hash key n { room := 2 * n + 1 }

/-- The first of some positions from `start` on that `is` says yes to. -/
@[specialize] def least (is : Nat → Bool) (start : Nat) : List Nat → (found : Option Nat) → Option Nat
  | [], found => found
  | i :: is', found => match Nat.ble start i && is i, found with
    | true, some j => least is start is' (some (Nat.min i j))
    | true, none => least is start is' (some i)
    | false, found => least is start is' found

/-- Whether the key at a position is `k`. -/
@[specialize] def hasKey (same : κ → κ → Bool) (key : Nat → Option κ) (k : κ) (i : Nat) : Bool :=
  match key i with
  | some j => same j k
  | none => false

/-- The first position from `start` on whose key is `k`, which has the hash `h`. -/
@[specialize] def find (x : Index) (same : κ → κ → Bool) (key : Nat → Option κ) (k : κ) (h start : Nat) : Option Nat :=
  least (hasKey same key k) start (x.positions h) none

/-! ## What they give -/

variable {hash}

/-- That a position has a key, and is at the place of its hash if it has one. -/
def Has (hash : κ → Option Nat) (key : Nat → Option κ) (x : Index) (i : Nat) : Prop :=
  ∃ k, key i = some k ∧ ∀ h, hash k = some h → i ∈ x.positions h

/-- An index has all of `n` positions that there are. -/
structure Complete (hash : κ → Option Nat) (key : Nat → Option κ) (n : Nat) (x : Index) : Prop where
  count : x.count = n
  has : ∀ i, i < n → x.Has hash key i

/-- The keys can change to others without a hash. -/
theorem Complete.mono {key key' : Nat → Option κ} {n : Nat} {x : Index} (hx : x.Complete hash key n)
    (h : ∀ i, i < n → ∀ k, key i = some k → ∃ k', key' i = some k' ∧ (k' = k ∨ hash k' = none)) : x.Complete hash key' n where
  count := hx.count
  has i hi := by
    obtain ⟨k, hk, hp⟩ := hx.has i hi
    obtain ⟨k', hk', e⟩ := h i hi k hk
    refine ⟨k', hk', fun h hh => ?_⟩
    rcases e with e | e
    · exact hp h (by rw [← e]; exact hh)
    · rw [e] at hh; cases hh

theorem positions_insert (x : Index) (is : List Nat) (h j c : Nat) :
    ({ x with count := c, places := x.places.insert is (x.place h) } : Index).positions j =
      if x.place j = x.place h then is else x.positions j := by
  show (match (x.places.insert is (x.place h)).get? (x.place j) with | some is => is | none => []) = _
  rw [Trie.get?_insert]
  by_cases e : x.place j = x.place h
  · rw [ite_eq_left e, ite_eq_left e]
  · rw [ite_eq_right e, ite_eq_right e]; rfl

/-- After `put` the position `i` has its new key, and the others have what they had. `key₀` may be the keys before that. -/
theorem complete_put {key key₀ : Nat → Option κ} {n i : Nat} {x y : Index} {k : κ} (hx : ∀ j, j < n → j ≠ i → x.Has hash key j)
    (h₀ : ∀ j, j < n → j ≠ i → key₀ j = key j) (hk : key i = some k) (h : x.put hash key₀ k i n = some y) : y.Complete hash key n := by
  unfold put at h
  cases hh : hash k with
  | none =>
    rw [hh] at h; cases h
    refine ⟨rfl, fun j hj => ?_⟩
    by_cases e : j = i
    · subst e; exact ⟨k, hk, fun h h' => by rw [hh] at h'; cases h'⟩
    · exact hx j hj e
  | some h' =>
    rw [hh] at h
    simp only at h
    split at h
    · cases h
    · cases h
      refine ⟨rfl, fun j hj => ?_⟩
      by_cases e : j = i
      · subst e
        refine ⟨k, hk, fun h h'' => ?_⟩
        rw [hh] at h''; cases h''
        rw [positions_insert, ite_eq_left rfl]; exact .head _
      · obtain ⟨k', hk', hp⟩ := hx j hj e
        refine ⟨k', hk', fun h h'' => ?_⟩
        have := hp h h''
        rw [positions_insert]
        split
        · next e' =>
          refine .tail _ (List.mem_filter.2 ⟨?_, ?_⟩)
          · unfold positions at this ⊢; rw [← e']; exact this
          · rw [Bool.and_eq_true]
            refine ⟨by rw [show Nat.beq j i = false by rw [← Bool.not_eq_true, Nat.beq_eq]; exact e]; rfl, ?_⟩
            unfold isAt
            rw [h₀ j hj e, hk']
            show (match hash k' with | some h => _ | none => _) = true
            rw [h'']
            rw [Nat.beq_eq]; exact e'
        · exact this

theorem complete_addAll {key : Nat → Option κ} : ∀ {n m : Nat} {x y : Index}, x.Complete hash key m → addAll hash key n x = some y →
    y.Complete hash key (m + n)
  | 0, _, _, _, hx, h => by cases h; exact hx
  | n + 1, m, x, y, hx, h => by
    unfold addAll at h
    split at h
    · next k hk =>
      split at h
      · next x' hp =>
        rw [hx.count] at hk hp
        have := complete_addAll (complete_put (fun j hj e => hx.has j (by omega)) (fun _ _ _ => rfl) hk hp) h
        rwa [Nat.add_assoc, Nat.add_comm 1] at this
      · cases h
    · cases h

theorem complete_build {key : Nat → Option κ} {n : Nat} {x : Index} (h : build hash key n = some x) : x.Complete hash key n := by
  have := complete_addAll (m := 0) (x := { room := 2 * n + 1 }) ⟨rfl, fun i hi => absurd hi (Nat.not_lt_zero i)⟩ h
  rwa [Nat.zero_add] at this

theorem least_spec {is : Nat → Bool} {start : Nat} : ∀ (l : List Nat) (found : Option Nat), (∀ i, found = some i → start ≤ i ∧ is i = true) →
    (∀ j, start ≤ j → is j = true → j ∈ l ∨ ∃ i, found = some i ∧ i ≤ j) → IsFirst is start (least is start l found)
  | [], found, hf, h => by
    unfold least
    cases found with
    | none =>
      intro j hj
      cases hi : is j with
      | false => rfl
      | true => rcases h j hj hi with h | ⟨_, h, _⟩ <;> cases h
    | some i =>
      refine ⟨(hf i rfl).1, (hf i rfl).2, fun j hj hi => ?_⟩
      rcases h j hj hi with h | ⟨_, h, h'⟩
      · cases h
      · cases h; exact h'
  | i :: l, found, hf, h => by
    unfold least
    split
    · next j hb =>
      rw [Bool.and_eq_true, Nat.ble_eq] at hb
      refine least_spec l _ (fun m hm => ?_) fun j' hj hi => ?_
      · cases hm
        rcases Nat.le_total i j with e | e
        · rw [show Nat.min i j = i from Nat.min_eq_left e]; exact hb
        · rw [show Nat.min i j = j from Nat.min_eq_right e]; exact hf j rfl
      · rcases h j' hj hi with h | ⟨m, h, h'⟩
        · cases h with
          | head => exact .inr ⟨_, rfl, Nat.min_le_left ..⟩
          | tail _ h => exact .inl h
        · cases h; exact .inr ⟨_, rfl, Nat.le_trans (Nat.min_le_right ..) h'⟩
    · next hb =>
      rw [Bool.and_eq_true, Nat.ble_eq] at hb
      refine least_spec l _ (fun m hm => by cases hm; exact hb) fun j' hj hi => ?_
      rcases h j' hj hi with h | ⟨m, h, h'⟩
      · cases h with
        | head => exact .inr ⟨_, rfl, Nat.le_refl _⟩
        | tail _ h => exact .inl h
      · cases h
    · next hb =>
      refine least_spec l _ hf fun j' hj hi => ?_
      rcases h j' hj hi with h | h
      · cases h with
        | head => rw [hi, Nat.ble_eq.mpr hj] at hb; cases hb
        | tail _ h => exact .inl h
      · exact .inr h

/-- spec 011 FR18: a complete index finds the first position with a key. -/
theorem find_first {same : κ → κ → Bool} {key : Nat → Option κ} {n : Nat} {x : Index} (hx : x.Complete hash key n)
    (hn : ∀ i, n ≤ i → key i = none) {k : κ} (hs : ∀ a, same a k = true → a = k) {h : Nat} (hh : hash k = some h) (start : Nat) :
    IsFirst (hasKey same key k) start (x.find same key k h start) := by
  refine least_spec _ _ (fun _ h => by cases h) fun j _ hj => .inl ?_
  unfold hasKey at hj
  split at hj
  · next k' hk =>
    have e := hs _ hj; subst e
    rcases Nat.lt_or_ge j n with hl | hl
    · obtain ⟨k'', h₁, h₂⟩ := hx.has j hl
      rw [hk] at h₁; cases h₁
      exact h₂ h hh
    · rw [hn j hl] at hk; cases hk
  · cases hj

end Index

end EcmaEngine
