/-!
# Packed data about code points

The tables that `cargo xtask gen` makes from the Unicode Character Database (spec 012 FR6). Data is packed into natural
numbers: digits of 21 bits, as many as the last code point needs, the first item lowest. The kernel divides such a number in
one step (spec 011 FR14), and Lean reads a table of 6,000 entries in half a second.
-/

namespace EcmaEngine.Unicode

/-- `count` items of packed data. -/
def items : (count data : Nat) → List Nat
  | 0, _ => []
  | count + 1, n => Nat.mod n 2097152 :: items count (Nat.div n 2097152)

/-- The set of the intervals in packed data, the first and the last code point of each, until nothing is left: the places where
membership changes, as in `Ecma.Chars`. -/
def intervalsIn : (fuel data : Nat) → List Nat
  | 0, _ => []
  | fuel + 1, n => match Nat.beq n 0 with
    | true => []
    | false =>
      Nat.mod n 2097152 :: Nat.succ (Nat.mod (Nat.div n 2097152) 2097152) :: intervalsIn fuel (Nat.div n 4398046511104)

/-- The set of the intervals in several numbers. Each has at most 16. -/
def intervals (data : List Nat) : List Nat := data.flatMap (intervalsIn 16)

/-- The entries in packed data: a key, how many values it has, and the values, until nothing is left. -/
def entriesIn : (fuel data : Nat) → List (Nat × List Nat)
  | 0, _ => []
  | fuel + 1, n => match Nat.beq n 0 with
    | true => []
    | false =>
      let count := Nat.mod (Nat.div n 2097152) 2097152
      let rest := Nat.div n 4398046511104
      (Nat.mod n 2097152, items count rest) :: entriesIn fuel (Nat.div rest (Nat.pow 2097152 count))

/-- The sequences of code points in several numbers of at most 16 entries: the first code point is the key. -/
def sequences (data : List Nat) : List (List Nat) := (data.flatMap (entriesIn 16)).map fun e => e.1 :: e.2

/-- The values of a key in packed entries whose keys are in order, without reading the values of the others. -/
def search (key : Nat) : (fuel data : Nat) → Option (List Nat)
  | 0, _ => none
  | fuel + 1, n => match Nat.beq n 0 with
    | true => none
    | false => match Nat.beq (Nat.mod n 2097152) key with
      | true => some (items (Nat.mod (Nat.div n 2097152) 2097152) (Nat.div n 4398046511104))
      | false => match Nat.blt key (Nat.mod n 2097152) with
        | true => none
        | false =>
          search key fuel (Nat.div (Nat.div n 4398046511104) (Nat.pow 2097152 (Nat.mod (Nat.div n 2097152) 2097152)))

/-- A map from code points to lists of numbers. -/
inductive Table where
  /-- At most 16 entries. -/
  | leaf (data : Nat)
  /-- The code points below `key` are on the left, and the others on the right. -/
  | node (key : Nat) (left right : Table)

namespace Table

/-- The values of a code point; `none` where the table has no entry for it. -/
def find : Table → Nat → Option (List Nat)
  | leaf data, c => search c 16 data
  | node key l r, c => match Nat.blt c key with
    | true => l.find c
    | false => r.find c

/-- The code points that have an entry, in order. -/
def keys : Table → List Nat
  | leaf data => (entriesIn 16 data).map (·.1)
  | node _ l r => l.keys ++ r.keys

/-- Whether something is true of every entry. -/
def all (p : Nat → List Nat → Bool) : Table → Bool
  | leaf data => (entriesIn 16 data).all fun e => p e.1 e.2
  | node _ l r => l.all p && r.all p

/-- spec 012 FR6: what is true of every entry of a table is true of whatever is found in it. -/
theorem of_find {p : Nat → List Nat → Bool} {t : Table} {c : Nat} {vs : List Nat} (ht : t.all p = true)
    (h : t.find c = some vs) : p c vs = true := by
  induction t with
  | node key l r hl hr =>
    unfold all at ht
    rw [Bool.and_eq_true] at ht
    unfold find at h
    split at h
    · exact hl ht.1 h
    · exact hr ht.2 h
  | leaf data =>
    unfold all at ht
    unfold find at h
    revert ht h
    generalize 16 = fuel
    induction fuel generalizing data with
    | zero => intro _ h; cases h
    | succ fuel ih =>
      intro ht h
      unfold entriesIn at ht
      unfold search at h
      split at h
      · cases h
      · next h0 =>
        simp only [h0, List.all_cons, Bool.and_eq_true] at ht
        split at h
        · next hk =>
          rw [Nat.beq_eq] at hk
          cases h
          rw [← hk]
          exact ht.1
        · split at h
          · cases h
          · exact ih _ ht.2 h

/-- spec 012 FR6: whatever is found in a table is under one of its keys. -/
theorem mem_keys {t : Table} {c : Nat} {vs : List Nat} (h : t.find c = some vs) : c ∈ t.keys := by
  have key : ∀ t : Table, t.all (fun k _ => t.keys.contains k) = true := by
    have widen : ∀ (t : Table) (p q : Nat → List Nat → Bool), (∀ k vs, p k vs = true → q k vs = true) →
        t.all p = true → t.all q = true := by
      intro t p q hpq
      induction t with
      | leaf data =>
        unfold all
        rw [List.all_eq_true, List.all_eq_true]
        exact fun h e he => hpq _ _ (h e he)
      | node key l r hl hr =>
        unfold all
        rw [Bool.and_eq_true, Bool.and_eq_true]
        exact fun h => ⟨hl h.1, hr h.2⟩
    intro t
    induction t with
    | leaf data =>
      unfold all
      rw [List.all_eq_true]
      exact fun e he => List.contains_iff_mem.2 (List.mem_map_of_mem he)
    | node key l r hl hr =>
      unfold all
      rw [Bool.and_eq_true]
      refine ⟨widen l _ _ (fun k _ h => ?_) hl, widen r _ _ (fun k _ h => ?_) hr⟩
      · exact List.contains_iff_mem.2 (List.mem_append.2 (.inl (List.contains_iff_mem.1 h)))
      · exact List.contains_iff_mem.2 (List.mem_append.2 (.inr (List.contains_iff_mem.1 h)))
  have := of_find (key t) h
  exact List.contains_iff_mem.1 this

end Table

/-- spec 012 FR6: digits of 21 bits, the first item lowest. -/
example : items 3 (0x41 + 2097152 * (1 + 2097152 * 0x61)) = [0x41, 1, 0x61] := by decide +kernel
/-- spec 012 FR6: two entries, one of them without values, and a key that is not there. -/
example :
    let t := Table.leaf (0x41 + 2097152 * (1 + 2097152 * (0x61 + 2097152 * (0x42 + 2097152 * 0))))
    t.find 0x41 = some [0x61] ∧ t.find 0x42 = some [] ∧ t.find 0x43 = none := by decide +kernel

end EcmaEngine.Unicode
