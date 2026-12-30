import Ecma.Characters
import EcmaEngine.Keyed

/-!
# What is known of Lists of characters

A long text is searched from each of its places, and for each the steps ask the whole List of its characters the same (`Ecma.charactersOf`). So the store remembers of such a
List which its largest character is, and how far the last question came: the next one goes on from there. This is beside the cells, as the indexes of `EcmaEngine.Keyed` are, and
no part of what a store is (spec 011 FR13, FR18, DEC-8).
-/

namespace EcmaEngine

open Ecma

/-- What is known of a List of characters. -/
structure Characters where
  /-- The largest one. -/
  largest : Nat
  /-- The first `index` characters were obtained from `units` elements of a String. -/
  units : Nat
  index : Nat
deriving DecidableEq

/-- That the first `index` characters were obtained from `units` elements: what is behind these is found when one goes on from there. -/
def Passed (cs : List Nat) (units index : Nat) : Prop := ∀ k, characterAt (units + k) 0 cs = characterAt k index (cs.drop index)

theorem Passed.start (cs : List Nat) : Passed cs 0 0 := fun k => by rw [Nat.zero_add]; rfl

section
variable {cs : List Nat} {units index c : Nat}

theorem Passed.one (h : Passed cs units index) (hc : cs[index]? = some c) (hs : Nat.ble c 0xFFFF = true) : Passed cs (units + 1) (index + 1) := fun k => by
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.1 hc
  rw [Nat.add_assoc, h, List.drop_eq_getElem_cons hi, Nat.add_comm 1 k]
  conv => lhs; unfold characterAt
  rw [hs]

theorem Passed.two (h : Passed cs units index) (hc : cs[index]? = some c) (hs : Nat.ble c 0xFFFF = false) : Passed cs (units + 2) (index + 1) := fun k => by
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.1 hc
  rw [Nat.add_assoc, h, List.drop_eq_getElem_cons hi, Nat.add_comm 2 k]
  conv => lhs; unfold characterAt
  rw [hs]
end

/-! ## Going through a row -/

variable (row : Row (Val sorts))

/-- The largest of `n` elements from `i` on and of `found`, if all of them are natural numbers. -/
def largestIn : (n i found : Nat) → Option Nat
  | 0, _, found => some found
  | n + 1, i, found => match row.get? i with
    | some (.math (.int (.ofNat c))) => largestIn n (i + 1) (Nat.max found c)
    | _ => none

/-- From the character at `index`, which `units` elements of a String are in front of, to the one that was obtained from the element `unit` places behind: how many are in front of
that one, and its index. -/
def goTo : (n unit units index : Nat) → Nat × Nat
  | 0, _, units, index => (units, index)
  | n + 1, unit, units, index => match row.get? index with
    | some (.math (.int (.ofNat c))) => match Nat.ble c 0xFFFF, unit with
      | _, 0 => (units, index)
      | true, unit + 1 => goTo n unit (units + 1) (index + 1)
      | false, 1 => (units, index)
      | false, unit + 2 => goTo n unit (units + 2) (index + 1)
    | _ => (units, index)

variable {row}

theorem largestIn_eq : ∀ (n i found : Nat), i + n = row.size → largestIn row n i found = (natsOf (row.toList.drop i)).map fun cs => cs.foldl Nat.max found
  | 0, i, found, h => by
    rw [List.drop_eq_nil_of_le (by rw [Row.length_toList]; omega)]; rfl
  | n + 1, i, found, h => by
    have hl : i < row.toList.length := by rw [Row.length_toList]; omega
    have ih := fun found => largestIn_eq n (i + 1) found (by omega)
    rw [List.drop_eq_getElem_cons hl]
    unfold largestIn
    rw [Row.get?_eq, List.getElem?_eq_getElem hl]
    generalize row.toList[i] = v
    generalize row.toList.drop (i + 1) = vs at ih ⊢
    split
    · next c hc =>
      cases hc
      rw [ih]
      conv => rhs; unfold natsOf
      cases natsOf vs <;> rfl
    · next hc =>
      unfold natsOf
      split
      · next hv => cases hv
      · next c vs hv => cases hv; exact (hc c rfl).elim
      · rfl

theorem goTo_eq {cs : List Nat} (hr : natsOf row.toList = some cs) : ∀ (n unit units index : Nat), index + n = row.size → Passed cs units index →
    (goTo row n unit units index).2 = characterAt unit index (cs.drop index) ∧ Passed cs (goTo row n unit units index).1 (goTo row n unit units index).2 := by
  have all := of_natsOf hr
  have size : cs.length = row.size := by rw [← Row.length_toList, all, List.length_map]
  intro n
  induction n with
  | zero =>
    intro unit units index h hp
    rw [List.drop_eq_nil_of_le (by omega)]
    exact ⟨by unfold goTo characterAt; rfl, hp⟩
  | succ n ih =>
    intro unit units index h hp
    have hl : index < cs.length := by omega
    have here : row.get? index = some (.math (.int (.ofNat cs[index]))) := by
      rw [Row.get?_eq, all, List.getElem?_map, List.getElem?_eq_getElem hl]; rfl
    have hc : cs[index]? = some cs[index] := List.getElem?_eq_getElem hl
    have step := List.drop_eq_getElem_cons hl
    unfold goTo
    rw [here, step]
    unfold characterAt
    simp only
    cases hb : Nat.ble cs[index] 0xFFFF with
    | true => cases unit with
      | zero => exact ⟨rfl, hp⟩
      | succ unit => exact ih unit _ _ (by omega) (hp.one hc hb)
    | false => match unit with
      | 0 => exact ⟨rfl, hp⟩
      | 1 => exact ⟨rfl, hp⟩
      | unit + 2 => exact ih unit _ _ (by omega) (hp.two hc hb)

/-! ## What is known -/

/-- That this is so of a List with these elements. -/
def Characters.IsOf (x : Characters) (row : Row (Val sorts)) : Prop :=
  ∃ cs, natsOf row.toList = some cs ∧ x.largest = Ecma.largest cs ∧ Passed cs x.units x.index ∧ x.index ≤ row.size

variable {n m : Nat}

/-- What is known of Lists of characters, by their addresses. -/
def Texts (cells : Memory Cell n) : Type := { x : Trie (Option Characters) // ∀ r c, x.get? r = some (some c) → c.IsOf (elemsAt cells r) }

/-- How many elements a List has at least of which something is remembered. A shorter one is gone through as quickly. -/
def longText : Nat := 32

/-- The answer for the List at `r` with the elements `row`, and what is known afterwards. -/
def charactersIn (x : Trie (Option Characters)) (r : Ref) (row : Row (Val sorts)) (unit : Nat) : Option (Nat × Nat) × Trie (Option Characters) :=
  match Nat.blt row.size longText with
  | true => (charactersOf unit row.toList, x)
  | false => match x.get? r with
    | some (some c) => match Nat.ble c.units unit with
      | true => match goTo row (row.size - c.index) (unit - c.units) c.units c.index with
        | (units, index) => (some (c.largest, index), x.insert (some { c with units, index }) r)
      | false => (some (c.largest, (goTo row row.size unit 0 0).2), x)
    | _ => match largestIn row row.size 0 0 with
      | some largest => match goTo row row.size unit 0 0 with
        | (units, index) => (some (largest, index), x.insert (some { largest, units, index }) r)
      | none => (none, x)

theorem goTo_le (row : Row (Val sorts)) : ∀ (n unit units index : Nat), index + n = row.size → (goTo row n unit units index).2 ≤ row.size
  | 0, _, _, index, h => by unfold goTo; show index ≤ _; omega
  | n + 1, unit, units, index, h => by
    unfold goTo
    split
    · split
      · show index ≤ _; omega
      · exact goTo_le row n _ _ _ (by omega)
      · show index ≤ _; omega
      · exact goTo_le row n _ _ _ (by omega)
    · show index ≤ _; omega

namespace Texts

/-- Nothing. -/
def nothing {cells : Memory Cell n} : Texts cells := ⟨.leaf, fun _ _ h => by cases h⟩

/-- What is known after a cell is another one: all but what was known of its own elements. -/
def after {cells : Memory Cell n} (x : Texts cells) (f : Cell → Cell) (r : Ref) : Texts (cells.modify f r) :=
  match h : x.1.get? r with
  | some (some _) => ⟨x.1.insert none r, fun s c hs => by
      rw [Trie.get?_insert] at hs
      by_cases e : s = r
      · rw [ite_eq_left e] at hs; cases hs
      · rw [ite_eq_right e] at hs; rw [elemsAt_other e]; exact x.2 s c hs⟩
  | some none => ⟨x.1, fun s c hs => by
      by_cases e : s = r
      · subst e; rw [h] at hs; cases hs
      · rw [elemsAt_other e]; exact x.2 s c hs⟩
  | none => ⟨x.1, fun s c hs => by
      by_cases e : s = r
      · subst e; rw [h] at hs; cases hs
      · rw [elemsAt_other e]; exact x.2 s c hs⟩

/-- A new cell without elements changes nothing. -/
def new {cells : Memory Cell n} (x : Texts cells) {c : Cell} (h : c.elems = {}) : Texts (cells.push c) :=
  ⟨x.1, fun s c' hs => by rw [elemsAt_new h]; exact x.2 s c' hs⟩

variable {cells : Memory Cell n}

/-- spec 011 FR18: whatever is known, the answer is what one finds in going through the List. -/
theorem fst (x : Texts cells) (r : Ref) (unit : Nat) : (charactersIn x.1 r (elemsAt cells r) unit).1 = charactersOf unit (elemsAt cells r).toList := by
  unfold charactersIn
  split
  · rfl
  · split
    · next c hc =>
      obtain ⟨cs, hcs, hl, hp, hi⟩ := x.2 r c hc
      have answer : charactersOf unit (elemsAt cells r).toList = some (largest cs, characterAt unit 0 cs) := by unfold charactersOf; rw [hcs]
      rw [answer]
      split
      · next hb =>
        rw [Nat.ble_eq] at hb
        have := (goTo_eq hcs ((elemsAt cells r).size - c.index) (unit - c.units) c.units c.index (by omega) hp).1
        rw [← hp, Nat.add_sub_cancel' hb] at this
        exact congrArg some (Prod.ext hl this)
      · have := (goTo_eq hcs (elemsAt cells r).size unit 0 0 (by omega) (.start cs)).1
        exact congrArg some (Prod.ext hl this)
    · have hs := largestIn_eq (row := elemsAt cells r) (elemsAt cells r).size 0 0 (by omega)
      rw [List.drop_zero] at hs
      unfold charactersOf
      cases hcs : natsOf (elemsAt cells r).toList with
      | none => rw [hs, hcs]; rfl
      | some cs =>
        rw [hs, hcs]
        exact congrArg some (Prod.ext rfl (goTo_eq hcs (elemsAt cells r).size unit 0 0 (by omega) (.start cs)).1)

/-- What is known afterwards is right, too. -/
theorem snd (x : Texts cells) (r : Ref) (unit : Nat) :
    ∀ s c, (charactersIn x.1 r (elemsAt cells r) unit).2.get? s = some (some c) → c.IsOf (elemsAt cells s) := by
  have put (c' : Characters) (h : c'.IsOf (elemsAt cells r)) : ∀ s c, (x.1.insert (some c') r).get? s = some (some c) → c.IsOf (elemsAt cells s) := by
    intro s c hs
    rw [Trie.get?_insert] at hs
    by_cases e : s = r
    · subst e; rw [ite_eq_left rfl] at hs; cases hs; exact h
    · rw [ite_eq_right e] at hs; exact x.2 s c hs
  unfold charactersIn
  split
  · exact x.2
  · split
    · next c hc =>
      obtain ⟨cs, hcs, hl, hp, hi⟩ := x.2 r c hc
      split
      · next hb =>
        have hp := (goTo_eq hcs ((elemsAt cells r).size - c.index) (unit - c.units) c.units c.index (by omega) hp).2
        exact put _ ⟨cs, hcs, hl, hp, goTo_le _ _ _ _ _ (by omega)⟩
      · exact x.2
    · have hs := largestIn_eq (row := elemsAt cells r) (elemsAt cells r).size 0 0 (by omega)
      rw [List.drop_zero] at hs
      cases hcs : natsOf (elemsAt cells r).toList with
      | none => rw [hs, hcs]; exact x.2
      | some cs =>
        rw [hs, hcs]
        exact put _ ⟨cs, hcs, rfl, (goTo_eq hcs (elemsAt cells r).size unit 0 0 (by omega) (.start cs)).2, goTo_le _ _ _ _ _ (by omega)⟩

end Texts

end EcmaEngine
