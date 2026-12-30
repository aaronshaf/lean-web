import Ecma.Keys
import Ecma.Laws
import EcmaEngine.Binary64.Laws
import EcmaEngine.Cell
import EcmaEngine.Cells
import EcmaEngine.Index

/-!
# What is known of Lists

A List with many elements that is asked for one by its key goes through all of them (spec 011 FR18). So the second time that it is asked, an `Index`
of it is made, and that stays beside the store for the next question. What is written to the store afterwards can change where a key is: another
element, or the field of a Record that is an element. Here is which indexes are right still then, which can be made right again, and which have to go.

What is known is no part of what a store is. `Indexes cells` says of each index that it fits `cells`, and a store has them in a `Squash`, so two that
have the same cells are equal, whatever has been asked of them (spec 011 FR13, DEC-8).
-/

namespace EcmaEngine

open Ecma

/-! ## Hashes -/

/-- A hash of a Number. -/
def numHash : Binary64 → Nat
  | .nan => 5
  | .inf false => 6
  | .inf true => 7
  | .finite false m e _ => Nat.add m e
  | .finite true m e _ => Nat.add (Nat.add m e) 1

/-- A hash of a BigInt. -/
def bigHash : Int → Nat
  | .ofNat n => Nat.mod n 1000000007
  | .negSucc n => Nat.add (Nat.mod n 1000000007) 1

/-- A hash of a value that can be looked for by its key (`Val.isKey`), and none for the others. -/
def hashOf : Val sorts → Option Nat
  | .undefined => some 1
  | .null => some 2
  | .bool true => some 3
  | .bool false => some 4
  | .str s => some (strHash s)
  | .num x => some (numHash x)
  | .big n => some (bigHash n)
  | .sym r | .obj r | .record r => some r
  | _ => none

/-- Whether two values are the same one of those that can be looked for. -/
def same : Val sorts → Val sorts → Bool := sameKey strSame Binary64.same fun (a b : Int) => decide (a = b)

theorem eq_of_same : ∀ {a b : Val sorts}, same a b = true → a = b := by
  intro a b h
  cases a <;> cases b <;> simp only [same, sameKey, Bool.false_eq_true] at h
  case undefined.undefined => rfl
  case null.null => rfl
  case bool.bool a b => rw [eq_of_beq h]
  case str.str s t => rw [(strSame_iff s t).1 h]
  case sym.sym r r' => rw [Nat.eq_of_beq_eq_true h]
  case num.num x y => rw [(Binary64.same_iff_eq x y).1 h]
  case big.big m n => rw [of_decide_eq_true h]
  case obj.obj r r' => rw [Nat.eq_of_beq_eq_true h]
  case record.record r r' => rw [Nat.eq_of_beq_eq_true h]

/-! ## The keys of a List's elements -/

variable {n m : Nat}

/-- The elements at an address. -/
def elemsAt (cells : Memory Cell n) (r : Ref) : Row (Val sorts) :=
  match cells.get? r with
  | some c => c.elems
  | none => {}

/-- The value of a field at an address. -/
def fieldAt (cells : Memory Cell n) (r : Ref) (f : Name) : Val sorts :=
  match cells.get? r with
  | some c => (find? f c.fields).getD .absent
  | none => .absent

/-- The key of the element at a position of a List: a field of it, or the element itself. -/
def keyOf (cells : Memory Cell n) (f : Option Name) (row : Row (Val sorts)) (i : Nat) : Option (Val sorts) :=
  match row.get? i with
  | some v => keyIn (fieldAt cells) f v
  | none => none

/-- The same for the List at an address. -/
abbrev keyAt (cells : Memory Cell n) (r : Ref) (f : Option Name) : Nat → Option (Val sorts) := keyOf cells f (elemsAt cells r)

theorem keyOf_none (cells : Memory Cell n) (f : Option Name) (row : Row (Val sorts)) {i : Nat} (h : row.size ≤ i) : keyOf cells f row i = none := by
  unfold keyOf
  rw [Row.get?_eq, List.getElem?_eq_none (by rw [Row.length_toList]; exact h)]

/-! ### After a change of one cell -/

section
variable {f : Cell → Cell} {cells : Memory Cell n} {r s : Ref}

theorem elemsAt_same (h : ∀ c, (f c).elems = c.elems) : elemsAt (cells.modify f r) s = elemsAt cells s := by
  unfold elemsAt
  rw [Memory.get?_modify]
  by_cases e : s = r
  · rw [ite_eq_left e]
    cases cells.get? s with
    | none => rfl
    | some c => exact h c
  · rw [ite_eq_right e]

theorem elemsAt_other (h : s ≠ r) : elemsAt (cells.modify f r) s = elemsAt cells s := by
  unfold elemsAt; rw [Memory.get?_modify, ite_eq_right h]

theorem elemsAt_changed {c : Cell} (h : cells.get? r = some c) : elemsAt (cells.modify f r) r = (f c).elems := by
  unfold elemsAt; rw [Memory.get?_modify, ite_eq_left rfl, h]; rfl

theorem fieldAt_same (h : ∀ c, (f c).fields = c.fields) (g : Name) : fieldAt (cells.modify f r) s g = fieldAt cells s g := by
  unfold fieldAt
  rw [Memory.get?_modify]
  by_cases e : s = r
  · rw [ite_eq_left e]
    cases cells.get? s with
    | none => rfl
    | some c => show (find? g (f c).fields).getD .absent = _; rw [h c]
  · rw [ite_eq_right e]

theorem fieldAt_other (h : s ≠ r) (g : Name) : fieldAt (cells.modify f r) s g = fieldAt cells s g := by
  unfold fieldAt; rw [Memory.get?_modify, ite_eq_right h]

theorem fieldAt_changed {c : Cell} (h : cells.get? r = some c) (g : Name) :
    fieldAt (cells.modify f r) r g = (find? g (f c).fields).getD .absent := by
  unfold fieldAt; rw [Memory.get?_modify, ite_eq_left rfl, h]; rfl

/-- A new cell is where nothing was. -/
theorem fieldAt_new (c : Cell) (g : Name) (h : fieldAt cells s g ≠ .absent) : fieldAt (cells.push c) s g = fieldAt cells s g := by
  unfold fieldAt at h ⊢
  rw [Memory.get?_push]
  by_cases e : s = n
  · subst e; rw [Memory.get?_none _ (Nat.le_refl _)] at h; exact absurd rfl h
  · rw [ite_eq_right e]

theorem elemsAt_new {c : Cell} (h : c.elems = {}) : elemsAt (cells.push c) s = elemsAt cells s := by
  unfold elemsAt
  rw [Memory.get?_push]
  by_cases e : s = n
  · subst e; rw [ite_eq_left rfl, Memory.get?_none _ (Nat.le_refl _)]; exact h
  · rw [ite_eq_right e]

end

/-- What can have become of a field for an index by it to be right still: wherever there was a value there is one, the same or one without a hash. -/
def Kept (cells : Memory Cell n) (cells' : Memory Cell m) (f : Name) : Prop :=
  ∀ r, fieldAt cells r f ≠ .absent → fieldAt cells' r f ≠ .absent ∧ (fieldAt cells' r f = fieldAt cells r f ∨ hashOf (fieldAt cells' r f) = none)

theorem Kept.of_eq {cells : Memory Cell n} {cells' : Memory Cell m} {f : Name}
    (h : ∀ r, fieldAt cells r f ≠ .absent → fieldAt cells' r f = fieldAt cells r f) : Kept cells cells' f :=
  fun r hr => ⟨by rw [h r hr]; exact hr, .inl (h r hr)⟩

theorem keyIn_field {field : Ref → Name → Val sorts} {f : Name} {v k : Val sorts} : keyIn field (some f) v = some k ↔
    ∃ r, (v = .record r ∨ v = .sym r) ∧ field r f = k ∧ k ≠ .absent := by
  cases v
  case record r => exact there_iff.trans ⟨fun h => ⟨r, .inl rfl, h⟩, fun ⟨_, h, h'⟩ => by rcases h with h | h <;> cases h; exact h'⟩
  case sym r => exact there_iff.trans ⟨fun h => ⟨r, .inr rfl, h⟩, fun ⟨_, h, h'⟩ => by rcases h with h | h <;> cases h; exact h'⟩
  all_goals exact ⟨nofun, fun ⟨_, h, _⟩ => by rcases h with h | h <;> cases h⟩

/-- An element that has a key has one still, the same or one without a hash. -/
theorem keyIn_kept {cells : Memory Cell n} {cells' : Memory Cell m} {f : Option Name} (hf : ∀ g, f = some g → Kept cells cells' g) {v k : Val sorts}
    (h : keyIn (fieldAt cells) f v = some k) : ∃ k', keyIn (fieldAt cells') f v = some k' ∧ (k' = k ∨ hashOf k' = none) := by
  cases f with
  | none => exact ⟨k, h, .inl rfl⟩
  | some f =>
    obtain ⟨r, hv, hk, hn⟩ := keyIn_field.1 h
    subst hk
    obtain ⟨h₁, h₂⟩ := hf f rfl r hn
    exact ⟨_, keyIn_field.2 ⟨r, hv, rfl, h₁⟩, h₂⟩

/-! ## What is known of Lists -/

/-- What is known of a List that was asked for an element by its key. -/
inductive Known where
  /-- It was asked once. An index is made for the second question, so a List that is asked only once costs no more than it does without. -/
  | asked
  | index (x : Index)
  /-- It can have no index: an element has no key, or too many keys fall together. -/
  | unfit

/-- What is known of a List by one field of its elements, or by the elements themselves. -/
structure Keyed where
  /-- The field of the elements that is the key; `none` when they are keys themselves. -/
  field : Option Name
  known : Known

/-- What is known of all Lists. -/
structure Indexed where
  /-- The fields that some of them are asked by. -/
  fields : List Name := []
  /-- By the address of the List. -/
  lists : Trie (List Keyed) := .leaf

namespace Indexed

/-- What is known of one List. -/
def of (x : Indexed) (r : Ref) : List Keyed :=
  match x.lists.get? r with
  | some ks => ks
  | none => []

/-- The same with something else about one List. -/
def set (x : Indexed) (r : Ref) (ks : List Keyed) : Indexed := { x with lists := x.lists.insert ks r }

theorem of_set (x : Indexed) (r r' : Ref) (ks : List Keyed) : (x.set r ks).of r' = if r' = r then ks else x.of r' := by
  show (match (x.lists.insert ks r).get? r' with | some xs => xs | none => []) = _
  rw [Trie.get?_insert]
  by_cases h : r' = r
  · rw [ite_eq_left h, ite_eq_left h]
  · rw [ite_eq_right h, ite_eq_right h]; rfl

/-- What is known after the List at `r` has other elements: nothing of this one. -/
def without (x : Indexed) (r : Ref) : Indexed :=
  match x.of r with
  | [] => x
  | _ :: _ => x.set r []

/-- What is known by one field when the element at `i` of the List at `r` is new, or another one: `v`. The List has `count` elements then. An index with
as many positions as places goes, and is made again with more room when it is asked for. -/
@[specialize] def nextOne (cells : Memory Cell n) (r : Ref) (v : Val sorts) (i count : Nat) (k : Keyed) : Keyed :=
  match k.known with
  | .asked | .unfit => k
  | .index x => match Nat.ble count x.room with
    | false => { k with known := .asked }
    | true => match keyIn (fieldAt cells) k.field v with
      | none => { k with known := .unfit }
      | some key => match x.put hashOf (keyAt cells r k.field) key i count with
        | some x => { k with known := .index x }
        | none => { k with known := .unfit }

/-- What is known after one element more, `v`, at the end of the List at `r`. The cells are those after it. -/
def push (x : Indexed) (cells : Memory Cell n) (r : Ref) (v : Val sorts) : Indexed :=
  match x.of r with
  | [] => x
  | ks => match (elemsAt cells r).size with
    | 0 => x.set r []
    | i + 1 => x.set r (ks.map (nextOne cells r v i (i + 1)))

/-- What is known after the element at `i` of the List at `r` is `v`, if it has so many. The cells are those after it. -/
def replace (x : Indexed) (cells : Memory Cell n) (r : Ref) (i : Nat) (v : Val sorts) : Indexed :=
  match x.of r with
  | [] => x
  | ks => match Nat.blt i (elemsAt cells r).size with
    | true => x.set r (ks.map (nextOne cells r v i (elemsAt cells r).size))
    | false => x

/-- Whether a field can have a new value while the indexes by it stay right: when nothing is asked by it, or nobody can look for the value. -/
def allows (x : Indexed) (f : Name) (v : Val sorts) : Bool :=
  !x.fields.any (Nat.beq f) || (hashOf v).isNone && !v.isAbsent

/-- What is known after a field of a cell is set: everything, or nothing any more when an index could be wrong. No step of the standard comes to that:
it gives a key to a Record when it makes it, and only takes it away later. -/
def afterField (x : Indexed) (f : Name) (v : Val sorts) : Indexed :=
  match x.allows f v with
  | true => x
  | false => {}

/-- The same for several fields. -/
def afterFields (x : Indexed) : List (Name × Val sorts) → Indexed
  | [] => x
  | (f, v) :: fs => afterFields (x.afterField f v) fs

/-- What is known of a List that is asked by a field. -/
def look (x : Indexed) (r : Ref) (f : Option Name) : Option Known :=
  match (x.of r).find? fun k => decide (k.field = f) with
  | some k => some k.known
  | none => none

/-- A field among others, once. -/
def withField (f : Option Name) (fs : List Name) : List Name :=
  match f with
  | none => fs
  | some f => match fs.any (Nat.beq f) with
    | true => fs
    | false => f :: fs

/-- Something known of one List by one field, in the place of what was known by it. -/
def know (x : Indexed) (r : Ref) (f : Option Name) (k : Known) : Indexed :=
  { fields := withField f x.fields, lists := x.lists.insert (⟨f, k⟩ :: (x.of r).filter fun k => !decide (k.field = f)) r }

end Indexed

/-! ## It is right -/

/-- That an index, if there is one, has all positions of the List at an address, by their keys. -/
def IsOf (cells : Memory Cell n) (r : Ref) (k : Keyed) : Prop :=
  ∀ x, k.known = .index x → x.Complete hashOf (keyAt cells r k.field) (elemsAt cells r).size

/-- An index is right still when the elements are the same, and the field is what it was or has no hash. -/
theorem IsOf.kept {cells : Memory Cell n} {cells' : Memory Cell m} {r : Ref} {k : Keyed} (hk : IsOf cells r k)
    (he : elemsAt cells' r = elemsAt cells r) (hf : ∀ g, k.field = some g → Kept cells cells' g) : IsOf cells' r k := by
  intro x hx
  rw [he]
  refine (hk x hx).mono fun i _ v hv => ?_
  unfold keyAt keyOf at hv ⊢
  rw [he]
  cases hi : (elemsAt cells r).get? i with
  | none => rw [hi] at hv; cases hv
  | some e => rw [hi] at hv; exact keyIn_kept hf hv

/-- Whether what is known is right: each index has all positions of its List, and its field is among the fields. -/
def Fits (cells : Memory Cell n) (x : Indexed) : Prop := ∀ r, ∀ k ∈ x.of r, IsOf cells r k ∧ ∀ f, k.field = some f → f ∈ x.fields

/-- What is known of the Lists of a store with these cells. -/
def Indexes (cells : Memory Cell n) : Type := { x : Indexed // Fits cells x }

namespace Fits

variable {cells : Memory Cell n} {cells' : Memory Cell m} {x : Indexed} {r : Ref}

theorem nothing : Fits cells {} := fun _ _ h => by cases h

/-- What is known is right still when no List has other elements, and the fields that they are asked by are kept. -/
theorem keep (hx : Fits cells x) (he : ∀ r, elemsAt cells' r = elemsAt cells r) (hf : ∀ f ∈ x.fields, Kept cells cells' f) : Fits cells' x :=
  fun r k hk => ⟨(hx r k hk).1.kept (he r) fun g hg => hf g ((hx r k hk).2 g hg), (hx r k hk).2⟩

/-- The same when one List has other elements. -/
theorem update {ks : List Keyed} (hx : Fits cells x) (he : ∀ s, s ≠ r → elemsAt cells' s = elemsAt cells s)
    (hf : ∀ s f, fieldAt cells' s f = fieldAt cells s f) (hk : ∀ k' ∈ ks, IsOf cells' r k' ∧ ∃ k ∈ x.of r, k'.field = k.field) :
    Fits cells' (x.set r ks) := fun s k' hk' => by
  rw [Indexed.of_set] at hk'
  by_cases hs : s = r
  · subst hs
    rw [ite_eq_left rfl] at hk'
    obtain ⟨h₁, k, hk, h₂⟩ := hk k' hk'
    exact ⟨h₁, fun f h => (hx s k hk).2 f (h₂ ▸ h)⟩
  · rw [ite_eq_right hs] at hk'
    exact ⟨(hx s k' hk').1.kept (he s hs) fun g _ => .of_eq fun s _ => hf s g, (hx s k' hk').2⟩

/-- When nothing is known of a List, its elements can be any others. -/
theorem others (hx : Fits cells x) (hr : x.of r = []) (he : ∀ s, s ≠ r → elemsAt cells' s = elemsAt cells s)
    (hf : ∀ s f, fieldAt cells' s f = fieldAt cells s f) : Fits cells' x := fun s k hk => by
  by_cases hs : s = r
  · subst hs; rw [hr] at hk; cases hk
  · exact ⟨(hx s k hk).1.kept (he s hs) fun g _ => .of_eq fun s _ => hf s g, (hx s k hk).2⟩

/-- After a write that leaves the elements and the fields of every cell. -/
theorem change (hx : Fits cells x) {f : Cell → Cell} (he : ∀ c, (f c).elems = c.elems) (hf : ∀ c, (f c).fields = c.fields) :
    Fits (cells.modify f r) x :=
  hx.keep (fun _ => elemsAt_same he) fun g _ => .of_eq fun _ _ => fieldAt_same hf g

/-- After a new cell without elements. -/
theorem new (hx : Fits cells x) {c : Cell} (h : c.elems = {}) : Fits (cells.push c) x :=
  hx.keep (fun _ => elemsAt_new h) fun g _ => .of_eq fun _ hr => fieldAt_new c g hr

/-- After a field of a cell is set. -/
theorem field (hx : Fits cells x) (f : Name) (v : Val sorts) :
    Fits (cells.modify (fun c => { c with fields := setIn f v c.fields }) r) (x.afterField f v) := by
  unfold Indexed.afterField
  split
  case h_2 => exact nothing
  next ha =>
    refine hx.keep (fun _ => elemsAt_same fun _ => rfl) fun g hg s hs => ?_
    by_cases e : s = r
    case neg => rw [fieldAt_other e]; exact ⟨hs, .inl rfl⟩
    subst e
    cases hc : cells.get? s with
    | none => unfold fieldAt at hs; rw [hc] at hs; exact absurd rfl hs
    | some c =>
      have was : fieldAt cells s g = (find? g c.fields).getD .absent := by unfold fieldAt; rw [hc]
      rw [fieldAt_changed hc]
      show (find? g (setIn f v c.fields)).getD .absent ≠ .absent ∧ ((find? g (setIn f v c.fields)).getD .absent = _ ∨
        hashOf ((find? g (setIn f v c.fields)).getD .absent) = none)
      rw [find?_setIn]
      by_cases hf : g = f
      · subst hf
        unfold Indexed.allows at ha
        rw [show x.fields.any (Nat.beq g) = true from List.any_eq_true.2 ⟨g, hg, Nat.beq_refl g⟩] at ha
        simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.not_eq_true', Option.isNone_iff_eq_none] at ha
        rw [ite_eq_left rfl]
        exact ⟨by rintro rfl; exact absurd ha.2 nofun, .inr ha.1⟩
      · rw [ite_eq_right hf, ← was]; exact ⟨hs, .inl rfl⟩

/-- After several are. -/
theorem fields {all : List (Name × Val sorts) → List (Name × Val sorts) → List (Name × Val sorts)} (h₀ : ∀ cs, all cs [] = cs)
    (h₁ : ∀ cs f v fs, all cs ((f, v) :: fs) = all (setIn f v cs) fs) : ∀ (fs : List (Name × Val sorts)) {cells : Memory Cell n} {x : Indexed},
    Fits cells x → Fits (cells.modify (fun c => { c with fields := all c.fields fs }) r) (x.afterFields fs)
  | [], cells, x, hx => hx.change (fun _ => rfl) fun c => h₀ c.fields
  | (f, v) :: fs, cells, x, hx => by
    have := fields h₀ h₁ fs (hx.field (r := r) f v)
    rw [show cells.modify (fun c => { c with fields := all c.fields ((f, v) :: fs) }) r =
      (cells.modify (fun c => { c with fields := setIn f v c.fields }) r).modify (fun c => { c with fields := all c.fields fs }) r from
      Memory.ext fun k _ => by
        rw [Memory.get?_modify, Memory.get?_modify, Memory.get?_modify]
        by_cases e : k = r
        · rw [ite_eq_left e, ite_eq_left e, ite_eq_left e, Option.map_map]
          exact congrArg (Option.map · _) (funext fun c => by show Cell.mk .. = Cell.mk ..; rw [h₁])
        · rw [ite_eq_right e, ite_eq_right e, ite_eq_right e]]
    exact this

section
variable {row : Cell → Row (Val sorts)}

theorem fields_withElems (s : Ref) (g : Name) : fieldAt (cells.modify (fun c => c.withElems (row c)) r) s g = fieldAt cells s g :=
  fieldAt_same (f := fun c => c.withElems (row c)) (fun _ => rfl) g

theorem others_withElems (s : Ref) (h : s ≠ r) : elemsAt (cells.modify (fun c => c.withElems (row c)) r) s = elemsAt cells s := elemsAt_other h

/-- After a List gets other elements. -/
theorem without (hx : Fits cells x) : Fits (cells.modify (fun c => c.withElems (row c)) r) (x.without r) := by
  unfold Indexed.without
  split
  · next hr => exact hx.others hr others_withElems fields_withElems
  · exact hx.update others_withElems fields_withElems nofun

end

theorem nextOne {cells' : Memory Cell m} {v : Val sorts} {i : Nat} {k : Keyed} (hk : IsOf cells r k) (hi : (elemsAt cells' r).get? i = some v)
    (hs : ∀ j, j < (elemsAt cells' r).size → j ≠ i → j < (elemsAt cells r).size)
    (he : ∀ j, j < (elemsAt cells' r).size → j ≠ i → keyAt cells' r k.field j = keyAt cells r k.field j) :
    IsOf cells' r (Indexed.nextOne cells' r v i (elemsAt cells' r).size k) ∧
      (Indexed.nextOne cells' r v i (elemsAt cells' r).size k).field = k.field := by
  unfold Indexed.nextOne
  split
  · next h => exact ⟨fun x hx => (by rw [h] at hx; cases hx), rfl⟩
  · next h => exact ⟨fun x hx => (by rw [h] at hx; cases hx), rfl⟩
  · next x hx =>
    split
    · exact ⟨fun _ hz => (by cases hz), rfl⟩
    · split
      · exact ⟨fun _ hz => (by cases hz), rfl⟩
      · next key hkey =>
        split
        · next y hy =>
          refine ⟨fun z hz => ?_, rfl⟩
          cases hz
          refine Index.complete_put (fun j hj hne => ?_) (fun _ _ _ => rfl) ?_ hy
          · obtain ⟨k', h₁, h₂⟩ := (hk x hx).has j (hs j hj hne)
            exact ⟨k', (he j hj hne).trans h₁, h₂⟩
          · show keyOf cells' k.field (elemsAt cells' r) i = some key
            unfold keyOf; rw [hi]; exact hkey
        · exact ⟨fun _ hz => (by cases hz), rfl⟩

/-- After one element more at the end of a List. -/
theorem push (hx : Fits cells x) (v : Val sorts) :
    Fits (cells.modify (fun c => c.withElems (c.elems.push v)) r) (x.push (cells.modify (fun c => c.withElems (c.elems.push v)) r) r v) := by
  unfold Indexed.push
  split
  · next hr => exact hx.others hr others_withElems fields_withElems
  · split
    · exact hx.update others_withElems fields_withElems nofun
    · next i hsize =>
      refine hx.update others_withElems fields_withElems fun k' hk' => ?_
      obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hk'
      cases hc : cells.get? r with
      | none =>
        have : elemsAt (cells.modify (fun c => c.withElems (c.elems.push v)) r) r = {} := by
          unfold elemsAt; rw [Memory.get?_modify, ite_eq_left rfl, hc]; rfl
        rw [this] at hsize; cases hsize
      | some c =>
        have now : elemsAt (cells.modify (fun c => c.withElems (c.elems.push v)) r) r = c.elems.push v := elemsAt_changed hc
        have was : elemsAt cells r = c.elems := by unfold elemsAt; rw [hc]
        have size : (c.elems.push v).size = c.elems.size + 1 := by
          rw [← Row.length_toList, Row.toList_push, List.length_append, Row.length_toList]; rfl
        obtain rfl : i = c.elems.size := by rw [now, size] at hsize; omega
        have := nextOne (cells' := cells.modify (fun c => c.withElems (c.elems.push v)) r) (v := v) (i := c.elems.size) (hx r k hk).1 (by
            rw [now, Row.get?_eq, Row.toList_push, List.getElem?_append_right (by rw [Row.length_toList]; exact Nat.le_refl _), Row.length_toList,
              Nat.sub_self]; rfl)
          (fun j hj hne => by rw [now, size] at hj; rw [was]; omega)
          (fun j hj hne => by
            rw [now, size] at hj
            unfold keyAt keyOf
            rw [now, was, Row.get?_eq, Row.get?_eq, Row.toList_push, List.getElem?_append_left (by rw [Row.length_toList]; omega),
              show fieldAt (cells.modify (fun c => c.withElems (c.elems.push v)) r) = fieldAt cells from
                funext fun s => funext fun g => fields_withElems s g])
        rw [hsize] at this
        exact ⟨this.1, k, hk, this.2⟩

/-- After an element of a List is another one. -/
theorem replace (hx : Fits cells x) (i : Nat) (v : Val sorts) :
    Fits (cells.modify (fun c => c.withElems (c.elems.set i v)) r) (x.replace (cells.modify (fun c => c.withElems (c.elems.set i v)) r) r i v) := by
  have fields : fieldAt (cells.modify (fun c => c.withElems (c.elems.set i v)) r) = fieldAt cells :=
    funext fun s => funext fun g => fields_withElems s g
  have now : elemsAt (cells.modify (fun c => c.withElems (c.elems.set i v)) r) r = (elemsAt cells r).set i v := by
    unfold elemsAt
    rw [Memory.get?_modify, ite_eq_left rfl]
    cases cells.get? r with
    | none => exact (show ({} : Row (Val sorts)).set i v = {} from rfl).symm
    | some c => rfl
  have size : ((elemsAt cells r).set i v).size = (elemsAt cells r).size := by
    rw [← Row.length_toList, Row.toList_set, List.length_set, Row.length_toList]
  have at_ (j : Nat) : ((elemsAt cells r).set i v).get? j =
      if i = j then if i < (elemsAt cells r).size then some v else none else (elemsAt cells r).get? j := Row.get?_set ..
  unfold Indexed.replace
  split
  · next hr => exact hx.others hr others_withElems fields_withElems
  · split
    · next hb =>
      have hb : i < (elemsAt cells r).size := by rw [now, size, Nat.blt_eq] at hb; exact hb
      refine hx.update others_withElems fields_withElems fun k' hk' => ?_
      obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hk'
      have := nextOne (cells' := cells.modify (fun c => c.withElems (c.elems.set i v)) r) (v := v) (i := i) (hx r k hk).1
        (by rw [now, at_, ite_eq_left rfl, ite_eq_left hb])
        (fun j hj _ => by rw [now, size] at hj; exact hj)
        (fun j _ hne => by unfold keyAt keyOf; rw [now, at_, ite_eq_right (fun e => hne e.symm), fields])
      exact ⟨this.1, k, hk, this.2⟩
    · next hb =>
      have hb : ¬i < (elemsAt cells r).size := by rw [now, size, ← Bool.not_eq_true, Nat.blt_eq] at hb; exact hb
      intro s k hk
      refine ⟨fun x' hx' => ?_, (hx s k hk).2⟩
      by_cases hs : s = r
      · subst hs
        rw [now, size]
        refine ((hx s k hk).1 x' hx').mono fun j hj k'' hk'' => ⟨k'', ?_, .inl rfl⟩
        unfold keyAt keyOf at hk'' ⊢
        rw [now, at_, ite_eq_right (by omega), fields]
        exact hk''
      · exact (hx s k hk).1.kept (others_withElems s hs) (fun g _ => .of_eq fun s _ => fields_withElems s g) x' hx'

theorem mem_withField {f : Option Name} {fs : List Name} {g : Name} (h : f = some g ∨ g ∈ fs) : g ∈ Indexed.withField f fs := by
  unfold Indexed.withField
  cases f with
  | none => exact h.resolve_left nofun
  | some f =>
    simp only
    split
    · next ha =>
      rcases h with h | h
      · cases h
        obtain ⟨g, hg, e⟩ := List.any_eq_true.1 ha
        rw [Nat.eq_of_beq_eq_true e]; exact hg
      · exact h
    · rcases h with h | h
      · cases h; exact .head _
      · exact .tail _ h

theorem know (hx : Fits cells x) {f : Option Name} {k : Known} (hi : IsOf cells r ⟨f, k⟩) : Fits cells (x.know r f k) := fun s k' hk' => by
  have hk' : k' ∈ (x.set r (⟨f, k⟩ :: (x.of r).filter fun k => !decide (k.field = f))).of s := hk'
  rw [Indexed.of_set] at hk'
  by_cases hs : s = r
  · subst hs
    rw [ite_eq_left rfl] at hk'
    cases hk' with
    | head => exact ⟨hi, fun g hg => mem_withField (.inl hg)⟩
    | tail _ hk => have hk := (List.mem_filter.1 hk).1; exact ⟨(hx s k' hk).1, fun g hg => mem_withField (.inr ((hx s k' hk).2 g hg))⟩
  · rw [ite_eq_right hs] at hk'
    exact ⟨(hx s k' hk').1, fun g hg => mem_withField (.inr ((hx s k' hk').2 g hg))⟩

theorem look (hx : Fits cells x) {f : Option Name} {i : Index} (h : x.look r f = some (.index i)) :
    i.Complete hashOf (keyAt cells r f) (elemsAt cells r).size := by
  unfold Indexed.look at h
  split at h
  · next k hk =>
    have hf : k.field = f := by simpa using List.find?_some hk
    subst hf
    injection h with h
    exact (hx r k (List.mem_of_find?_eq_some hk)).1 i h
  · cases h

end Fits

/-! ## Finding -/

/-- The first position from `i` on whose key is `k`, among `n` elements at most, one after the other. -/
@[specialize] def scan (key : Nat → Option (Val sorts)) (is : Val sorts → Bool) : (n i : Nat) → Option (Option Nat)
  | 0, _ => some none
  | n + 1, i => match key i with
    | none => none
    | some k => match is k with
      | true => some (some i)
      | false => scan key is n (i + 1)

theorem scan_eq {cells : Memory Cell n} {f : Option Name} {row : Row (Val sorts)} {is : Val sorts → Bool} : ∀ (m i : Nat), i + m = row.size →
    scan (keyOf cells f row) is m i = firstAt (keyIn (fieldAt cells) f) is i (row.toList.drop i)
  | 0, i, h => by
    rw [List.drop_eq_nil_of_le (by rw [Row.length_toList]; omega)]; rfl
  | m + 1, i, h => by
    have hl : i < row.toList.length := by rw [Row.length_toList]; omega
    have here : keyOf cells f row i = keyIn (fieldAt cells) f row.toList[i] := by
      unfold keyOf; rw [Row.get?_eq, List.getElem?_eq_getElem hl]
    rw [List.drop_eq_getElem_cons hl]
    unfold scan firstAt
    rw [here]
    cases keyIn (fieldAt cells) f row.toList[i] with
    | none => rfl
    | some k =>
      simp only
      cases is k with
      | true => rfl
      | false => exact scan_eq (row := row) m (i + 1) (by omega)

/-- What an index finds is what is found one after the other. -/
theorem find_eq {cells : Memory Cell n} {f : Option Name} {row : Row (Val sorts)} {x : Index} (hx : x.Complete hashOf (keyOf cells f row) row.size)
    {k : Val sorts} {h : Nat} (hh : hashOf k = some h) (start : Nat) :
    some (x.find same (keyOf cells f row) k h start) = firstAt (keyIn (fieldAt cells) f) (same · k) start (row.toList.drop start) := by
  have all : ∀ v ∈ row.toList.drop start, (keyIn (fieldAt cells) f v).isSome = true := fun v hv => by
    obtain ⟨i, hi, he⟩ := List.getElem_of_mem (List.mem_of_mem_drop hv)
    obtain ⟨k', hk', _⟩ := hx.has i (by rwa [← Row.length_toList])
    unfold keyOf at hk'
    rw [Row.get?_eq, List.getElem?_eq_getElem hi, he] at hk'
    simp only at hk'
    rw [hk']; rfl
  obtain ⟨r, hr⟩ := Option.isSome_iff_exists.1 (firstAt_isSome (is := (same · k)) (i := start) all)
  rw [hr]
  refine congrArg some (IsFirst.unique ?_ (firstAt_isFirst hr))
  have he : Index.hasKey same (keyOf cells f row) k = hasAt (keyIn (fieldAt cells) f) (same · k) row.toList := by
    funext i
    unfold Index.hasKey keyOf hasAt
    rw [Row.get?_eq]
    cases row.toList[i]? with
    | none => rfl
    | some v =>
      simp only
      cases keyIn (fieldAt cells) f v <;> rfl
  rw [← he]
  exact Index.find_first hx (fun i hi => keyOf_none cells f row hi) (fun a ha => eq_of_same ha) hh start

namespace Indexed

/-- The first position from `start` on in the List at `r`, whose elements are `row`, that has the key `k` with the hash `h`; and what is known
afterwards. -/
def locate (x : Indexed) (cells : Memory Cell n) (r : Ref) (f : Option Name) (row : Row (Val sorts)) (k : Val sorts) (h start : Nat) :
    Option (Option Nat) × Indexed :=
  match x.look r f with
  | some (.index i) => (some (i.find same (keyOf cells f row) k h start), x)
  | some .unfit => (scan (keyOf cells f row) (same · k) (row.size - start) start, x)
  | some .asked => match Index.build hashOf (keyOf cells f row) row.size with
    | some i => (some (i.find same (keyOf cells f row) k h start), x.know r f (.index i))
    | none => (scan (keyOf cells f row) (same · k) (row.size - start) start, x.know r f .unfit)
  | none => (scan (keyOf cells f row) (same · k) (row.size - start) start, x.know r f .asked)

end Indexed

theorem scan_from {cells : Memory Cell n} {f : Option Name} {row : Row (Val sorts)} {is : Val sorts → Bool} (start : Nat) :
    scan (keyOf cells f row) is (row.size - start) start = firstAt (keyIn (fieldAt cells) f) is start (row.toList.drop start) := by
  rcases Nat.le_total start row.size with h | h
  · exact scan_eq (row := row) _ _ (by omega)
  · rw [Nat.sub_eq_zero_of_le h, List.drop_eq_nil_of_le (by rw [Row.length_toList]; exact h)]; rfl

/-- spec 011 FR18: whatever is known of a List, the answer is the same: what is found when one goes through it. -/
theorem Fits.locate_fst {cells : Memory Cell n} {x : Indexed} (hx : Fits cells x) (r : Ref) (f : Option Name) (k : Val sorts) {h : Nat}
    (hh : hashOf k = some h) (start : Nat) : (x.locate cells r f (elemsAt cells r) k h start).1 =
      firstAt (keyIn (fieldAt cells) f) (same · k) start ((elemsAt cells r).toList.drop start) := by
  unfold Indexed.locate
  split
  · next hl => exact find_eq (hx.look hl) hh start
  · exact scan_from start
  · split
    · next hb => exact find_eq (Index.complete_build hb) hh start
    · exact scan_from start
  · exact scan_from start

theorem Fits.locate_snd {cells : Memory Cell n} {x : Indexed} (hx : Fits cells x) (r : Ref) (f : Option Name) (k : Val sorts) (h start : Nat) :
    Fits cells (x.locate cells r f (elemsAt cells r) k h start).2 := by
  unfold Indexed.locate
  split
  · exact hx
  · exact hx
  · split
    · next hb => exact hx.know fun y hy => by cases hy; exact Index.complete_build hb
    · exact hx.know nofun
  · exact hx.know nofun

end EcmaEngine
