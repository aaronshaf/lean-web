import Ecma.Machine.Act
import Ecma.Terms
import Web.Ops

/-!
# What the terms of the Infra Standard mean here

The web standards use the words of the Infra Standard: a list, an item, a byte, a string, to append, to insert. Its steps are transcribed
(`spec-data/infra/`), and so is what it says in sentences where that has steps of its own. Its basic terms are what the machine does itself, and
each theorem here says of one of them that this is what its sentence says. The mark of that sentence names the theorem (spec 010 FR12), and
`notation gen --check` looks for it.

A list is a List of ECMA-262: "Whenever JavaScript expects a List, a list as defined here can be used; they are the same type." (§5.1)
-/

namespace Web.Terms

open Ecma Ecma.Notation Ecma.Machine

variable {M : Model} (E : Env M) (σ : M.Store) (v : Value M)

/-- What an action did to the items of a list: the store is `σ` but for them, and the contexts are the same. -/
def Makes (cx : List Ref) (r : Ref) (vs : List (Value M)) : Acted M → Prop
  | .ok σ' cx' => M.elems σ' r = vs ∧ cx' = cx
  | .fail .. => False

/-! ## Booleans, numbers, bytes and code points (§4) -/

/-- §4.2: "A boolean is either true or false." -/
theorem boolean : isA E σ .boolean v = true ↔ v = .bool true ∨ v = .bool false := Ecma.Terms.boolean E σ v

/-- §4.6: "A code point is a Unicode code point and is represented as "U+" followed by four-to-six ASCII upper hex digits, in the range U+0000 to
U+10FFFF, inclusive. A code point's value is its underlying number." A code point is that number. -/
theorem codePoint : isA E σ (.kind .codePoint) v = true ↔ ∃ n : Nat, v = .math (.int n) ∧ n ≤ 0x10FFFF := by
  show Machine.between 0 0x10FFFF v = true ↔ _
  rw [Ecma.Terms.between]
  exact ⟨fun ⟨n, h, _, h'⟩ => ⟨n, h, h'⟩, fun ⟨n, h, h'⟩ => ⟨n, h, Nat.zero_le _, h'⟩⟩

/-! ## Byte sequences (§4.5) -/

/-- §4.5: "A byte sequence is a sequence of bytes, represented as a space-separated sequence of bytes." It is a source text whose code units are the
bytes: `BytesOf` gives them in their order, and nothing else is one. -/
theorem byteSequence (bs : List Nat) : bytesOf v = some bs ↔ ∃ s, v = .text s ∧ M.strUnits s = bs ∧ ∀ b ∈ bs, b < 256 := by
  cases v with
  | text s =>
    show (match (M.strUnits s).all fun b => Nat.blt b 256 with
      | true => some (M.strUnits s)
      | false => none) = some bs ↔ _
    cases h : (M.strUnits s).all fun b => Nat.blt b 256 with
    | true =>
      refine ⟨fun e => ⟨s, rfl, Option.some.inj e, fun b hb => ?_⟩, fun ⟨s', e, e', _⟩ => ?_⟩
      · rw [← Option.some.inj e] at hb; exact Nat.blt_eq.mp (List.all_eq_true.mp h b hb)
      · cases e; rw [← e']
    | false =>
      refine ⟨fun e => (nomatch e), fun ⟨s', e, e', h'⟩ => ?_⟩
      cases e; rw [← e'] at h'
      rw [List.all_eq_true.mpr fun b hb => Nat.blt_eq.mpr (h' b hb)] at h; exact nomatch h
  | _ => exact ⟨fun e => (nomatch e), fun ⟨_, e, _⟩ => (nomatch e)⟩

/-! ## Strings (§4.7) -/

/-- §4.7: "A string is a sequence of 16-bit unsigned integers, also known as code units. A string is also known as a JavaScript string." -/
theorem string : (isA E σ .string v = true ↔ ∃ s, v = .str s) ∧ ∀ s : M.Str, ∀ u ∈ M.strUnits s, u < 2 ^ 16 :=
  ⟨Ecma.Terms.string E σ v, Ecma.Terms.strings_are_sequences.1⟩

/-- §4.7: "A string _a_ is or is identical to a string _b_ if it consists of the same sequence of code units." -/
theorem isIdentical (a b : M.Str) : isSame (.str a : Value M) (.str b) = true ↔ M.strUnits a = M.strUnits b := M.laws.strIs_iff a b

/-! ## Lists (§5.1) -/

/-- §5.1: "A list is a specification type consisting of a finite ordered sequence of items." An item is found by its index, and there are as many as
the size says. -/
theorem list (r : Ref) : M.length σ r = (M.elems σ r).length ∧ ∀ i : Nat, M.elem σ r i = (M.elems σ r)[i]? :=
  ⟨M.laws.length_eq σ r, M.laws.elem_eq σ r⟩

/-- What the items of a list are after they are set. -/
theorem elems_setElems {r : Ref} (vs : List (Value M)) (h : M.kind σ r ≠ none) : M.elems (M.setElems σ r vs) r = vs := by
  have h := congrArg Contents.elems (M.laws.setElems_eq σ r vs h r)
  rw [ite_eq_left rfl] at h; exact h

/-- §5.1: "To append to a list that is not an ordered set is to add the given item to the end of the list." -/
theorem append (cx : List Ref) (r : Ref) (h : M.kind σ r ≠ none) : Makes cx r (M.elems σ r ++ [v]) (Machine.Act.run .append E [v, .list r] σ cx) := by
  refine ⟨?_, rfl⟩
  have h := congrArg Contents.elems (M.laws.push_eq σ r v h r)
  rw [ite_eq_left rfl] at h; exact h

/-- §5.1: "To extend a list that is not an ordered set _A_ with a list _B_, for each _item_ of _B_, append _item_ to _A_." -/
theorem extend (cx : List Ref) (A B : Ref) (h : M.kind σ A ≠ none) : Makes cx A (M.elems σ A ++ M.elems σ B) (Machine.Act.run .appendAll E [.list B, .list A] σ cx) :=
  ⟨elems_setElems σ _ h, rfl⟩

/-- §5.1: "To prepend to a list that is not an ordered set is to add the given item to the beginning of the list." -/
theorem prepend (cx : List Ref) (r : Ref) (h : M.kind σ r ≠ none) : Makes cx r (v :: M.elems σ r) (Machine.Act.run .prepend E [v, .list r] σ cx) :=
  ⟨elems_setElems σ _ h, rfl⟩

/-- The items with one more before the index `i`: those in front of it, and then the others. -/
theorem inserted_eq : ∀ (i : Nat) (vs : List (Value M)), i ≤ vs.length → Machine.Act.inserted v i vs = some (vs.take i ++ v :: vs.drop i)
  | 0, vs, _ => rfl
  | i + 1, [], h => absurd h (Nat.not_succ_le_zero i)
  | i + 1, w :: ws, h => by
    show (match Machine.Act.inserted v i ws with | some ws => some (w :: ws) | none => none) = _
    rw [inserted_eq i ws (Nat.le_of_succ_le_succ h)]; rfl

/-- §5.1: "To insert an item into a list before an index is to add the given item to the list between the given index − 1 and the given index. If the
given index is 0, then prepend the given item to the list." -/
theorem insert (cx : List Ref) (r : Ref) (i : Nat) (h : M.kind σ r ≠ none) (hi : i ≤ (M.elems σ r).length) :
    Makes cx r ((M.elems σ r).take i ++ v :: (M.elems σ r).drop i) (Machine.Act.run .insertAt E [v, .list r, .math (.int i)] σ cx) := by
  show Makes cx r _ (match Machine.Act.inserted v i (M.elems σ r) with
    | some vs => .ok (M.setElems σ r vs) cx
    | none => .fail (.stuck n%"List index") σ)
  rw [inserted_eq v i _ hi]
  exact ⟨elems_setElems σ _ h, rfl⟩

/-- §5.1: "To iterate over a list, performing a set of steps on each item in order, use phrasing of the form "For each _item_ of _list_", and then
operate on _item_ in the subsequent prose." The loop has the items that the list has when it starts, and takes the first of those that are left each
time, until there are none. -/
theorem iterate (r : Ref) : elementsOf (.ok (.list r) σ : Res M (Value M)) = .ok (.rest (M.elems σ r)) σ ∧
    (∀ (w : Value M) (ws : List (Value M)), Val.visit (.rest (w :: ws)) = some (some (w, .rest ws))) ∧
    Val.visit (.rest [] : Value M) = some none := ⟨rfl, fun _ _ => rfl, rfl⟩

/-! ## Structs (§5.3) -/

/-- §5.3: "A struct is a specification type consisting of a finite set of items, each of which has a unique and immutable name. An item holds a value
of a defined type." A struct is a Record: a new one has the items that it is given, under the names of `fs`, and no others. -/
theorem struct (schema : Name) (fs : List (Name × Value M)) (h : (fs.map (·.1)).Nodup) (item : Name) :
    M.field (M.alloc σ schema fs).2 (M.alloc σ schema fs).1 item = (find? item fs).getD .absent := M.laws.field_alloc σ schema item fs h

/-- All items of a struct that is made with a value for each. -/
theorem present_eq : ∀ (fs : List (Name × Value M)), (∀ f ∈ fs, f.2.isAbsent = false) → present fs = fs
  | [], _ => rfl
  | (f, v) :: fs, h => by
    rw [present, h (f, v) (List.mem_cons_self ..)]
    exact congrArg _ (present_eq fs fun g hg => h g (List.mem_cons_of_mem _ hg))

/-- §5.3: "A tuple is a struct whose items are ordered." The items of a new Record come in the order in which it is given them, so that the first has
the index 0 (`ItemsOf`). -/
theorem tuple (schema : Name) (fs : List (Name × Value M)) (h : ∀ f ∈ fs, f.2.isAbsent = false) :
    M.fields (M.alloc σ schema fs).2 (M.alloc σ schema fs).1 = fs := by
  have := congrArg Contents.fields (M.laws.alloc_contents σ schema fs (M.alloc σ schema fs).1)
  rw [ite_eq_left rfl] at this
  exact this.trans (present_eq fs h)

end Web.Terms
