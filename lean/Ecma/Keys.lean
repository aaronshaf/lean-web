import Ecma.Value

/-!
# Elements of a List by their keys

Many steps look for one element of a List by its key: "For each Record { [[Key]], [[Value]] } _p_ of _M_.[[MapData]], do: if _p_.[[Key]] is not ~empty~
and SameValue(_p_.[[Key]], _key_) is *true*", "_O_.[[PrivateElements]] contains a PrivateElement _pe_ such that _pe_.[[Key]] is _P_", "_list_ contains
_x_". Here is what they ask, as a function of the elements: the first position whose key is the one that is looked for. A model can answer that
without going through the List (`Ops.locate`, spec 011 FR18).
-/

namespace Ecma

variable {S : Sorts}

/-! ## Keys -/

/-- A value that is there. -/
def there : Val S → Option (Val S)
  | .absent => none
  | v => some v

theorem there_iff {v k : Val S} : there v = some k ↔ v = k ∧ k ≠ .absent := by
  constructor
  · intro h
    cases v <;> cases h <;> exact ⟨rfl, nofun⟩
  · rintro ⟨rfl, h⟩
    cases v <;> first | rfl | exact absurd rfl h

/-- The key of an element: the element itself, or what a field of it has, for a Record or a Symbol. `field` is what the store says. -/
def keyIn (field : Ref → Name → Val S) (f : Option Name) (v : Val S) : Option (Val S) :=
  match f with
  | none => there v
  | some f => match v with
    | .record r | .sym r => there (field r f)
    | _ => none

/-- Whether a value can be looked for by its key: a value of the language, or a Record. Of these it is known by one look whether two are the same, and
~empty~, which a deleted entry has for its key, is none of them. -/
def Val.isKey : Val S → Bool
  | undefined | null | bool _ | str _ | sym _ | num _ | big _ | obj _ | record _ => true
  | _ => false

/-- Whether two values are the same one of those that can be looked for (§5.2.8): by their address when they have identity, and by what they are when
they have none. -/
def sameKey (strIs : S.Str → S.Str → Bool) (numIs : S.Number → S.Number → Bool) (bigIs : S.BigInt → S.BigInt → Bool) : Val S → Val S → Bool
  | .undefined, .undefined => true
  | .null, .null => true
  | .bool a, .bool b => a == b
  | .str a, .str b => strIs a b
  | .sym a, .sym b => Nat.beq a b
  | .num a, .num b => numIs a b
  | .big a, .big b => bigIs a b
  | .obj a, .obj b => Nat.beq a b
  | .record a, .record b => Nat.beq a b
  | _, _ => false

/-! ## The first position -/

/-- That a position is the first one from `start` on that `is` says yes to, or that there is none. -/
def IsFirst (is : Nat → Bool) (start : Nat) : Option Nat → Prop
  | some i => start ≤ i ∧ is i = true ∧ ∀ j, start ≤ j → is j = true → i ≤ j
  | none => ∀ j, start ≤ j → is j = false

theorem IsFirst.unique {is : Nat → Bool} {start : Nat} : ∀ {a b : Option Nat}, IsFirst is start a → IsFirst is start b → a = b
  | some i, some j, h, h' => congrArg some (Nat.le_antisymm (h.2.2 j h'.1 h'.2.1) (h'.2.2 i h.1 h.2.1))
  | some i, none, h, h' => by have := h' i h.1; rw [h.2.1] at this; cases this
  | none, some i, h, h' => by have := h i h'.1; rw [h'.2.1] at this; cases this
  | none, none, _, _ => rfl

/-- Goes through elements, the first of which has the position `i`, to the first whose key `is` says yes to: its position, or none when there is none.
When it comes to an element without a key there is no answer: a step that asks for that key would stop the run. -/
@[specialize] def firstAt (key : Val S → Option (Val S)) (is : Val S → Bool) : (i : Nat) → List (Val S) → Option (Option Nat)
  | _, [] => some none
  | i, v :: vs => match key v with
    | none => none
    | some k => match is k with
      | true => some (some i)
      | false => firstAt key is (i + 1) vs

/-- Whether the element at a position has a key that `is` says yes to. -/
def hasAt (key : Val S → Option (Val S)) (is : Val S → Bool) (vs : List (Val S)) (i : Nat) : Bool :=
  match vs[i]? with
  | some v => match key v with
    | some k => is k
    | none => false
  | none => false

variable {key : Val S → Option (Val S)} {is : Val S → Bool}

/-- Where each element has a key, there is an answer. -/
theorem firstAt_isSome : ∀ {vs : List (Val S)} {i : Nat}, (∀ v ∈ vs, (key v).isSome = true) → (firstAt key is i vs).isSome = true
  | [], _, _ => rfl
  | v :: vs, i, h => by
    unfold firstAt
    split
    · next hk => have := h v (.head _); rw [hk] at this; cases this
    · split
      · rfl
      · exact firstAt_isSome fun w hw => h w (.tail _ hw)

/-- What the answer says about the elements. -/
theorem firstAt_spec : ∀ {vs : List (Val S)} {i : Nat} {r : Option Nat}, firstAt key is i vs = some r → match r with
    | some j => ∃ n, j = i + n ∧ hasAt key is vs n = true ∧ (∀ m, m < n → hasAt key is vs m = false) ∧ ∀ v ∈ vs.take n, (key v).isSome = true
    | none => (∀ m, hasAt key is vs m = false) ∧ ∀ v ∈ vs, (key v).isSome = true
  | [], _, _, h => by cases h; exact ⟨fun _ => rfl, nofun⟩
  | v :: vs, i, r, h => by
    unfold firstAt at h
    split at h
    · cases h
    · next k hk =>
      have here : hasAt key is (v :: vs) 0 = is k := by simp [hasAt, hk]
      split at h
      · next hb =>
        cases h
        exact ⟨0, rfl, here.trans hb, fun m hm => absurd hm (Nat.not_lt_zero m), nofun⟩
      · next hb =>
        have ih := firstAt_spec h
        have has : (key v).isSome = true := by rw [hk]; rfl
        cases r with
        | none =>
          refine ⟨fun m => ?_, fun w hw => ?_⟩
          · cases m with
            | zero => exact here.trans hb
            | succ m => exact ih.1 m
          · cases hw with
            | head => exact has
            | tail _ hw => exact ih.2 w hw
        | some j =>
          obtain ⟨n, hj, hn, hm, hv⟩ := ih
          refine ⟨n + 1, by omega, hn, fun m h' => ?_, fun w hw => ?_⟩
          · cases m with
            | zero => exact here.trans hb
            | succ m => exact hm m (by omega)
          · rw [List.take_succ_cons] at hw
            cases hw with
            | head => exact has
            | tail _ hw => exact hv w hw

theorem hasAt_drop (vs : List (Val S)) (start i : Nat) : hasAt key is (vs.drop start) i = hasAt key is vs (start + i) := by
  unfold hasAt; rw [List.getElem?_drop]

/-- spec 011 FR18: what `firstAt` gives for the elements from `start` on is the first position from there with such a key. -/
theorem firstAt_isFirst {vs : List (Val S)} {start : Nat} {r : Option Nat} (h : firstAt key is start (vs.drop start) = some r) :
    IsFirst (hasAt key is vs) start r := by
  have h := firstAt_spec h
  cases r with
  | none =>
    intro j hj
    have := h.1 (j - start)
    rwa [hasAt_drop, Nat.add_sub_cancel' hj] at this
  | some i =>
    obtain ⟨n, hn, hi, hm, _⟩ := h
    subst hn
    rw [hasAt_drop] at hi
    refine ⟨Nat.le_add_right .., hi, fun j hj hj' => ?_⟩
    rcases Nat.lt_or_ge (j - start) n with hl | hl
    · have := hm _ hl
      rw [hasAt_drop, Nat.add_sub_cancel' hj, hj'] at this; cases this
    · omega

end Ecma
