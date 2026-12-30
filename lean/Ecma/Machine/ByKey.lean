import Ecma.Machine.Eval

/-!
# Searches that ask for a key

"For each Record { [[Key]], [[Value]] } _p_ of _M_.[[MapData]], do: if _p_.[[Key]] is not ~empty~ and SameValue(_p_.[[Key]], _key_) is *true*, return
_p_.[[Value]]" asks the same question about every entry of a Map. `seek` and its like do that, one element after the other. When the question is of this
kind (`Test.byKey?`), all that it reads of an element is its key, and what the key is compared with is the same each time. So compiled code asks the
model where the List has that key (`Ops.locate`), and a model can answer that without going through the List (spec 011 FR18).

`lookFor_eq` and `lookForFirst_eq` say that this finds the same element and leaves the same locals and store, and fails in the same way, for every
question, List and store.
-/

namespace Ecma.Machine

open Notation

variable {M : Model} {E : Env M} {L : Locals M} {σ : M.Store} {x : Nat}

/-! ## What such a question asks -/

/-- What an expression gives that reads another local, or a field of that, doesn't depend on `x`, and the store stays. -/
theorem eval_apart {e : Exp} (h : e.isApart x = true) (v : Value M) (σ : M.Store) :
    eval E (setLocal L x v) e σ = eval E L e σ ∧ ∀ w σ', eval E L e σ = .ok w σ' → σ' = σ := by
  have get (f : Name) (r : Res M (Value M)) (hr : ∀ w σ', r = .ok w σ' → σ' = σ) : ∀ w σ', getField E f r = .ok w σ' → σ' = σ := by
    intro w σ' hw
    unfold getField Prim.fieldOf completionField at hw
    repeat' split at hw
    all_goals first | (cases hw; exact hr _ _ rfl) | cases hw
  have read (v : Value M) : ∀ w σ', readLocal v σ = .ok w σ' → σ' = σ := by
    intro w σ' hw
    unfold readLocal at hw
    split at hw <;> cases hw; rfl
  have ne {y : Nat} (h : (!Nat.beq y x) = true) : x ≠ y := fun e => by subst e; rw [Nat.beq_refl] at h; cases h
  unfold Exp.isApart at h
  split at h
  · next y =>
    refine ⟨?_, read _⟩
    show readLocal (local? (setLocal L x v) y) σ = _
    rw [local?_apart v (ne h)]; rfl
  · next y f =>
    refine ⟨?_, get f _ (read _)⟩
    show getField E f (readLocal (local? (setLocal L x v) y) σ) = _
    rw [local?_apart v (ne h)]; rfl
  · cases h

/-- The key of the element in `x`, when it has one. -/
theorem eval_key {e : Exp} {f : Option Name} (h : e.keyField? x = some f) (hx : x < L.size) {v k : Value M} (hk : keyIn (M.field σ) f v = some k) :
    eval E (setLocal L x v) e σ = .ok k σ := by
  have read : readLocal (local? (setLocal L x v) x) σ = readLocal v σ := by rw [local?_same v hx]
  unfold Exp.keyField? at h
  split at h
  · next y =>
    split at h
    · next hy =>
      cases h
      obtain ⟨rfl, hn⟩ := there_iff.1 hk
      rw [Nat.eq_of_beq_eq_true hy]
      refine read.trans ?_
      unfold readLocal
      split
      · exact absurd rfl hn
      · rfl
    · cases h
  · next y g =>
    split at h
    · next hy =>
      cases h
      rw [Nat.eq_of_beq_eq_true hy]
      refine (congrArg (getField E g) read).trans ?_
      have here (r : Ref) (h : there (M.field σ r g) = some k) : Prim.fieldOf σ r g = .ok k σ := by
        obtain ⟨he, hn⟩ := there_iff.1 h
        unfold Prim.fieldOf
        rw [he]
        split
        · exact absurd rfl hn
        · rfl
      cases v
      case record r => exact here r hk
      case sym r => exact here r hk
      all_goals cases hk
    · cases h
  · cases h

/-- Whether a value is a Record. -/
def isRecord : Value M → Bool
  | .record _ => true
  | _ => false

/-- Whether SameValue says of a value when it is `k` what "is" says: of no Record it says yes. -/
def ByKey.fits (q : ByKey) (k : Value M) : Bool := k.isKey && !(q.isSameValue && isRecord k)

/-- SameValue of a value that can be looked for by its key (§7.2.8). -/
theorem compared_key {v k : Value M} (h : k.isKey = true) (hr : isRecord k = false) :
    compared .value v k = sameKey M.strIs M.numIs M.bigIs v k := by
  cases k <;> first | (cases h; done) | (cases hr; done) | (cases v <;> rfl)

theorem test_comparesKey {t : Test} {q : ByKey} (h : t.comparesKey? x = some q) (hx : x < L.size) {k : Value M} (hb : eval E L q.key σ = .ok k σ)
    (hk : q.fits k = true) {v w : Value M} (hv : keyIn (M.field σ) q.field v = some w) :
    test E (setLocal L x v) t σ = .ok (sameKey M.strIs M.numIs M.bigIs w k) σ := by
  unfold ByKey.fits at hk
  rw [Bool.and_eq_true] at hk
  unfold Test.comparesKey? at h
  split at h
  · next a b =>
    split at h
    · next f ha hb' =>
      cases h
      show aboutAll areSame (andThen _ (compareTwoValues .value (andThen (fun σ => andThen (.ok []) (eval E (setLocal L x v) b σ))
        (eval E (setLocal L x v) a σ)))) = _
      rw [eval_key ha hx hv]
      show aboutAll areSame (andThen _ (compareTwoValues .value (prependTo w (andThen (.ok []) (eval E (setLocal L x v) b σ))))) = _
      rw [(eval_apart hb' v σ).1, hb]
      show Res.ok (compared .value w k == true) σ = _
      rw [compared_key hk.1 (by simpa using hk.2)]
      cases sameKey M.strIs M.numIs M.bigIs w k <;> rfl
    · cases h
  · next a b _ =>
    split at h
    · next f ha hb' =>
      cases h
      show aboutAll areSame (andThen (fun σ => andThen (.ok []) (eval E (setLocal L x v) b σ)) (eval E (setLocal L x v) a σ)) = _
      rw [eval_key ha hx hv]
      show aboutAll areSame (prependTo w (andThen (.ok []) (eval E (setLocal L x v) b σ))) = _
      rw [(eval_apart hb' v σ).1, hb]
      show Res.ok (isSame w k) σ = _
      rw [isSame_key hk.1]
    · cases h
  · cases h

theorem isApart_of_comparesKey {t : Test} {q : ByKey} (h : t.comparesKey? x = some q) : q.key.isApart x = true := by
  unfold Test.comparesKey? at h
  split at h
  · split at h
    · next hb => cases h; exact hb
    · cases h
  · split at h
    · next hb => cases h; exact hb
    · cases h
  · cases h

theorem isApart_of_byKey {t : Test} {q : ByKey} (h : t.byKey? x = some q) : q.key.isApart x = true := by
  unfold Test.byKey? at h
  split at h
  · split at h
    · next hq =>
      split at h
      · cases h; exact isApart_of_comparesKey hq
      · cases h
    · cases h
  · exact isApart_of_comparesKey h

theorem eq_of_isSameField : ∀ {f g : Option Name}, isSameField f g = true → f = g
  | none, none, _ => rfl
  | some _, some _, h => by rw [Nat.eq_of_beq_eq_true h]
  | none, some _, h | some _, none, h => by cases h

/-- What such a question answers about an element that has a key. -/
theorem test_byKey {t : Test} {q : ByKey} (h : t.byKey? x = some q) (hx : x < L.size) {k : Value M} (hb : eval E L q.key σ = .ok k σ)
    (hk : q.fits k = true) {v w : Value M} (hv : keyIn (M.field σ) q.field v = some w) :
    test E (setLocal L x v) t σ = .ok (sameKey M.strIs M.numIs M.bigIs w k) σ := by
  unfold Test.byKey? at h
  split at h
  · next a e t =>
    split at h
    · next f ha hq =>
      split at h
      · next hf =>
        cases h
        rw [eq_of_isSameField hf] at ha
        show ifTrue (fun σ => ifTrue (fun σ => .ok true σ) (test E (setLocal L x v) t σ)) (negate (aboutAll areSame
          (andThen _ (eval E (setLocal L x v) a σ)))) = _
        rw [eval_key ha hx hv]
        show ifTrue _ (.ok (!isSame w (.enum e)) σ) = _
        cases hs : isSame w (.enum e) with
        | true =>
          have : sameKey M.strIs M.numIs M.bigIs w k = false := by
            cases w <;> first | rfl | (cases hs; done)
          rw [this]; rfl
        | false =>
          show ifTrue _ (test E (setLocal L x v) t σ) = _
          rw [test_comparesKey hq hx hb hk hv]
          cases sameKey M.strIs M.numIs M.bigIs w k <;> rfl
      · cases h
    · cases h
  · exact test_comparesKey h hx hb hk hv

/-! ## Going through the elements -/

variable {t : Test} {q : ByKey} {k : Value M}

theorem seek_cons (c : Test) (wanted : Bool) (v : Value M) (vs : List (Value M)) : seek E c x wanted (v :: vs) L σ =
    match test E (setLocal L x v) c σ with
    | .ok b σ => match b, wanted with
      | true, true | false, false => .ok (some v) σ
      | _, _ => seek E c x wanted vs (setLocal L x v) σ
    | .fail why σ => .fail why σ := rfl

theorem seekFirst_cons (c : Test) (v : Value M) (vs : List (Value M)) : seekFirst E c x (v :: vs) L σ =
    match test E (setLocal L x v) c σ with
    | .ok true σ => .ok (true, setLocal L x v) σ
    | .ok false σ => seekFirst E c x vs (setLocal L x v) σ
    | .fail why σ => .fail why σ := rfl

theorem seekOne_cons (c : Test) (v : Value M) (vs : List (Value M)) (found : Option (Value M)) : seekOne E c x (v :: vs) found L σ =
    match test E (setLocal L x v) c σ with
    | .ok true σ => match found with
      | some _ => .ok none σ
      | none => seekOne E c x vs (some v) (setLocal L x v) σ
    | .ok false σ => seekOne E c x vs found (setLocal L x v) σ
    | .fail why σ => .fail why σ := rfl

section
variable (h : t.byKey? x = some q) (hb : eval E L q.key σ = .ok k σ) (hk : q.fits k = true)
include h hb hk

/-- What such a question answers when another element is in `x` already. -/
theorem test_again (hx : x < L.size) {v w u : Value M} (hv : keyIn (M.field σ) q.field v = some w) :
    test E (setLocal (setLocal L x u) x v) t σ = .ok (sameKey M.strIs M.numIs M.bigIs w k) σ := by
  rw [setLocal_again]; exact test_byKey h hx hb hk hv

/-- `seek` for the first element for which the question is answered with yes. -/
theorem seek_firstAt (hx : x < L.size) : ∀ (vs : List (Value M)) (i : Nat) (found : Option Nat) (L' : Locals M), (L' = L ∨ ∃ u, L' = setLocal L x u) →
    firstAt (keyIn (M.field σ) q.field) (sameKey M.strIs M.numIs M.bigIs · k) i vs = some found →
    seek E t x true vs L' σ = .ok (match found with | some j => vs[j - i]? | none => none) σ ∧ ∀ j, found = some j → i ≤ j
  | [], i, found, L', _, hf => by cases hf; exact ⟨rfl, nofun⟩
  | v :: vs, i, found, L', hl, hf => by
    unfold firstAt at hf
    split at hf
    · cases hf
    · next w hw =>
      have ht : test E (setLocal L' x v) t σ = .ok (sameKey M.strIs M.numIs M.bigIs w k) σ := by
        rcases hl with rfl | ⟨u, rfl⟩
        · exact test_byKey h hx hb hk hw
        · exact test_again h hb hk hx hw
      rw [seek_cons, ht]
      split at hf
      · next hs =>
        cases hf
        rw [hs]
        simp
      · next hs =>
        rw [hs]
        have ih := seek_firstAt hx vs (i + 1) found (setLocal L' x v) (.inr (by
          rcases hl with rfl | ⟨u, rfl⟩
          · exact ⟨v, rfl⟩
          · exact ⟨v, by rw [setLocal_again]⟩)) hf
        refine ⟨ih.1.trans ?_, fun j hj => Nat.le_of_succ_le (ih.2 j hj)⟩
        cases found with
        | none => rfl
        | some j =>
          have := ih.2 j rfl
          show Res.ok (vs[j - (i + 1)]?) σ = Res.ok ((v :: vs)[j - i]?) σ
          rw [show j - i = (j - (i + 1)) + 1 by omega, List.getElem?_cons_succ]

/-- `seekFirst` for it: `x` has the element that was found, or the last one. -/
theorem seekFirst_firstAt (hx : x < L.size) : ∀ (vs : List (Value M)) (i : Nat) (found : Option Nat) (L' : Locals M),
    (L' = L ∨ ∃ u, L' = setLocal L x u) → firstAt (keyIn (M.field σ) q.field) (sameKey M.strIs M.numIs M.bigIs · k) i vs = some found →
    seekFirst E t x vs L' σ = .ok (match found with
      | some j => (true, setFound L x vs[j - i]?)
      | none => (false, match vs with | [] => L' | _ :: _ => setFound L x vs.getLast?)) σ ∧ ∀ j, found = some j → i ≤ j ∧ j - i < vs.length
  | [], i, found, L', _, hf => by cases hf; exact ⟨rfl, nofun⟩
  | v :: vs, i, found, L', hl, hf => by
    unfold firstAt at hf
    split at hf
    · cases hf
    · next w hw =>
      have hset : setLocal L' x v = setLocal L x v := by
        rcases hl with rfl | ⟨u, rfl⟩
        · rfl
        · rw [setLocal_again]
      have ht : test E (setLocal L' x v) t σ = .ok (sameKey M.strIs M.numIs M.bigIs w k) σ := by
        rw [hset]; exact test_byKey h hx hb hk hw
      rw [seekFirst_cons, ht]
      split at hf
      · next hs =>
        cases hf
        rw [hs]
        refine ⟨?_, fun j hj => by cases hj; exact ⟨Nat.le_refl _, by rw [Nat.sub_self]; exact Nat.zero_lt_succ _⟩⟩
        show Res.ok (true, setLocal L' x v) σ = Res.ok (true, setFound L x (v :: vs)[i - i]?) σ
        rw [Nat.sub_self, hset]; rfl
      · next hs =>
        rw [hs]
        have ih := seekFirst_firstAt hx vs (i + 1) found (setLocal L' x v) (.inr ⟨v, hset⟩) hf
        refine ⟨ih.1.trans ?_, fun j hj => ⟨Nat.le_of_succ_le (ih.2 j hj).1, ?_⟩⟩
        · cases found with
          | none => cases vs with
            | nil => show Res.ok (false, setLocal L' x v) σ = Res.ok (false, setLocal L x v) σ; rw [hset]
            | cons u us => show Res.ok (false, setFound L x (u :: us).getLast?) σ = Res.ok (false, setFound L x (v :: u :: us).getLast?) σ; rfl
          | some j =>
            have hj := ih.2 j rfl
            show Res.ok (true, setFound L x vs[j - (i + 1)]?) σ = Res.ok (true, setFound L x (v :: vs)[j - i]?) σ
            rw [show j - i = (j - (i + 1)) + 1 by omega, List.getElem?_cons_succ]
        · have := (ih.2 j hj); show j - i < vs.length + 1; omega

/-- `seekOne` for it, when the question is answered with yes for none of the elements. -/
theorem seekOne_none (hx : x < L.size) : ∀ (vs : List (Value M)) (i : Nat) (seen : Option (Value M)) (L' : Locals M),
    (L' = L ∨ ∃ u, L' = setLocal L x u) → firstAt (keyIn (M.field σ) q.field) (sameKey M.strIs M.numIs M.bigIs · k) i vs = some none →
    seekOne E t x vs seen L' σ = .ok seen σ
  | [], _, _, _, _, _ => rfl
  | v :: vs, i, seen, L', hl, hf => by
    unfold firstAt at hf
    split at hf
    · cases hf
    · next w hw =>
      have hset : setLocal L' x v = setLocal L x v := by
        rcases hl with rfl | ⟨u, rfl⟩
        · rfl
        · rw [setLocal_again]
      have ht : test E (setLocal L' x v) t σ = .ok (sameKey M.strIs M.numIs M.bigIs w k) σ := by
        rw [hset]; exact test_byKey h hx hb hk hw
      rw [seekOne_cons, ht]
      split at hf
      · cases hf
      · next hs => rw [hs]; exact seekOne_none hx vs (i + 1) seen _ (.inr ⟨v, hset⟩) hf

/-- And when `j` is the first position with yes: it goes on behind it, unless there was one before these elements. -/
theorem seekOne_some (hx : x < L.size) : ∀ (vs : List (Value M)) (i j : Nat) (seen : Option (Value M)) (L' : Locals M),
    (L' = L ∨ ∃ u, L' = setLocal L x u) → firstAt (keyIn (M.field σ) q.field) (sameKey M.strIs M.numIs M.bigIs · k) i vs = some (some j) →
    i ≤ j ∧ ∃ L'', (L'' = L ∨ ∃ u, L'' = setLocal L x u) ∧ seekOne E t x vs seen L' σ = match seen with
      | some _ => .ok none σ
      | none => seekOne E t x (vs.drop (j - i + 1)) vs[j - i]? L'' σ
  | [], _, _, _, _, _, hf => by cases hf
  | v :: vs, i, j, seen, L', hl, hf => by
    unfold firstAt at hf
    split at hf
    · cases hf
    · next w hw =>
      have hset : setLocal L' x v = setLocal L x v := by
        rcases hl with rfl | ⟨u, rfl⟩
        · rfl
        · rw [setLocal_again]
      have ht : test E (setLocal L' x v) t σ = .ok (sameKey M.strIs M.numIs M.bigIs w k) σ := by
        rw [hset]; exact test_byKey h hx hb hk hw
      rw [seekOne_cons, ht]
      split at hf
      · next hs =>
        cases hf
        rw [hs]
        refine ⟨Nat.le_refl _, setLocal L' x v, .inr ⟨v, hset⟩, ?_⟩
        cases seen with
        | some _ => rfl
        | none => simp
      · next hs =>
        rw [hs]
        obtain ⟨hj, L'', hl'', ih⟩ := seekOne_some hx vs (i + 1) j seen (setLocal L' x v) (.inr ⟨v, hset⟩) hf
        refine ⟨Nat.le_of_succ_le hj, L'', hl'', ih.trans ?_⟩
        rw [show j - i = (j - (i + 1)) + 1 by omega, List.getElem?_cons_succ, List.drop_succ_cons]

/-- "Exactly one element": the first position with yes, and none behind it. -/
theorem seekOne_firstAt (hx : x < L.size) {vs : List (Value M)} {j : Nat} {next : Option Nat}
    (h₁ : firstAt (keyIn (M.field σ) q.field) (sameKey M.strIs M.numIs M.bigIs · k) 0 vs = some (some j))
    (h₂ : firstAt (keyIn (M.field σ) q.field) (sameKey M.strIs M.numIs M.bigIs · k) (j + 1) (vs.drop (j + 1)) = some next) :
    seekOne E t x vs none L σ = .ok (match next with | some _ => none | none => vs[j]?) σ := by
  obtain ⟨_, L', hl, he⟩ := seekOne_some h hb hk hx vs 0 j none L (.inl rfl) h₁
  rw [he]
  show seekOne E t x (vs.drop (j - 0 + 1)) vs[j - 0]? L' σ = _
  rw [Nat.sub_zero]
  obtain ⟨n, hn, hi, _⟩ := firstAt_spec h₁
  obtain rfl : j = n := by omega
  have hj : ∃ v, vs[j]? = some v := by
    unfold hasAt at hi
    split at hi
    · next v hv => exact ⟨v, hv⟩
    · cases hi
  obtain ⟨v, hv⟩ := hj
  rw [hv]
  cases next with
  | none => exact seekOne_none h hb hk hx _ (j + 1) (some v) L' hl h₂
  | some j' =>
    obtain ⟨_, _, _, he⟩ := seekOne_some h hb hk hx _ (j + 1) j' (some v) L' hl h₂
    exact he

end

/-- An element for which "not" is not true is one for which the condition is. -/
theorem seek_not (t : Test) : ∀ (vs : List (Value M)) (L : Locals M) (σ : M.Store), seek E (.not t) x false vs L σ = seek E t x true vs L σ
  | [], _, _ => rfl
  | v :: vs, L, σ => by
    rw [seek_cons, seek_cons]
    show (match negate (test E (setLocal L x v) t σ) with
      | .ok b σ => match b, false with
        | true, true | false, false => .ok (some v) σ
        | _, _ => seek E (.not t) x false vs (setLocal L x v) σ
      | .fail why σ => .fail why σ : Res M (Option (Value M))) = _
    cases test E (setLocal L x v) t σ with
    | fail why σ => rfl
    | ok b σ => cases b with
      | true => rfl
      | false => exact seek_not t vs (setLocal L x v) σ

/-! ## Asking the model -/

/-- What a search asks about each element, when that is its key. -/
def Search.byKey? (what : Search) (x : Nat) (c : Test) : Option ByKey :=
  match what, c with
  | .all, .not t => t.byKey? x
  | .all, _ => none
  | _, c => c.byKey? x

/-- What the key of the elements is compared with, if a model can look for it. -/
def ByKey.wanted? (q : ByKey) (E : Env M) (L : Locals M) (x : Nat) (σ : M.Store) : Option (Value M) :=
  match Nat.blt x L.size with
  | true => match eval E L q.key σ with
    | .ok k _ => match q.fits k with
      | true => some k
      | false => none
    | .fail _ _ => none
  | false => none

/-- `lookFor` in the List at `r`, when it asks for a key. Where the model has no answer, it goes through the List after all. -/
def lookForKey (E : Env M) (L : Locals M) (what : Search) (x : Nat) (c : Test) (q : ByKey) (r : Ref) (σ : M.Store) : Res M (Option (Value M)) :=
  match q.wanted? E L x σ with
  | none => find E L what c x (.ok (M.elems σ r) σ)
  | some k => match M.locate σ r q.field k 0 with
    | (none, σ) => find E L what c x (.ok (M.elems σ r) σ)
    | (some none, σ) => .ok none σ
    | (some (some i), σ) => match what with
      | .one => match M.locate σ r q.field k (i + 1) with
        | (none, σ) => find E L .one c x (.ok (M.elems σ r) σ)
        | (some none, σ) => .ok (M.elem σ r i) σ
        | (some (some _), σ) => .ok none σ
      | _ => .ok (M.elem σ r i) σ

/-- `lookFor`, as compiled code does it. -/
def lookForKnowing (E : Env M) (L : Locals M) (what : Search) (x : Nat) (xs : Exp) (c : Test) (σ : M.Store) : Res M (Option (Value M)) :=
  match eval E L xs σ with
  | .ok (.list r) σ => match Nat.blt (M.length σ r) fewest with
    | true => find E L what c x (.ok (M.elems σ r) σ)
    | false => match what.byKey? x c with
      | none => find E L what c x (.ok (M.elems σ r) σ)
      | some q => lookForKey E L what x c q r σ
  | v => find E L what c x (allElements (elementsOf v))

/-- `lookForFirst` in the List at `r`, when it asks for a key. -/
def lookForFirstKey (E : Env M) (L : Locals M) (x rest : Nat) (c : Test) (q : ByKey) (r : Ref) (σ : M.Store) : Res M (Bool × Locals M) :=
  match q.wanted? E L x σ with
  | none => withLeft rest (.rest []) (seekFirst E c x (M.elems σ r) L σ)
  | some k => match M.locate σ r q.field k 0 with
    | (none, σ) => withLeft rest (.rest []) (seekFirst E c x (M.elems σ r) L σ)
    | (some (some i), σ) => .ok (true, setLocal (setFound L x (M.elem σ r i)) rest (.rest [])) σ
    | (some none, σ) => .ok (false, setLocal (setFound L x (M.elem σ r (M.length σ r - 1))) rest (.rest [])) σ

/-- `lookForFirst`, as compiled code does it. -/
def lookForFirstKnowing (E : Env M) (L : Locals M) (x rest : Nat) (xs : Exp) (c : Test) (σ : M.Store) : Res M (Bool × Locals M) :=
  match eval E L xs σ with
  | .ok (.list r) σ => match Nat.blt (M.length σ r) fewest with
    | true => withLeft rest (.rest []) (seekFirst E c x (M.elems σ r) L σ)
    | false => match c.byKey? x with
      | none => withLeft rest (.rest []) (seekFirst E c x (M.elems σ r) L σ)
      | some q => lookForFirstKey E L x rest c q r σ
  | v => goToFirst E L c x rest (elementsOf v)

theorem ByKey.wanted_spec {q : ByKey} (ha : q.key.isApart x = true) (h : q.wanted? E L x σ = some k) :
    x < L.size ∧ eval E L q.key σ = .ok k σ ∧ q.fits k = true := by
  unfold ByKey.wanted? at h
  split at h
  · next hx =>
    split at h
    · next k' σ' he =>
      split at h
      · next hf =>
        cases h
        obtain rfl := (eval_apart (E := E) (L := L) ha .undefined σ).2 _ _ he
        exact ⟨by rwa [Nat.blt_eq] at hx, he, hf⟩
      · cases h
    · cases h
  · cases h

/-- What the model says is what is found when one goes through the List, and the store is the same. -/
theorem locate_spec {r : Ref} {f : Option Name} {start : Nat} {found : Option (Option Nat)} {σ' : M.Store} (h : M.locate σ r f k start = (found, σ')) :
    σ' = σ ∧ firstAt (keyIn (M.field σ) f) (sameKey M.strIs M.numIs M.bigIs · k) start ((M.elems σ r).drop start) = found := by
  rw [M.laws.locate_eq] at h
  injection h with h₁ h₂
  exact ⟨h₂.symm, h₁⟩

section
variable {r : Ref} (hk : q.wanted? E L x σ = some k)
include hk

/-- `seek` when the model has an answer. -/
theorem seek_locate (ht : t.byKey? x = some q) {found : Option Nat} {σ' : M.Store} (hl : M.locate σ r q.field k 0 = (some found, σ')) :
    seek E t x true (M.elems σ r) L σ = .ok (match found with | some i => M.elem σ r i | none => none) σ := by
  obtain ⟨h₁, h₂, h₃⟩ := ByKey.wanted_spec (isApart_of_byKey ht) hk
  obtain ⟨_, hf⟩ := locate_spec hl
  rw [(seek_firstAt ht h₂ h₃ h₁ (M.elems σ r) 0 found L (.inl rfl) hf).1]
  cases found with
  | none => rfl
  | some i => show Res.ok (M.elems σ r)[i - 0]? σ = Res.ok (M.elem σ r i) σ; rw [M.laws.elem_eq, Nat.sub_zero]

/-- `seekOne` when the model finds none. -/
theorem seekOne_locate_none (ht : t.byKey? x = some q) {σ' : M.Store} (hl : M.locate σ r q.field k 0 = (some none, σ')) :
    seekOne E t x (M.elems σ r) none L σ = .ok none σ := by
  obtain ⟨h₁, h₂, h₃⟩ := ByKey.wanted_spec (isApart_of_byKey ht) hk
  exact seekOne_none ht h₂ h₃ h₁ (M.elems σ r) 0 none L (.inl rfl) (locate_spec hl).2

/-- `seekOne` when it finds one, and what it finds behind that. -/
theorem seekOne_locate (ht : t.byKey? x = some q) {i : Nat} {next : Option Nat} {σ' σ'' : M.Store}
    (hl : M.locate σ r q.field k 0 = (some (some i), σ')) (hl' : M.locate σ r q.field k (i + 1) = (some next, σ'')) :
    seekOne E t x (M.elems σ r) none L σ = .ok (match next with | some _ => none | none => M.elem σ r i) σ := by
  obtain ⟨h₁, h₂, h₃⟩ := ByKey.wanted_spec (isApart_of_byKey ht) hk
  have := (locate_spec hl).2
  rw [List.drop_zero] at this
  rw [seekOne_firstAt ht h₂ h₃ h₁ this (locate_spec hl').2]
  cases next with
  | none => show Res.ok (M.elems σ r)[i]? σ = Res.ok (M.elem σ r i) σ; rw [M.laws.elem_eq]
  | some _ => rfl

/-- `seekFirst` when the model has an answer. -/
theorem seekFirst_locate (ht : t.byKey? x = some q) {found : Option Nat} {σ' : M.Store} (hl : M.locate σ r q.field k 0 = (some found, σ')) :
    seekFirst E t x (M.elems σ r) L σ = .ok (match found with
      | some i => (true, setFound L x (M.elem σ r i))
      | none => (false, setFound L x (M.elem σ r (M.length σ r - 1)))) σ := by
  obtain ⟨h₁, h₂, h₃⟩ := ByKey.wanted_spec (isApart_of_byKey ht) hk
  obtain ⟨_, hf⟩ := locate_spec hl
  rw [(seekFirst_firstAt ht h₂ h₃ h₁ (M.elems σ r) 0 found L (.inl rfl) hf).1]
  cases found with
  | none =>
    show Res.ok (false, match M.elems σ r with | [] => L | _ :: _ => setFound L x (M.elems σ r).getLast?) σ =
      Res.ok (false, setFound L x (M.elem σ r (M.length σ r - 1))) σ
    rw [M.laws.elem_eq, M.laws.length_eq, ← List.getLast?_eq_getElem?]
    cases M.elems σ r <;> rfl
  | some i =>
    show Res.ok (true, setFound L x (M.elems σ r)[i - 0]?) σ = Res.ok (true, setFound L x (M.elem σ r i)) σ
    rw [M.laws.elem_eq, Nat.sub_zero]

end

/-- A search that asks for a key is `seek` or `seekOne` with a question that does. -/
theorem find_byKey {what : Search} {c : Test} (h : what.byKey? x c = some q) : ∃ t : Test, t.byKey? x = some q ∧ ∀ (E : Env M) (L : Locals M) vs σ,
    find E L what c x (.ok vs σ) = match what with
      | .one => seekOne E t x vs none L σ
      | _ => seek E t x true vs L σ := by
  cases what with
  | all => cases c with
    | not t => exact ⟨t, h, fun _ _ vs _ => seek_not t vs _ _⟩
    | _ => cases h
  | _ => exact ⟨c, h, fun _ _ _ _ => rfl⟩

theorem lookForKey_eq {what : Search} {c : Test} (hq : what.byKey? x c = some q) (r : Ref) (σ : M.Store) :
    lookForKey E L what x c q r σ = find E L what c x (.ok (M.elems σ r) σ) := by
  unfold lookForKey
  split
  · rfl
  · next k hk =>
    obtain ⟨t, ht, hf⟩ := find_byKey (M := M) hq
    split
    · next σ' hl => rw [(locate_spec hl).1]
    · next σ' hl =>
      rw [(locate_spec hl).1, hf]
      cases what with
      | one => exact (seekOne_locate_none hk ht hl).symm
      | _ => exact (seek_locate hk ht hl).symm
    · next i σ' hl =>
      have hs := (locate_spec hl).1
      subst hs
      split
      · split
        · next σ'' hl' => rw [(locate_spec hl').1]
        · next σ'' hl' => rw [(locate_spec hl').1, hf]; exact (seekOne_locate hk ht hl hl').symm
        · next j σ'' hl' => rw [(locate_spec hl').1, hf]; exact (seekOne_locate hk ht hl hl').symm
      · next hw =>
        rw [hf]
        cases what with
        | one => exact absurd rfl hw
        | _ => exact (seek_locate hk ht hl).symm

/-- spec 011 FR18, spec 002 FR3: compiled code finds the same element, leaves the same store, and fails in the same way. -/
@[csimp] theorem lookFor_eq : @lookFor = @lookForKnowing := by
  funext M E L what x xs c σ₀
  unfold lookForKnowing
  split
  · next r σ he =>
    have go : lookFor E L what x xs c σ₀ = find E L what c x (.ok (M.elems σ r) σ) := by
      show find E L what c x (allElements (elementsOf (eval E L xs σ₀))) = _
      rw [he]; rfl
    rw [go]
    split
    · rfl
    · split
      · rfl
      · next hq => exact (lookForKey_eq hq r σ).symm
  · rfl

theorem lookForFirstKey_eq {c : Test} (hq : c.byKey? x = some q) (rest : Nat) (r : Ref) (σ : M.Store) :
    lookForFirstKey E L x rest c q r σ = withLeft rest (.rest []) (seekFirst E c x (M.elems σ r) L σ) := by
  unfold lookForFirstKey
  split
  · rfl
  · next k hk =>
    split
    · next σ' hl => rw [(locate_spec hl).1]
    · next i σ' hl => rw [(locate_spec hl).1, seekFirst_locate hk hq hl]; rfl
    · next σ' hl => rw [(locate_spec hl).1, seekFirst_locate hk hq hl]; rfl

/-- spec 011 FR18, spec 002 FR3: the same of a loop that ends with the first element for which its question is answered with yes. -/
@[csimp] theorem lookForFirst_eq : @lookForFirst = @lookForFirstKnowing := by
  funext M E L x rest xs c σ₀
  unfold lookForFirstKnowing
  split
  · next r σ he =>
    have go : lookForFirst E L x rest xs c σ₀ = withLeft rest (.rest []) (seekFirst E c x (M.elems σ r) L σ) := by
      show goToFirst E L c x rest (elementsOf (eval E L xs σ₀)) = _
      rw [he]; rfl
    rw [go]
    split
    · rfl
    · split
      · rfl
      · next hq => exact (lookForFirstKey_eq hq rest r σ).symm
  · rfl

end Ecma.Machine
