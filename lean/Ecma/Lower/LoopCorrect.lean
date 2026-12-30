import Ecma.Lower.Alg
import Ecma.Machine.Goes

/-!
# Loops that ask one question

"For each Record _p_ of _M_.[[MapData]], do: if _p_.[[Key]] is not ~empty~ and SameValue(_p_.[[Key]], _key_) is *true*, return _p_.[[Value]]". The body
of every fourth loop of ES2026 is one "if" whose condition calls nothing. Lowering has one instruction for it, `nextSuch`, which goes on to the next
element for which the condition holds (`Lower.eachSuch`), where a loop takes four steps for every element (`Lower.eachLeft`).

Here are both pieces of code side by side. From the same locals and store they come to the same place with the same locals and store: to what is done
when the condition holds, or to what is behind the loop; or both stop, with the same fault at the same step of the text (`such_is_each`). There is no
condition about the question: it can read whatever it likes and change the store. And lowering has the question right, and the code of what is done then
(`question_is_the_body`).
-/

namespace Ecma.Lower

open Notation (StepPath)
open Machine

variable {M : Model} {H : HostOps M} {P : Program} {cx : List Ref} {ag : Ref} {a : AlgId} {pc : Nat} {p d : StepPath} {dst : Nat}
  {below : List (Frame M.toSorts)} {x r : Nat} {t : Test} {yes : List Op}

/-! ## The code of a piece -/

/-- The code of an algorithm at the position `pc` is this. -/
def Has (P : Program) (a : AlgId) (pc : Nat) (code : List Op) : Prop :=
  ∀ i l, (linesOf code)[i]? = some l → fetch P a (pc + i) = some l

theorem Has.at {code : List Op} (h : Has P a pc code) (i : Nat) {l : Line} (hl : (linesOf code)[i]? = some l) : fetch P a (pc + i) = some l :=
  h i l hl

/-- The code of "if `t`, then `yes`", as the body of a loop. -/
def asked (d : StepPath) (t : Test) (yes : List Op) : List Op := ops d [.branch t yes.length] ++ yes

theorem length_linesOf : ∀ os : List Op, (linesOf os).length = os.length
  | [] => rfl
  | .line _ :: os | .break_ _ :: os | .continue_ _ :: os => congrArg (· + 1) (length_linesOf os)

theorem length_inLoop : ∀ (n : Nat) (os : List Op), (inLoop n os).length = os.length
  | _, [] => rfl
  | n, .line _ :: os | n, .break_ _ :: os | n, .continue_ _ :: os => congrArg (· + 1) (length_inLoop (n - 1) os)

theorem linesOf_append : ∀ os os' : List Op, linesOf (os ++ os') = linesOf os ++ linesOf os'
  | [], _ => rfl
  | .line _ :: os, os' | .break_ _ :: os, os' | .continue_ _ :: os, os' => congrArg (_ :: ·) (linesOf_append os os')

theorem lines_each : linesOf (eachLeft p x r (asked d t yes)) =
    ⟨p, .next x r (yes.length + 2)⟩ :: ⟨d, .branch t yes.length⟩ :: (linesOf (inLoop yes.length yes) ++ [⟨p, .loop (yes.length + 2)⟩]) := by
  simp only [eachLeft, loopOf, asked, ops, List.nil_append, List.cons_append, List.length_cons, List.length_nil, linesOf, inLoop,
    linesOf_append, Nat.add_sub_cancel]
  simp only [Nat.add_comm, Nat.add_left_comm, Nat.zero_add]

theorem lines_such : linesOf (eachSuch p d x r t yes) =
    ⟨d, .nextSuch x r t (yes.length + 1)⟩ :: (linesOf (inLoop yes.length yes) ++ [⟨p, .loop (yes.length + 1)⟩]) := by
  simp only [eachSuch, ops, List.cons_append, List.nil_append, linesOf, linesOf_append]

/-! ## Where the loop comes to -/

/-- The run stops at the next step, at the step `s` of the algorithm `a`, for this reason. -/
def StopsAt (P : Program) (H : HostOps M) (cx : List Ref) (ag : Ref) (a : AlgId) (s : StepPath) (why : Fault) (pc : Nat) (L : Locals M) (dst : Nat)
    (below : List (Frame M.toSorts)) (σ σ' : M.Store) : Prop :=
  ∀ h m, Machine.step P H ⟨.alg a pc L dst :: below, cx, ag, σ, h, m⟩ =
    seenByProgram P (m + 1) (.stop (why.stop a s) ⟨.alg a pc L dst :: below, cx, ag, σ', h, m + 1⟩)

section
variable (H)
/-- What the loop does while the other one looks at `most` elements in one step: the same, element by element. `s` is where the text has the fault:
at the question, or at the loop when it goes over something that is no List. -/
theorem each_does (hc : Has P a pc (eachLeft p x r (asked d t yes))) (cx : List Ref) (ag : Ref) (dst : Nat) (below : List (Frame M.toSorts)) :
    ∀ (most : Nat) (L : Locals M) (σ : M.Store), match seekNext ⟨P, below, cx, ag⟩ t x r most L σ with
      | .ok (.found, L') σ' => ∃ k, GoesTo P H cx ag k (.alg a pc L dst :: below) σ (.alg a (pc + 2) L' dst :: below) σ'
      | .ok (.nothing, L') σ' => ∃ k, GoesTo P H cx ag k (.alg a pc L dst :: below) σ (.alg a (pc + 3 + yes.length) L' dst :: below) σ'
      | .ok (.more, L') σ' => ∃ k, GoesTo P H cx ag k (.alg a pc L dst :: below) σ (.alg a pc L' dst :: below) σ'
      | .fail why σ' => ∃ k pc' L₁ σ₁ s, (s = p ∨ s = d) ∧ GoesTo P H cx ag k (.alg a pc L dst :: below) σ (.alg a pc' L₁ dst :: below) σ₁ ∧
        StopsAt P H cx ag a s why pc' L₁ dst below σ₁ σ' := by
  have hnext : fetch P a pc = some ⟨p, .next x r (yes.length + 2)⟩ := hc.at 0 (by rw [lines_each]; rfl)
  have hbranch : fetch P a (pc + 1) = some ⟨d, .branch t yes.length⟩ := hc.at 1 (by rw [lines_each]; rfl)
  have hloop : fetch P a (pc + (2 + yes.length)) = some ⟨p, .loop (yes.length + 2)⟩ := hc.at (2 + yes.length) (by
    rw [lines_each, Nat.add_comm 2]
    simp only [List.getElem?_cons_succ]
    rw [List.getElem?_append_right (by rw [length_linesOf, length_inLoop]; exact Nat.le_refl _), length_linesOf, length_inLoop, Nat.sub_self]; rfl)
  intro most
  induction most with
  | zero => exact fun L σ => ⟨0, .refl _⟩
  | succ most ih =>
    intro L σ
    unfold seekNext
    cases hv : (local? L r).visit with
    | none => exact ⟨0, pc, L, σ, p, .inl rfl, .refl _, fun h m => by rw [step_at hnext]; simp only [exec, nextOf, hv]; rfl⟩
    | some o => cases o with
      | none =>
        have go := goes_past (H := H) (σ := σ) (cx := cx) (ag := ag) (dst := dst) (below := below) hnext hv
        exact ⟨1, by rwa [show pc + 1 + (yes.length + 2) = pc + 3 + yes.length by omega] at go⟩
      | some vw =>
        obtain ⟨v, w⟩ := vw
        have go₁ := goes_next (H := H) (σ := σ) (cx := cx) (ag := ag) (dst := dst) (below := below) hnext hv
        show match (match test ⟨P, below, cx, ag⟩ (setLocal (setLocal L r w) x v) t σ with
          | .ok true σ => .ok (.found, setLocal (setLocal L r w) x v) σ
          | .ok false σ => seekNext ⟨P, below, cx, ag⟩ t x r most (setLocal (setLocal L r w) x v) σ
          | .fail why σ => .fail why σ : Res M (Sought × Locals M)) with
        | .ok (.found, L') σ' => _
        | .ok (.nothing, L') σ' => _
        | .ok (.more, L') σ' => _
        | .fail why σ' => _
        cases ht : test ⟨P, below, cx, ag⟩ (setLocal (setLocal L r w) x v) t σ with
        | fail why σ' =>
          exact ⟨1, pc + 1, _, σ, d, .inr rfl, go₁, fun h m => by rw [step_at hbranch]; simp only [exec, ht]; rfl⟩
        | ok b σ₁ => cases b with
          | true => exact ⟨1 + 1, go₁.trans (goes_yes hbranch ht)⟩
          | false =>
            have go₂ := goes_no (H := H) (dst := dst) hbranch ht
            rw [show pc + 1 + 1 + yes.length = pc + (2 + yes.length) by omega] at go₂
            have go₃ := goes_loop (H := H) (σ := σ₁) (cx := cx) (ag := ag) (L := setLocal (setLocal L r w) x v) (dst := dst) (below := below) hloop
            rw [show pc + (2 + yes.length) - (yes.length + 2) = pc by omega] at go₃
            have go := (go₁.trans go₂).trans go₃
            have h := ih (setLocal (setLocal L r w) x v) σ₁
            show match seekNext ⟨P, below, cx, ag⟩ t x r most (setLocal (setLocal L r w) x v) σ₁ with
              | .ok (.found, L') σ' => _
              | .ok (.nothing, L') σ' => _
              | .ok (.more, L') σ' => _
              | .fail why σ' => _
            cases hs : seekNext ⟨P, below, cx, ag⟩ t x r most (setLocal (setLocal L r w) x v) σ₁ with
            | ok o σ' =>
              obtain ⟨o, L'⟩ := o
              rw [hs] at h
              cases o <;> (obtain ⟨k, h⟩ := h; exact ⟨_, go.trans h⟩)
            | fail why σ' =>
              rw [hs] at h
              obtain ⟨k, pc', L₁, σ₂, s, hs, h₁, h₂⟩ := h
              exact ⟨_, pc', L₁, σ₂, s, hs, go.trans h₁, h₂⟩

/-- spec 002 FR3, spec 011 FR4: `nextSuch` does what the loop does that asks the question of one element after the other. `P` has the loop at `pc`, and
`P'` has `nextSuch` at `pc'`. After its one step the run of `P` comes to the same place, with the same locals and the same store: to what is done when
the condition holds, to what is behind the loop, or back to its start with fewer elements left. When the step has a fault, the loop comes to the same
one, at a step of the same text. For every question, List, store, model, host and budget. -/
theorem such_is_each {P' : Program} {a' : AlgId} {pc' : Nat} (hloop : Has P a pc (eachLeft p x r (asked d t yes)))
    (hsuch : Has P' a' pc' (eachSuch p d x r t yes)) (same : ∀ (L : Locals M) (σ : M.Store),
      test ⟨P', below, cx, ag⟩ L t σ = test ⟨P, below, cx, ag⟩ L t σ) (L : Locals M) (σ : M.Store) :
    (∃ (o : Sought) (L' : Locals M) (σ' : M.Store) (k : Nat), GoesTo P' H cx ag 1 (.alg a' pc' L dst :: below) σ
        (.alg a' (match o with | .found => pc' + 1 | .nothing => pc' + 2 + yes.length | .more => pc') L' dst :: below) σ' ∧
      GoesTo P H cx ag k (.alg a pc L dst :: below) σ
        (.alg a (match o with | .found => pc + 2 | .nothing => pc + 3 + yes.length | .more => pc) L' dst :: below) σ') ∨
    ∃ why σ' k pc₁ L₁ σ₁ s, (s = p ∨ s = d) ∧ StopsAt P' H cx ag a' d why pc' L dst below σ σ' ∧
      GoesTo P H cx ag k (.alg a pc L dst :: below) σ (.alg a pc₁ L₁ dst :: below) σ₁ ∧ StopsAt P H cx ag a s why pc₁ L₁ dst below σ₁ σ' := by
  have hs : fetch P' a' pc' = some ⟨d, .nextSuch x r t (yes.length + 1)⟩ := hsuch.at 0 (by rw [lines_such]; rfl)
  have seek : ∀ (most : Nat) (L : Locals M) (σ : M.Store),
      seekNext ⟨P', below, cx, ag⟩ t x r most L σ = seekNext ⟨P, below, cx, ag⟩ t x r most L σ := fun most => by
    induction most with
    | zero => exact fun _ _ => rfl
    | succ most ih => intro L σ; simp only [seekNext, same, ih]
  have h := each_does H hloop cx ag dst below mostInAStep L σ
  cases hq : seekNext ⟨P, below, cx, ag⟩ t x r mostInAStep L σ with
  | ok o σ' =>
    obtain ⟨o, L'⟩ := o
    rw [hq] at h
    have go := goes_such (H := H) (dst := dst) hs ((seek ..).trans hq)
    refine .inl ⟨o, L', σ', ?_⟩
    cases o <;> (obtain ⟨k, h⟩ := h; refine ⟨k, ?_, h⟩)
    · exact go
    · rwa [show pc' + 2 + yes.length = pc' + 1 + (yes.length + 1) by omega]
    · exact go
  | fail why σ' =>
    rw [hq] at h
    obtain ⟨k, pc₁, L₁, σ₁, s, hs', h₁, h₂⟩ := h
    refine .inr ⟨why, σ', k, pc₁, L₁, σ₁, s, hs', fun h m => ?_, h₁, h₂⟩
    rw [step_at hs]; simp only [exec, seek, hq]; rfl

/-- What is done when the condition holds is the same code in both, and the jumps out of it and to the next round go to the same places: behind the
loop, or to the instruction that goes back to its start. -/
theorem same_code_when_found {P' : Program} {a' : AlgId} {pc' : Nat} (hloop : Has P a pc (eachLeft p x r (asked d t yes)))
    (hsuch : Has P' a' pc' (eachSuch p d x r t yes)) :
    (∀ i l, (linesOf (inLoop yes.length yes))[i]? = some l → fetch P a (pc + 2 + i) = some l ∧ fetch P' a' (pc' + 1 + i) = some l) ∧
    fetch P a (pc + 2 + yes.length) = some ⟨p, .loop (yes.length + 2)⟩ ∧ fetch P' a' (pc' + 1 + yes.length) = some ⟨p, .loop (yes.length + 1)⟩ := by
  have len : (linesOf (inLoop yes.length yes)).length = yes.length := by rw [length_linesOf, length_inLoop]
  refine ⟨fun i l hl => ⟨?_, ?_⟩, ?_, ?_⟩
  · rw [Nat.add_assoc, Nat.add_comm 2]
    refine hloop.at (i + 2) ?_
    rw [lines_each]; simp only [List.getElem?_cons_succ]
    rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 hl).1]; exact hl
  · rw [Nat.add_assoc, Nat.add_comm 1]
    refine hsuch.at (i + 1) ?_
    rw [lines_such]; simp only [List.getElem?_cons_succ]
    rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 hl).1]; exact hl
  · rw [Nat.add_assoc, Nat.add_comm 2]
    refine hloop.at (yes.length + 2) ?_
    rw [lines_each]; simp only [List.getElem?_cons_succ]
    rw [List.getElem?_append_right (by rw [len]; exact Nat.le_refl _), len, Nat.sub_self]; rfl
  · rw [Nat.add_assoc, Nat.add_comm 1]
    refine hsuch.at (yes.length + 1) ?_
    rw [lines_such]; simp only [List.getElem?_cons_succ]
    rw [List.getElem?_append_right (by rw [len]; exact Nat.le_refl _), len, Nat.sub_self]; rfl
end

/-- spec 011 FR4: when lowering finds a question in the code of a loop's body, that code is "if `t`, then `yes`". So the loop that `such_is_each`
speaks of is the one with this body. -/
theorem question_is_the_body : ∀ {body : List Op} {d t yes}, question? body = some (d, t, yes) → body = asked d t yes
  | .line ⟨_, .branch _ skip⟩ :: os, _, _, _, h => by
    simp only [question?] at h
    split at h
    · next hs => cases h; rw [Nat.eq_of_beq_eq_true hs]; rfl
    · cases h

/-! ## A loop that ends with the first element

"For each …, do: if _p_.[[Key]] is …, return _p_.[[Value]]". When what is done with an element returns, it is done with the first one for which the
question is answered with yes, and one step can go there (`Instr.first`). The model may know where that is without going through the List
(`Ecma.Machine.lookForFirst_eq`). Only the local with the elements that are left is another one then, and nothing reads it (`goesToFirst`). -/

/-- What a "For each" step visits in a value: these elements, and what is left of it after them. -/
inductive Visits : Value M → List (Value M) → Value M → Prop where
  | nil {v} (h : v.visit = some none) : Visits v [] v
  | cons {v u w vs left} (h : v.visit = some (some (u, w))) (hw : Visits w vs left) : Visits v (u :: vs) left

theorem visits_itemsOf {v : Value M} : (∃ vs left, itemsOf v = some (vs, left) ∧ Visits v vs left) ∨ itemsOf v = none ∧ v.visit = none := by
  cases v with
  | rest vs =>
    refine .inl ⟨vs, _, rfl, ?_⟩
    induction vs with
    | nil => exact .nil rfl
    | cons v vs ih => exact .cons rfl ih
  | interval a n d =>
    refine .inl ⟨_, _, rfl, ?_⟩
    induction n generalizing a with
    | zero => cases d with
      | true => rw [show a - ((0 : Nat) : Int) = a from Int.sub_zero a]; exact .nil rfl
      | false => rw [show a + ((0 : Nat) : Int) = a from Int.add_zero a]; exact .nil rfl
    | succ n ih =>
      refine .cons rfl ?_
      have := ih (Val.after d a)
      cases d with
      | true => rwa [show Val.after true a - (n : Int) = a - ((n + 1 : Nat) : Int) by unfold Val.after; simp only; omega] at this
      | false => rwa [show Val.after false a + (n : Int) = a + ((n + 1 : Nat) : Int) by unfold Val.after; simp only; omega] at this
  | _ => exact .inr ⟨rfl, rfl⟩

/-- Locals are the same when each of them is. -/
theorem locals_ext {L L' : Locals M} (hs : L.size = L'.size) (h : ∀ i, local? L i = local? L' i) : L = L' := by
  apply Array.ext hs
  intro i hi hi'
  have := h i
  simp only [local?_eq, localAt] at this
  simpa [hi, hi'] using this

theorem _root_.Ecma.Machine.SameBut.eq_set {L L' : Locals M} (h : SameBut r L L') (hr : r < L.size) : L = setLocal L' r (local? L r) := by
  refine locals_ext (by rw [size_setLocal, h.1]) fun i => ?_
  by_cases hi : i = r
  · subst hi; rw [local?_same _ (h.1 ▸ hr)]
  · rw [local?_apart _ (Ne.symm hi)]; exact h.2 i hi

/-- What `seekNext` gives where going through all of the elements gives this, with the same locals but for `r`, which has `left` at the end. -/
def Follows (r : Nat) (left : Value M) (all : Res M (Bool × Locals M)) (next : Res M (Sought × Locals M)) : Prop :=
  match all with
  | .ok (true, L₀) σ => ∃ L, next = .ok (.found, L) σ ∧ SameBut r L L₀
  | .ok (false, L₀) σ => ∃ L, next = .ok (.nothing, L) σ ∧ L = setLocal L₀ r left
  | .fail why σ => next = .fail why σ

theorem seekNext_seekFirst {E : Env M} (hx : x ≠ r) (ht : t.reads r = false) {v left : Value M} {vs : List (Value M)} (hv : Visits v vs left) :
    ∀ (most : Nat) (L L₀ : Locals M) (σ : M.Store), vs.length < most → r < L.size → SameBut r L L₀ → local? L r = v →
      Follows r left (seekFirst E t x vs L₀ σ) (seekNext E t x r most L σ) := by
  induction hv with
  | nil h => exact fun
    | 0, _, _, _, hm, _, _, _ => absurd hm (Nat.not_lt_zero _)
    | most + 1, L, L₀, σ, _, hr, hs, hl => ⟨L, by unfold seekNext; rw [hl, h], by rw [← hl]; exact hs.eq_set hr⟩
  | cons h _ ih => exact fun
    | 0, _, _, _, hm, _, _, _ => absurd hm (Nat.not_lt_zero _)
    | most + 1, L, L₀, σ, hm, hr, hs, hl => by
      rename_i v u w vs left _
      have hs' : SameBut r (setLocal (setLocal L r w) x u) (setLocal L₀ x u) := by
        refine SameBut.set ⟨by rw [size_setLocal]; exact hs.1, fun i hi => ?_⟩ x u
        rw [local?_apart w (Ne.symm hi)]; exact hs.2 i hi
      have hr' : r < (setLocal (setLocal L r w) x u).size := by rw [size_setLocal, size_setLocal]; exact hr
      have hl' : local? (setLocal (setLocal L r w) x u) r = w := by
        rw [local?_apart u hx, local?_same w hr]
      have hn : seekNext E t x r (most + 1) L σ = match test E (setLocal (setLocal L r w) x u) t σ with
          | .ok true σ => .ok (.found, setLocal (setLocal L r w) x u) σ
          | .ok false σ => seekNext E t x r most (setLocal (setLocal L r w) x u) σ
          | .fail why σ => .fail why σ := by
        show (match (local? L r).visit with
          | some (some (v, rest)) => match test E (setLocal (setLocal L r rest) x v) t σ with
            | .ok true σ => .ok (.found, setLocal (setLocal L r rest) x v) σ
            | .ok false σ => seekNext E t x r most (setLocal (setLocal L r rest) x v) σ
            | .fail why σ => .fail why σ
          | some none => .ok (.nothing, L) σ
          | none => .fail (.stuck n%"not a List") σ : Res M (Sought × Locals M)) = _
        rw [hl, h]
      rw [hn, seekFirst_cons, test_same hs' t σ ht]
      cases test E (setLocal L₀ x u) t σ with
      | fail why σ' => exact rfl
      | ok b σ' => cases b with
        | true => exact ⟨_, rfl, hs'⟩
        | false => exact ih most _ _ σ' (Nat.lt_of_succ_lt_succ hm) hr' hs' hl'

/-- An instruction, and the code behind it. -/
theorem Has.cons {l : Line} {os : List Op} (h : Has P a pc (.line l :: os)) : fetch P a pc = some l ∧ Has P a (pc + 1) os :=
  ⟨h 0 l rfl, fun i l' hl => by have := h (i + 1) l' hl; rwa [show pc + (i + 1) = pc + 1 + i by omega] at this⟩

section
variable {a' : AlgId} {pc' : Nat} {xs : Exp} (hloop : Has P a pc (ops p [.eval r (.elements xs)] ++ eachLeft p x r (asked d t yes)))
  (hfirst : Has P a' pc' (toFirst d x r xs t yes)) (h : goesToFirst x r t yes = true)
include hloop hfirst h

variable (H) in
/-- spec 002 FR3, spec 011 FR4, FR18: `first` does what the loop does that asks the question of one element after the other, in no more steps. `P` has
both, at two places. From the same locals and store, after its one step `first` is where the loop comes to: at what is done with the element, with the
same locals but for the elements that are left, or behind the loop with the same locals. When it has a fault, the loop comes to the same one, at a
step of the same text. For every List, store, model, host and budget. -/
theorem first_is_each (L : Locals M) (hr : r < L.size) (σ : M.Store) :
    (∃ L₁ L₂ σ' k, GoesTo P H cx ag 1 (.alg a' pc' L dst :: below) σ (.alg a' (pc' + 1) L₂ dst :: below) σ' ∧
      GoesTo P H cx ag (1 + k) (.alg a pc L dst :: below) σ (.alg a (pc + 3) L₁ dst :: below) σ' ∧ SameBut r L₁ L₂) ∨
    (∃ L' σ' k, GoesTo P H cx ag 1 (.alg a' pc' L dst :: below) σ (.alg a' (pc' + 1 + yes.length) L' dst :: below) σ' ∧
      GoesTo P H cx ag (1 + k) (.alg a pc L dst :: below) σ (.alg a (pc + 4 + yes.length) L' dst :: below) σ') ∨
    ∃ why σ' k pc₁ L₁ σ₁ s, (s = p ∨ s = d) ∧ StopsAt P H cx ag a' d why pc' L dst below σ σ' ∧
      GoesTo P H cx ag k (.alg a pc L dst :: below) σ (.alg a pc₁ L₁ dst :: below) σ₁ ∧ StopsAt P H cx ag a s why pc₁ L₁ dst below σ₁ σ' := by
  obtain ⟨heval, hloop⟩ : _ ∧ Has P a (pc + 1) (eachLeft p x r (asked d t yes)) := Has.cons hloop
  have hf : fetch P a' pc' = some ⟨d, .first x r xs t yes.length⟩ := (Has.cons hfirst).1
  obtain ⟨hx, ht⟩ : x ≠ r ∧ t.reads r = false := by
    unfold goesToFirst at h
    split at h
    · rw [Bool.and_eq_true, Bool.and_eq_true] at h
      exact ⟨fun e => (by have := h.1.1; subst e; rw [Nat.beq_refl] at this; cases this), by simpa using h.1.2⟩
    · cases h
  -- the elements
  cases he : eval ⟨P, below, cx, ag⟩ L (.elements xs) σ with
  | fail why σ' =>
    refine .inr (.inr ⟨why, σ', 0, pc, L, σ, p, .inl rfl, fun h m => ?_, .refl _, fun h m => ?_⟩)
    · rw [step_at hf]; simp only [exec, lookForFirst, he]; rfl
    · rw [step_at heval]; simp only [exec, he]; rfl
  | ok v σ₁ =>
    have go₁ := goes_eval (H := H) (dst := dst) heval he
    rcases visits_itemsOf (v := v) with ⟨vs, left, hi, hv⟩ | ⟨hi, hv⟩
    case inr =>
      -- no List
      refine .inr (.inr ⟨.stuck n%"not a List", σ₁, 1, pc + 1, _, σ₁, p, .inl rfl, fun h m => ?_, go₁, fun h m => ?_⟩)
      · rw [step_at hf]; simp only [exec, lookForFirst, he, goToFirst, hi]; rfl
      · have hnext : fetch P a (pc + 1) = some ⟨p, .next x r (yes.length + 2)⟩ := hloop.at 0 (by rw [lines_each]; rfl)
        rw [step_at hnext]; simp only [exec, nextOf, local?_same v hr, hv]; rfl
    have hfind : lookForFirst ⟨P, below, cx, ag⟩ L x r xs t σ = withLeft r left (seekFirst ⟨P, below, cx, ag⟩ t x vs L σ₁) := by
      simp only [lookForFirst, he, goToFirst, hi]
    have does := each_does H hloop cx ag dst below (vs.length + 1) (setLocal L r v) σ₁
    have follows := seekNext_seekFirst (E := ⟨P, below, cx, ag⟩) hx ht hv (vs.length + 1) (setLocal L r v) L σ₁ (Nat.lt_succ_self _)
      (by rw [size_setLocal]; exact hr) ⟨by rw [size_setLocal], fun i hi => local?_apart v (Ne.symm hi)⟩ (local?_same v hr)
    cases hs : seekFirst ⟨P, below, cx, ag⟩ t x vs L σ₁ with
    | fail why σ' =>
      rw [hs] at follows hfind
      rw [show seekNext ⟨P, below, cx, ag⟩ t x r (vs.length + 1) (setLocal L r v) σ₁ = .fail why σ' from follows] at does
      obtain ⟨k, pc₁, L₁, σ₂, s, hs', h₁, h₂⟩ := does
      refine .inr (.inr ⟨why, σ', 1 + k, pc₁, L₁, σ₂, s, hs', fun h m => ?_, go₁.trans h₁, h₂⟩)
      rw [step_at hf]; simp only [exec, hfind]; rfl
    | ok o σ' =>
      obtain ⟨found, L₀⟩ := o
      rw [hs] at follows hfind
      have go := goes_first (H := H) (dst := dst) hf (show lookForFirst ⟨P, below, cx, ag⟩ L x r xs t σ = .ok (found, setLocal L₀ r left) σ' from hfind)
      cases found with
      | true =>
        obtain ⟨L', hn, hb⟩ := follows
        rw [hn] at does
        obtain ⟨k, h₁⟩ := does
        exact .inl ⟨L', _, σ', k, go, go₁.trans h₁,
          ⟨by rw [size_setLocal]; exact hb.1, fun i hi => by rw [local?_apart left (Ne.symm hi)]; exact hb.2 i hi⟩⟩
      | false =>
        obtain ⟨L', hn, hb⟩ := follows
        rw [hn] at does
        obtain ⟨k, h₁⟩ := does
        subst hb
        rw [show pc + 1 + 3 + yes.length = pc + 4 + yes.length by omega] at h₁
        exact .inr (.inl ⟨_, σ', k, go, go₁.trans h₁⟩)

end

/-- The first instruction of code that returns, when more comes behind it, only goes on to the next one. -/
theorem returnsWithout_cons {l : Line} {o : Op} {os : List Op} (h : returnsWithout r (.line l :: o :: os) = true) :
    goesOnWithout r l.instr = true ∧ returnsWithout r (o :: os) = true := by
  have he : returnsWithout r (.line l :: o :: os) = (goesOnWithout r l.instr && returnsWithout r (o :: os)) := by
    obtain ⟨_, i⟩ := l
    cases i <;> rfl
  rwa [he, Bool.and_eq_true] at h

/-- No jump is in the code that returns, so it stands in a loop as it is. -/
theorem inLoop_returns (r : Nat) : ∀ {yes : List Op}, returnsWithout r yes = true → ∀ n, inLoop n yes = yes
  | [], h, _ => by cases h
  | .break_ _ :: _, h, _ | .continue_ _ :: _, h, _ => by cases h
  | .line _ :: [], _, _ => rfl
  | .line l :: _ :: _, h, n => congrArg (Op.line l :: ·) (inLoop_returns r (returnsWithout_cons h).2 (n - 1))

/-- The step that `first` goes to when there is such an element, and that the loop goes to, is the same code: `yes`. Behind it is what comes after the
loop. -/
theorem same_code_when_first {xs : Exp} {a' : AlgId} {pc' : Nat} (hloop : Has P a pc (ops p [.eval r (.elements xs)] ++ eachLeft p x r (asked d t yes)))
    (hfirst : Has P a' pc' (toFirst d x r xs t yes)) (h : goesToFirst x r t yes = true) :
    returnsWithout r yes = true ∧ Has P a (pc + 3) yes ∧ Has P a' (pc' + 1) yes := by
  have hy : returnsWithout r yes = true := by
    unfold goesToFirst at h
    split at h
    · rw [Bool.and_eq_true] at h; exact h.2
    · cases h
  refine ⟨hy, fun i l hl => ?_, (Has.cons hfirst).2⟩
  obtain ⟨_, hloop⟩ : _ ∧ Has P a (pc + 1) (eachLeft p x r (asked d t yes)) := Has.cons hloop
  have := hloop (i + 2) l (by
    rw [lines_each, inLoop_returns r hy]; simp only [List.getElem?_cons_succ]
    rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 hl).1]; exact hl)
  rwa [show pc + 1 + (i + 2) = pc + 3 + i by omega] at this

/-- What a step at `pc` of `a` and one at `pc'` of `a'` come to, when they do the same: both go on to their next instruction, with the same context
stack and store and with locals that are the same but for `r`; or they return the same value to what called them; or they stop for the same reason, at
the same step of the text. -/
def Alike (r : Nat) (a : AlgId) (pc : Nat) (a' : AlgId) (pc' dst : Nat) (below : List (Frame M.toSorts)) (ag : Ref) (h : H.State) (k : Nat)
    (one other : StepResult M H) : Prop :=
  (∃ cx σ L L', SameBut r L L' ∧ one = .next ⟨.alg a (pc + 1) L dst :: below, cx, ag, σ, h, k⟩ ∧
    other = .next ⟨.alg a' (pc' + 1) L' dst :: below, cx, ag, σ, h, k⟩) ∨
  (∃ cx v σ, one = returnValue dst below cx ag h k v σ ∧ other = returnValue dst below cx ag h k v σ) ∨
  ∃ cx σ L L' s, (one = .stop (.assertionFailed a s) ⟨.alg a pc L dst :: below, cx, ag, σ, h, k⟩ ∧
      other = .stop (.assertionFailed a' s) ⟨.alg a' pc' L' dst :: below, cx, ag, σ, h, k⟩) ∨
    ∃ why : Fault, one = .stop (why.stop a s) ⟨.alg a pc L dst :: below, cx, ag, σ, h, k⟩ ∧
      other = .stop (why.stop a' s) ⟨.alg a' pc' L' dst :: below, cx, ag, σ, h, k⟩

/-- spec 011 FR18, spec 002 FR3: what is done with the element is the same. Each instruction of the code that returns does the same at both places,
when the locals are the same but for `r`: none of them reads that one, and they are the same but for `r` at the next instruction, too. -/
theorem same_steps_when_first : ∀ {yes : List Op}, returnsWithout r yes = true → ∀ {i : Nat} {l : Line}, (linesOf yes)[i]? = some l →
    ∀ {L L' : Locals M}, SameBut r L L' → ∀ (a : AlgId) (pc : Nat) (a' : AlgId) (pc' dst : Nat) (below : List (Frame M.toSorts)) (cx : List Ref)
      (ag : Ref) (h : H.State) (k : Nat) (σ : M.Store), Alike r a pc a' pc' dst below ag h k
        (exec a pc L dst below cx ag k l.at H h ⟨P, below, cx, ag⟩ σ l.instr)
        (exec a' pc' L' dst below cx ag k l.at H h ⟨P, below, cx, ag⟩ σ l.instr)
  | [], hy, _, _, _, _, _, _ => by cases hy
  | .break_ _ :: _, hy, _, _, _, _, _, _ | .continue_ _ :: _, hy, _, _, _, _, _, _ => by cases hy
  | .line l :: o :: os, hy, i + 1, l', hl, _, _, hs => same_steps_when_first (returnsWithout_cons hy).2 hl hs
  | .line _ :: [], _, i + 1, _, hl, _, _, _ => by cases hl
  | .line ⟨q, ins⟩ :: [], hy, 0, _, hl, L, L', hs => fun a pc a' pc' dst below cx ag h k σ => by
    cases hl
    cases ins with
    | ret e =>
      have he : e.reads r = false := by simpa [returnsWithout] using hy
      simp only [exec, eval_same hs e σ he]
      cases eval ⟨P, below, cx, ag⟩ L' e σ with
      | ok v σ => exact .inr (.inl ⟨cx, v, σ, rfl, rfl⟩)
      | fail why σ => exact .inr (.inr ⟨cx, σ, _, _, q, .inr ⟨why, rfl, rfl⟩⟩)
    | _ => unfold returnsWithout at hy; simp [returnsWithout] at hy
  | .line ⟨q, ins⟩ :: o :: os, hy, 0, _, hl, L, L', hs => fun a pc a' pc' dst below cx ag h k σ => by
    cases hl
    have hi := (returnsWithout_cons hy).1
    have fails (cx : List Ref) (σ : M.Store) (L L' : Locals M) (why : Fault) : Alike r a pc a' pc' dst below ag h k
        (stopHere a pc L dst below cx ag h k q why σ : StepResult M H) (stopHere a' pc' L' dst below cx ag h k q why σ) :=
      .inr (.inr ⟨cx, σ, L, L', q, .inr ⟨why, rfl, rfl⟩⟩)
    have fails' (cx : List Ref) (σ : M.Store) (L L' : Locals M) : Alike r a pc a' pc' dst below ag h k
        (assertionFailed a pc L dst below cx ag h k q σ : StepResult M H) (assertionFailed a' pc' L' dst below cx ag h k q σ) :=
      .inr (.inr ⟨cx, σ, L, L', q, .inl ⟨rfl, rfl⟩⟩)
    cases ins with
    | eval d e =>
      have he : e.reads r = false := by simpa [goesOnWithout] using hi
      simp only [exec, eval_same hs e σ he]
      cases eval ⟨P, below, cx, ag⟩ L' e σ with
      | ok v σ => exact .inl ⟨cx, σ, _, _, hs.set d v, rfl, rfl⟩
      | fail why σ => exact fails ..
    | setField o f e =>
      have he : Exp.anyReads r [o, e] = false := by simpa [goesOnWithout] using hi
      simp only [exec, evalAll_same hs [o, e] σ he]
      unfold putInField
      split
      · exact .inl ⟨cx, _, _, _, hs, rfl, rfl⟩
      · split
        · exact .inl ⟨cx, _, _, _, hs, rfl, rfl⟩
        · exact fails ..
      · exact fails ..
      · exact fails ..
    | act act args =>
      have he : Exp.anyReads r args = false := by simpa [goesOnWithout] using hi
      simp only [exec, evalArgs_same hs args σ he]
      unfold actOn
      split
      · unfold acted
        split
        · exact .inl ⟨_, _, _, _, hs, rfl, rfl⟩
        · exact fails ..
      · exact fails ..
    | assert t =>
      have ht : t.reads r = false := by simpa [goesOnWithout] using hi
      simp only [exec, test_same hs t σ ht]
      unfold assertThat
      split
      · exact .inl ⟨cx, _, _, _, hs, rfl, rfl⟩
      · exact fails' ..
      · exact fails ..
    | search what d x xs t =>
      have ht : xs.reads r = false ∧ t.reads r = false := by simpa [goesOnWithout] using hi
      simp only [exec, lookFor_same hs what x ht.1 ht.2 σ]
      unfold searched
      split
      · next found _ _ =>
        split
        · refine .inl ⟨cx, _, _, _, SameBut.set ?_ d _, rfl, rfl⟩
          cases found with
          | none => exact hs
          | some v => exact hs.set x v
        · exact fails' ..
      · exact fails ..
    | _ => cases hi

/-- spec 011 FR4: the code of a "For each" step is the loop that `first_is_each` speaks of, or `first` when it goes to one element. -/
theorem forEachOf_first {xs : Exp} {body : List Op} {d t yes} (hx : elementsOf xs = .elements xs) (hq : question? body = some (d, t, yes))
    (h : goesToFirst x r t yes = true) : forEachOf p x r xs body = toFirst d x r xs t yes ∧
      ops p [.eval r (elementsOf xs)] ++ eachLeft p x r body = ops p [.eval r (.elements xs)] ++ eachLeft p x r (asked d t yes) := by
  refine ⟨?_, by rw [hx, question_is_the_body hq]⟩
  unfold forEachOf
  rw [hx, hq]
  simp only [h]

/-! ## Calls that a search makes once

"any element of the LexicallyDeclaredNames of |StatementList| also occurs in the VarDeclaredNames of |StatementList|" (§14.2.1) speaks of two Lists.
One can go through the first and ask for the second for each of its elements (`searchEach`), or ask for the second once and then look for a common
element (`searchOnce`). When a call gives a List with the same elements however often it is made, both have the same answer. -/

/-- The code of a condition comes to its end whenever the store is one of `I`, and leaves it one; it changes only the locals in `used`; and then the
condition is true for exactly those of `vs` that `is` says yes to. -/
def Asks (P : Program) (H : HostOps M) (cx : List Ref) (ag : Ref) (a : AlgId) (dst : Nat) (below : List (Frame M.toSorts)) (used : Nat → Prop)
    (I : M.Store → Prop) (vs : List (Value M)) (is : Value M → Bool) (x pc : Nat) (cond : Piece Test) : Prop :=
  ∀ L σ, I σ → ∃ k L' σ', GoesTo P H cx ag k (.alg a pc L dst :: below) σ (.alg a (pc + cond.code.length) L' dst :: below) σ' ∧ I σ' ∧
    L'.size = L.size ∧ (∀ i, ¬used i → local? L' i = local? L i) ∧
    ∀ v ∈ vs, test ⟨P, below, cx, ag⟩ (setLocal L' x v) cond.result σ' = .ok (is v) σ'

/-- A run comes to the end of some code with the answer in the local `t`: whether one of `vs` is among those that `is` says yes to. Then `x` has the
first one. Only the locals in `used`, `x`, `rest` and `t` have changed. -/
def Answers (P : Program) (H : HostOps M) (cx : List Ref) (ag : Ref) (a : AlgId) (dst : Nat) (below : List (Frame M.toSorts)) (used : Nat → Prop)
    (I : M.Store → Prop) (vs : List (Value M)) (is : Value M → Bool) (x rest t pc : Nat) (code : List Instr) (L : Locals M) (σ : M.Store) : Prop :=
  ∃ k L' σ', GoesTo P H cx ag k (.alg a pc L dst :: below) σ (.alg a (pc + code.length) L' dst :: below) σ' ∧ I σ' ∧ L'.size = L.size ∧
    local? L' t = .bool (vs.any is) ∧ (∀ v, vs.find? is = some v → local? L' x = v) ∧
    ∀ i, ¬used i → i ≠ x → i ≠ rest → i ≠ t → local? L' i = local? L i

section
variable {used : Nat → Prop} {I : M.Store → Prop} {vs : List (Value M)} {is : Value M → Bool} {rest list j : Nat} {L : Locals M} {σ : M.Store}
  {cond : Piece Test}

/-- The instruction at a place of a piece's code. -/
theorem Has.ops_at {is : List Instr} (h : Has P a pc (ops p is)) (i : Nat) {ins : Instr} (hi : is[i]? = some ins) :
    fetch P a (pc + i) = some ⟨p, ins⟩ := by
  refine h.at i ?_
  have : ∀ (is : List Instr) (i : Nat), is[i]? = some ins → (linesOf (ops p is))[i]? = some ⟨p, ins⟩ := by
    intro is
    induction is with
    | nil => intro i hi; cases hi
    | cons _ is ih => intro i hi; cases i with
      | zero => cases hi; rfl
      | succ i => exact ih i hi
  exact this is i hi

/-- A search over the elements of a List whose condition is `is`, when there is one. -/
theorem lookFor_any {E : Env M} {xs : Exp} {t : Test} (hx : eval E L (.elements xs) σ = .ok (.rest vs) σ)
    (ht : ∀ v ∈ vs, test E (setLocal L x v) t σ = .ok (is v) σ) : lookFor E L .any x xs t σ = .ok (vs.find? is) σ := by
  unfold lookFor
  rw [hx]
  show seek E t x true vs L σ = _
  rw [seek_finds_the_first E t x true is σ vs L ht, show (fun v => is v == true) = is from funext fun v => by cases is v <;> rfl]

theorem find?_isSome_any (is : Value M → Bool) : ∀ vs : List (Value M), (vs.find? is).isSome = vs.any is
  | [] => rfl
  | v :: vs => by
    rw [List.find?_cons, List.any_cons]
    cases is v with
    | true => rfl
    | false => exact find?_isSome_any is vs

theorem eval_local {E : Env M} {l : Nat} {ref : Ref} (hl : local? L l = .list ref) :
    eval E L (.elements (.var l)) σ = .ok (.rest (M.elems σ ref)) σ := by
  show Machine.elementsOf (readLocal (local? L l) σ) = _
  rw [hl]; rfl

/-- `searchOnce` has that answer. -/
theorem once_answers (hc : Has P a pc (ops p (searchOnce x rest j (.var list) cond))) (ha : Asks P H cx ag a dst below used I vs is x (pc + 2) cond)
    (hI : ∀ σ, I σ → M.elems σ r = vs) (hl : local? L list = .list r) (hu : ¬used list) (hx : x < L.size ∧ rest < L.size ∧ j < L.size)
    (hd : list ≠ x ∧ list ≠ rest ∧ x ≠ rest ∧ x ≠ j) (hσ : I σ) :
    Answers P H cx ag a dst below used I vs is x rest j pc (searchOnce x rest j (.var list) cond) L σ := by
  obtain ⟨hx, hr, hj⟩ := hx
  obtain ⟨hlx, hlr, hxr, hxj⟩ := hd
  have len : (searchOnce x rest j (.var list) cond).length = cond.code.length + 5 := by simp [searchOnce]
  have at0 : fetch P a pc = some ⟨p, .eval rest (.elements (.var list))⟩ := hc.ops_at 0 rfl
  have at1 : fetch P a (pc + 1) = some ⟨p, .next x rest (cond.code.length + 2)⟩ := hc.ops_at 1 rfl
  have at2 : fetch P a (pc + 2 + cond.code.length) = some ⟨p, .search .any j x (.var list) cond.result⟩ := by
    have := hc.ops_at (2 + cond.code.length) (ins := .search .any j x (.var list) cond.result) (by simp [searchOnce, Nat.add_comm 2])
    rwa [← Nat.add_assoc] at this
  have at3 : fetch P a (pc + 3 + cond.code.length) = some ⟨p, .jump 1⟩ := by
    have := hc.ops_at (3 + cond.code.length) (ins := .jump 1) (by
      simp only [searchOnce, Nat.add_comm 3, List.cons_append, List.getElem?_cons_succ]
      rw [List.getElem?_append_right (by omega)]; simp)
    rwa [← Nat.add_assoc] at this
  have at4 : fetch P a (pc + 4 + cond.code.length) = some ⟨p, setBool j false⟩ := by
    have := hc.ops_at (4 + cond.code.length) (ins := setBool j false) (by
      simp only [searchOnce, Nat.add_comm 4, List.cons_append, List.getElem?_cons_succ]
      rw [List.getElem?_append_right (by omega)]; simp)
    rwa [← Nat.add_assoc] at this
  have go₀ := goes_eval (H := H) (cx := cx) (ag := ag) (dst := dst) (below := below) (σ := σ) at0 (eval_local (E := ⟨P, below, cx, ag⟩) hl)
  rw [hI σ hσ] at go₀
  cases hvs : vs with
  | nil =>
    subst hvs
    have left : (local? (setLocal L rest (.rest [])) rest).visit = some none := by rw [local?_same _ hr]; rfl
    have go₁ := goes_past (H := H) (σ := σ) (cx := cx) (ag := ag) (dst := dst) (below := below) at1 left
    rw [show pc + 1 + 1 + (cond.code.length + 2) = pc + 4 + cond.code.length by omega] at go₁
    have go₂ := goes_eval (H := H) (cx := cx) (ag := ag) (dst := dst) (below := below) (L := setLocal L rest (.rest [])) (σ := σ) (v := .bool false)
      at4 rfl
    have go := (go₀.trans go₁).trans go₂
    rw [show pc + 4 + cond.code.length + 1 = pc + (searchOnce x rest j (.var list) cond).length by rw [len]; omega] at go
    refine ⟨_, _, σ, go, hσ, ?_, ?_, (fun _ hn => by cases hn), ?_⟩
    · rw [size_setLocal, size_setLocal]
    · rw [local?_same _ (by rw [size_setLocal]; exact hj)]; rfl
    · intro i _ _ hir hij; rw [local?_apart _ (Ne.symm hij), local?_apart _ (Ne.symm hir)]
  | cons v ws =>
    have left : (local? (setLocal L rest (.rest vs)) rest).visit = some (some (v, .rest ws)) := by rw [local?_same _ hr, hvs]; rfl
    have go₁ := goes_next (H := H) (σ := σ) (cx := cx) (ag := ag) (dst := dst) (below := below) at1 left
    obtain ⟨k, L₂, σ₂, go₂, hσ₂, hs₂, hk₂, ht⟩ := ha (setLocal (setLocal (setLocal L rest (.rest vs)) rest (.rest ws)) x v) σ hσ
    have hl₂ : local? L₂ list = .list r := by
      rw [hk₂ list hu, local?_apart _ (Ne.symm hlx), local?_apart _ (Ne.symm hlr), local?_apart _ (Ne.symm hlr)]; exact hl
    have hs₂ : L₂.size = L.size := by rw [hs₂, size_setLocal, size_setLocal, size_setLocal]
    have found : lookFor ⟨P, below, cx, ag⟩ L₂ .any x (.var list) cond.result σ₂ = .ok (vs.find? is) σ₂ :=
      lookFor_any (by rw [eval_local hl₂, hI σ₂ hσ₂]) ht
    have go₃ := goes_search (H := H) (dst := dst) at2 found (v := .bool (vs.find? is).isSome) rfl
    have go₄ := goes_jump (H := H) (σ := σ₂) (cx := cx) (ag := ag) (dst := dst) (below := below)
      (L := setLocal (setFound L₂ x (vs.find? is)) j (.bool (vs.find? is).isSome)) at3
    rw [show pc + 2 + cond.code.length + 1 = pc + 3 + cond.code.length by omega] at go₃
    have hsf : (setFound L₂ x (vs.find? is)).size = L.size := by
      cases vs.find? is with
      | none => exact hs₂
      | some u => show (setLocal L₂ x u).size = _; rw [size_setLocal, hs₂]
    have go := (((go₀.trans go₁).trans go₂).trans go₃).trans go₄
    rw [show pc + 3 + cond.code.length + 1 + 1 = pc + (searchOnce x rest j (.var list) cond).length by rw [len]; omega] at go
    refine ⟨_, _, σ₂, go, hσ₂, ?_, ?_, ?_, ?_⟩
    · rw [size_setLocal, hsf]
    · rw [local?_same _ (by rw [hsf]; exact hj), find?_isSome_any, hvs]
    · intro u hu'
      rw [← hvs] at hu'
      rw [local?_apart _ (Ne.symm hxj), hu']
      exact local?_same _ (by rw [hs₂]; exact hx)
    · intro i hi hix hir hij
      rw [local?_apart _ (Ne.symm hij)]
      have : local? (setFound L₂ x (vs.find? is)) i = local? L₂ i := by
        cases vs.find? is with
        | none => rfl
        | some u => exact local?_apart _ (Ne.symm hix)
      rw [this, hk₂ i hi, local?_apart _ (Ne.symm hix), local?_apart _ (Ne.symm hir), local?_apart _ (Ne.symm hir)]

/-- The loop of `searchEach`, from its start, when these elements are left. -/
theorem each_loop (hc : Has P a pc (ops p (searchEach x rest j (.var list) cond))) (ha : Asks P H cx ag a dst below used I vs is x (pc + 2) cond)
    (hu : ¬used x ∧ ¬used rest) (hd : x ≠ rest ∧ x ≠ j) :
    ∀ (ws : List (Value M)), (∀ v ∈ ws, v ∈ vs) → ∀ (L : Locals M) (σ : M.Store), x < L.size ∧ rest < L.size ∧ j < L.size →
      local? L rest = .rest ws → I σ → ∃ k L' σ',
        GoesTo P H cx ag k (.alg a (pc + 1) L dst :: below) σ (.alg a (pc + (cond.code.length + 7)) L' dst :: below) σ' ∧ I σ' ∧ L'.size = L.size ∧
        local? L' j = .bool (ws.any is) ∧ (∀ v, ws.find? is = some v → local? L' x = v) ∧
        ∀ i, ¬used i → i ≠ x → i ≠ rest → i ≠ j → local? L' i = local? L i := by
  have at1 : fetch P a (pc + 1) = some ⟨p, .next x rest (cond.code.length + 3 + 1)⟩ := hc.ops_at 1 (by simp [searchEach, eachOf, choose])
  have mid (i : Nat) {ins : Instr}
      (hi : ([.branch cond.result 2, setBool j true, .jump 2, .loop (cond.code.length + 3 + 1), setBool j false] : List Instr)[i]? = some ins) :
      fetch P a (pc + 2 + cond.code.length + i) = some ⟨p, ins⟩ := by
    have := hc.ops_at (2 + cond.code.length + i) (ins := ins) (by
      have e : searchEach x rest j (.var list) cond = .eval rest (elementsOf (.var list)) :: .next x rest (cond.code.length + 3 + 1) :: (cond.code ++
          [.branch cond.result 2, setBool j true, .jump 2, .loop (cond.code.length + 3 + 1), setBool j false]) := by
        simp [searchEach, eachOf, choose]
      rw [e, show 2 + cond.code.length + i = (cond.code.length + i) + 2 by omega]
      show (cond.code ++ _)[cond.code.length + i]? = _
      rw [List.getElem?_append_right (Nat.le_add_right ..), Nat.add_sub_cancel_left]; exact hi)
    rwa [show pc + (2 + cond.code.length + i) = pc + 2 + cond.code.length + i by omega] at this
  intro ws
  induction ws with
  | nil =>
    intro _ L σ ⟨hx, hr, hj⟩ hl hσ
    have go₁ := goes_past (H := H) (σ := σ) (cx := cx) (ag := ag) (dst := dst) (below := below) at1
      (show (local? L rest).visit = some none by rw [hl]; rfl)
    rw [show pc + 1 + 1 + (cond.code.length + 3 + 1) = pc + 2 + cond.code.length + 4 by omega] at go₁
    have go₂ := goes_eval (H := H) (cx := cx) (ag := ag) (dst := dst) (below := below) (L := L) (σ := σ) (v := .bool false) (mid 4 rfl) rfl
    have go := go₁.trans go₂
    rw [show pc + 2 + cond.code.length + 4 + 1 = pc + (cond.code.length + 7) by omega] at go
    exact ⟨_, _, σ, go, hσ, size_setLocal .., local?_same _ hj, (fun _ hn => by cases hn), fun i _ _ _ hij => local?_apart _ (Ne.symm hij)⟩
  | cons v ws ih =>
    intro hin L σ ⟨hx, hr, hj⟩ hl hσ
    have go₁ := goes_next (H := H) (σ := σ) (cx := cx) (ag := ag) (dst := dst) (below := below) at1
      (show (local? L rest).visit = some (some (v, .rest ws)) by rw [hl]; rfl)
    obtain ⟨k, L₂, σ₂, go₂, hσ₂, hs₂, hk₂, ht⟩ := ha (setLocal (setLocal L rest (.rest ws)) x v) σ hσ
    have hs₂ : L₂.size = L.size := by rw [hs₂, size_setLocal, size_setLocal]
    have hx₂ : local? L₂ x = v := by rw [hk₂ x hu.1]; exact local?_same _ (by rw [size_setLocal]; exact hx)
    have ht := ht v (hin v (.head _))
    rw [show setLocal L₂ x v = L₂ from locals_ext (size_setLocal ..) fun i => by
      by_cases hi : x = i
      · subst hi; rw [local?_same _ (by rw [hs₂]; exact hx), hx₂]
      · exact local?_apart _ hi] at ht
    have kept (i : Nat) (hi : ¬used i) (hix : i ≠ x) (hir : i ≠ rest) : local? L₂ i = local? L i := by
      rw [hk₂ i hi, local?_apart _ (Ne.symm hix), local?_apart _ (Ne.symm hir)]
    cases hv : is v with
    | true =>
      rw [hv] at ht
      have go₃ := goes_yes (H := H) (dst := dst) (mid 0 rfl) ht
      have go₄ := goes_eval (H := H) (cx := cx) (ag := ag) (dst := dst) (below := below) (L := L₂) (σ := σ₂) (v := .bool true) (mid 1 rfl) rfl
      have go₅ := goes_jump (H := H) (σ := σ₂) (cx := cx) (ag := ag) (dst := dst) (below := below) (L := setLocal L₂ j (.bool true)) (mid 2 rfl)
      have go := (((go₁.trans go₂).trans go₃).trans go₄).trans go₅
      rw [show pc + 2 + cond.code.length + 2 + 1 + 2 = pc + (cond.code.length + 7) by omega] at go
      refine ⟨_, _, σ₂, go, hσ₂, ?_, ?_, ?_, ?_⟩
      · rw [size_setLocal, hs₂]
      · rw [local?_same _ (by rw [hs₂]; exact hj), List.any_cons, hv]; rfl
      · intro u hu'
        rw [List.find?_cons, hv] at hu'
        cases hu'
        rw [local?_apart _ (Ne.symm hd.2), hx₂]
      · intro i hi hix hir hij; rw [local?_apart _ (Ne.symm hij)]; exact kept i hi hix hir
    | false =>
      rw [hv] at ht
      have go₃ := goes_no (H := H) (dst := dst) (mid 0 rfl) ht
      have go₄ := goes_loop (H := H) (σ := σ₂) (cx := cx) (ag := ag) (L := L₂) (dst := dst) (below := below) (mid 3 rfl)
      rw [show pc + 2 + cond.code.length + 3 - (cond.code.length + 3 + 1) = pc + 1 by omega] at go₄
      obtain ⟨k', L', σ', go₅, hσ', hs', hj', hx', hk'⟩ := ih (fun u hu => hin u (.tail _ hu)) L₂ σ₂ (by rw [hs₂]; exact ⟨hx, hr, hj⟩)
        (by rw [hk₂ rest hu.2, local?_apart _ hd.1]; exact local?_same _ hr) hσ₂
      refine ⟨_, L', σ', (((go₁.trans go₂).trans go₃).trans go₄).trans go₅, hσ', by rw [hs', hs₂], ?_, ?_, ?_⟩
      · rw [hj', List.any_cons, hv, Bool.false_or]
      · intro u hu'; rw [List.find?_cons, hv] at hu'; exact hx' u hu'
      · intro i hi hix hir hij; rw [hk' i hi hix hir hij]; exact kept i hi hix hir

/-- `searchEach` has that answer. -/
theorem each_answers (hc : Has P a pc (ops p (searchEach x rest j (.var list) cond))) (ha : Asks P H cx ag a dst below used I vs is x (pc + 2) cond)
    (hI : ∀ σ, I σ → M.elems σ r = vs) (hl : local? L list = .list r) (hu : ¬used x ∧ ¬used rest) (hx : x < L.size ∧ rest < L.size ∧ j < L.size)
    (hd : x ≠ rest ∧ x ≠ j) (hσ : I σ) :
    Answers P H cx ag a dst below used I vs is x rest j pc (searchEach x rest j (.var list) cond) L σ := by
  have at0 : fetch P a pc = some ⟨p, .eval rest (.elements (.var list))⟩ := hc.ops_at 0 rfl
  have go₀ := goes_eval (H := H) (cx := cx) (ag := ag) (dst := dst) (below := below) (σ := σ) at0 (eval_local (E := ⟨P, below, cx, ag⟩) hl)
  rw [hI σ hσ] at go₀
  obtain ⟨k, L', σ', go, hσ', hs', hj', hx', hk'⟩ := each_loop hc ha hu hd vs (fun _ h => h) (setLocal L rest (.rest vs)) σ
    (by rw [size_setLocal]; exact hx) (local?_same _ hx.2.1) hσ
  have go := go₀.trans go
  rw [show cond.code.length + 7 = (searchEach x rest j (.var list) cond).length by simp [searchEach, eachOf, choose]] at go
  exact ⟨_, L', σ', go, hσ', by rw [hs', size_setLocal], hj', hx', fun i hi hix hir hij => by
    rw [hk' i hi hix hir hij]; exact local?_apart _ (Ne.symm hir)⟩

end

/-- spec 002 FR3, spec 011 FR4: "any element of `xs` also occurs in" a List that a call gives: asking for that List once, and once for each element,
have the same answer, and the alias has the same element when there is one. `P` has both pieces of code, at two places. `I` says what is known of the
store: that `xs` has these elements, and whatever the calls need to give a List with the same elements each time, which they have to leave true. -/
theorem once_is_each {used : Nat → Prop} {I : M.Store → Prop} {vs : List (Value M)} {is : Value M → Bool} {rest list j pc' : Nat} {L : Locals M}
    {σ : M.Store} {cond : Piece Test} (honce : Has P a pc (ops p (searchOnce x rest j (.var list) cond)))
    (heach : Has P a pc' (ops p (searchEach x rest j (.var list) cond))) (ha : Asks P H cx ag a dst below used I vs is x (pc + 2) cond)
    (ha' : Asks P H cx ag a dst below used I vs is x (pc' + 2) cond) (hI : ∀ σ, I σ → M.elems σ r = vs) (hl : local? L list = .list r)
    (hu : ¬used list ∧ ¬used x ∧ ¬used rest) (hx : x < L.size ∧ rest < L.size ∧ j < L.size) (hd : list ≠ x ∧ list ≠ rest ∧ x ≠ rest ∧ x ≠ j)
    (hσ : I σ) :
    Answers P H cx ag a dst below used I vs is x rest j pc (searchOnce x rest j (.var list) cond) L σ ∧
      Answers P H cx ag a dst below used I vs is x rest j pc' (searchEach x rest j (.var list) cond) L σ :=
  ⟨once_answers honce ha hI hl hu.1 hx hd hσ, each_answers heach ha' hI hl hu.2 hx hd.2.2 hσ⟩

end Ecma.Lower
