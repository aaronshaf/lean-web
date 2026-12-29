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

end Ecma.Lower
