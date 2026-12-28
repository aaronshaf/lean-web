import EcmaParse.Syntax.Nesting
import EcmaParse.Syntax.Ops

/-!
# The parser that the machine calls has an answer

`Edition.answered`: whatever text an algorithm parses, it gets a Parse Node or a syntax error, or the parser says `ambiguous`, when it
has less than 2 ^ 62 code units.
-/

namespace EcmaParse
open Ecma Ecma.Notation

/-- What is asked of the machine's parser: with the goal symbols `goals`, a text of less than 2 ^ 62 code units gets a Parse Node or a
syntax error, unless a nonterminal has two derivations over the same part of it. -/
def Parse.Answered (goals : Nat → Nat → Prop) (parse : Nat → Nat → Bool → List Nat → Except ParseFailure ParseNode) : Prop :=
  ∀ goal args strict src e, goals goal args → src.length < 2 ^ 62 → parse goal args strict src = .error e → e.IsAnswer

namespace Edition

/-- Whether the edition parses with this goal symbol and these parameters. `T` and `T'` are about the semicolons of its two grammars
of source text (`Twice.isGoal`). -/
def isGoal (E : Edition) (T T' : Twice) (goal args : Nat) : Bool :=
  if Nat.beq goal n%"Pattern" then E.patterns.asked.any fun x => Nat.beq x.1 args
  else if Nat.beq goal n%"JSONText" then (Json.lexer.X.instId goal args).isSome
  else (E.texts.X.instId goal args).isSome ||
    (if Nat.beq goal n%"Module" then T'.isGoal E.module goal args else T.isGoal E.source goal args)

theorem decode_length_le : ∀ (pos : Nat) (us : List Nat), (decode pos us).length ≤ us.length := by
  intro pos us
  induction pos, us using decode.induct with
  | case1 | case2 => exact Nat.le_refl _
  | case3 pos u v us h ih => simp only [decode, h, ite_true, List.length_cons]; omega
  | case4 pos u v us h ih => simp only [decode, h, Bool.false_eq_true, ite_false, List.length_cons] at ih ⊢; omega

theorem separate_length : ∀ (pos : Nat) (us : List Nat), (separate pos us).length = us.length
  | _, [] => rfl
  | pos, _ :: us => by simp only [separate, List.length_cons, separate_length (pos + 1) us]

/-- spec 015 FR9, FR17: the parser that the machine calls has an answer for every text of less than 2 ^ 62 code units, whatever it is
parsed as. -/
theorem answered {E : Edition} {G G' : Prods} {T T' : Twice} (ok : E.Ok G) (covers : Nodes.CoversOk G E.source E.roles)
    (semis : T.For E.source) (module : E.module.Ok G') (roles : E.moduleRoles.Ok G') (covers' : Nodes.CoversOk G' E.module E.moduleRoles)
    (semis' : T'.For E.module) : Parse.Answered (fun goal args => E.isGoal T T' goal args = true) E.parse := by
  intro goal args strict src e hg hl h
  unfold parse at h
  generalize hcs : (if isUnitPattern goal args then separate 0 src else decode 0 src) = cs at h
  have hl : cs.length < 2 ^ 62 := by
    rw [← hcs]
    split
    · rw [separate_length]; exact hl
    · exact Nat.lt_of_le_of_lt (decode_length_le _ _) hl
  -- a text that is no source text ends at no limit
  have text : ∀ r, E.text goal args cs = some r → r ≠ .limit := by
    rintro r hr rfl
    unfold Edition.text at hr
    split at hr
    · obtain ⟨_, okP⟩ := ok.patterns
      exact PatternParser.no_limit okP (by omega) hr
    · split at hr
      · exact Lexer.whole_ends Json.ok (by omega) hr
      · exact Lexer.whole_ends ok.texts (by omega) hr
  simp only at h
  split at h
  · rename_i r hr
    have := text r hr
    unfold textNode at h
    split at h
    · cases h
    · cases h; trivial
    · cases h; rfl
    · exact absurd rfl this
  · rename_i hr
    -- source text, then: `goal` is not known as the goal symbol of another text
    have known : (if Nat.beq goal n%"Module" then T'.isGoal E.module goal args else T.isGoal E.source goal args) = true := by
      unfold isGoal at hg
      unfold Edition.text at hr
      split at hg
      · rename_i hp
        rw [hp] at hr; simp only [ite_true] at hr
        unfold PatternParser.parse at hr
        split at hr
        · rename_i hn
          rw [List.find?_eq_none] at hn
          obtain ⟨x, hx, hb⟩ := List.any_eq_true.mp hg
          exact absurd hb (hn x hx)
        · cases hr
      · rename_i hp
        split at hg
        · rename_i hj
          rw [ite_eq_right hp, ite_eq_left hj] at hr
          unfold Lexer.whole at hr
          split at hr
          · rename_i hn; rw [hn] at hg; cases hg
          · cases hr
        · rename_i hj
          rw [ite_eq_right hp, ite_eq_right hj] at hr
          unfold Lexer.whole at hr
          split at hr
          · rename_i hn; rw [hn] at hg; simpa using hg
          · cases hr
    split at h
    · rename_i hm
      rw [hm] at known; simp only [ite_true] at known
      exact Parse.answers module roles covers' semis' known hl h
    · rename_i hm
      rw [ite_eq_right hm] at known
      exact Parse.answers ok.source ok.roles covers semis known hl h

end Edition
end EcmaParse
