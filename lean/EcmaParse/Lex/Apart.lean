import EcmaParse.Grammar.Check
import EcmaParse.Lex.Lexer

/-!
# Where the goal symbols of the lexical grammar differ

The lexical grammar has several goal symbols (§12) because a `/` divides or starts a regular expression, and
a `}` is a punctuator or goes on with a template. Everything else they read alike. So a token that starts with
another code point is read once, whatever goal symbol the syntactic grammar then asks for. `coversBut` checks
this of a compiled grammar.
-/

namespace EcmaParse

/-- The code points with which an input element starts that not every goal symbol reads: `/` and `}`. -/
def isApart (c : Nat) : Bool :=
  match Nat.beq c 0x2F with
  | true => true
  | false => Nat.beq c 0x7D

namespace Lexer

/-- Does everything that the symbols `ys` match start with a code point that is apart? `f` bounds how deep
to look; beyond that the answer is `false`. -/
def startsApart (L : Lexer) : (f : Nat) → (ys : List Sym) → Bool
  | _ + 1, .t a :: _ => match L.X.elems[a]? with
    | some (.char c) => isApart c
    | _ => false
  | f + 1, .n B :: _ => (L.C.prodsOf B).all fun q => L.startsApart f q.rhs
  | _, _ => false

/-- How deep `startsApart` has to look. -/
def apartDepth : Nat := 8

/-- Is everything that `A` matches also a `B`, but for what starts with a code point that is apart? -/
def coversBut (L : Lexer) (B A : Nat) : Bool :=
  (L.C.prodsOf A).all fun q => L.startsApart apartDepth q.rhs ||
    (L.C.prodsOf B).any fun q' => Checked.sameSyms q.rhs q'.rhs

variable {L : Lexer}

theorem startsApart_spec : ∀ {f : Nat} {ys : List Sym}, L.startsApart f ys = true →
    ∀ {cs : List Ch} {i : Nat} {ks ks' : List Raw}, Ders L.C (L.input cs) ys 0 i ks ks' →
      ∃ x, cs[0]? = some x ∧ isApart x.cp = true := by
  intro f
  induction f with
  | zero => intro ys h; simp [startsApart] at h
  | succ f ih =>
    intro ys h cs i ks ks' hd
    cases hd with
    | nil => simp [startsApart] at h
    | t ht _ =>
      obtain ⟨e, he, c, hc, hh, _⟩ := ht
      simp only [startsApart, he] at h
      split at h
      · rename_i c' heq
        cases heq
        simp only [Elem.holds, Nat.beq_eq] at hh
        exact ⟨c, hc, by rw [hh]; exact h⟩
      · cases h
    | n hq h₁ _ =>
      simp only [startsApart, List.all_eq_true] at h
      exact ih (h _ hq) h₁
    | z _ _ => simp [startsApart] at h
    | e _ => simp [startsApart] at h

/-- What starts with another code point and is an `A`, is a `B`. -/
theorem coversBut_spec {A B : Nat} (h : L.coversBut B A = true) {x : Ch} (hx : isApart x.cp = false)
    {cs : List Ch} {i : Nat} {t : Raw} (hd : Der L.C (L.input (x :: cs)) A 0 i t) :
    ∃ t', Der L.C (L.input (x :: cs)) B 0 i t' := by
  obtain ⟨q, hq, ks, hd, _⟩ := hd
  have hq := List.all_eq_true.mp h q hq
  rcases Bool.or_eq_true_iff.mp hq with hs | hs
  · obtain ⟨y, hy, hp⟩ := startsApart_spec hs hd
    cases hy; rw [hx] at hp; cases hp
  · obtain ⟨q', hq', hs⟩ := List.any_eq_true.mp hs
    exact ⟨_, q', hq', ks, Checked.sameSyms_eq hs ▸ hd, rfl⟩

/-- Nothing that is an `A` starts with another code point. -/
theorem startsApart_der {A : Nat} (h : L.startsApart apartDepth [.n A] = true) {x : Ch}
    (hx : isApart x.cp = false) {cs : List Ch} {i : Nat} {t : Raw} :
    ¬ Der L.C (L.input (x :: cs)) A 0 i t := by
  rintro ⟨q, hq, ks, hd, _⟩
  obtain ⟨y, hy, hp⟩ := startsApart_spec h (.n (ks := []) hq hd .nil)
  cases hy; rw [hx] at hp; cases hp

end Lexer
end EcmaParse
