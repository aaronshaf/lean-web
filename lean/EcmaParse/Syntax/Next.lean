import EcmaParse.Syntax.Parser
import EcmaParse.Grammar.Permit

/-!
# The next token, and what the source goes on with

`next` goes to the token that `NextToken` says is next (`next_spec`), and `look` tells which
restrictions hold (`look_spec`).
-/

namespace EcmaParse
open Ecma Ecma.Notation

variable {G : Prods} {U : Unicode}

theorem Longest.unique {g : Name} {cs : List Ch} {n m : Nat} (h : Longest G U g cs n)
    (h' : Longest G U g cs m) : n = m := by
  obtain ⟨_, ⟨t, ht⟩, hn⟩ := h
  obtain ⟨_, ⟨t', ht'⟩, hm⟩ := h'
  have := hn _ _ ht'; have := hm _ _ ht; omega

/-- The next input element is not white space, a line terminator or a comment. -/
def Stops (G : Prods) (U : Unicode) (c : Name) (cs : List Ch) : Prop :=
  ∀ n, Longest G U c cs n → ¬ Trivia G U cs n

/-- There is one way to skip what is not a token. -/
theorem Skip.unique {g c : Name} {cs s₁ s₂ : List Ch} {nl₁ nl₂ : Bool} {c₁ c₂ : Name}
    (h₁ : Skip G U g c cs nl₁ s₁ c₁) (e₁ : Stops G U c₁ s₁) (h₂ : Skip G U g c cs nl₂ s₂ c₂)
    (e₂ : Stops G U c₂ s₂) : nl₁ = nl₂ ∧ s₁ = s₂ ∧ c₁ = c₂ := by
  induction h₁ generalizing nl₂ s₂ c₂ with
  | none =>
    cases h₂ with
    | none => exact ⟨rfl, rfl, rfl⟩
    | more hl ht _ => exact absurd ht (e₁ _ hl)
  | more hl ht _ ih =>
    cases h₂ with
    | none => exact absurd ht (e₂ _ hl)
    | more hl' _ h₂ =>
      obtain rfl := hl.unique hl'
      obtain ⟨rfl, rfl, rfl⟩ := ih e₁ h₂ e₂
      exact ⟨rfl, rfl, rfl⟩

namespace Lexer
variable {L : Lexer}

/-- `A` is the number of the nonterminal `nt`, which matches no empty text. -/
structure Named (L : Lexer) (nt : Name) (A : Nat) : Prop where
  id : L.X.instId nt 0 = some A
  eats : L.X.empties.get? A = none

/-- What a nonterminal of the lexical grammar derives is what the engine derives. -/
theorem lexDerives_iff (ok : L.Ok G) {nt : Name} {A : Nat} (h : L.Named nt A) {cs : List Ch}
    {n : Nat} {t : Raw} : LexDerives G L.U nt cs n t ↔ Der L.C (L.input cs) A 0 n t := by
  unfold LexDerives
  rw [compile_correct ok.compiled h.id]
  constructor
  · rintro (h' | ⟨_, h'⟩)
    · exact h'
    · rw [h.eats] at h'; cases h'
  · exact .inl

theorem lexDerives_pos (ok : L.Ok G) {nt : Name} {A : Nat} (h : L.Named nt A) {cs : List Ch}
    {n : Nat} {t : Raw} (hd : LexDerives G L.U nt cs n t) : 0 < n :=
  Engine.Der.lt ok.compiled.ok ((lexDerives_iff ok h).mp hd)

/-- A match answers for each of its goals. -/
theorem Match.answers (ok : L.Ok G) {g : Nat} {goals : List Nat} {cs : List Ch} {m : Match}
    (h : m.Right L g goals cs) {nt : Name} {A : Nat} (hA : L.Named nt A) (hm : A ∈ goals) (t : Raw) :
    m.st.result A = some t ↔ LexDerives G L.U nt cs m.st.i t := by
  rw [lexDerives_iff ok hA]
  exact ⟨fun ht => (h.right.result_sound hm ht).1, fun hd => h.right.result_complete hm hd⟩

/-- `longest` finds the longest input element. -/
theorem longest_some (ok : L.Ok G) {c : Name} {g : Nat} (hg : L.Named c g) {others : List Nat}
    {cs : List Ch} {m : Match} (h : L.longest g others cs = .ok (some m)) :
    m.Right L g (g :: others) cs ∧ Longest G L.U c cs m.st.i := by
  obtain ⟨h₁, _⟩ := longest_spec ok h
  obtain ⟨right, max⟩ := h₁ m rfl
  obtain ⟨t, ht⟩ := right.found
  have hd := (Match.answers ok right hg List.mem_cons_self t).mp ht
  exact ⟨right, lexDerives_pos ok hg hd, ⟨t, hd⟩, fun n t h => max n t ((lexDerives_iff ok hg).mp h)⟩

theorem longest_none (ok : L.Ok G) {c : Name} {g : Nat} (hg : L.Named c g) {others : List Nat}
    {cs : List Ch} (h : L.longest g others cs = .ok none) : ∀ n, ¬ Longest G L.U c cs n := by
  rintro n ⟨_, ⟨t, hd⟩, _⟩
  exact (longest_spec ok h).2 rfl n t ((lexDerives_iff ok hg).mp hd)

/-- Nothing is derived past the end of the source. -/
theorem lexDerives_le (ok : L.Ok G) {nt : Name} {A : Nat} (h : L.Named nt A) {cs : List Ch}
    {n : Nat} {t : Raw} (hd : LexDerives G L.U nt cs n t) : n ≤ cs.length := by
  refine Der.stuck (goals := [A]) List.mem_cons_self ((lexDerives_iff ok h).mp hd) fun a t ht => ?_
  obtain ⟨_, _, c, hc, _⟩ := ht
  simp at hc

end Lexer

namespace Parser

/-- What the parser relies on. -/
structure Ok (G : Prods) (P : Parser) : Prop where
  lexer : P.L.Ok G
  compiled : Compiled G .tokens P.X P.C
  tables : Parser.ofTables P.L P.X P.C = some P
  texts : P.X.texts = []
  /-- No input element of the lexical grammar matches nothing. -/
  eats : ∀ A ∈ P.ids.div :: P.ids.regExp :: P.ids.regExpOrTail :: P.ids.tail :: P.ids.hashbang ::
    P.ids.numeric :: (P.ids.trivia ++ (P.ids.afterNumber ++ P.toks.map (·.nt))), P.L.X.empties.get? A = none

variable {P : Parser}

/-- `ofTables` makes a parser that is right when its lexer is, its grammar is what `compile` makes of the
transcription, and no input element matches nothing. -/
theorem Ok.of_tables {L : Lexer} {X : Tables} {C : CG} (h : ofTables L X C = some P)
    (lexer : L.Ok G) (compiled : Compiled G .tokens X C) (texts : X.texts = [])
    (eats : ((P.ids.div :: P.ids.regExp :: P.ids.regExpOrTail :: P.ids.tail :: P.ids.hashbang ::
      P.ids.numeric :: (P.ids.trivia ++ (P.ids.afterNumber ++ P.toks.map (·.nt)))).all fun A =>
        (P.L.X.empties.get? A).isNone) = true) :
    P.Ok G := by
  have fields : P.L = L ∧ P.X = X ∧ P.C = C := by
    simp only [ofTables] at h
    split at h
    · simp only [Option.some.injEq] at h; rw [← h]; exact ⟨rfl, rfl, rfl⟩
    · cases h
  obtain ⟨rfl, rfl, rfl⟩ := fields
  exact ⟨lexer, compiled, h, texts, fun A hA => by
    simpa using List.all_eq_true.mp eats A hA⟩

theorem Ok.ids (ok : P.Ok G) : P.L.X.instId n%"InputElementDiv" 0 = some P.ids.div ∧
    P.L.X.instId n%"InputElementRegExp" 0 = some P.ids.regExp ∧
    P.L.X.instId n%"InputElementRegExpOrTemplateTail" 0 = some P.ids.regExpOrTail ∧
    P.L.X.instId n%"InputElementTemplateTail" 0 = some P.ids.tail ∧
    P.L.X.instId n%"InputElementHashbangOrRegExp" 0 = some P.ids.hashbang ∧
    allSome (fun nt => P.L.X.instId nt 0) triviaNames = some P.ids.trivia ∧
    P.L.X.instId n%"NumericLiteral" 0 = some P.ids.numeric ∧
    allSome (fun nt => P.L.X.instId nt 0) EcmaParse.afterNumber = some P.ids.afterNumber := by
  have h := ok.tables
  simp only [ofTables] at h
  split at h
  · rename_i ids toks hids _
    have : P.ids = ids := by
      have := congrArg (Option.map Parser.ids) h
      simpa using this.symm
    subst this
    clear h
    simp only [lexIds] at hids
    split at hids
    · rename_i h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈
      simp only [Option.some.injEq] at hids
      rw [← hids]
      exact ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩
    · cases hids
  · cases h

theorem Ok.named (ok : P.Ok G) {nt : Name} {A : Nat} (h : P.L.X.instId nt 0 = some A)
    (hm : A ∈ P.ids.div :: P.ids.regExp :: P.ids.regExpOrTail :: P.ids.tail :: P.ids.hashbang ::
      P.ids.numeric :: (P.ids.trivia ++ (P.ids.afterNumber ++ P.toks.map (·.nt)))) : P.L.Named nt A :=
  ⟨h, ok.eats A hm⟩

theorem Ok.div (ok : P.Ok G) : P.L.Named n%"InputElementDiv" P.ids.div :=
  ok.named ok.ids.1 (by simp)

/-- The first `n` code points are white space, a line terminator or a comment exactly when the match
says so. -/
theorem trivia_iff (ok : P.Ok G) {g : Nat} {others : List Nat} {cs : List Ch} {m : Lexer.Match}
    (h : m.Right P.L g (g :: (P.ids.trivia ++ others)) cs) :
    P.ids.trivia.any m.st.has = true ↔ Trivia G P.L.U cs m.st.i := by
  obtain ⟨h₁, h₂⟩ := allSome_some ok.ids.2.2.2.2.2.1
  simp only [List.any_eq_true, St.has_iff, Trivia]
  constructor
  · rintro ⟨A, hA, t, ht⟩
    obtain ⟨nt, hn, hi⟩ := h₂ A hA
    exact ⟨nt, hn, t, (Lexer.Match.answers ok.lexer h (ok.named hi (by simp [hA])) (by simp [hA]) t).mp ht⟩
  · rintro ⟨nt, hn, t, hd⟩
    obtain ⟨A, hA, hi⟩ := h₁ nt hn
    exact ⟨A, hA, t, (Lexer.Match.answers ok.lexer h (ok.named hi (by simp [hA])) (by simp [hA]) t).mpr hd⟩

/-- `startsAny` finds a nonterminal that starts the source when there is one. -/
theorem startsAny_spec {L : Lexer} (ok : L.Ok G) {cs : List Ch} : ∀ {gs : List Nat} {b : Bool},
    startsAny L gs cs = .ok b → (b = true ↔ ∃ g ∈ gs, ∃ i t, Der L.C (L.input cs) g 0 i t) := by
  intro gs
  induction gs with
  | nil => intro b h; cases h; simp
  | cons g gs ih =>
    intro b h
    simp only [startsAny] at h
    split at h
    · rename_i m hl
      cases h
      obtain ⟨right, _⟩ := (Lexer.longest_spec ok hl).1 m rfl
      obtain ⟨t, ht⟩ := right.found
      simp only [true_iff]
      exact ⟨g, List.mem_cons_self, _, t, (right.right.result_sound List.mem_cons_self ht).1⟩
    · rename_i hl
      rw [ih h]
      constructor
      · rintro ⟨g', hg, h'⟩; exact ⟨g', List.mem_cons_of_mem _ hg, h'⟩
      · rintro ⟨g', hg, i, t, h'⟩
        rcases List.mem_cons.mp hg with rfl | hg
        · exact absurd h' ((Lexer.longest_spec ok hl).2 rfl i t)
        · exact ⟨g', hg, i, t, h'⟩
    · cases h
    · cases h

/-- What the match says about |NumericLiteral|, and `startsAny` about what comes after it. -/
theorem separated_iff (ok : P.Ok G) {g : Nat} {others : List Nat} {cs : List Ch} {m : Lexer.Match}
    (h : m.Right P.L g (g :: (P.ids.trivia ++ P.ids.numeric :: others)) cs) :
    (m.st.has P.ids.numeric = false → Separated G P.L.U cs m.st.i) ∧
    ∀ b, startsAny P.L P.ids.afterNumber m.rest = .ok b → m.st.has P.ids.numeric = true →
      (b = true ↔ ¬ Separated G P.L.U cs m.st.i) := by
  have number : m.st.has P.ids.numeric = true ↔ ∃ t, LexDerives G P.L.U n%"NumericLiteral" cs m.st.i t := by
    rw [St.has_iff]
    exact exists_congr fun t => Lexer.Match.answers ok.lexer h
      (ok.named ok.ids.2.2.2.2.2.2.1 (by simp)) (by simp) t
  constructor
  · intro hn hd
    rw [number.mpr hd] at hn; cases hn
  · intro b hb hn
    have after : (∃ g ∈ P.ids.afterNumber, ∃ i t, Der P.L.C (P.L.input m.rest) g 0 i t) ↔
        ∃ nt ∈ EcmaParse.afterNumber, ∃ i t, LexDerives G P.L.U nt (cs.drop m.st.i) i t := by
      obtain ⟨h₁, h₂⟩ := allSome_some ok.ids.2.2.2.2.2.2.2
      rw [← h.rest]
      constructor
      · rintro ⟨A, hA, i, t, hd⟩
        obtain ⟨nt, hnt, hi⟩ := h₂ A hA
        exact ⟨nt, hnt, i, t, (Lexer.lexDerives_iff ok.lexer (ok.named hi (by simp [hA]))).mpr hd⟩
      · rintro ⟨nt, hnt, i, t, hd⟩
        obtain ⟨A, hA, hi⟩ := h₁ nt hnt
        exact ⟨A, hA, i, t, (Lexer.lexDerives_iff ok.lexer (ok.named hi (by simp [hA]))).mp hd⟩
    rw [startsAny_spec ok.lexer hb, after]
    constructor
    · intro ha hs; exact hs (number.mp hn) ha
    · intro hs
      exact Classical.byContradiction fun ha => hs fun _ => ha

/-- What `next` says, in the terms of `NextToken`: `g` and `c` are the goal symbols and `nl` tells
whether a line terminator was seen before `cs`. -/
def NextIs (G : Prods) (P : Parser) (others : List Nat) (g c : Name) (cs : List Ch) (nl : Bool) :
    Next → Prop
  | .fin nl' => ∃ b c', Skip G P.L.U g c cs b [] c' ∧ nl' = (nl || b)
  | .tok nl' src m => ∃ b c' A, Skip G P.L.U g c cs b src c' ∧ nl' = (nl || b) ∧ src ≠ [] ∧
      Longest G P.L.U c' src m.st.i ∧ ¬ Trivia G P.L.U src m.st.i ∧ Separated G P.L.U src m.st.i ∧
      m.Right P.L A (A :: (P.ids.trivia ++ P.ids.numeric :: others)) src
  | .bad src => ∃ b c', Skip G P.L.U g c cs b src c' ∧ src ≠ [] ∧ Stops G P.L.U c' src ∧
      ∀ n, Longest G P.L.U c' src n → ¬ Separated G P.L.U src n

theorem next_spec (ok : P.Ok G) {gN : Name} {g : Nat} (hg : P.L.Named gN g) {others : List Nat} :
    ∀ (f : Nat) {cN : Name} {c : Nat} (_ : P.L.Named cN c) {cs : List Ch} {nl : Bool} {x : Next},
      P.next g others f c cs nl = .ok x → NextIs G P others gN cN cs nl x := by
  intro f
  induction f with
  | zero => intro cN c _ cs nl x h; simp [next] at h
  | succ f ih =>
    intro cN c hc cs nl x h
    cases cs with
    | nil =>
      simp only [next, Res.ok.injEq] at h; subst h
      exact ⟨false, cN, .none, by simp⟩
    | cons y cs =>
      simp only [next] at h
      split at h
      · rename_i hl
        simp only [Res.ok.injEq] at h; subst h
        have none := Lexer.longest_none ok.lexer hc hl
        exact ⟨false, cN, .none, by simp, fun n h => absurd h (none n), fun n h => absurd h (none n)⟩
      · rename_i m hl
        obtain ⟨right, long⟩ := Lexer.longest_some ok.lexer hc hl
        split at h
        · rename_i ht
          have ht := (trivia_iff ok right).mp ht
          have hx := ih hg h
          have hr : m.rest = (y :: cs).drop m.st.i := right.rest
          rw [hr] at hx
          cases x with
          | fin nl' =>
            obtain ⟨b, c', hs, rfl⟩ := hx
            exact ⟨_, c', .more long ht hs, by rw [Bool.or_assoc]⟩
          | tok nl' src m' =>
            obtain ⟨b, c', A, hs, rfl, hx⟩ := hx
            exact ⟨_, c', A, .more long ht hs, by rw [Bool.or_assoc], hx⟩
          | bad src =>
            obtain ⟨b, c', hs, hx⟩ := hx
            exact ⟨_, c', .more long ht hs, hx⟩
        · rename_i ht
          have ht : ¬ Trivia G P.L.U (y :: cs) m.st.i := fun h => ht ((trivia_iff ok right).mpr h)
          obtain ⟨s₁, s₂⟩ := separated_iff ok right
          have token : Separated G P.L.U (y :: cs) m.st.i →
              NextIs G P others gN cN (y :: cs) nl (.tok nl (y :: cs) m) := fun hs =>
            ⟨false, cN, c, .none, by simp, by simp, long, ht, hs, right⟩
          split at h
          · rename_i hn
            split at h
            · rename_i hb
              simp only [Res.ok.injEq] at h; subst h
              exact ⟨false, cN, .none, by simp, fun n hl' => by rwa [hl'.unique long],
                fun n hl' => by rw [hl'.unique long]; exact (s₂ _ hb hn).mp rfl⟩
            · rename_i hb
              simp only [Res.ok.injEq] at h; subst h
              exact token (Classical.byContradiction fun hs => by cases (s₂ _ hb hn).mpr hs)
            · cases h
            · cases h
          · rename_i hn
            simp only [Res.ok.injEq] at h; subst h
            exact token (s₁ (by simpa using hn))
      · cases h
      · cases h

/-- Nothing of the lexical grammar matches at the end of the source. -/
theorem stops_nil (ok : P.Ok G) (c : Name) : Stops G P.L.U c [] := by
  rintro n ⟨h, _, _⟩ ⟨nt, hn, t, hd⟩
  obtain ⟨A, hA, hi⟩ := (allSome_some ok.ids.2.2.2.2.2.1).1 nt hn
  have := Lexer.lexDerives_le ok.lexer (ok.named hi (by simp [hA])) hd
  simp at this; omega

variable {others : List Nat} {g c : Name} {cs : List Ch}

/-- `next` said that no token is left: so it is. -/
theorem NextIs.fin (ok : P.Ok G) {nl' : Bool} (h : NextIs G P others g c cs false (.fin nl')) :
    NoToken G P.L.U g c cs ∧ ∀ b src n, ¬ NextToken G P.L.U g c cs b src n := by
  obtain ⟨b, c', hs, _⟩ := h
  refine ⟨⟨b, c', hs⟩, ?_⟩
  rintro b' src n ⟨c'', hs', hl, ht, _⟩
  obtain ⟨rfl, rfl, rfl⟩ := hs.unique (stops_nil ok c') hs' (fun m hm => by rwa [← hl.unique hm])
  obtain ⟨h, ⟨t, hd⟩, _⟩ := hl
  -- a token at the end of the source would have to be there under some goal symbol
  exact absurd hd (by
    intro hd
    unfold LexDerives Derives at hd
    obtain ⟨_, _, _, _, _, _, _, hp, _⟩ := hd
    have key : ∀ {env ps j i ks ks'}, Parts G .codePoints (lexReading P.L.U []) env ps j i ks ks' → i = j := by
      intro env ps j i ks ks' hp
      induction hp with
      | nil => rfl
      | elem h _ _ => obtain ⟨c, hc, _⟩ := h; simp at hc
      | @text _ cs ps j i rs ks ks' h _ ih =>
        cases cs with
        | nil => simpa using ih
        | cons x xs => obtain ⟨_, _, ⟨c, hc, _⟩, _⟩ := h; simp at hc
      | inst _ _ _ _ _ ih₁ ih₂ => omega
      | check _ _ ih => exact ih
      | absent _ ih => exact ih
      | present _ ih => exact ih
    have := key hp; omega)

/-- `next` found a token: it is the next one, and the only one. -/
theorem NextIs.tok (ok : P.Ok G) {nl' : Bool} {src : List Ch} {m : Lexer.Match}
    (h : NextIs G P others g c cs false (.tok nl' src m)) :
    (∀ b s n, NextToken G P.L.U g c cs b s n ↔ b = nl' ∧ s = src ∧ n = m.st.i) ∧
      ¬ NoToken G P.L.U g c cs := by
  obtain ⟨b, c', A, hs, hb, hne, hl, ht, hsep, _⟩ := h
  have st : Stops G P.L.U c' src := fun n hn => by rwa [← hl.unique hn]
  simp only [Bool.false_or] at hb; subst hb
  refine ⟨fun b' s n => ⟨?_, ?_⟩, ?_⟩
  · rintro ⟨c'', hs', hl', ht', _⟩
    obtain ⟨rfl, rfl, rfl⟩ := hs.unique st hs' (fun n hn => by rwa [← hl'.unique hn])
    exact ⟨rfl, rfl, hl'.unique hl⟩
  · rintro ⟨rfl, rfl, rfl⟩; exact ⟨c', hs, hl, ht, hsep⟩
  · rintro ⟨b', c'', hs'⟩
    obtain ⟨_, h, _⟩ := hs.unique st hs' (stops_nil ok c'')
    exact hne h

/-- `next` found something that is no input element: there is no next token, nor an end. -/
theorem NextIs.bad (ok : P.Ok G) {src : List Ch} (h : NextIs G P others g c cs false (.bad src)) :
    (∀ b s n, ¬ NextToken G P.L.U g c cs b s n) ∧ ¬ NoToken G P.L.U g c cs := by
  obtain ⟨b, c', hs, hne, st, hn⟩ := h
  constructor
  · rintro b' s n ⟨c'', hs', hl', ht', hsep⟩
    obtain ⟨rfl, rfl, rfl⟩ := hs.unique st hs' (fun n hn => by rwa [← hl'.unique hn])
    exact hn _ hl' hsep
  · rintro ⟨b', c'', hs'⟩
    obtain ⟨_, h, _⟩ := hs.unique st hs' (stops_nil ok c'')
    exact hne h

/-- What the source `cs` goes on with, for restrictions: the next token under |InputElementDiv|, where
the first input element has the goal symbol `g`. -/
abbrev Ahead (G : Prods) (P : Parser) (others : List Nat) (g : Name) (cs : List Ch) (x : Next) :
    Prop :=
  NextIs G P others n%"InputElementDiv" g cs false x

theorem goesOn_spec (ok : P.Ok G) : ∀ (s : List EcmaParse.Ahead) {others : List Nat} {g : Name}
    {cs : List Ch} {x : Next} {b : Bool}, Ahead G P others g cs x → P.goesOn s x = .ok b →
    (b = true ↔ GoesOn G P.L.U g s cs) := by
  intro s
  induction s with
  | nil => intro _ g cs x b _ h; cases h; simp [GoesOn]
  | cons a s ih =>
    intro others g cs x b hx h
    cases a with
    | noLineTerminator =>
      cases x with
      | tok nl src m =>
        have ht := (NextIs.tok ok hx).1
        cases nl with
        | true =>
          simp only [goesOn, Res.ok.injEq] at h; subst h
          simp only [Bool.false_eq_true, false_iff, GoesOn]
          rintro ⟨h, _⟩
          exact h src m.st.i ((ht _ _ _).mpr ⟨rfl, rfl, rfl⟩)
        | false =>
          rw [ih hx (by simpa only [goesOn] using h)]
          simp only [GoesOn, iff_and_self]
          intro _ src' n h'
          have := ((ht _ _ _).mp h').1
          cases this
      | fin nl =>
        rw [ih hx (by simpa only [goesOn] using h)]
        simp only [GoesOn, iff_and_self]
        intro _ src' n; exact (NextIs.fin ok hx).2 _ _ _
      | bad src =>
        rw [ih hx (by simpa only [goesOn] using h)]
        simp only [GoesOn, iff_and_self]
        intro _ src' n; exact (NextIs.bad ok hx).1 _ _ _
    | elem e =>
      -- without a next token, the sequence does not come next
      have no : (∀ b s n, ¬ NextToken G P.L.U n%"InputElementDiv" g cs b s n) →
          ¬ GoesOn G P.L.U g (.elem e :: s) cs := by
        rintro hn ⟨b, src, n, h, _⟩; exact hn _ _ _ h
      cases e with
      | word w =>
        cases x with
        | tok nl src m =>
          have ht := (NextIs.tok ok hx).1
          have hr : m.rest = src.drop m.st.i := by
            obtain ⟨_, _, _, _, _, _, _, _, _, hm⟩ := hx; exact hm.rest
          simp only [goesOn] at h
          have eq : GoesOn G P.L.U g (.elem (.word w) :: s) cs ↔
              (Token.source src m.st.i).text = w ∧
                GoesOn G P.L.U n%"InputElementDiv" s (src.drop m.st.i) := by
            constructor
            · rintro ⟨b', src', n, h₁, ⟨w', he, hw⟩, h₂⟩
              obtain ⟨rfl, rfl, rfl⟩ := (ht _ _ _).mp h₁
              cases he; exact ⟨hw, h₂⟩
            · rintro ⟨hw, h₂⟩
              exact ⟨nl, src, m.st.i, (ht _ _ _).mpr ⟨rfl, rfl, rfl⟩, ⟨w, rfl, hw⟩, h₂⟩
          rw [eq]
          split at h
          · rename_i hw
            simp only [hw, true_and]
            cases s with
            | nil =>
              simp only [List.isEmpty_nil, ite_true, Res.ok.injEq] at h
              subst h; simp [GoesOn]
            | cons a s =>
              simp only [List.isEmpty_cons, Bool.false_eq_true, ite_false] at h
              split at h
              · rename_i x' hx'
                have := next_spec ok ok.div nextFuel ok.div hx'
                rw [hr] at this
                exact ih this h
              · cases h
              · cases h
          · rename_i hw; cases h; simp [hw]
        | fin nl =>
          cases h
          simp only [Bool.false_eq_true, false_iff]; exact no (NextIs.fin ok hx).2
        | bad src =>
          cases h
          simp only [Bool.false_eq_true, false_iff]; exact no (NextIs.bad ok hx).1
      | _ =>
        simp only [goesOn, Res.ok.injEq] at h; subst h
        simp only [Bool.false_eq_true, false_iff]
        rintro ⟨_, _, _, _, ⟨_, he, _⟩, _⟩; cases he

theorem goesOnAny_spec (ok : P.Ok G) {others : List Nat} {g : Name} {cs : List Ch} {x : Next}
    (hx : Ahead G P others g cs x) : ∀ {ss : List (List EcmaParse.Ahead)} {b : Bool},
    P.goesOnAny ss x = .ok b → (b = true ↔ ∃ s ∈ ss, GoesOn G P.L.U g s cs) := by
  intro ss
  induction ss with
  | nil => intro b h; cases h; simp
  | cons s ss ih =>
    intro b h
    simp only [goesOnAny] at h
    split at h
    · rename_i hs
      cases h
      have := (goesOn_spec ok s hx hs).mp rfl
      simp only [true_iff]; exact ⟨s, List.mem_cons_self, this⟩
    · rename_i hs
      have := goesOn_spec ok s hx hs
      rw [ih h]
      constructor
      · rintro ⟨s', hs', h'⟩; exact ⟨s', List.mem_cons_of_mem _ hs', h'⟩
      · rintro ⟨s', hs', h'⟩
        rcases List.mem_cons.mp hs' with rfl | hs'
        · have := this.mpr h'; cases this
        · exact ⟨s', hs', h'⟩
    · cases h
    · cases h

theorem holding_spec (ok : P.Ok G) {others : List Nat} {g : Name} {cs : List Ch} {x : Next}
    (hx : Ahead G P others g cs x) : ∀ {ks : List (Nat × Check)} {held : List Nat},
    P.holding x ks = .ok held →
      ∀ c, c ∈ held ↔ ∃ k, (c, k) ∈ ks ∧ TokenHolds G P.L.U g cs k := by
  intro ks
  induction ks with
  | nil => intro held h c; cases h; simp
  | cons ck ks ih =>
    obtain ⟨c₀, k₀⟩ := ck
    intro held h c
    simp only [holding] at h
    split at h
    · rename_i held' hh
      have ih := ih hh c
      -- adding the first restriction when it holds
      have add : ∀ {b : Bool}, (b = true ↔ TokenHolds G P.L.U g cs k₀) →
          .ok (if b then c₀ :: held' else held') = Res.ok held →
          (c ∈ held ↔ ∃ k, (c, k) ∈ (c₀, k₀) :: ks ∧ TokenHolds G P.L.U g cs k) := by
        intro b hb he
        simp only [Res.ok.injEq] at he; subst he
        simp only [List.mem_cons, _root_.Prod.mk.injEq]
        cases b with
        | true =>
          have hb := hb.mp rfl
          simp only [ite_true, List.mem_cons, ih]
          constructor
          · rintro (rfl | ⟨k, h₁, h₂⟩)
            · exact ⟨k₀, .inl ⟨rfl, rfl⟩, hb⟩
            · exact ⟨k, .inr h₁, h₂⟩
          · rintro ⟨k, ⟨rfl, rfl⟩ | h₁, h₂⟩
            · exact .inl rfl
            · exact .inr ⟨k, h₁, h₂⟩
        | false =>
          have hb : ¬ TokenHolds G P.L.U g cs k₀ := fun h => by have := hb.mpr h; cases this
          simp only [Bool.false_eq_true, ite_false, ih]
          constructor
          · rintro ⟨k, h₁, h₂⟩; exact ⟨k, .inr h₁, h₂⟩
          · rintro ⟨k, ⟨rfl, rfl⟩ | h₁, h₂⟩
            · exact absurd h₂ hb
            · exact ⟨k, h₁, h₂⟩
      cases k₀ with
      | noLineTerminator =>
        simp only at h
        split at h
        · rename_i b hb; exact add (goesOn_spec ok _ hx hb) h
        · cases h
        · cases h
      | lookahead must seqs =>
        simp only at h
        split at h
        · rename_i b hb
          refine add (b := b == must) ?_ h
          have := goesOnAny_spec ok hx hb
          simp only [TokenHolds, ← this]
          cases b <;> cases must <;> simp
        · cases h
        · cases h
      | butNot texts => exact add (b := false) (by simp [TokenHolds]) h
      | onlyIf c => exact add (b := false) (by simp [TokenHolds]) h
    · rename_i hh; exact (hh held h).elim

theorem Ok.checks (ok : P.Ok G) (c : Nat) (k : Check) :
    (c, k) ∈ P.checks ↔ P.X.checks[c]? = some k := by
  have h := ok.tables
  have : P.checks = number 0 P.X.checks := by
    simp only [ofTables] at h
    split at h
    · have := congrArg (Option.map Parser.checks) h
      simpa using this.symm
    · cases h
  rw [this, mem_number]
  constructor
  · rintro ⟨k', rfl, h⟩; simpa using h
  · intro h; exact ⟨c, by omega, h⟩

/-- `look` finds what the source goes on with, and the restrictions that hold. -/
theorem look_spec (ok : P.Ok G) {g : Name} {c : Nat} (hc : P.L.Named g c) {cs : List Ch} {x : Next}
    {held : List Nat} (h : P.look c cs = .ok (x, held)) : Ahead G P P.divTokens g cs x ∧
      ∀ c, held.contains c = true ↔ ∃ k, P.X.checks[c]? = some k ∧ TokenHolds G P.L.U g cs k := by
  simp only [look] at h
  split at h
  · rename_i x' hx
    have hx := next_spec ok ok.div nextFuel hc hx
    split at h
    · rename_i held' hh
      simp only [Res.ok.injEq, _root_.Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨hx, fun c => ?_⟩
      rw [List.contains_iff_mem, holding_spec ok hx hh c]
      simp only [ok.checks]
    · cases h
    · cases h
  · cases h
  · cases h

end Parser
end EcmaParse
