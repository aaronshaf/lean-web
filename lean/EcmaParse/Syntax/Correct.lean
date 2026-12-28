import EcmaParse.Syntax.Next

/-!
# The parser is right

`Parse.sound`: a tree that the parser returns is the parse of the source, and the only one.
`Parse.complete`: when the source has a parse, the parser returns it, or stops with `ambiguous` or
`limit`; when it reports a syntax error there is none. No assumption about the grammar is made
beyond what `Parser.Ok` checks of the compiled tables.
-/

namespace EcmaParse
open Ecma Ecma.Notation

namespace Parser
variable {G : Prods} {P : Parser} {nt g₀ : Name} {mask A : Nat} {src : List Ch}

/-- The input of the engine for the tokens `ts` of `src`, whose first input element has the goal symbol
`g₀` in restrictions. -/
abbrev inputOf (G : Prods) (P : Parser) (g₀ : Name) (src : List Ch) (ts : List Token) : Input :=
  P.X.input (tokenReading G P.L.U g₀ src ts)

/-- The parse so far is right after the tokens `ts`. -/
structure Right (G : Prods) (P : Parser) (g₀ : Name) (A : Nat) (src : List Ch) (ts : List Token)
    (w : Work) : Prop where
  toks : w.ts = ts.reverse
  st : w.st.Right P.C (inputOf G P g₀ src ts) [A]
  i : w.st.i = ts.length
  rest : w.rest = restAt src ts ts.length
  ahead : Ahead G P P.divTokens (if Nat.beq ts.length 0 then g₀ else n%"InputElementDiv") w.rest w.ahead

/-- The goal symbol of the first input element of a parse for `nt`, in restrictions. -/
abbrev start (nt : Name) : Name := firstGoal nt 0 n%"InputElementDiv"

theorem start_eq (nt : Name) (j : Nat) :
    (if Nat.beq j 0 then start nt else n%"InputElementDiv") = firstGoal nt j n%"InputElementDiv" := by
  cases j <;> rfl

theorem Ok.engine (ok : P.Ok G) : P.C.Ok := ok.compiled.ok

theorem Ok.fields (ok : P.Ok G) : P.words = .file Elem.word? (number 0 P.X.elems) ∧
    P.semis = semiElems (number 0 P.X.elems) ∧
    tokElems P.L (number 0 P.X.elems) = some P.toks ∧
    P.regExp = elemsOf n%"RegularExpressionLiteral" (number 0 P.X.elems) ∧
    P.tail = elemsOf n%"TemplateMiddle" (number 0 P.X.elems) ++
      elemsOf n%"TemplateTail" (number 0 P.X.elems) := by
  have h := ok.tables
  simp only [ofTables] at h
  split at h
  · rename_i ids toks _ htoks
    have h₁ := congrArg (Option.map Parser.words) h
    have h₂ := congrArg (Option.map Parser.semis) h
    have h₃ := congrArg (Option.map Parser.toks) h
    have h₄ := congrArg (Option.map Parser.regExp) h
    have h₅ := congrArg (Option.map Parser.tail) h
    simp only [Option.map_some, Option.some.injEq] at h₁ h₂ h₃ h₄ h₅
    exact ⟨h₁.symm, h₂.symm, by rw [htoks, h₃], h₄.symm, h₅.symm⟩
  · cases h

theorem mem_elems {X : Tables} {a : Nat} {e : Elem} :
    (a, e) ∈ number 0 X.elems ↔ X.elems[a]? = some e := by
  rw [mem_number]
  constructor
  · rintro ⟨k, rfl, h⟩; simpa using h
  · intro h; exact ⟨a, by omega, h⟩

theorem mem_elemsOf {nt : Name} {a : Nat} : a ∈ elemsOf nt (number 0 P.X.elems) ↔
    P.X.elems[a]? = some (.token nt []) := by
  simp only [elemsOf, List.mem_map, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨b, e⟩, ⟨h₁, h₂⟩, rfl⟩
    simp only at h₂; subst h₂; exact mem_elems.mp h₁
  · intro h; exact ⟨(a, _), ⟨mem_elems.mpr h, rfl⟩, rfl⟩

theorem mem_semiElems {a : Nat} {s : Semi} : ∀ {es : List (Nat × Elem)},
    (a, s) ∈ semiElems es ↔ (a, .semi s) ∈ es := by
  intro es
  induction es with
  | nil => simp [semiElems]
  | cons x es ih =>
    obtain ⟨b, e⟩ := x
    cases e <;> simp [semiElems, ih]

theorem mem_tokElems {L : Lexer} : ∀ {es : List (Nat × Elem)} {ts : List TokElem},
    tokElems L es = some ts →
    (∀ a nt ex, (a, .token nt ex) ∈ es → ∃ A, L.X.instId nt 0 = some A ∧ ⟨a, ex, A⟩ ∈ ts) ∧
    (∀ t ∈ ts, ∃ nt, (t.id, .token nt t.excluded) ∈ es ∧ L.X.instId nt 0 = some t.nt) := by
  intro es
  induction es with
  | nil => intro ts h; cases h; simp
  | cons x es ih =>
    obtain ⟨b, e⟩ := x
    intro ts h
    cases e with
    | token nt ex =>
      simp only [tokElems] at h
      split at h
      · rename_i A ts' hA hts
        cases h
        obtain ⟨h₁, h₂⟩ := ih hts
        constructor
        · intro a nt' ex' hm
          rcases List.mem_cons.mp hm with he | hm
          · cases he; exact ⟨A, hA, List.mem_cons_self⟩
          · obtain ⟨A', h, hm⟩ := h₁ a nt' ex' hm; exact ⟨A', h, List.mem_cons_of_mem _ hm⟩
        · intro t ht
          rcases List.mem_cons.mp ht with rfl | ht
          · exact ⟨nt, List.mem_cons_self, hA⟩
          · obtain ⟨nt', hm, h⟩ := h₂ t ht; exact ⟨nt', List.mem_cons_of_mem _ hm, h⟩
      · cases h
    | _ =>
      simp only [tokElems] at h
      obtain ⟨h₁, h₂⟩ := ih h
      constructor
      · intro a nt' ex' hm
        rcases List.mem_cons.mp hm with he | hm
        · cases he
        · exact h₁ a nt' ex' hm
      · intro t ht; obtain ⟨nt', hm, h⟩ := h₂ t ht; exact ⟨nt', List.mem_cons_of_mem _ hm, h⟩

/-! ## One more token -/

theorem getElem?_snoc (ts : List Token) (k : Token) {j : Nat} (h : j < ts.length) :
    (ts ++ [k])[j]? = ts[j]? := List.getElem?_append_left h

theorem getElem?_last (ts : List Token) (k : Token) : (ts ++ [k])[ts.length]? = some k := by simp

theorem restAt_snoc (ts : List Token) (k : Token) {j : Nat} (h : j ≤ ts.length) :
    restAt src (ts ++ [k]) j = restAt src ts j := by
  cases j with
  | zero => rfl
  | succ j => simp only [restAt, getElem?_snoc ts k (show j < ts.length by omega)]

theorem restAt_last (ts : List Token) (k : Token) :
    restAt src (ts ++ [k]) (ts.length + 1) = k.rest := by
  simp only [restAt, getElem?_last]

/-- A right parse stays right when a token is added to what it is compared with. -/
theorem Right.snoc (ok : P.Ok G) {ts : List Token} {w : Work} (h : Right G P g₀ A src ts w)
    (k : Token) : w.st.Right P.C (inputOf G P g₀ src (ts ++ [k])) [A] := by
  refine h.st.congr ok.engine (fun j hj a t => ?_) (fun j hj c ks => ?_)
  · rw [h.i] at hj
    simp only [inputOf, Tables.input, tokenReading, getElem?_snoc ts k hj]
  · rw [h.i] at hj
    simp only [inputOf, Tables.input, tokenReading, restAt_snoc ts k hj]

/-- The terminals that the token `k` is, in the input after it. -/
theorem term_last {ts : List Token} {k : Token} {a : Nat} {t : Raw} :
    (inputOf G P g₀ src (ts ++ [k])).term ts.length a t ↔
      ∃ e, P.X.elems[a]? = some e ∧ k.Is G P.L.U e t := by
  simp only [inputOf, Tables.input, tokenReading, getElem?_last, Option.some.injEq, exists_eq_left']

/-- The token `k` is one of the elements that may come next. -/
def Fits (G : Prods) (P : Parser) (g₀ : Name) (src : List Ch) (ts : List Token) (w : Work)
    (k : Token) : Prop :=
  ∃ a t, (inputOf G P g₀ src (ts ++ [k])).term ts.length a t ∧ w.st.permits P.C a = true

/-- `push` reads a token that fits and refuses another. `terms` has to give what the token is. -/
theorem push_fits (ok : P.Ok G) {ts : List Token} {w : Work} (h : Right G P g₀ A src ts w) {k : Token}
    {terms : Tok} (gives : Engine.Gives P.C (inputOf G P g₀ src (ts ++ [k])) [A] ts.length terms) :
    (∀ w', P.push w k terms = some (.ok w') →
      Right G P g₀ A src (ts ++ [k]) w' ∧ Fits G P g₀ src ts w k) ∧
    (P.push w k terms = none → ¬ Fits G P g₀ src ts w k) := by
  have st := h.snoc ok k
  have gives' : Engine.Gives P.C (inputOf G P g₀ src (ts ++ [k])) [A] w.st.i terms := by
    rw [h.i]; exact gives
  constructor
  · intro w' hw
    simp only [push] at hw
    split at hw
    · rename_i ahead held hl
      obtain ⟨hx, hheld⟩ := look_spec ok ok.div hl
      split at hw
      · cases hw
      · rename_i st' hf
        cases hw
        obtain ⟨st', hi⟩ := St.feed_right ok.engine st gives' (fun c ks => by
          rw [hheld c, h.i]
          simp only [inputOf, Tables.input, tokenReading, restAt_last]; rfl) hf
        refine ⟨⟨by simp [h.toks], st', by simp [hi, h.i], ?_, ?_⟩, ?_⟩
        · simp only [List.length_append, List.length_cons, List.length_nil, Nat.zero_add]
          exact (restAt_last ts k).symm
        · simp only [List.length_append, List.length_cons, List.length_nil, Nat.zero_add]
          exact hx
        · apply Classical.byContradiction
          intro hn
          have : St.feed P.C w.st terms (fun c _ => held.contains c) = none :=
            (st.feed_none ok.engine).mpr fun a t hm hp => hn ⟨a, t, gives.sound a t hm,
              (st.permits_iff ok.engine a).mpr hp⟩
          rw [this] at hf; cases hf
      · cases hw
      · cases hw
    · cases hw
    · cases hw
  · intro hw
    simp only [push] at hw
    split at hw
    · split at hw
      · rename_i hf
        rintro ⟨a, t, ht, hp⟩
        have hp := (st.permits_iff ok.engine a).mp hp
        exact st.refused ok.engine gives' hf a t (by rw [h.i]; exact ht) hp
      · cases hw
      · cases hw
      · cases hw
    · cases hw
    · cases hw

/-- What may come next is what the grammar permits. -/
theorem Right.permits (ok : P.Ok G) (hA : P.X.instId nt mask = some A) {ts : List Token} {w : Work}
    (h : Right G P (start nt) A src ts w) {e : Elem} : PermitsAfter G P.L.U nt mask src ts e ↔
      ∃ a, P.X.elems[a]? = some e ∧ w.st.permits P.C a = true := by
  unfold PermitsAfter
  rw [permitted_iff ok.compiled ok.texts hA]
  simp only [h.st.permits_iff ok.engine, h.i]

/-- A token is allowed exactly when something that it is, is permitted. -/
theorem Right.allowed (ok : P.Ok G) (hA : P.X.instId nt mask = some A) {ts : List Token} {w : Work}
    (h : Right G P (start nt) A src ts w) {k : Token} : Allowed G P.L.U nt mask src ts k ↔
      Fits G P (start nt) src ts w k := by
  simp only [Allowed, h.permits ok hA, Fits, term_last]
  constructor
  · rintro ⟨e, r, hk, a, ha, hp⟩; exact ⟨a, r, ⟨e, ha, hk⟩, hp⟩
  · rintro ⟨a, r, ⟨e, ha, hk⟩, hp⟩; exact ⟨e, r, hk, a, ha, hp⟩

/-- `push` reads an allowed token and refuses another. -/
theorem push_spec (ok : P.Ok G) (hA : P.X.instId nt mask = some A) {ts : List Token} {w : Work}
    (h : Right G P (start nt) A src ts w) {k : Token} {terms : Tok}
    (gives : Engine.Gives P.C (inputOf G P (start nt) src (ts ++ [k])) [A] ts.length terms) :
    (∀ w', P.push w k terms = some (.ok w') →
      Right G P (start nt) A src (ts ++ [k]) w' ∧ Allowed G P.L.U nt mask src ts k) ∧
    (P.push w k terms = none → ¬ Allowed G P.L.U nt mask src ts k) := by
  rw [h.allowed ok hA]; exact push_fits ok h gives

/-! ## What a token is -/

/-- The number of an element of the lexical grammar names its nonterminal in the lexer. -/
theorem Ok.tok (ok : P.Ok G) {e : TokElem} (he : e ∈ P.toks) :
    ∃ nt, P.X.elems[e.id]? = some (.token nt e.excluded) ∧ P.L.Named nt e.nt := by
  obtain ⟨_, _, ht, _⟩ := ok.fields
  obtain ⟨nt, hn, hi⟩ := (mem_tokElems ht).2 e he
  exact ⟨nt, mem_elems.mp hn, ok.named hi (by
    simp only [List.mem_cons, List.mem_append, List.mem_map]
    exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨e, he, rfl⟩))))))))⟩

/-- `tokenTerms` gives what a token of the source is, at a boundary `j` of any input that has it
there. `st` is the lexer's state after the token, which answers for the elements `toks`: at least
those that may come next. -/
theorem tokenTerms_gives (ok : P.Ok G) {I : Input} {goals : List Nat} {j : Nat} {s : List Ch}
    {st : St} {toks : List TokElem}
    (term : ∀ a t, I.term j a t ↔ ∃ e, P.X.elems[a]? = some e ∧
      (Token.source s st.i).Is G P.L.U e t)
    (sub : ∀ e ∈ toks, e ∈ P.toks)
    (answers : ∀ e ∈ toks, ∀ nt, P.L.Named nt e.nt → ∀ t,
      st.result e.nt = some t ↔ LexDerives G P.L.U nt s st.i t)
    (all : ∀ e ∈ P.toks, Permits P.C I goals j e.id → ∀ nt, P.L.Named nt e.nt → ∀ t,
      LexDerives G P.L.U nt s st.i t → e ∈ toks) :
    Engine.Gives P.C I goals j (P.tokenTerms toks s st) := by
  obtain ⟨hw, hs, ht, _, _⟩ := ok.fields
  obtain ⟨t₁, t₂⟩ := mem_tokElems ht
  have fits : ∀ a ∈ number 0 P.X.elems, ∀ n, Elem.word? a = some n → Tab.fits n = true := by
    intro a _ n h
    obtain ⟨_, e⟩ := a
    cases e <;> cases h
    simp only [Tab.fits, Nat.blt_eq]
    exact Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide)
  constructor
  · intro a t hm'
    rw [term]
    simp only [tokenTerms, List.mem_append, List.mem_map, List.mem_filter, decide_eq_true_eq,
      List.mem_filterMap] at hm'
    rcases hm' with ⟨⟨a', e⟩, ⟨hw', he⟩, h⟩ | h | ⟨e, he, h⟩
    · cases h
      rw [hw, Tab.mem_file _ _ fits] at hw'
      simp only at he; subst he
      exact ⟨_, mem_elems.mp hw'.1, rfl, rfl⟩
    · split at h
      · rename_i htext
        obtain ⟨⟨a', s'⟩, hs', h⟩ := List.mem_map.mp h
        cases h
        rw [hs, mem_semiElems] at hs'
        exact ⟨_, mem_elems.mp hs', htext, rfl⟩
      · cases h
    · split at h
      · cases h
      · rename_i hex
        obtain ⟨t', ht', h⟩ := Option.map_eq_some_iff.mp h
        cases h
        obtain ⟨nt', hn, hN⟩ := ok.tok (sub e he)
        exact ⟨_, hn, t', (answers e he nt' hN t').mp ht', hex, rfl⟩
  · intro a t ht' hp
    rw [term] at ht'
    obtain ⟨e, he, hk⟩ := ht'
    simp only [tokenTerms, List.mem_append, List.mem_map, List.mem_filter, decide_eq_true_eq,
      List.mem_filterMap]
    cases e with
    | word w' =>
      obtain ⟨rfl, rfl⟩ := hk
      refine .inl ⟨(a, _), ⟨?_, rfl⟩, rfl⟩
      rw [hw, Tab.mem_file _ _ fits]
      exact ⟨mem_elems.mpr he, rfl⟩
    | semi s' =>
      obtain ⟨htext, rfl⟩ := hk
      refine .inr (.inl ?_)
      rw [ite_eq_left htext]
      refine List.mem_map.mpr ⟨(a, s'), ?_, rfl⟩
      rw [hs, mem_semiElems]; exact mem_elems.mpr he
    | token nt' ex =>
      obtain ⟨t', hd, hex, rfl⟩ := hk
      obtain ⟨A', hi, hmem⟩ := t₁ a nt' ex (mem_elems.mpr he)
      obtain ⟨nt'', hn, hN⟩ := ok.tok hmem
      rw [he] at hn; cases hn
      have hmem' := all _ hmem hp _ hN _ hd
      refine .inr (.inr ⟨_, hmem', ?_⟩)
      rw [ite_eq_right hex, (answers _ hmem' _ hN t').mpr hd]
      rfl
    | char c => cases hk
    | cls d => cases hk

/-- `semiTerms` gives what an inserted semicolon is. -/
theorem semiTerms_gives (ok : P.Ok G) (ts : List Token) (doWhile : Bool) (pos : Nat)
    (rest : List Ch) : Engine.Gives P.C (inputOf G P g₀ src (ts ++ [.semicolon doWhile pos rest])) [A]
      ts.length (P.semiTerms doWhile pos) := by
  obtain ⟨_, hs, _⟩ := ok.fields
  have key : ∀ a t, (a, t) ∈ (P.semiTerms doWhile pos).terms ↔
      (inputOf G P g₀ src (ts ++ [.semicolon doWhile pos rest])).term ts.length a t := by
    intro a t
    rw [term_last]
    simp only [semiTerms, List.mem_map, List.mem_filter, Bool.or_eq_true, decide_eq_true_eq,
      Bool.and_eq_true, Bool.not_eq_true']
    constructor
    · rintro ⟨⟨a', s⟩, ⟨hm, hc⟩, h⟩
      cases h
      rw [hs, mem_semiElems] at hm
      exact ⟨_, mem_elems.mp hm, hc, rfl⟩
    · rintro ⟨e, he, hk⟩
      cases e with
      | semi s =>
        obtain ⟨hc, rfl⟩ := hk
        refine ⟨(a, s), ⟨?_, hc⟩, rfl⟩
        rw [hs, mem_semiElems]; exact mem_elems.mpr he
      | _ => cases hk
  exact ⟨fun a t h => (key a t).mp h, fun a t h _ => (key a t).mpr h⟩

/-! ## The next token under the right goal symbol -/

/-- The number of the goal symbol of a first input element. -/
theorem Ok.first (ok : P.Ok G) (nt : Name) (j : Nat) {gN : Name} {g : Nat} (hg : P.L.Named gN g) :
    P.L.Named (firstGoal nt j gN)
      (if Nat.beq j 0 && startsScript nt then P.ids.hashbang else g) := by
  unfold firstGoal startsScript
  by_cases h : (Nat.beq j 0 && (Nat.beq nt n%"Script" || Nat.beq nt n%"Module")) = true
  · rw [ite_eq_left h, ite_eq_left h]; exact ok.named ok.ids.2.2.2.2.1 (by simp)
  · rw [ite_eq_right h, ite_eq_right h]; exact hg

theorem Right.isEmpty {ts : List Token} {w : Work} (h : Right G P (start nt) A src ts w) :
    w.ts.isEmpty = ts.isEmpty := by
  rw [h.toks]; cases ts <;> simp

/-- The parser's test for an element of the lexical grammar is the grammar's. -/
theorem Right.any (ok : P.Ok G) (hA : P.X.instId nt mask = some A) {ts : List Token} {w : Work}
    (h : Right G P (start nt) A src ts w) (e : Name) :
    (∃ a ∈ elemsOf e (number 0 P.X.elems), w.st.permits P.C a = true) ↔
      PermitsAfter G P.L.U nt mask src ts (.token e []) := by
  rw [h.permits ok hA]
  constructor
  · rintro ⟨a, ha, hp⟩; exact ⟨a, mem_elemsOf.mp ha, hp⟩
  · rintro ⟨a, ha, hp⟩; exact ⟨a, mem_elemsOf.mpr ha, hp⟩

/-- `nextToken` goes to the next token under the goal symbol of §12, and its match answers for every
token that is permitted. -/
theorem nextToken_spec (ok : P.Ok G) (hA : P.X.instId nt mask = some A) {ts : List Token}
    {w : Work} (h : Right G P (start nt) A src ts w) {x : Next}
    (hx : (P.nextToken (startsScript nt) w).1 = .ok x) :
    ∃ g others, GoalAfter G P.L.U nt mask src ts g ∧
      NextIs G P others g (firstGoal nt ts.length g) (restAt src ts ts.length) false x ∧
      (∀ e ∈ (P.nextToken (startsScript nt) w).2, e ∈ P.toks ∧ e.nt ∈ others) ∧
      (∀ e ∈ P.toks, w.st.permits P.C e.id = true → e ∈ (P.nextToken (startsScript nt) w).2) := by
  obtain ⟨_, _, _, hr, ht⟩ := ok.fields
  have regExp : P.regExp.any (w.st.permits P.C) = true ↔
      PermitsAfter G P.L.U nt mask src ts (.token n%"RegularExpressionLiteral" []) := by
    rw [← h.any ok hA, hr, List.any_eq_true]
  have tail : P.tail.any (w.st.permits P.C) = true ↔
      PermitsAfter G P.L.U nt mask src ts (.token n%"TemplateMiddle" []) ∨
        PermitsAfter G P.L.U nt mask src ts (.token n%"TemplateTail" []) := by
    rw [← h.any ok hA, ← h.any ok hA, ht, List.any_eq_true]
    simp only [List.mem_append, or_and_right, exists_or]
  obtain ⟨i₁, i₂, i₃, i₄, i₅, _⟩ := ok.ids
  -- reading under a goal symbol
  have read : ∀ {gN : Name} {g : Nat}, P.L.X.instId gN 0 = some g →
      g ∈ [P.ids.div, P.ids.regExp, P.ids.regExpOrTail, P.ids.tail] → ∀ {others : List Nat},
      P.next g others nextFuel (P.firstGoalId (startsScript nt) w g) w.rest false = .ok x →
      NextIs G P others gN (firstGoal nt ts.length gN) (restAt src ts ts.length) false x := by
    intro gN g hg hm others hx
    have hg : P.L.Named gN g := ok.named hg (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm ⊢
      rcases hm with rfl | rfl | rfl | rfl <;> simp)
    have hc : P.L.Named (firstGoal nt ts.length gN) (P.firstGoalId (startsScript nt) w g) := by
      have : ts.isEmpty = Nat.beq ts.length 0 := by cases ts <;> rfl
      rw [firstGoalId, h.isEmpty, this]; exact ok.first nt _ hg
    rw [← h.rest]
    exact next_spec ok hg nextFuel hc hx
  have toks : (P.nextToken (startsScript nt) w).2 =
      P.toks.filter fun e => w.st.permits P.C e.id := rfl
  have all : ∀ e ∈ P.toks, w.st.permits P.C e.id = true →
      e ∈ (P.nextToken (startsScript nt) w).2 := by
    intro e he hp; rw [toks]; exact List.mem_filter.mpr ⟨he, hp⟩
  have sub : ∀ e ∈ (P.nextToken (startsScript nt) w).2, e ∈ P.toks ∧
      e.nt ∈ (P.toks.filter fun e => w.st.permits P.C e.id).map (·.nt) := by
    intro e he; rw [toks] at he
    exact ⟨(List.mem_filter.mp he).1, List.mem_map.mpr ⟨e, he, rfl⟩⟩
  simp only [nextToken] at hx
  split at hx
  · rename_i hR hT
    exact ⟨_, _, .inl ⟨regExp.mp hR, tail.mp hT, rfl⟩, read i₃ (by simp) hx, sub, all⟩
  · rename_i hR hT
    have hT : ¬ P.tail.any (w.st.permits P.C) = true := by rw [hT]; simp
    exact ⟨_, _, .inr (.inl ⟨regExp.mp hR, fun h => hT (tail.mpr h), rfl⟩),
      read i₂ (by simp) hx, sub, all⟩
  · rename_i hR hT
    have hR : ¬ P.regExp.any (w.st.permits P.C) = true := by rw [hR]; simp
    exact ⟨_, _, .inr (.inr (.inl ⟨fun h => hR (regExp.mpr h), tail.mp hT, rfl⟩)),
      read i₄ (by simp) hx, sub, all⟩
  · rename_i hR hT
    have hR' : ¬ P.regExp.any (w.st.permits P.C) = true := by rw [hR]; simp
    have hT' : ¬ P.tail.any (w.st.permits P.C) = true := by rw [hT]; simp
    have goal : GoalAfter G P.L.U nt mask src ts n%"InputElementDiv" :=
      .inr (.inr (.inr ⟨fun h => hR' (regExp.mpr h), fun h => hT' (tail.mpr h), rfl⟩))
    -- the state of the parse has it already
    cases hx
    refine ⟨_, P.divTokens, goal, by rw [← h.rest, ← start_eq]; exact h.ahead, fun e he => ?_, all⟩
    rw [toks] at he
    obtain ⟨he, hp⟩ := List.mem_filter.mp he
    refine ⟨he, List.mem_map.mpr ⟨e, List.mem_filter.mpr ⟨he, ?_⟩, rfl⟩⟩
    simp only [Bool.not_eq_true', Bool.or_eq_false_iff]
    constructor
    · cases hc : P.regExp.contains e.id with
      | false => rfl
      | true => exact absurd (List.any_eq_true.mpr ⟨_, List.contains_iff_mem.mp hc, hp⟩) hR'
    · cases hc : P.tail.contains e.id with
      | false => rfl
      | true => exact absurd (List.any_eq_true.mpr ⟨_, List.contains_iff_mem.mp hc, hp⟩) hT'

/-- There is one goal symbol. -/
theorem GoalAfter.unique {U : Unicode} {ts : List Token} {g g' : Name} (h : GoalAfter G U nt mask src ts g)
    (h' : GoalAfter G U nt mask src ts g') : g = g' := by
  unfold GoalAfter at h h'
  rcases h with ⟨a, b, rfl⟩ | ⟨a, b, rfl⟩ | ⟨a, b, rfl⟩ | ⟨a, b, rfl⟩ <;>
    rcases h' with ⟨a', b', rfl⟩ | ⟨a', b', rfl⟩ | ⟨a', b', rfl⟩ | ⟨a', b', rfl⟩ <;>
    first | rfl | exact absurd a a' | exact absurd a' a | exact absurd b b' | exact absurd b' b

/-! ## The end of the source -/

/-- `finish` returns what the grammar derives from the tokens. -/
theorem finish_derives (ok : P.Ok G) (hA : P.X.instId nt mask = some A) {ts : List Token} {w : Work}
    (h : Right G P g₀ A src ts w) (t : Raw) : P.finish A w = some t ↔
      Derives G .tokens (tokenReading G P.L.U g₀ src ts) nt mask 0 ts.length t := by
  rw [compile_correct ok.compiled hA]
  cases ts with
  | nil =>
    have : w.ts = [] := by rw [h.toks]; rfl
    simp only [finish, this, List.length_nil, true_and]
    constructor
    · exact .inr
    · rintro (hd | ht)
      · have := Engine.Der.lt ok.engine hd; omega
      · exact ht
  | cons k ts =>
    have hw : ∃ k' ts', w.ts = k' :: ts' := by
      cases hw : w.ts with
      | nil => have := h.toks; rw [hw] at this; simp at this
      | cons k' ts' => exact ⟨k', ts', rfl⟩
    obtain ⟨k', ts', hw⟩ := hw
    simp only [finish, hw, List.length_cons, Nat.right_eq_add, Nat.add_eq_zero_iff,
      Nat.succ_ne_self, and_false, false_and, or_false]
    rw [show ts.length + 1 = w.st.i by rw [h.i]; rfl]
    exact ⟨fun ht => (h.st.result_sound List.mem_cons_self ht).1,
      fun hd => h.st.result_complete List.mem_cons_self hd⟩

/-- `finish` returns the parse tree of the tokens, or there is none. -/
theorem finish_spec (ok : P.Ok G) (hA : P.X.instId nt mask = some A) {ts : List Token} {w : Work}
    (h : Right G P (start nt) A src ts w) (t : Raw) :
    P.finish A w = some t ↔ Tree G P.L.U nt mask src ts t := finish_derives ok hA h t

theorem finish_none (ok : P.Ok G) (hA : P.X.instId nt mask = some A) {ts : List Token} {w : Work}
    (h : Right G P (start nt) A src ts w) :
    P.finish A w = none ↔ ∀ t, ¬ Tree G P.L.U nt mask src ts t := by
  simp only [← finish_spec ok hA h]
  cases P.finish A w <;> simp

theorem Right.lastStop {ts : List Token} {w : Work} (h : Right G P (start nt) A src ts w) :
    w.lastStop = lastStop ts := by
  unfold Work.lastStop EcmaParse.lastStop
  rw [h.toks]
  cases hr : ts.reverse with
  | nil => rw [List.reverse_eq_nil_iff.mp hr]; rfl
  | cons k ks =>
    have : ts.getLast? = some k := by rw [List.getLast?_eq_head?_reverse, hr]; rfl
    rw [this]; rfl

theorem Right.head {ts : List Token} {w : Work} (h : Right G P (start nt) A src ts w) :
    w.ts.head? = ts.getLast? := by rw [h.toks, List.getLast?_eq_head?_reverse]

/-- A source read as more than `ts` has a next token after `ts`. -/
theorem _root_.EcmaParse.Reads.next {U : Unicode} {ts ts' : List Token} (h : Reads G U nt mask src ts')
    (hp : ts <+: ts') : ts = ts' ∨ ∃ k, Follows G U nt mask src ts k ∧ ts ++ [k] <+: ts' := by
  induction h with
  | nil => exact .inl (List.prefix_nil.mp hp)
  | @snoc ts₁ k _ hf ih =>
    rcases List.prefix_concat_iff.mp hp with rfl | hp
    · exact .inl rfl
    · rcases ih hp with rfl | ⟨k', hk, hp'⟩
      · exact .inr ⟨k, hf, List.prefix_refl _⟩
      · exact .inr ⟨k', hk, hp'.trans (List.prefix_append _ _)⟩

/-- A parse whose tokens go on from `ts`. -/
def ParseFrom (G : Prods) (U : Unicode) (nt : Name) (mask : Nat) (src : List Ch) (ts : List Token)
    (ts' : List Token) (t : Raw) : Prop :=
  ∃ ts₁, ts <+: ts₁ ∧ Reads G U nt mask src ts₁ ∧ Finished G U nt mask src ts₁ ∧
    ((ts' = ts₁ ∧ Tree G U nt mask src ts₁ t) ∨
     (ts' = ts₁ ++ [.semicolon false (EcmaParse.lastStop ts₁) []] ∧
      (∀ t', ¬ Tree G U nt mask src ts₁ t') ∧
      Tree G U nt mask src (ts₁ ++ [.semicolon false (EcmaParse.lastStop ts₁) []]) t))

theorem parseFrom_nil {U : Unicode} {ts : List Token} {t : Raw} :
    ParseFrom G U nt mask src [] ts t ↔ IsParse G U nt mask src ts t := by
  constructor
  · rintro ⟨ts₁, _, hr, hf, ⟨rfl, ht⟩ | ⟨rfl, hn, ht⟩⟩
    · exact .whole hr hf ht
    · exact .semicolon hr hf hn ht
  · intro h
    cases h with
    | whole hr hf ht => exact ⟨_, List.nil_prefix, hr, hf, .inl ⟨rfl, ht⟩⟩
    | semicolon hr hf hn ht => exact ⟨_, List.nil_prefix, hr, hf, .inr ⟨rfl, hn, ht⟩⟩

/-- The last token of a tree is allowed after the others. -/
theorem Right.allowed_of_tree (ok : P.Ok G) (hA : P.X.instId nt mask = some A) {ts : List Token}
    {w : Work} (h : Right G P (start nt) A src ts w) {k : Token} {t : Raw}
    (ht : Tree G P.L.U nt mask src (ts ++ [k]) t) : Allowed G P.L.U nt mask src ts k := by
  unfold Tree at ht
  rw [compile_correct ok.compiled hA] at ht
  rcases ht with hd | ⟨h0, _⟩
  · obtain ⟨θ, hi, _⟩ := Item.of_der (goals := [A]) List.mem_cons_self hd
    obtain ⟨a, t', hp, ht'⟩ := hi.through ts.length (by simp)
    exact (h.allowed ok hA).mpr
      ⟨a, t', ht', ((h.snoc ok k).permits_iff ok.engine a).mpr (by rw [h.i]; exact hp)⟩
  · simp at h0

/-- What an outcome says about the parses that go on from `ts`. -/
def Answers (G : Prods) (U : Unicode) (nt : Name) (mask : Nat) (src : List Ch) (ts : List Token) :
    Outcome → Prop
  | .tree ts' t => ParseFrom G U nt mask src ts ts' t ∧
      ∀ ts₂ t₂, ParseFrom G U nt mask src ts ts₂ t₂ → ts₂ = ts' ∧ t₂ = t
  | .syntaxError _ => ∀ ts' t, ¬ ParseFrom G U nt mask src ts ts' t
  | .ambiguous | .limit => True

/-- The answer after one more token is the answer before it, when that token is the only way to go
on. -/
theorem Answers.step {U : Unicode} {ts : List Token} {k : Token} {o : Outcome}
    (h : Answers G U nt mask src (ts ++ [k]) o)
    (only : ∀ k', Follows G U nt mask src ts k' → k' = k)
    (more : ¬ Finished G U nt mask src ts) : Answers G U nt mask src ts o := by
  -- a parse that goes on from `ts` goes on from `ts ++ [k]`
  have up : ∀ {ts' t}, ParseFrom G U nt mask src ts ts' t →
      ParseFrom G U nt mask src (ts ++ [k]) ts' t := by
    rintro ts' t ⟨ts₁, hp, hr, hf, ht⟩
    rcases hr.next hp with rfl | ⟨k', hk, hp'⟩
    · exact absurd hf more
    · obtain rfl := only k' hk
      exact ⟨ts₁, hp', hr, hf, ht⟩
  cases o with
  | tree ts' t =>
    obtain ⟨⟨ts₁, hp, h₁⟩, h₂⟩ := h
    exact ⟨⟨ts₁, (List.prefix_append _ _).trans hp, h₁⟩, fun ts₂ t₂ h => h₂ ts₂ t₂ (up h)⟩
  | syntaxError n => exact fun ts' t h' => h ts' t (up h')
  | ambiguous => trivial
  | limit => trivial

theorem loop_spec (ok : P.Ok G) (hA : P.X.instId nt mask = some A) :
    ∀ (f : Nat) {ts : List Token} {w : Work}, Right G P (start nt) A src ts w → Reads G P.L.U nt mask src ts →
      Answers G P.L.U nt mask src ts (P.loop A (startsScript nt) f w) := by
  intro f
  induction f with
  | zero => intro ts w _ _; trivial
  | succ f ih =>
    intro ts w h hr
    simp only [loop]
    split
    · trivial
    · trivial
    · -- no input element: no parse goes on from here
      rename_i s hx
      obtain ⟨g, others, hg, hn, _, _⟩ := nextToken_spec ok hA h hx
      obtain ⟨n₁, n₂⟩ := NextIs.bad ok hn
      rintro ts' t ⟨ts₁, hp, hr₁, hf, _⟩
      rcases hr₁.next hp with rfl | ⟨k, hk, _⟩
      · obtain ⟨g', hg', hf⟩ := hf
        rw [← GoalAfter.unique hg hg'] at hf; exact n₂ hf
      · cases hk with
        | token hg' h' _ => rw [← GoalAfter.unique hg hg'] at h'; exact n₁ _ _ _ h'
        | semicolon hg' h' _ _ _ => rw [← GoalAfter.unique hg hg'] at h'; exact n₁ _ _ _ h'
        | doWhile hg' h' _ _ _ _ => rw [← GoalAfter.unique hg hg'] at h'; exact n₁ _ _ _ h'
    · -- the end of the source
      rename_i nl hx
      obtain ⟨g, others, hg, hn, _, _⟩ := nextToken_spec ok hA h hx
      obtain ⟨n₁, n₂⟩ := NextIs.fin ok hn
      have fin : Finished G P.L.U nt mask src ts := ⟨g, hg, n₁⟩
      -- so a parse that goes on from here ends here
      have here : ∀ {ts₁}, ts <+: ts₁ → Reads G P.L.U nt mask src ts₁ → ts₁ = ts := by
        intro ts₁ hp hr₁
        rcases hr₁.next hp with rfl | ⟨k, hk, _⟩
        · rfl
        · cases hk with
          | token hg' h' _ => rw [← GoalAfter.unique hg hg'] at h'; exact absurd h' (n₂ _ _ _)
          | semicolon hg' h' _ _ _ =>
            rw [← GoalAfter.unique hg hg'] at h'; exact absurd h' (n₂ _ _ _)
          | doWhile hg' h' _ _ _ _ =>
            rw [← GoalAfter.unique hg hg'] at h'; exact absurd h' (n₂ _ _ _)
      split
      · rename_i t ht
        have ht' := (finish_spec ok hA h t).mp ht
        rw [h.toks, List.reverse_reverse]
        refine ⟨⟨ts, List.prefix_refl _, hr, fin, .inl ⟨rfl, ht'⟩⟩, ?_⟩
        rintro ts₂ t₂ ⟨ts₁, hp, hr₁, _, ⟨rfl, h₂⟩ | ⟨_, none, _⟩⟩
        · obtain rfl := here hp hr₁
          refine ⟨rfl, ?_⟩
          have := (finish_spec ok hA h t₂).mpr h₂
          rw [ht] at this; cases this; rfl
        · obtain rfl := here hp hr₁
          exact absurd ht' (none t)
      · rename_i ht
        have none := (finish_none ok hA h).mp ht
        rw [h.lastStop]
        obtain ⟨p₁, p₂⟩ := push_spec ok hA h
          (semiTerms_gives ok ts false (EcmaParse.lastStop ts) [])
        -- the only parse is with a semicolon at the end
        have semi : ∀ {ts₂ t₂}, ParseFrom G P.L.U nt mask src ts ts₂ t₂ →
            ts₂ = ts ++ [.semicolon false (EcmaParse.lastStop ts) []] ∧
            Tree G P.L.U nt mask src (ts ++ [.semicolon false (EcmaParse.lastStop ts) []]) t₂ := by
          rintro ts₂ t₂ ⟨ts₁, hp, hr₁, _, ⟨rfl, h₂⟩ | ⟨rfl, _, h₂⟩⟩
          · obtain rfl := here hp hr₁; exact absurd h₂ (none t₂)
          · obtain rfl := here hp hr₁; exact ⟨rfl, h₂⟩
        split
        · rename_i w' hw
          obtain ⟨h', _⟩ := p₁ w' hw
          split
          · rename_i t' ht'
            have ht'' := (finish_spec ok hA h' t').mp ht'
            rw [h'.toks, List.reverse_reverse]
            refine ⟨⟨ts, List.prefix_refl _, hr, fin, .inr ⟨rfl, none, ht''⟩⟩, fun ts₂ t₂ hp => ?_⟩
            obtain ⟨rfl, h₂⟩ := semi hp
            refine ⟨rfl, ?_⟩
            have := (finish_spec ok hA h' t₂).mpr h₂
            rw [ht'] at this; cases this; rfl
          · rename_i ht'
            intro ts₂ t₂ hp
            exact (finish_none ok hA h').mp ht' t₂ (semi hp).2
        · trivial
        · trivial
        · rename_i hw
          intro ts₂ t₂ hp
          -- a tree over the semicolon would have it allowed
          exact p₂ hw (h.allowed_of_tree ok hA (semi hp).2)
    · -- a token
      rename_i nl s m hx
      obtain ⟨g, others, hg, hn, sub, all⟩ := nextToken_spec ok hA h hx
      obtain ⟨n₁, n₂⟩ := NextIs.tok ok hn
      have hm : ∃ g', m.Right P.L g' (g' :: (P.ids.trivia ++ P.ids.numeric :: others)) s := by
        obtain ⟨_, _, g', _, _, _, _, _, _, hm⟩ := hn; exact ⟨g', hm⟩
      obtain ⟨g', hm⟩ := hm
      have next : NextToken G P.L.U g (firstGoal nt ts.length g) (restAt src ts ts.length) nl s m.st.i :=
        (n₁ _ _ _).mpr ⟨rfl, rfl, rfl⟩
      have more : ¬ Finished G P.L.U nt mask src ts := by
        rintro ⟨g'', hg', hf⟩; rw [← GoalAfter.unique hg hg'] at hf; exact n₂ hf
      -- no parse goes on from here when no token follows
      have over : (∀ k, ¬ Follows G P.L.U nt mask src ts k) → ∀ n,
          Answers G P.L.U nt mask src ts (.syntaxError n) := by
        rintro none n ts' t ⟨ts₁, hp, hr₁, hf, _⟩
        rcases hr₁.next hp with rfl | ⟨k, hk, _⟩
        · exact more hf
        · exact none k hk
      obtain ⟨p₁, p₂⟩ := push_spec ok hA h (k := .source s m.st.i)
        (tokenTerms_gives ok (fun a t => term_last) (fun e he => (sub e he).1)
          (fun e he nt hN t => Lexer.Match.answers ok.lexer hm hN (by simp [(sub e he).2]) t)
          (fun e he hp _ _ _ _ => all e he
            (((h.snoc ok _).permits_iff ok.engine e.id).mpr (by rw [h.i]; exact hp))))
      split
      · -- it is allowed
        rename_i w' hw
        obtain ⟨h', al⟩ := p₁ w' hw
        refine (ih h' (.snoc hr (.token hg next al))).step (fun k' hk => ?_) more
        cases hk with
        | token hg' h' _ =>
          rw [← GoalAfter.unique hg hg'] at h'
          obtain ⟨_, rfl, rfl⟩ := (n₁ _ _ _).mp h'; rfl
        | semicolon hg' h' na _ _ =>
          rw [← GoalAfter.unique hg hg'] at h'
          obtain ⟨_, rfl, rfl⟩ := (n₁ _ _ _).mp h'; exact absurd al na
        | doWhile hg' h' na _ _ _ =>
          rw [← GoalAfter.unique hg hg'] at h'
          obtain ⟨_, rfl, rfl⟩ := (n₁ _ _ _).mp h'; exact absurd al na
      · trivial
      · trivial
      · -- it is an offending token
        rename_i hw
        have na := p₂ hw
        have any : (nl || decide ((Token.source s m.st.i).text = [0x7D])) = true ↔
            (nl = true ∨ (Token.source s m.st.i).text = [0x7D]) := by simp
        have paren : decide (w.ts.head?.map Token.text = some [0x29]) = true ↔
            ts.getLast?.map Token.text = some [0x29] := by rw [h.head]; simp
        split
        · rename_i hc
          rw [h.lastStop]
          obtain ⟨q₁, q₂⟩ := push_spec ok hA h (semiTerms_gives ok ts
            (!(nl || decide ((Token.source s m.st.i).text = [0x7D]))) (EcmaParse.lastStop ts) s)
          -- the only token that can follow is this semicolon
          have only : ∀ k', Follows G P.L.U nt mask src ts k' → k' =
              .semicolon (!(nl || decide ((Token.source s m.st.i).text = [0x7D])))
                (EcmaParse.lastStop ts) s := by
            intro k' hk
            cases hk with
            | token hg' h' al =>
              rw [← GoalAfter.unique hg hg'] at h'
              obtain ⟨_, rfl, rfl⟩ := (n₁ _ _ _).mp h'; exact absurd al na
            | semicolon hg' h' _ hc' _ =>
              rw [← GoalAfter.unique hg hg'] at h'
              obtain ⟨e₁, e₂, e₃⟩ := (n₁ _ _ _).mp h'
              rw [e₁, e₂, e₃] at hc'
              rw [any.mpr hc', e₂]; rfl
            | doWhile hg' h' _ hc' _ _ =>
              rw [← GoalAfter.unique hg hg'] at h'
              obtain ⟨e₁, e₂, e₃⟩ := (n₁ _ _ _).mp h'
              rw [e₁, e₂, e₃] at hc'
              have : (nl || decide ((Token.source s m.st.i).text = [0x7D])) = false := by
                cases hb : (nl || decide ((Token.source s m.st.i).text = [0x7D])) with
                | false => rfl
                | true => exact absurd (any.mp hb) hc'
              rw [this, e₂]; rfl
          split
          · rename_i w' hw'
            obtain ⟨h', al⟩ := q₁ w' hw'
            refine (ih h' (.snoc hr ?_)).step only more
            cases hb : (nl || decide ((Token.source s m.st.i).text = [0x7D])) with
            | true =>
              rw [hb] at al
              exact .semicolon hg next na (any.mp hb) al
            | false =>
              rw [hb] at al hc
              refine .doWhile hg next na (fun h => ?_) (paren.mp (by simpa using hc)) al
              rw [any.mpr h] at hb; cases hb
          · trivial
          · trivial
          · rename_i hw'
            refine over (fun k' hk => ?_) _
            have na' := q₂ hw'
            rw [← only k' hk] at na'
            cases hk with
            | token hg' h' al =>
              rw [← GoalAfter.unique hg hg'] at h'
              obtain ⟨_, e₂, e₃⟩ := (n₁ _ _ _).mp h'
              rw [e₂, e₃] at al; exact na al
            | semicolon _ _ _ _ al => exact na' al
            | doWhile _ _ _ _ _ al => exact na' al
        · rename_i hc
          refine over (fun k' hk => ?_) _
          cases hk with
          | token hg' h' al =>
            rw [← GoalAfter.unique hg hg'] at h'
            obtain ⟨_, rfl, rfl⟩ := (n₁ _ _ _).mp h'; exact na al
          | semicolon hg' h' _ hc' _ =>
            rw [← GoalAfter.unique hg hg'] at h'
            obtain ⟨e₁, e₂, e₃⟩ := (n₁ _ _ _).mp h'
            rw [e₁, e₂, e₃] at hc'
            exact hc (by rw [any.mpr hc']; rfl)
          | doWhile hg' h' _ _ hc' _ =>
            exact hc (by rw [paren.mpr hc', Bool.or_true])

/-- A parse starts right. -/
theorem start_spec (ok : P.Ok G) {c : Nat} (hc : P.L.Named g₀ c) {w : Work}
    (h : P.start? A c src = .ok w) : Right G P g₀ A src [] w := by
  simp only [start?] at h
  split at h
  · cases h
  · cases h
  · rename_i ahead held hl
    obtain ⟨hx, hheld⟩ := look_spec ok hc hl
    split at h
    · cases h
    · cases h
    · rename_i st hs
      cases h
      obtain ⟨right, hi⟩ := St.init_right (I := inputOf G P g₀ src []) ok.engine
        (fun c ks => by rw [hheld c]; rfl) hs
      exact ⟨rfl, right, hi, rfl, hx⟩

/-- What `run` answers is right. -/
theorem run_spec (ok : P.Ok G) {o : Outcome} (h : P.run nt mask src = some o) :
    Answers G P.L.U nt mask src [] o := by
  simp only [run] at h
  split at h
  · cases h
  · rename_i A hA
    simp only [Option.some.injEq] at h
    split at h
    · subst h; trivial
    · subst h; trivial
    · rename_i w hw
      rw [← h]
      exact loop_spec ok hA _ (start_spec ok (ok.first nt 0 ok.div) hw) .nil

end Parser

/-- A tree that the parser returns is the parse of the source, and the only one. -/
theorem Parse.sound {G : Prods} {P : Parser} (ok : P.Ok G) {nt : Name} {mask : Nat}
    {src : List Ch} {ts : List Token} {t : Raw} (h : P.run nt mask src = some (.tree ts t)) :
    IsParse G P.L.U nt mask src ts t ∧
      ∀ ts' t', IsParse G P.L.U nt mask src ts' t' → ts' = ts ∧ t' = t := by
  obtain ⟨h₁, h₂⟩ := Parser.run_spec ok h
  exact ⟨Parser.parseFrom_nil.mp h₁, fun ts' t' h => h₂ ts' t' (Parser.parseFrom_nil.mpr h)⟩

/-- When the parser reports a syntax error, the source has no parse. -/
theorem Parse.refuses {G : Prods} {P : Parser} (ok : P.Ok G) {nt : Name} {mask n : Nat}
    {src : List Ch} (h : P.run nt mask src = some (.syntaxError n)) :
    ∀ ts t, ¬ IsParse G P.L.U nt mask src ts t :=
  fun ts t h' => Parser.run_spec ok h ts t (Parser.parseFrom_nil.mpr h')

/-- When the source has a parse, the parser returns it, unless it stops with `ambiguous` or
`limit`. -/
theorem Parse.complete {G : Prods} {P : Parser} (ok : P.Ok G) {nt : Name} {mask : Nat}
    {src : List Ch} {ts : List Token} {t : Raw} (h : IsParse G P.L.U nt mask src ts t)
    (goal : (P.X.instId nt mask).isSome = true) :
    P.run nt mask src = some (.tree ts t) ∨ P.run nt mask src = some .ambiguous ∨
      P.run nt mask src = some .limit := by
  cases ho : P.run nt mask src with
  | none =>
    simp only [Parser.run] at ho
    split at ho
    · rename_i hn; rw [hn] at goal; cases goal
    · cases ho
  | some o =>
    cases o with
    | tree ts' t' =>
      obtain ⟨rfl, rfl⟩ := (Parse.sound ok ho).2 ts t h; exact .inl rfl
    | syntaxError n => exact absurd h (Parse.refuses ok ho ts t)
    | ambiguous => exact .inr (.inl rfl)
    | limit => exact .inr (.inr rfl)

end EcmaParse
