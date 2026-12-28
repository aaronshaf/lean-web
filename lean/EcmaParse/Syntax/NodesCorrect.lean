import EcmaParse.Syntax.AgainCorrect
import EcmaParse.Syntax.Nodes

/-!
# The Parse Nodes are right

The pass of `Finish.lean` goes over a derivation, child by child and token by token. `node_spec` says that
what it returns is the Parse Node of the tree, and `node_refused` that there is none when it finds an error;
both by recursion on the tree, for covers nested to any depth.
-/

namespace EcmaParse
open Ecma Ecma.Notation

namespace Nodes
variable {G : Prods} {R : Reading} {n : Nat}

/-! ## The children of a derivation -/

mutual
/-- A child in a derivation over `n` tokens, with the boundaries around what it derives. -/
inductive KidAt (G : Prods) (R : Reading) (n : Nat) : Raw → Nat → Nat → Prop where
  | absent {j} : KidAt G R n .absent j j
  | fixed {s e c j x} : R.elem j x (.leaf s e c) → j < n → KidAt G R n (.leaf s e c) j (j + 1)
  | token {t j x} : R.elem j x (Token.tokenTree t) → j < n → KidAt G R n (Token.tokenTree t) j (j + 1)
  | inst {nt j i alt args ks} : Derives G .tokens R nt args j i (.node alt args ks) → alt ≠ 0 →
      KidsAt G R n ks j i → KidAt G R n (.node alt args ks) j i
/-- The children of a node. -/
inductive KidsAt (G : Prods) (R : Reading) (n : Nat) : List Raw → Nat → Nat → Prop where
  | nil {j} : KidsAt G R n [] j j
  | cons {k ks j m i} : KidAt G R n k j m → KidsAt G R n ks m i → KidsAt G R n (k :: ks) j i
end

/-- The part has no run of code points, which only the lexical grammar has. -/
def noText : Part → Bool
  | .text _ => false
  | .opt p => noText p
  | _ => true

theorem readSymbol_noText : ∀ (s : Symbol) {ps : List Part}, readSymbol G .tokens s = some ps →
    ∀ p ∈ ps, noText p = true
  | .terminal cs, ps, h, p, hp => by
    simp only [readSymbol, Option.some.injEq] at h; subst h
    obtain rfl := List.mem_singleton.mp hp; rfl
  | .nonterminal nt args, ps, h, p, hp => by
    simp only [readSymbol] at h
    repeat' split at h
    all_goals
      simp only [Option.some.injEq] at h; subst h
      obtain rfl := List.mem_singleton.mp hp; rfl
  | .opt s, ps, h, p, hp => by
    simp only [readSymbol] at h
    split at h
    · rename_i q hq
      simp only [Option.some.injEq] at h; subst h
      obtain rfl := List.mem_singleton.mp hp
      exact readSymbol_noText s hq q (List.mem_singleton.mpr rfl)
    · cases h
  | .butNot s excluded, ps, h, p, hp => by
    simp only [readSymbol] at h
    split at h
    · split at h
      · obtain ⟨ws, _, h⟩ := Option.map_eq_some_iff.mp h
        subst h; obtain rfl := List.mem_singleton.mp hp; rfl
      · rename_i hl _; cases hl
      · rename_i hl _; cases hl
      · cases h
    · cases h
  | .descriptive d, ps, h, p, hp => by
    simp only [readSymbol, Option.some.injEq] at h; subst h
    obtain rfl := List.mem_singleton.mp hp; rfl
  | .noLineTerminator, ps, h, p, hp => by
    simp only [readSymbol, Option.some.injEq] at h; subst h
    obtain rfl := List.mem_singleton.mp hp; rfl
  | .lookahead must seqs, ps, h, p, hp => by
    simp only [readSymbol] at h
    obtain ⟨_, _, h⟩ := Option.map_eq_some_iff.mp h
    subst h; obtain rfl := List.mem_singleton.mp hp; rfl
  | .lookaheadNonterminal must nt, ps, h, p, hp => by
    simp only [readSymbol] at h
    split at h <;> first
      | cases h; done
      | (simp only [Option.some.injEq] at h; subst h; obtain rfl := List.mem_singleton.mp hp; rfl)
  | .onlyIf c, ps, h, p, hp => by
    cases c <;> simp only [readSymbol, Option.some.injEq] at h <;> try cases h
    all_goals obtain rfl := List.mem_singleton.mp hp; rfl

theorem noText_mark (s : Semi) : ∀ p : Part, noText (p.mark s) = noText p
  | .opt p => by simp only [Part.mark, noText, noText_mark s p]
  | .elem e => by
    unfold Part.mark; split <;> rename_i h <;> try cases h
    · rfl
    · rfl
  | .text cs => rfl
  | .inst nt args => rfl
  | .check c => rfl

theorem readAlternative_noText {p : Production} {mask : Nat} {a : Alternative} {ps : List Part}
    (h : readAlternative G .tokens p mask a = some ps) : ∀ q ∈ ps, noText q = true := by
  simp only [readAlternative] at h
  split at h
  · obtain ⟨qs, hq, rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [readSymbols] at hq
    obtain ⟨rs, hr, rfl⟩ := Option.map_eq_some_iff.mp hq
    intro q hq
    obtain ⟨q', hq', rfl⟩ := List.mem_map.mp hq
    rw [Part.at_tokens, noText_mark]
    obtain ⟨r, hr', hq''⟩ := List.mem_flatten.mp hq'
    obtain ⟨s, _, hs⟩ := (allSome_some hr).2 r hr'
    exact readSymbol_noText s hs q' hq''
  · cases h

/-- What a reading of tokens has to be for the children to be told apart: an element is one token, with a
tree that marks it. -/
def Tokens (R : Reading) (n : Nat) : Prop := ∀ j e r, R.elem j e r → j < n ∧
  ((∃ s e c, r = .leaf s e c) ∨ ∃ t, r = Token.tokenTree t)

theorem kids_of_parts (ids : ∀ nt p, G.find? nt = some p → ∀ a ∈ p.alternatives, a.id ≠ 0)
    (hR : Tokens R n) {env : Name → Bool} {ps : List Part} {x y : Nat} {ks ks' : List Raw}
    (h : Parts G .tokens R env ps x y ks ks') : (∀ p ∈ ps, noText p = true) →
      ∃ new, ks' = new.reverse ++ ks ∧ KidsAt G R n new x y := by
  induction h with
  | nil => intro _; exact ⟨[], rfl, .nil⟩
  | @elem _ _ _ _ _ r _ _ h₁ _ ih =>
    intro hp
    obtain ⟨new, rfl, hk⟩ := ih fun p h => hp p (List.mem_cons_of_mem _ h)
    refine ⟨r :: new, by simp, .cons ?_ hk⟩
    obtain ⟨hj, ⟨s, e, c, rfl⟩ | ⟨t, rfl⟩⟩ := hR _ _ _ h₁
    · exact .fixed h₁ hj
    · exact .token h₁ hj
  | text _ _ _ => intro hp; have := hp _ List.mem_cons_self; cases this
  | @inst env nt args p a qs ps j m i ks ks₁ ks' h₁ h₂ h₃ h₄ _ ih₁ ih₂ =>
    intro hp
    obtain ⟨new, rfl, hk⟩ := ih₂ fun p h => hp p (List.mem_cons_of_mem _ h)
    obtain ⟨new₁, e, hk₁⟩ := ih₁ (readAlternative_noText h₃)
    refine ⟨.node a.id (argMask env args p.params) ks₁.reverse :: new, by simp,
      .cons (.inst ⟨p, a, qs, ks₁, h₁, h₂, h₃, h₄, rfl⟩ (ids nt p h₁ a h₂) ?_) hk⟩
    rw [e]; simpa using hk₁
  | check _ _ ih => intro hp; exact ih fun p h => hp p (List.mem_cons_of_mem _ h)
  | absent _ ih =>
    intro hp
    obtain ⟨new, rfl, hk⟩ := ih fun p h => hp p (List.mem_cons_of_mem _ h)
    exact ⟨.absent :: new, by simp, .cons .absent hk⟩
  | @present env p ps _ _ _ _ _ ih =>
    intro hp
    refine ih fun q h => ?_
    rcases List.mem_cons.mp h with rfl | h
    · exact hp (.opt q) List.mem_cons_self
    · exact hp q (List.mem_cons_of_mem _ h)

/-- A derivation is a node with its children. -/
theorem KidAt.of_derives (ids : ∀ nt p, G.find? nt = some p → ∀ a ∈ p.alternatives, a.id ≠ 0)
    (hR : Tokens R n) {nt : Name} {mask j i : Nat} {t : Raw} (h : Derives G .tokens R nt mask j i t) :
    KidAt G R n t j i := by
  obtain ⟨p, a, qs, ks, h₁, h₂, h₃, h₄, rfl⟩ := h
  obtain ⟨new, e, hk⟩ := kids_of_parts ids hR h₄ (readAlternative_noText h₃)
  refine .inst ⟨p, a, qs, ks, h₁, h₂, h₃, h₄, rfl⟩ (ids nt p h₁ a h₂) ?_
  rw [e]; simpa using hk

mutual
/-- A child spans as many tokens as its tree has. -/
theorem KidAt.tokens {t : Raw} {j i : Nat} (h : KidAt G R n t j i) :
    i = j + t.tokens ∧ (j ≤ n → i ≤ n) := by
  cases h with
  | absent => exact ⟨rfl, id⟩
  | fixed _ hj => exact ⟨rfl, fun _ => hj⟩
  | token _ hj => exact ⟨rfl, fun _ => hj⟩
  | @inst _ _ _ alt args ks _ ha hk =>
    have := hk.tokens
    have h0 : Nat.beq alt 0 = false := by
      cases hb : Nat.beq alt 0 with
      | false => rfl
      | true => exact absurd (Nat.eq_of_beq_eq_true hb) ha
    simp only [Raw.tokens, h0, Bool.false_eq_true, ite_false]
    exact this
theorem KidsAt.tokens {ks : List Raw} {j i : Nat} (h : KidsAt G R n ks j i) :
    i = j + Raw.tokensAll ks ∧ (j ≤ n → i ≤ n) := by
  cases h with
  | nil => exact ⟨rfl, id⟩
  | cons hk hks =>
    obtain ⟨h₁, h₂⟩ := hk.tokens
    obtain ⟨h₃, h₄⟩ := hks.tokens
    exact ⟨by simp only [Raw.tokensAll]; omega, fun h => h₄ (h₂ h)⟩
end

/-! ## The pass over a tree -/

theorem isSet_maskOf (env : Name → Bool) : ∀ (ps : List Name) (x : Name),
    isSet ps (Finish.coverMask.maskOf env ps) x = (ps.any (Nat.beq x) && env x)
  | [], x => rfl
  | p :: ps, x => by
    have low : ((if env p then 1 else 0) + 2 * Finish.coverMask.maskOf env ps) % 2 =
        if env p then 1 else 0 := by split <;> omega
    have high : ((if env p then 1 else 0) + 2 * Finish.coverMask.maskOf env ps) / 2 =
        Finish.coverMask.maskOf env ps := by split <;> omega
    simp only [Finish.coverMask.maskOf, isSet, List.any_cons, low, high, isSet_maskOf env ps x]
    cases h : Nat.beq x p with
    | true =>
      obtain rfl := Nat.eq_of_beq_eq_true h
      cases env x <;> rfl
    | false => simp

theorem isSet_absent : ∀ (ps : List Name) (mask : Nat) (x : Name), ps.any (Nat.beq x) = false →
    isSet ps mask x = false
  | [], _, _, _ => rfl
  | p :: ps, mask, x, h => by
    simp only [List.any_cons, Bool.or_eq_false_iff] at h
    simp only [isSet, h.1, Bool.false_eq_true, ite_false]
    exact isSet_absent ps _ x h.2

/-- Parameters that are “set to the same values” are the same parameters. -/
theorem isSet_coverMask {c : Cover} {ps : List Name} (h₁ : c.given = ps) (h₂ : c.params = ps)
    (args : Nat) : isSet ps (Finish.coverMask c args) = isSet ps args := by
  funext x
  rw [Finish.coverMask, h₁, h₂, isSet_maskOf]
  cases h : ps.any (Nat.beq x) with
  | true => simp
  | false => simp [isSet_absent ps args x h]

/-- The children of the tokens of a source are tokens with their trees. -/
theorem tokens_reading (G : Prods) (U : Unicode) (g₀ : Name) (src : List Ch) (ts : List Token) :
    Tokens (tokenReading G U g₀ src ts) ts.length := by
  rintro j e r ⟨k, hk, h⟩
  refine ⟨(List.getElem?_eq_some_iff.mp hk).1, ?_⟩
  cases k with
  | source s m =>
    cases e with
    | word w => exact .inl ⟨_, _, _, h.2⟩
    | semi s => exact .inl ⟨_, _, _, h.2⟩
    | token nt ex => obtain ⟨t, _, _, h⟩ := h; exact .inr ⟨t, h⟩
    | char c => cases h
    | cls d => cases h
  | semicolon dw pos rest =>
    cases e with
    | semi s => exact .inl ⟨_, _, _, h.2⟩
    | _ => cases h

section walk
variable {P : Parser} {Ro : Roles} {g₀ : Name} {src : List Ch} {ts : List Token}
  {covered : (strict : Bool) → Raw → Finish.At → Except ParseFailure (ParseNode × Finish.At)}

/-- The pass is at the boundary `j` of the tokens. -/
structure AtIs (P : Parser) (g₀ : Name) (src : List Ch) (ts : List Token) (a : Finish.At) (j : Nat) :
    Prop where
  toks : a.ts = ts.drop j
  rest : a.rest = restAt src ts j
  first : P.LooksFor P.divTokens (if Nat.beq j 0 then g₀ else n%"InputElementDiv")
    (if a.first then P.goals.hashbang else P.goals.div)

theorem AtIs.numbered {a : Finish.At} {j : Nat} (h : AtIs P g₀ src ts a j) (id : Nat) :
    AtIs P g₀ src ts { a with id } j := ⟨h.toks, h.rest, h.first⟩

theorem AtIs.pass (ok : P.Ok G) {a : Finish.At} {j : Nat} (h : AtIs P g₀ src ts a j)
    (hj : j < ts.length) : AtIs P g₀ src ts a.pass (j + 1) := by
  have e : a.ts = ts[j] :: ts.drop (j + 1) := by rw [h.toks]; exact List.drop_eq_getElem_cons hj
  unfold Finish.At.pass
  rw [e]
  refine ⟨rfl, ?_, ok.looks.1⟩
  simp only [restAt, List.getElem?_eq_getElem hj]

/-- The hypothesis about nodes that others cover, which the pass goes over in the same way. -/
def Covers (G : Prods) (P : Parser) (Ro : Roles) (g₀ : Name) (src : List Ch) (ts : List Token)
    (covered : (strict : Bool) → Raw → Finish.At → Except ParseFailure (ParseNode × Finish.At)) : Prop :=
  ∀ (strict : Bool) (t : Raw) (a : Finish.At) (n : ParseNode) (a' : Finish.At) (j i : Nat),
    KidAt G (tokenReading G P.L.U g₀ src ts) ts.length t j i → AtIs P g₀ src ts a j → j ≤ ts.length →
    covered strict t a = .ok (n, a') →
      Shows G (tokenReading G P.L.U g₀ src ts) Ro strict n t none j i ∧ AtIs P g₀ src ts a' i

/-- What the tokens of the child `k` match with another goal symbol, as a derivation at its place. -/
theorem again_derives (ok : P.Ok G) {k : Raw} {a : Finish.At} {nt mask j i : Nat} {r : Option Raw}
    (hk : KidAt G (tokenReading G P.L.U g₀ src ts) ts.length k j i) (ha : AtIs P g₀ src ts a j)
    (hj : j ≤ ts.length)
    (h : P.again nt mask (if a.first then P.goals.hashbang else P.goals.div) a.rest (a.ts.take k.tokens) =
      some (.ok r)) (t : Raw) :
    r = some t ↔ Derives G .tokens (tokenReading G P.L.U g₀ src ts) nt mask j i t := by
  obtain ⟨hi, hle⟩ := hk.tokens
  have hle := hle hj
  rw [ha.toks, ha.rest] at h
  have len : ((ts.drop j).take k.tokens).length = k.tokens := by
    rw [List.length_take, List.length_drop]; omega
  rw [Parser.again_spec ok ha.first h t, len, derives_slice, ← hi]

/-- What the role of an alternative says that a role does not say by default is in the table. -/
theorem role_some {α : Type} {Ro : Roles} {alt : Name} (f : Role → Option α) (h₀ : f {} = none) {x : α}
    (h : f (Ro.role alt) = some x) : ∃ r, Ro.find? alt = some r ∧ f r = some x := by
  unfold Roles.role at h
  cases hr : Ro.find? alt with
  | none => rw [hr] at h; simp only [Option.getD_none, h₀] at h; cases h
  | some r => rw [hr] at h; exact ⟨r, rfl, h⟩

theorem role_none {Ro : Roles} {alt : Name} (h : Ro.find? alt = none) : Ro.role alt = {} := by
  simp [Roles.role, h]

theorem inBlocks_spec {b : Block} (h : ∀ n mask id, Alone G n Roles.blockPath mask (Finish.wrap n b.around mask id).1)
    (args : Nat) : ∀ (ns : List ParseNode) (id : Nat),
      InBlocks G (b.pass.mask args) ns (Finish.inBlocks b args ns id).1
  | [], _ => .nil
  | n :: ns, id => by
    unfold Finish.inBlocks
    split
    · rename_i hn; exact .block hn (h _ _ _) (inBlocks_spec h args ns _)
    · rename_i hn; exact .same hn (inBlocks_spec h args ns _)

theorem cover_spec (ok : P.Ok G) (ro : Ro.Ok G) (hcov : Covers G P Ro g₀ src ts covered)
    {alt₀ : Name} {r : Role} {c : Cover} (hr : Ro.find? alt₀ = some r) (hrc : r.cover = some c)
    {k : Raw} {n n' : ParseNode} {a : Finish.At} {id id' p mask j i : Nat} {strict : Bool} {c' : Cover}
    (hk : KidAt G (tokenReading G P.L.U g₀ src ts) ts.length k j i) (ha : AtIs P g₀ src ts a j)
    (hj : j ≤ ts.length) (hn : Shows G (tokenReading G P.L.U g₀ src ts) Ro strict n k none j i)
    (hneed : Finish.need (some c) p k = some (c', mask))
    (h : Finish.cover P covered c' mask strict k n a id = .ok (n', id')) :
    Shows G (tokenReading G P.L.U g₀ src ts) Ro strict n' k (some (c'.nt, mask)) j i := by
  unfold Finish.need at hneed
  split at hneed
  case h_2 => cases hneed
  rename_i c₀ alt args ks e
  cases e
  split at hneed
  case isFalse => cases hneed
  rename_i hcond
  cases hneed
  have h0 : alt ≠ 0 := by
    intro e; subst e
    simp at hcond
  unfold Finish.cover at h
  split at h
  · -- the same right-hand side
    rename_i s₁ b hfind
    have hs := List.find?_some hfind
    have hm := List.mem_of_find?_eq_some hfind
    simp only [Finish.altOf, Bool.and_eq_true] at hs
    obtain rfl := Nat.eq_of_beq_eq_true hs.1
    have hchild := Nat.eq_of_beq_eq_true hs.2
    obtain ⟨p, q, hp, hq, hg, hpar, hqp, hsemi, hra, hrb, halt⟩ := ro.same alt₀ r c hr hrc _ hm
    have hra := role_none hra
    have hrb := role_none hrb
    cases hn with
    | token => exact absurd rfl h0
    | inBlocks _ hb _ _ _ => rw [hra] at hb; cases hb
    | @node _ nid _ _ s e kids _ nt _ _ hD hb hAll =>
      simp only [Except.ok.injEq, _root_.Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have shown := Shows.node (id := nid) (s := s) (e := e) hD hb hAll
      obtain ⟨p', a', qs, ks', hG, ha', hR, hP, he⟩ := hD
      simp only [Raw.node.injEq] at he
      obtain ⟨rfl, _, rfl⟩ := he
      have hnt := (ro.ids nt p' hG a' ha').2
      rw [hchild] at hnt; subst hnt
      rw [hp] at hG; cases hG
      obtain ⟨y, hy, rfl, hyg, hys⟩ := halt a' ha' rfl
      have env := isSet_coverMask (c := c) hg hpar args
      have hR' : readAlternative G .tokens q (Finish.coverMask c args) y = some qs := by
        rw [← hR]
        simp only [readAlternative, Part.at_tokens, hqp, env, hyg, hys, hsemi]
      have hD' : Derives G .tokens (tokenReading G P.L.U g₀ src ts) c.nt (Finish.coverMask c args) j i
          (.node y.id (Finish.coverMask c args) ks'.reverse) :=
        ⟨q, y, qs, ks', hq, hy, hR', by rw [hqp, env]; exact hP, rfl⟩
      rw [hra] at hAll
      have shown' := Shows.node (Ro := Ro) (strict := strict) (id := id) (s := s) (e := e) (kids := kids) hD'
        (by rw [hrb]) (by rw [hrb]; exact hAll)
      have plain : Finish.outer (Ro.role y.id) strict = strict := by rw [hrb]; simp [Finish.outer]
      rw [plain] at shown'
      exact .covers shown hD' shown'
  · -- parsed again
    split at h
    · cases h
    · cases h
    · cases h
    · cases h
    · rename_i t hagain
      split at h
      · rename_i m a₁ hm
        simp only [Except.ok.injEq, _root_.Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        have hD' := (again_derives ok hk ha hj hagain t).mp rfl
        have hk' := KidAt.of_derives (fun nt p hG a ha => (ro.ids nt p hG a ha).1)
          (tokens_reading G P.L.U g₀ src ts) hD'
        have hm := (hcov _ _ _ _ _ _ _ hk' (ha.numbered _) hj hm).1
        cases hn with
        | token => exact absurd rfl h0
        | node hD hb hAll => exact .covers (.node hD hb hAll) hD' hm
        | inBlocks hD hb hs hAll hB => exact .covers (.inBlocks hD hb hs hAll hB) hD' hm
      · cases h

mutual
theorem node_spec (ok : P.Ok G) (ro : Ro.Ok G) (hcov : Covers G P Ro g₀ src ts covered) :
    ∀ (t : Raw) {strict : Bool} {a : Finish.At} {n : ParseNode} {a' : Finish.At} {j i : Nat},
      KidAt G (tokenReading G P.L.U g₀ src ts) ts.length t j i → AtIs P g₀ src ts a j → j ≤ ts.length →
      Finish.node P Ro covered strict t a = .ok (n, a') →
        Shows G (tokenReading G P.L.U g₀ src ts) Ro strict n t none j i ∧ AtIs P g₀ src ts a' i
  | .absent, strict, a, n, a', j, i, hk, ha, hj, h => by
    cases hk
    simp only [Finish.node, Except.ok.injEq, _root_.Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨.absent, ha⟩
  | .leaf s e c, strict, a, n, a', j, i, hk, ha, hj, h => by
    cases hk with
    | fixed _ hlt =>
      simp only [Finish.node, Except.ok.injEq, _root_.Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨.fixed, ha.pass ok hlt⟩
  | .node alt args ks, strict, a, n, a', j, i, hk, ha, hj, h => by
    cases hk with
    | @token t _ _ _ hlt =>
      simp only [Finish.node, Nat.beq_refl, ite_true, Finish.lexNodes, Except.ok.injEq,
        _root_.Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨.token, (ha.pass ok hlt).numbered _⟩
    | @inst nt _ _ _ _ _ hD h0 hks =>
      have hb : Nat.beq alt 0 = false := by
        cases hb : Nat.beq alt 0 with
        | false => rfl
        | true => exact absurd (Nat.eq_of_beq_eq_true hb) h0
      simp only [Finish.node, hb, Bool.false_eq_true, ite_false] at h
      split at h
      · cases h
      · rename_i ns a₁ hns
        obtain ⟨hAll, ha'⟩ := nodes_spec ok ro hcov ks (fun c hc => ⟨alt, role_some (·.cover) rfl hc⟩) hks
          (ha.numbered _) hj hns
        split at h
        · rename_i hbl
          simp only [Except.ok.injEq, _root_.Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          exact ⟨.node hD hbl hAll, ha'⟩
        · rename_i b hbl
          split at h
          · cases h
          · rename_i hst
            simp only [Except.ok.injEq, _root_.Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            obtain ⟨r, hr, hb'⟩ := role_some (·.block) rfl hbl
            exact ⟨.inBlocks hD hbl hst hAll (inBlocks_spec (ro.around alt r b hr hb') args ns _),
              ha'.numbered _⟩
theorem nodes_spec (ok : P.Ok G) (ro : Ro.Ok G) (hcov : Covers G P Ro g₀ src ts covered) :
    ∀ (ks : List Raw) {outer inner : Bool} {c : Option Cover} {p : Nat} {code : List Bool}
      {a : Finish.At} {ns : List ParseNode} {a' : Finish.At} {j i : Nat},
      (∀ c', c = some c' → ∃ alt r, Ro.find? alt = some r ∧ r.cover = some c') →
      KidsAt G (tokenReading G P.L.U g₀ src ts) ts.length ks j i → AtIs P g₀ src ts a j →
      j ≤ ts.length → Finish.nodes P Ro covered outer inner c p code ks a = .ok (ns, a') →
        ShowsAll G (tokenReading G P.L.U g₀ src ts) Ro outer inner code ns ks c p j i ∧ AtIs P g₀ src ts a' i
  | [], outer, inner, c, p, code, a, ns, a', j, i, _, hks, ha, hj, h => by
    cases hks
    simp only [Finish.nodes, Except.ok.injEq, _root_.Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨.nil, ha⟩
  | k :: ks, outer, inner, c, p, code, a, ns, a', j, i, hc, hks, ha, hj, h => by
    cases hks with
    | @cons _ _ _ m _ hk hks =>
      simp only [Finish.nodes] at h
      split at h
      · cases h
      · rename_i n a₁ hn
        obtain ⟨hs, ha₁⟩ := node_spec ok ro hcov k hk ha hj hn
        have hm := hk.tokens.2 hj
        -- the node, with what it covers
        have first : ∀ {n' id'}, (match Finish.need c p k with
            | some (c, mask) => Finish.cover P covered c mask (Finish.kidStrict outer inner code) k n a a₁.id
            | none => .ok (n, a₁.id)) = .ok (n', id') →
            Shows G (tokenReading G P.L.U g₀ src ts) Ro (Finish.kidStrict outer inner code) n' k
              ((Finish.need c p k).map fun x => (x.1.nt, x.2)) j m := by
          intro n' id' hf
          cases hneed : Finish.need c p k with
          | some x =>
            obtain ⟨c', mask⟩ := x
            simp only [hneed] at hf
            cases c with
            | none => simp [Finish.need] at hneed
            | some c₁ =>
              obtain ⟨alt₀, r, hr, hrc⟩ := hc c₁ rfl
              exact cover_spec ok ro hcov hr hrc hk ha hj hs hneed hf
          | none =>
            simp only [hneed, Except.ok.injEq, _root_.Prod.mk.injEq] at hf
            obtain ⟨rfl, rfl⟩ := hf
            exact hs
        split at h
        · cases h
        · rename_i n' id' hr
          split at h
          · rename_i ns' a₂ hns
            simp only [Except.ok.injEq, _root_.Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            obtain ⟨hAll, ha₂⟩ := nodes_spec ok ro hcov ks hc hks (ha₁.numbered _) hm hns
            exact ⟨.cons (first hr) hAll, ha₂⟩
          · cases h
end

theorem nodeTo_spec (ok : P.Ok G) (ro : Ro.Ok G) : ∀ f : Nat,
    Covers G P Ro g₀ src ts (Finish.nodeTo P Ro f) := by
  intro f
  induction f with
  | zero => intro strict t a n a' j i _ _ _ h; cases h
  | succ f ih => intro strict t a n a' j i hk ha hj h; exact node_spec ok ro ih t hk ha hj h

/-! ## What the pass refuses -/

/-- A Parse Node spans as many tokens as its tree has. -/
theorem shows_tokens (ro : Ro.Ok G) {n : ParseNode} {t : Raw} {c : Option (Name × Nat)} {j i : Nat}
    {strict : Bool} (h : Shows G (tokenReading G P.L.U g₀ src ts) Ro strict n t c j i) : i = j + t.tokens := by
  have node : ∀ {nt mask alt args ks},
      Derives G .tokens (tokenReading G P.L.U g₀ src ts) nt mask j i (.node alt args ks) →
        i = j + (Raw.node alt args ks).tokens := fun hD =>
    (KidAt.of_derives (fun nt p hG a ha => (ro.ids nt p hG a ha).1)
      (tokens_reading G P.L.U g₀ src ts) hD).tokens.1
  cases h with
  | absent => rfl
  | fixed => rfl
  | token => rfl
  | node hD _ _ => exact node hD
  | inBlocks hD _ _ _ _ => exact node hD
  | @covers _ id alt args b s e kids _ _ _ _ _ _ _ h _ _ =>
    generalize ParseNode.node id alt args b s e kids [] = m at h
    cases h with
    | absent => rfl
    | fixed => rfl
    | token => rfl
    | node hD _ _ => exact node hD
    | inBlocks hD _ _ _ _ => exact node hD

/-- The hypothesis about nodes that others cover, when the pass refuses one. -/
def Refuses (G : Prods) (P : Parser) (Ro : Roles) (g₀ : Name) (src : List Ch) (ts : List Token)
    (covered : (strict : Bool) → Raw → Finish.At → Except ParseFailure (ParseNode × Finish.At)) : Prop :=
  ∀ (strict : Bool) (t : Raw) (a : Finish.At) (x j i : Nat),
    KidAt G (tokenReading G P.L.U g₀ src ts) ts.length t j i → AtIs P g₀ src ts a j → j ≤ ts.length →
    covered strict t a = .error (.syntaxError x) →
      ∀ n, ¬ Shows G (tokenReading G P.L.U g₀ src ts) Ro strict n t none j i

theorem cover_refused (ok : P.Ok G) (ro : Ro.Ok G) (hno : Refuses G P Ro g₀ src ts covered)
    {k : Raw} {m : ParseNode} {a : Finish.At} {id mask x j i : Nat} {strict : Bool} {c : Cover}
    (hk : KidAt G (tokenReading G P.L.U g₀ src ts) ts.length k j i) (ha : AtIs P g₀ src ts a j)
    (hj : j ≤ ts.length)
    (h : Finish.cover P covered c mask strict k m a id = .error (.syntaxError x)) (n : ParseNode) :
    ¬ Shows G (tokenReading G P.L.U g₀ src ts) Ro strict n k (some (c.nt, mask)) j i := by
  intro hn
  cases hn with
  | @covers _ _ _ _ _ _ _ _ _ _ t' _ _ _ _ _ hD hm =>
    unfold Finish.cover at h
    split at h
    · cases h
    · split at h
      · cases h
      · cases h
      · cases h
      · rename_i hagain
        cases (again_derives ok hk ha hj hagain t').mpr hD
      · rename_i t hagain
        split at h
        · cases h
        · rename_i e he
          simp only [Except.error.injEq] at h; subst h
          cases (again_derives ok hk ha hj hagain t').mpr hD
          exact hno _ _ _ _ _ _ (KidAt.of_derives (fun nt p hG a ha => (ro.ids nt p hG a ha).1)
            (tokens_reading G P.L.U g₀ src ts) hD) (ha.numbered _) hj he _ hm

mutual
theorem node_refused (ok : P.Ok G) (ro : Ro.Ok G) (hcov : Covers G P Ro g₀ src ts covered)
    (hno : Refuses G P Ro g₀ src ts covered) :
    ∀ (t : Raw) {strict : Bool} {a : Finish.At} {x j i : Nat},
      KidAt G (tokenReading G P.L.U g₀ src ts) ts.length t j i → AtIs P g₀ src ts a j → j ≤ ts.length →
      Finish.node P Ro covered strict t a = .error (.syntaxError x) →
        ∀ n, ¬ Shows G (tokenReading G P.L.U g₀ src ts) Ro strict n t none j i
  | .absent, strict, a, x, j, i, hk, ha, hj, h, n => by cases h
  | .leaf s e c, strict, a, x, j, i, hk, ha, hj, h, n => by cases h
  | .node alt args ks, strict, a, x, j, i, hk, ha, hj, h, n => by
    cases hk with
    | @token t _ _ _ hlt => cases h
    | @inst nt _ _ _ _ _ hD h0 hks =>
      have hb : Nat.beq alt 0 = false := by
        cases hb : Nat.beq alt 0 with
        | false => rfl
        | true => exact absurd (Nat.eq_of_beq_eq_true hb) h0
      simp only [Finish.node, hb, Bool.false_eq_true, ite_false] at h
      intro hn
      -- its children show theirs, and an alternative that asks for blocks is not in strict mode code
      obtain ⟨kids, hAll, hst⟩ : ∃ kids, ShowsAll G (tokenReading G P.L.U g₀ src ts) Ro
          (Finish.outer (Ro.role alt) strict) (Finish.inner (Ro.role alt) strict ks) (Ro.role alt).code kids ks
          (Ro.role alt).cover 0 j i ∧
          ∀ b, (Ro.role alt).block = some b → Finish.outer (Ro.role alt) strict = false := by
        cases hn with
        | token => exact absurd rfl h0
        | node _ hbl hAll => exact ⟨_, hAll, fun b h => by rw [hbl] at h; cases h⟩
        | inBlocks _ _ hst hAll _ => exact ⟨_, hAll, fun _ _ => hst⟩
      split at h
      · rename_i e he
        simp only [Except.error.injEq] at h; subst h
        exact nodes_refused ok ro hcov hno ks (fun c hc => ⟨alt, role_some (·.cover) rfl hc⟩) hks
          (ha.numbered _) hj he _ hAll
      · split at h
        · cases h
        · rename_i b hbl
          rw [hst b hbl] at h
          cases h
theorem nodes_refused (ok : P.Ok G) (ro : Ro.Ok G) (hcov : Covers G P Ro g₀ src ts covered)
    (hno : Refuses G P Ro g₀ src ts covered) :
    ∀ (ks : List Raw) {outer inner : Bool} {c : Option Cover} {p : Nat} {code : List Bool}
      {a : Finish.At} {x j i : Nat},
      (∀ c', c = some c' → ∃ alt r, Ro.find? alt = some r ∧ r.cover = some c') →
      KidsAt G (tokenReading G P.L.U g₀ src ts) ts.length ks j i → AtIs P g₀ src ts a j →
      j ≤ ts.length → Finish.nodes P Ro covered outer inner c p code ks a = .error (.syntaxError x) →
        ∀ ns, ¬ ShowsAll G (tokenReading G P.L.U g₀ src ts) Ro outer inner code ns ks c p j i
  | [], outer, inner, c, p, code, a, x, j, i, _, hks, ha, hj, h, ns => by cases h
  | k :: ks, outer, inner, c, p, code, a, x, j, i, hc, hks, ha, hj, h, ns => by
    cases hks with
    | @cons _ _ _ m _ hk hks =>
      intro hn
      cases hn with
      | @cons _ _ _ n ns _ _ _ _ _ m' _ hn hns =>
        obtain rfl : m' = m := by rw [shows_tokens ro hn, ← hk.tokens.1]
        -- the node without what it covers
        have bare : ∃ n, Shows G (tokenReading G P.L.U g₀ src ts) Ro (Finish.kidStrict outer inner code) n k
            none j m' := by
          cases hx : Finish.need c p k with
          | none => rw [hx] at hn; exact ⟨_, hn⟩
          | some x => rw [hx] at hn; cases hn with | covers h _ _ => exact ⟨_, h⟩
        simp only [Finish.nodes] at h
        split at h
        · rename_i e he
          simp only [Except.error.injEq] at h; subst h
          obtain ⟨n, hn⟩ := bare
          exact node_refused ok ro hcov hno k hk ha hj he n hn
        · rename_i n₁ a₁ hn₁
          obtain ⟨_, ha₁⟩ := node_spec ok ro hcov k hk ha hj hn₁
          split at h
          · rename_i e he
            simp only [Except.error.injEq] at h; subst h
            cases hneed : Finish.need c p k with
            | none => simp only [hneed] at he; cases he
            | some x =>
              obtain ⟨c', mask⟩ := x
              rw [hneed] at hn
              simp only [hneed] at he
              cases c with
              | none => simp [Finish.need] at hneed
              | some c₁ => exact cover_refused ok ro hno hk ha hj he n hn
          · split at h
            · cases h
            · rename_i e he
              simp only [Except.error.injEq] at h; subst h
              exact nodes_refused ok ro hcov hno ks hc hks (ha₁.numbered _) (hk.tokens.2 hj) he _ hns
end

theorem nodeTo_refused (ok : P.Ok G) (ro : Ro.Ok G) : ∀ f : Nat,
    Refuses G P Ro g₀ src ts (Finish.nodeTo P Ro f) := by
  intro f
  induction f with
  | zero => intro strict t a x j i _ _ _ h; cases h
  | succ f ih =>
    intro strict t a x j i hk ha hj h
    exact node_refused ok ro (nodeTo_spec ok ro f) ih t hk ha hj h

end walk
end Nodes

/-- spec 015 FR2, FR4, FR13, FR15: the Parse Node that the parser returns is the parse tree of the source, the only one, and has at every
place where a rule says so what its node covers. -/
theorem Parse.nodes_sound {G : Prods} {P : Parser} {Ro : Roles} (ok : P.Ok G) (ro : Ro.Ok G) {nt : Name}
    {mask : Nat} {strict : Bool} {src : List Ch} {n : ParseNode}
    (h : P.parse Ro nt mask strict src = .ok n) :
    ∃ ts t, IsParse G P.L.U nt mask src ts t ∧
      (∀ ts' t', IsParse G P.L.U nt mask src ts' t' → ts' = ts ∧ t' = t) ∧
      Shows G (readingOf G P.L.U nt src ts) Ro (Finish.sourceStrict nt strict t) n t none 0 ts.length := by
  unfold Parser.parse at h
  split at h
  · cases h
  · cases h
  · cases h
  · cases h
  · rename_i ts t hrun
    obtain ⟨hp, unique⟩ := Parse.sound ok hrun
    refine ⟨ts, t, hp, unique, ?_⟩
    have tree : Tree G P.L.U nt mask src ts t := by cases hp <;> assumption
    unfold Parser.nodes at h
    split at h
    · rename_i n' a hn
      simp only [Except.ok.injEq] at h; subst h
      have hk := Nodes.KidAt.of_derives (fun nt p hG a ha => (ro.ids nt p hG a ha).1)
        (Nodes.tokens_reading G P.L.U _ src ts) tree
      refine (Nodes.nodeTo_spec ok ro _ _ _ _ _ _ _ _ hk ⟨rfl, rfl, ?_⟩ (Nat.zero_le _) hn).1
      exact ok.start nt
    · cases h

/-- spec 015 FR2, FR4: when the parser reports a syntax error, the source has no parse, or its parse tree has a node that must
cover an |N| and matches no |N|: “Otherwise (if the parse fails), it is an early Syntax Error.” (§5.1.4) -/
theorem Parse.nodes_refused {G : Prods} {P : Parser} {Ro : Roles} (ok : P.Ok G) (ro : Ro.Ok G) {nt : Name}
    {mask x : Nat} {strict : Bool} {src : List Ch}
    (h : P.parse Ro nt mask strict src = .error (.syntaxError x)) :
    ∀ ts t n, IsParse G P.L.U nt mask src ts t →
      ¬ Shows G (readingOf G P.L.U nt src ts) Ro (Finish.sourceStrict nt strict t) n t none 0 ts.length := by
  intro ts' t' n hp'
  unfold Parser.parse at h
  split at h
  · cases h
  · cases h
  · cases h
  · rename_i hrun; exact absurd hp' (Parse.refuses ok hrun ts' t')
  · rename_i ts t hrun
    obtain ⟨hp, unique⟩ := Parse.sound ok hrun
    obtain ⟨rfl, rfl⟩ := unique ts' t' hp'
    have tree : Tree G P.L.U nt mask src ts' t' := by cases hp <;> assumption
    unfold Parser.nodes at h
    split at h
    · cases h
    · rename_i e he
      simp only [Except.error.injEq] at h; subst h
      have hk := Nodes.KidAt.of_derives (fun nt p hG a ha => (ro.ids nt p hG a ha).1)
        (Nodes.tokens_reading G P.L.U _ src ts') tree
      refine Nodes.nodeTo_refused ok ro _ _ _ _ _ _ _ hk ⟨rfl, rfl, ?_⟩ (Nat.zero_le _) he n
      exact ok.start nt

end EcmaParse
