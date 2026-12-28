import EcmaParse.Syntax.NodesCorrect
import EcmaParse.Syntax.Ranges

/-!
# The ranges of Parse Nodes are right

Inside a token the code points follow one another without a gap (`Joined`), and tokens follow one another
with only input elements between them that are not tokens (`Placed`). The pass of `Finish.lean` keeps both,
so the range it gives a node is that of its terminals.
-/

namespace EcmaParse
open Ecma Ecma.Notation

namespace Ranges

/-! ## Inside a token -/

mutual
/-- A tree over the code points `cs`, with the boundaries around what it derives: its leaves are the code
points between them. -/
inductive LexAt (cs : List Ch) : Raw → Nat → Nat → Prop where
  | absent {j} : LexAt cs .absent j j
  | leaf {c j} : cs[j]? = some c → LexAt cs (.leaf c.start c.stop c.cp) j (j + 1)
  | node {alt args ks j i} : LexAll cs ks j i → LexAt cs (.node alt args ks) j i
/-- `LexAt` for a list of trees. -/
inductive LexAll (cs : List Ch) : List Raw → Nat → Nat → Prop where
  | nil {j} : LexAll cs [] j j
  | cons {k ks j m i} : LexAt cs k j m → LexAll cs ks m i → LexAll cs (k :: ks) j i
end

theorem lexAll_text {U : Unicode} {cs : List Ch} : ∀ {ws : List Nat} {j : Nat} {rs : List Raw},
    ReadsText (lexReading U cs) ws j rs → LexAll cs rs j (j + ws.length)
  | [], j, rs, h => by simp only [ReadsText] at h; subst h; exact .nil
  | w :: ws, j, rs, h => by
    obtain ⟨r, rs', ⟨c, hc, _, rfl⟩, hs, rfl⟩ := h
    have := lexAll_text hs
    rw [show j + (w :: ws).length = j + 1 + ws.length by simp only [List.length_cons]; omega]
    exact .cons (.leaf hc) this

theorem lexAll_parts {G : Prods} {U : Unicode} {cs : List Ch} {env : Name → Bool} {ps : List Part}
    {x y : Nat} {ks ks' : List Raw} (h : Parts G .codePoints (lexReading U cs) env ps x y ks ks') :
    ∃ new, ks' = new.reverse ++ ks ∧ LexAll cs new x y := by
  induction h with
  | nil => exact ⟨[], rfl, .nil⟩
  | @elem _ _ _ _ _ r _ _ h₁ _ ih =>
    obtain ⟨new, rfl, hk⟩ := ih
    obtain ⟨c, hc, _, rfl⟩ := h₁
    exact ⟨_ :: new, by simp, .cons (.leaf hc) hk⟩
  | @text _ _ _ _ _ rs _ _ h₁ _ ih =>
    obtain ⟨new, rfl, hk⟩ := ih
    exact ⟨textTree rs :: new, by simp, .cons (.node (lexAll_text h₁)) hk⟩
  | @inst env nt args p a qs ps j m i ks ks₁ ks' _ _ _ _ _ ih₁ ih₂ =>
    obtain ⟨new, rfl, hk⟩ := ih₂
    obtain ⟨new₁, e, hk₁⟩ := ih₁
    refine ⟨.node a.id (argMask env args p.params) ks₁.reverse :: new, by simp, .cons (.node ?_) hk⟩
    rw [e]; simpa using hk₁
  | check _ _ ih => exact ih
  | absent _ ih =>
    obtain ⟨new, rfl, hk⟩ := ih
    exact ⟨.absent :: new, by simp, .cons .absent hk⟩
  | present _ ih => exact ih

theorem lexAt_derives {G : Prods} {U : Unicode} {cs : List Ch} {nt : Name} {mask n : Nat} {t : Raw}
    (h : Derives G .codePoints (lexReading U cs) nt mask 0 n t) : LexAt cs t 0 n := by
  obtain ⟨p, a, qs, ks, _, _, _, h, rfl⟩ := h
  obtain ⟨new, e, hk⟩ := lexAll_parts h
  refine .node ?_
  rw [e]; simpa using hk

mutual
theorem LexAt.le {cs : List Ch} {t : Raw} {j i : Nat} (h : LexAt cs t j i) :
    j ≤ i ∧ (j < i → i ≤ cs.length) := by
  cases h with
  | absent => exact ⟨Nat.le_refl _, fun h => absurd h (Nat.lt_irrefl _)⟩
  | leaf hc => exact ⟨by omega, fun _ => (List.getElem?_eq_some_iff.mp hc).1⟩
  | node h => exact h.le
theorem LexAll.le {cs : List Ch} {ks : List Raw} {j i : Nat} (h : LexAll cs ks j i) :
    j ≤ i ∧ (j < i → i ≤ cs.length) := by
  cases h with
  | nil => exact ⟨Nat.le_refl _, fun h => absurd h (Nat.lt_irrefl _)⟩
  | @cons _ _ _ m _ hk hks =>
    obtain ⟨h₁, h₂⟩ := hk.le
    obtain ⟨h₃, h₄⟩ := hks.le
    refine ⟨by omega, fun h => ?_⟩
    by_cases e : m < i
    · exact h₄ e
    · have := h₂ (by omega); omega
end

/-- The ranges follow one another from `lo` to `hi` without a gap. -/
inductive Joined : Nat → List (Nat × Nat) → Nat → Prop where
  | nil {lo} : Joined lo [] lo
  | cons {s e rs hi} : s < e → Joined e rs hi → Joined s ((s, e) :: rs) hi

theorem Joined.append {lo mid hi : Nat} {rs rs' : List (Nat × Nat)} (h : Joined lo rs mid)
    (h' : Joined mid rs' hi) : Joined lo (rs ++ rs') hi := by
  induction h with
  | nil => exact h'
  | cons h₁ _ ih => exact .cons h₁ (ih h')

theorem Joined.inOrder {lo hi : Nat} {rs : List (Nat × Nat)} (h : Joined lo rs hi) : InOrder lo rs hi := by
  induction h with
  | nil => exact .nil (Nat.le_refl _)
  | cons h₁ _ ih => exact .cons (Nat.le_refl _) h₁ ih

/-- The range of what follows one another without a gap is all of it. -/
theorem Joined.range {lo hi s e : Nat} {rs : List (Nat × Nat)} (h : Joined lo rs hi) (hm : Matched rs s e) :
    (rs = [] ∧ lo = hi ∧ s = e) ∨ (rs ≠ [] ∧ s = lo ∧ e = hi ∧ lo < hi) := by
  obtain ⟨d, rfl, rfl⟩ := hm
  have last : ∀ {lo hi : Nat} {rs : List (Nat × Nat)}, Joined lo rs hi → rs ≠ [] →
      (rs.getLast?.map (·.2)).getD d = hi := by
    intro lo hi rs h
    induction h with
    | nil => intro h; exact absurd rfl h
    | @cons s e rs hi _ h ih =>
      intro _
      cases h with
      | nil => rfl
      | cons h₁ h₂ => simpa using ih (by simp)
  cases h with
  | nil => exact .inl ⟨rfl, rfl, rfl⟩
  | @cons _ e rs _ h₁ h₂ =>
    have := h₂.inOrder.le
    exact .inr ⟨by simp, rfl, last (.cons h₁ h₂) (by simp), by omega⟩

/-- Where a list of finished nodes starts and stops. -/
theorem matched_startOf {lo hi : Nat} : ∀ {ns : List ParseNode} (d : Nat), RangedAll ns →
    InOrder lo (terminalsAll ns) hi →
    Finish.startOf d ns = ((terminalsAll ns).head?.map (·.1)).getD d ∧
      Finish.stopOf d ns = ((terminalsAll ns).getLast?.map (·.2)).getD d := by
  intro ns
  induction ns generalizing lo with
  | nil => intro d _ _; exact ⟨rfl, rfl⟩
  | cons n ns ih =>
    intro d hr ho
    cases hr with
    | cons hn hns =>
      -- the terminals of the first node, and of the others
      have split : ∀ {rs rs' : List (Nat × Nat)} {lo : Nat}, InOrder lo (rs ++ rs') hi →
          ∃ mid, InOrder lo rs mid ∧ InOrder mid rs' hi := by
        intro rs
        induction rs with
        | nil => intro rs' lo h; exact ⟨lo, .nil (Nat.le_refl _), h⟩
        | cons r rs ih =>
          intro rs' lo h
          cases h with
          | cons h₁ h₂ h₃ =>
            obtain ⟨mid, i₁, i₂⟩ := ih h₃
            exact ⟨mid, .cons h₁ h₂ i₁, i₂⟩
      obtain ⟨mid, h₁, h₂⟩ := split ho
      have range : (terminals n = [] ∧ Nat.blt n.start n.stop = false) ∨
          (∃ a b, (terminals n).head? = some a ∧ (terminals n).getLast? = some b ∧ n.start = a.1 ∧
            n.stop = b.2 ∧ Nat.blt n.start n.stop = true) := by
        cases hn with
        | absent => exact .inl ⟨rfl, rfl⟩
        | @term s e =>
          simp only [terminals, ParseNode.start, ParseNode.stop]
          cases hb : Nat.blt s e with
          | false => exact .inl ⟨rfl, rfl⟩
          | true => exact .inr ⟨(s, e), (s, e), rfl, rfl, rfl, rfl, rfl⟩
        | node hm _ _ =>
          rcases hm.range h₁ with ⟨h, rfl⟩ | ⟨a, b, ha, hb, rfl, rfl, _, h, _⟩
          · refine .inl ⟨h, ?_⟩
            cases hb : Nat.blt _ _ with
            | false => rfl
            | true => exact absurd (Nat.blt_eq.mp hb) (Nat.lt_irrefl _)
          · exact .inr ⟨a, b, ha, hb, rfl, rfl, Nat.blt_eq.mpr h⟩
      simp only [Finish.startOf, Finish.stopOf, terminalsAll]
      rcases range with ⟨h, hb⟩ | ⟨a, b, ha, hb, hs, he, hlt⟩
      · simp only [h, hb, Bool.false_eq_true, ite_false, List.nil_append]
        exact ih d hns h₂
      · obtain ⟨r, rs, e⟩ : ∃ r rs, terminals n = r :: rs := by
          cases h : terminals n with
          | nil => rw [h] at ha; cases ha
          | cons r rs => exact ⟨r, rs, rfl⟩
        simp only [hlt, ite_true]
        constructor
        · rw [hs, List.head?_append, ha]; rfl
        · rw [(ih n.stop hns h₂).2, List.getLast?_append, hb, he]
          cases (terminalsAll ns).getLast? <;> rfl

theorem matched_of {lo hi d : Nat} {ns : List ParseNode} (hr : RangedAll ns)
    (ho : InOrder lo (terminalsAll ns) hi) :
    Matched (terminalsAll ns) (Finish.startOf d ns) (Finish.stopOf d ns) :=
  ⟨d, (matched_startOf d hr ho).1, (matched_startOf d hr ho).2⟩

section lex
variable {p : Nat} {cs : List Ch} {us : List Nat} {strict : Bool} {pos : Nat}

mutual
/-- The nodes of a token's tree have the ranges of their code points. -/
theorem lexNode_ranged (hu : Units p cs us) : ∀ (t : Raw) {id j i : Nat}, LexAt cs t j i →
    Ranged (Finish.lexNode strict pos t id).1 ∧
      Joined (endOf p cs j) (terminals (Finish.lexNode strict pos t id).1) (endOf p cs i)
  | .absent, id, j, i, h => by cases h; exact ⟨.absent, .nil⟩
  | .leaf s e c, id, j, i, h => by
    cases h with
    | leaf hc =>
      obtain ⟨h₁, h₂, h₃⟩ := hu.endOf_succ hc
      refine ⟨.term, ?_⟩
      simp only [Finish.lexNode, terminals, Nat.blt_eq.mpr h₃, ite_true]
      rw [← h₁, ← h₂]; exact .cons h₃ .nil
  | .node alt args ks, id, j, i, h => by
    cases h with
    | node h =>
      simp only [Finish.lexNode]
      split
      · obtain ⟨h₁, h₂⟩ := lexNodes_ranged hu ks (id := id) h
        refine ⟨.term, ?_⟩
        rcases h₂.range (matched_of (d := pos) h₁ h₂.inOrder) with ⟨_, e, e'⟩ | ⟨_, e, e', hlt⟩
        · have : Nat.blt (Finish.startOf pos (Finish.lexNodes strict pos ks id).1)
              (Finish.stopOf pos (Finish.lexNodes strict pos ks id).1) = false := by
            cases hb : Nat.blt _ _ with
            | false => rfl
            | true => exact absurd (Nat.blt_eq.mp hb) (by omega)
          simp only [terminals, this, Bool.false_eq_true, ite_false, e]; exact .nil
        · simp only [terminals, e, e', Nat.blt_eq.mpr hlt, ite_true]
          exact .cons hlt .nil
      · obtain ⟨h₁, h₂⟩ := lexNodes_ranged hu ks (id := id + 1) h
        exact ⟨.node (matched_of h₁ h₂.inOrder) h₁ .nil, h₂⟩
/-- `lexNode_ranged` for a list of trees. -/
theorem lexNodes_ranged (hu : Units p cs us) : ∀ (ks : List Raw) {id j i : Nat}, LexAll cs ks j i →
    RangedAll (Finish.lexNodes strict pos ks id).1 ∧
      Joined (endOf p cs j) (terminalsAll (Finish.lexNodes strict pos ks id).1) (endOf p cs i)
  | [], id, j, i, h => by cases h; exact ⟨.nil, .nil⟩
  | k :: ks, id, j, i, h => by
    cases h with
    | cons hk hks =>
      obtain ⟨h₁, h₂⟩ := lexNode_ranged hu k (id := id) hk
      obtain ⟨h₃, h₄⟩ := lexNodes_ranged hu ks (id := (Finish.lexNode strict pos k id).2) hks
      exact ⟨.cons h₁ h₃, h₂.append h₄⟩
end

end lex

/-! ## The tokens of a source -/

/-- The token `k` comes after the offset `lo` of the code units `us`, and is what is there. An inserted
semicolon is at `lo`. -/
def Placed (us : List Nat) (lo : Nat) : Token → Prop
  | .source s n => ∃ p, lo ≤ p ∧ p ≤ us.length ∧ 0 < n ∧ n ≤ s.length ∧ Units p s (us.drop p)
  | .semicolon _ pos _ => pos = lo

/-- What `endOf` starts from does not matter past the first code point. -/
theorem endOf_pos {p q : Nat} : ∀ {cs : List Ch} {n : Nat}, 0 < n → n ≤ cs.length →
    endOf p cs n = endOf q cs n
  | [], _, h₁, h₂ => absurd h₂ (by simp only [List.length_nil]; omega)
  | _ :: _, _ + 1, _, _ => rfl

theorem Units.start {p : Nat} {cs : List Ch} {us : List Nat} (h : Units p cs us) {n : Nat} (h₁ : 0 < n)
    (h₂ : n ≤ cs.length) : (Token.source cs n).start = p ∧ (Token.source cs n).stop = endOf p cs n := by
  refine ⟨?_, endOf_pos h₁ h₂⟩
  cases h with
  | nil => simp only [List.length_nil] at h₂; omega
  | cons _ => rfl

/-- The code units in the range of a token are its text, encoded in UTF-16. -/
theorem Placed.text {us : List Nat} {lo n : Nat} {s : List Ch} (h : Placed us lo (.source s n)) :
    lo ≤ (Token.source s n).start ∧ (Token.source s n).start < (Token.source s n).stop ∧
      (Token.source s n).stop ≤ us.length ∧
      (us.drop (Token.source s n).start).take ((Token.source s n).stop - (Token.source s n).start) =
        (Token.source s n).text.flatMap Utf16.unitsOfCodePoint := by
  obtain ⟨p, h₁, hp, h₂, h₃, hu⟩ := h
  obtain ⟨e₁, e₂⟩ := hu.start h₂ h₃
  obtain ⟨d₁, d₂, d₃, _⟩ := hu.drop n h₃
  rw [e₁, e₂]
  have len := congrArg List.length d₃
  simp only [List.length_append, List.length_drop] at len
  rw [List.length_drop] at d₂
  have pos : p < endOf p s n := by
    have hn : n - 1 < s.length := by omega
    obtain ⟨c₁, c₂, c₃⟩ := hu.endOf_succ (List.getElem?_eq_getElem hn)
    have := (hu.drop (n - 1) (by omega)).1
    rw [show n - 1 + 1 = n by omega] at c₂
    omega
  refine ⟨h₁, pos, by omega, ?_⟩
  conv => lhs; rw [d₃]
  rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
  rfl

section tokens
variable {G : Prods} {U : Unicode} {us : List Nat}

/-- Past input elements that are not tokens. -/
theorem skip_units {g c c' : Name} {cs cs' : List Ch} {nl : Bool} (h : Skip G U g c cs nl cs' c') :
    ∀ {p : Nat}, p ≤ us.length → Units p cs (us.drop p) →
      ∃ p', p ≤ p' ∧ p' ≤ us.length ∧ Units p' cs' (us.drop p') := by
  induction h with
  | none => intro p hp hu; exact ⟨p, Nat.le_refl _, hp, hu⟩
  | @more c cs n nl cs' c' hl _ _ ih =>
    intro p hp hu
    obtain ⟨hn, ⟨t, ht⟩, _⟩ := hl
    obtain ⟨h₁, h₂, _, h₃⟩ := hu.drop n ((lexAt_derives ht).le.2 hn)
    rw [List.length_drop] at h₂
    rw [List.drop_drop, show p + (endOf p cs n - p) = endOf p cs n by omega] at h₃
    obtain ⟨p', i₁, i₂, i₃⟩ := ih (by omega) h₃
    exact ⟨p', by omega, i₂, i₃⟩

theorem lastStop_snoc (ts : List Token) (k : Token) : lastStop (ts ++ [k]) = k.stop := by
  simp [lastStop]

/-- What reading a source comes to: its tokens are where they say, and the rest starts after them. -/
structure Read (us : List Nat) (ts : List Token) : Prop where
  placed : ∀ j k, ts[j]? = some k → Placed us (lastStop (ts.take j)) k
  rest : ∃ p, lastStop ts ≤ p ∧ p ≤ us.length ∧ Units p (restAt (decode 0 us) ts ts.length) (us.drop p)

theorem Read.snoc {ts : List Token} (h : Read us ts) {k : Token} (hk : Placed us (lastStop ts) k)
    (hr : ∃ p, k.stop ≤ p ∧ p ≤ us.length ∧ Units p k.rest (us.drop p)) : Read us (ts ++ [k]) := by
  refine ⟨fun j k' hj => ?_, ?_⟩
  · by_cases hlt : j < ts.length
    · rw [Parser.getElem?_snoc ts k hlt] at hj
      rw [List.take_append_of_le_length (Nat.le_of_lt hlt)]
      exact h.placed j k' hj
    · have : j < (ts ++ [k]).length := (List.getElem?_eq_some_iff.mp hj).1
      have e : j = ts.length := by simp only [List.length_append, List.length_singleton] at this; omega
      subst e
      rw [Parser.getElem?_last] at hj; cases hj
      rw [List.take_left]; exact hk
  · rw [lastStop_snoc, List.length_append, List.length_singleton, Parser.restAt_last]; exact hr

theorem reads_placed {nt : Name} {mask : Nat} (hus : ∀ u ∈ us, u ≤ 0xFFFF) {ts : List Token}
    (h : Reads G U nt mask (decode 0 us) ts) : Read us ts := by
  induction h with
  | nil =>
    refine ⟨fun j k h => by simp at h, 0, Nat.le_refl _, Nat.zero_le _, ?_⟩
    simpa [restAt] using decode_units us 0 hus
  | @snoc ts k _ hf ih =>
    obtain ⟨p, hp, hp', hu⟩ := ih.rest
    have semi : ∀ {d g c nl s n}, NextToken G U g c (restAt (decode 0 us) ts ts.length) nl s n →
        Read us (ts ++ [.semicolon d (lastStop ts) s]) := by
      rintro d g c nl s n ⟨c', hs, _⟩
      obtain ⟨p', h₁, h₂, h₃⟩ := skip_units hs hp' hu
      exact ih.snoc rfl ⟨p', Nat.le_trans hp h₁, h₂, h₃⟩
    cases hf with
    | token _ hn _ =>
      obtain ⟨c', hs, ⟨hpos, ⟨t, ht⟩, _⟩, _⟩ := hn
      obtain ⟨p', h₁, h₂, h₃⟩ := skip_units hs hp' hu
      have hle := (lexAt_derives ht).le.2 hpos
      refine ih.snoc ⟨p', Nat.le_trans hp h₁, h₂, hpos, hle, h₃⟩ ⟨_, Nat.le_of_eq (h₃.start hpos hle).2, ?_⟩
      obtain ⟨d₁, d₂, _, d₃⟩ := h₃.drop _ hle
      rw [List.length_drop] at d₂
      rw [List.drop_drop, show ∀ x, p' ≤ x → p' + (x - p') = x by omega] at d₃
      · exact ⟨by omega, d₃⟩
      · exact d₁
    | semicolon _ hn _ _ _ => exact semi hn
    | doWhile _ hn _ _ _ _ => exact semi hn

/-- The tokens of a parse are where they say. -/
theorem isParse_placed {nt : Name} {mask : Nat} (hus : ∀ u ∈ us, u ≤ 0xFFFF) {ts : List Token} {t : Raw}
    (h : IsParse G U nt mask (decode 0 us) ts t) :
    (∀ j k, ts[j]? = some k → Placed us (lastStop (ts.take j)) k) ∧ lastStop ts ≤ us.length := by
  cases h with
  | whole hr _ _ =>
    have := reads_placed hus hr
    obtain ⟨p, h₁, h₂, _⟩ := this.rest
    exact ⟨this.placed, Nat.le_trans h₁ h₂⟩
  | semicolon hr _ _ _ =>
    have := reads_placed hus hr
    obtain ⟨p, h₁, h₂, _⟩ := this.rest
    have := this.snoc (k := .semicolon false _ []) rfl
      ⟨us.length, Nat.le_trans h₁ h₂, Nat.le_refl _, by simpa [Token.rest] using .nil⟩
    obtain ⟨p, h₁, h₂, _⟩ := this.rest
    exact ⟨this.placed, Nat.le_trans h₁ h₂⟩

end tokens

/-! ## The pass over a tree -/

theorem ranged_withCover {m n : ParseNode} (hn : Ranged n) (hm : Ranged m) :
    Ranged (Finish.withCover m n) ∧ terminals (Finish.withCover m n) = terminals n := by
  cases hn with
  | absent => exact ⟨.absent, rfl⟩
  | term => exact ⟨.term, rfl⟩
  | node h hk _ => exact ⟨.node h hk (.cons hm .nil), rfl⟩

theorem terminals_brace (s : Nat) : terminals (.term s s) = [] := by
  have : Nat.blt s s = false := by
    cases h : Nat.blt s s with
    | false => rfl
    | true => exact absurd (Nat.blt_eq.mp h) (Nat.lt_irrefl _)
  simp [terminals, this]

/-- The nodes that `wrap` puts around `n` have the range and the terminals of `n`. -/
theorem wrap_ranged {n : ParseNode} (hn : Ranged n) (hm : Matched (terminals n) n.start n.stop) :
    ∀ (as : List Around) (mask id : Nat), Ranged (Finish.wrap n as mask id).1 ∧
      terminals (Finish.wrap n as mask id).1 = terminals n
  | [], _, _ => ⟨hn, rfl⟩
  | a :: as, mask, id => by
    obtain ⟨h₁, h₂⟩ := wrap_ranged hn hm as (a.pass.mask mask) (id + 1)
    simp only [Finish.wrap]
    cases a.braces with
    | true =>
      have h : terminalsAll [.term n.start n.start, (Finish.wrap n as (a.pass.mask mask) (id + 1)).1,
          .term n.stop n.stop] = terminals n := by simp [terminalsAll, terminals_brace, h₂]
      exact ⟨.node (by simp only [ite_true]; rw [h]; exact hm) (.cons .term (.cons h₁ (.cons .term .nil))) .nil,
        by simp only [terminals, ite_true]; exact h⟩
    | false =>
      have h : terminalsAll [(Finish.wrap n as (a.pass.mask mask) (id + 1)).1] = terminals n := by
        simp [terminalsAll, h₂]
      exact ⟨.node (by simp only [Bool.false_eq_true, ite_false]; rw [h]; exact hm) (.cons h₁ .nil) .nil,
        by simp only [terminals, Bool.false_eq_true, ite_false]; exact h⟩

theorem inBlocks_ranged (b : Block) (args : Nat) : ∀ {ns : List ParseNode} (_ : RangedAll ns) (id : Nat),
    RangedAll (Finish.inBlocks b args ns id).1 ∧
      terminalsAll (Finish.inBlocks b args ns id).1 = terminalsAll ns
  | [], _, _ => ⟨.nil, rfl⟩
  | n :: ns, h, id => by
    cases h with
    | cons hn hns =>
      unfold Finish.inBlocks
      split
      · rename_i hi
        have hm : Matched (terminals n) n.start n.stop := by
          cases hn with
          | absent => cases hi
          | term => cases hi
          | node h _ _ => exact h
        obtain ⟨h₁, h₂⟩ := wrap_ranged hn hm b.around (b.pass.mask args) id
        obtain ⟨h₃, h₄⟩ := inBlocks_ranged b args hns (Finish.wrap n b.around (b.pass.mask args) id).2
        exact ⟨.cons h₁ h₃, by simp only [terminalsAll, h₂, h₄]⟩
      · obtain ⟨h₃, h₄⟩ := inBlocks_ranged b args hns id
        exact ⟨.cons hn h₃, by simp only [terminalsAll, h₄]⟩

section walk
variable {G : Prods} {P : Parser} {Ro : Roles} {g₀ : Name} {src : List Ch} {us : List Nat}
  {ts : List Token}
  {covered : (strict : Bool) → Raw → Finish.At → Except ParseFailure (ParseNode × Finish.At)}

/-- The offset where the first `j` tokens end. -/
abbrev offset (ts : List Token) (j : Nat) : Nat := lastStop (ts.take j)

theorem offset_succ {j : Nat} {k : Token} (h : ts[j]? = some k) : offset ts (j + 1) = k.stop := by
  obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.mp h
  rw [offset, ← List.take_append_getElem hj, lastStop_snoc]

theorem pos_pass {a : Finish.At} {j : Nat} (h : Nodes.AtIs P g₀ src ts a j) (hj : j < ts.length) :
    a.pass.pos = offset ts (j + 1) := by
  have e : a.ts = ts[j] :: ts.drop (j + 1) := by rw [h.toks]; exact List.drop_eq_getElem_cons hj
  rw [offset_succ (List.getElem?_eq_getElem hj)]
  unfold Finish.At.pass
  rw [e]

/-- The node `n`, for what is between the boundaries `j` and `i`, has the range of its terminals. -/
def Good (ts : List Token) (n : ParseNode) (a' : Finish.At) (j i : Nat) : Prop :=
  Ranged n ∧ InOrder (offset ts j) (terminals n) (offset ts i) ∧ a'.pos = offset ts i

/-- The hypothesis about nodes that others cover. -/
def CoversGood (G : Prods) (P : Parser) (g₀ : Name) (src : List Ch) (ts : List Token)
    (covered : (strict : Bool) → Raw → Finish.At → Except ParseFailure (ParseNode × Finish.At)) : Prop :=
  ∀ (strict : Bool) (t : Raw) (a : Finish.At) (n : ParseNode) (a' : Finish.At) (j i : Nat),
    Nodes.KidAt G (tokenReading G P.L.U g₀ src ts) ts.length t j i → Nodes.AtIs P g₀ src ts a j →
    a.pos = offset ts j → j ≤ ts.length → covered strict t a = .ok (n, a') → Good ts n a' j i

theorem cover_good (ok : P.Ok G) (ro : Ro.Ok G) (hcov : CoversGood G P g₀ src ts covered) {k : Raw}
    {n n' : ParseNode} {a : Finish.At} {id id' mask j i : Nat} {strict : Bool} {c : Cover}
    (hk : Nodes.KidAt G (tokenReading G P.L.U g₀ src ts) ts.length k j i)
    (ha : Nodes.AtIs P g₀ src ts a j) (hp : a.pos = offset ts j) (hj : j ≤ ts.length) (hn : Ranged n)
    (h : Finish.cover P covered c mask strict k n a id = .ok (n', id')) :
    Ranged n' ∧ terminals n' = terminals n := by
  unfold Finish.cover at h
  split at h
  · simp only [Except.ok.injEq, _root_.Prod.mk.injEq] at h
    obtain ⟨rfl, _⟩ := h
    cases hn with
    | absent => exact ⟨.absent, rfl⟩
    | term => exact ⟨.term, rfl⟩
    | node h hk hc => exact ranged_withCover (.node h hk hc) (.node h hk .nil)
  · split at h
    · cases h
    · cases h
    · cases h
    · cases h
    · rename_i t hagain
      split at h
      · rename_i m a₁ hm
        simp only [Except.ok.injEq, _root_.Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        have hD := (Nodes.again_derives ok hk ha hj hagain t).mp rfl
        have hk' := Nodes.KidAt.of_derives (fun nt p hG a ha => (ro.ids nt p hG a ha).1)
          (Nodes.tokens_reading G P.L.U g₀ src ts) hD
        exact ranged_withCover hn (hcov _ _ _ _ _ _ _ hk' (ha.numbered id) hp hj hm).1
      · cases h

mutual
theorem node_good (ok : P.Ok G) (ro : Ro.Ok G) (hcov₀ : Nodes.Covers G P Ro g₀ src ts covered)
    (hcov : CoversGood G P g₀ src ts covered)
    (hts : ∀ j k, ts[j]? = some k → Placed us (offset ts j) k) :
    ∀ (t : Raw) {strict : Bool} {a : Finish.At} {n : ParseNode} {a' : Finish.At} {j i : Nat},
      Nodes.KidAt G (tokenReading G P.L.U g₀ src ts) ts.length t j i → Nodes.AtIs P g₀ src ts a j →
      a.pos = offset ts j → j ≤ ts.length → Finish.node P Ro covered strict t a = .ok (n, a') →
        Good ts n a' j i
  | .absent, strict, a, n, a', j, i, hk, ha, hp, hj, h => by
    cases hk
    simp only [Finish.node, Except.ok.injEq, _root_.Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨.absent, .nil (Nat.le_refl _), hp⟩
  | .leaf s e c, strict, a, n, a', j, i, hk, ha, hp, hj, h => by
    cases hk with
    | fixed hR hlt =>
      simp only [Finish.node, Except.ok.injEq, _root_.Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨.term, ?_, pos_pass ha hlt⟩
      obtain ⟨k, hk, hi⟩ := hR
      rw [offset_succ hk]
      have placed := hts j k hk
      cases k with
      | source src' m =>
        have text := placed.text
        have : s = (Token.source src' m).start ∧ e = (Token.source src' m).stop := by
          rename_i x
          cases x with
          | word w => have := hi.2; cases this; exact ⟨rfl, rfl⟩
          | semi w => have := hi.2; cases this; exact ⟨rfl, rfl⟩
          | token nt ex => obtain ⟨_, _, _, h⟩ := hi; cases h
          | _ => cases hi
        obtain ⟨rfl, rfl⟩ := this
        simp only [terminals, Nat.blt_eq.mpr text.2.1, ite_true]
        exact .cons text.1 text.2.1 (.nil (Nat.le_refl _))
      | semicolon d pos rest =>
        have : s = pos ∧ e = pos := by
          rename_i x
          cases x with
          | semi w => have := hi.2; cases this; exact ⟨rfl, rfl⟩
          | _ => cases hi
        have hb : Nat.blt pos pos = false := by
          cases hb : Nat.blt pos pos with
          | false => rfl
          | true => exact absurd (Nat.blt_eq.mp hb) (Nat.lt_irrefl _)
        rw [this.1, this.2]
        simp only [terminals, hb, Bool.false_eq_true, ite_false]
        exact .nil (Nat.le_of_eq placed.symm)
  | .node alt args ks, strict, a, n, a', j, i, hk, ha, hp, hj, h => by
    cases hk with
    | @token t _ _ hR hlt =>
      simp only [Finish.node, Nat.beq_refl, ite_true, Finish.lexNodes, Except.ok.injEq,
        _root_.Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨k, hk, hi⟩ := hR
      have placed := hts j k hk
      cases k with
      | source src' m =>
        rename_i x
        cases x with
        | token nt ex =>
          obtain ⟨t', hD, _, e⟩ := hi
          simp only [Token.tokenTree, Raw.node.injEq, List.cons.injEq, and_true, true_and] at e
          subst e
          obtain ⟨p, h₁, _, h₂, h₃, hu⟩ := placed
          obtain ⟨r₁, r₂⟩ := lexNode_ranged hu (strict := strict) (pos := a.pos) t (id := a.id)
            (lexAt_derives hD)
          refine ⟨r₁, ?_, pos_pass ha hlt⟩
          rw [offset_succ hk, (hu.start h₂ h₃).2]
          have e₀ : endOf p src' 0 = p := by cases src' <;> rfl
          rw [e₀] at r₂
          exact r₂.inOrder.widen h₁ (Nat.le_refl _)
        | word w => have := hi.2; cases this
        | semi w => have := hi.2; cases this
        | _ => cases hi
      | semicolon d pos rest =>
        rename_i x
        cases x with
        | semi w => have := hi.2; cases this
        | _ => cases hi
    | @inst nt _ _ _ _ _ hD h0 hks =>
      have hb : Nat.beq alt 0 = false := by
        cases hb : Nat.beq alt 0 with
        | false => rfl
        | true => exact absurd (Nat.eq_of_beq_eq_true hb) h0
      simp only [Finish.node, hb, Bool.false_eq_true, ite_false] at h
      split at h
      · cases h
      · rename_i ns a₁ hns
        obtain ⟨h₁, h₂, h₃⟩ := nodes_good ok ro hcov₀ hcov hts ks hks (ha.numbered (a.id + 1)) hp hj hns
        have range := matched_of (d := a.pos) h₁ h₂
        split at h
        · simp only [Except.ok.injEq, _root_.Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          exact ⟨.node range h₁ .nil, h₂, h₃⟩
        · rename_i b _
          split at h
          · cases h
          · simp only [Except.ok.injEq, _root_.Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            obtain ⟨h₄, h₅⟩ := inBlocks_ranged b args h₁ a₁.id
            exact ⟨.node (by rw [h₅]; exact range) h₄ .nil, by simp only [terminals, h₅]; exact h₂, h₃⟩
theorem nodes_good (ok : P.Ok G) (ro : Ro.Ok G) (hcov₀ : Nodes.Covers G P Ro g₀ src ts covered)
    (hcov : CoversGood G P g₀ src ts covered)
    (hts : ∀ j k, ts[j]? = some k → Placed us (offset ts j) k) :
    ∀ (ks : List Raw) {outer inner : Bool} {c : Option Cover} {p : Nat} {code : List Bool}
      {a : Finish.At} {ns : List ParseNode} {a' : Finish.At} {j i : Nat},
      Nodes.KidsAt G (tokenReading G P.L.U g₀ src ts) ts.length ks j i → Nodes.AtIs P g₀ src ts a j →
      a.pos = offset ts j → j ≤ ts.length →
      Finish.nodes P Ro covered outer inner c p code ks a = .ok (ns, a') →
        RangedAll ns ∧ InOrder (offset ts j) (terminalsAll ns) (offset ts i) ∧ a'.pos = offset ts i
  | [], outer, inner, c, p, code, a, ns, a', j, i, hks, ha, hp, hj, h => by
    cases hks
    simp only [Finish.nodes, Except.ok.injEq, _root_.Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨.nil, .nil (Nat.le_refl _), hp⟩
  | k :: ks, outer, inner, c, p, code, a, ns, a', j, i, hks, ha, hp, hj, h => by
    cases hks with
    | @cons _ _ _ m _ hk hks =>
      simp only [Finish.nodes] at h
      split at h
      · cases h
      · rename_i n a₁ hn
        obtain ⟨g₁, g₂, g₃⟩ := node_good ok ro hcov₀ hcov hts k hk ha hp hj hn
        have ha₁ := (Nodes.node_spec ok ro hcov₀ k hk ha hj hn).2
        have hm := hk.tokens.2 hj
        have first : ∀ {n' id'}, (match Finish.need c p k with
            | some (c, mask) => Finish.cover P covered c mask (Finish.kidStrict outer inner code) k n a a₁.id
            | none => .ok (n, a₁.id)) = .ok (n', id') → Ranged n' ∧ terminals n' = terminals n := by
          intro n' id' hf
          cases hneed : Finish.need c p k with
          | some x =>
            obtain ⟨c', mask⟩ := x
            simp only [hneed] at hf
            exact cover_good ok ro hcov hk ha hp hj g₁ hf
          | none =>
            simp only [hneed, Except.ok.injEq, _root_.Prod.mk.injEq] at hf
            obtain ⟨rfl, rfl⟩ := hf
            exact ⟨g₁, rfl⟩
        split at h
        · cases h
        · rename_i n' id' hr
          split at h
          · rename_i ns' a₂ hns
            simp only [Except.ok.injEq, _root_.Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            obtain ⟨h₁, h₂, h₃⟩ := nodes_good ok ro hcov₀ hcov hts ks hks (ha₁.numbered id') g₃ hm hns
            obtain ⟨f₁, f₂⟩ := first hr
            refine ⟨.cons f₁ h₁, ?_, h₃⟩
            simp only [terminalsAll, f₂]
            exact g₂.append h₂
          · cases h
end

theorem nodeTo_good (ok : P.Ok G) (ro : Ro.Ok G)
    (hts : ∀ j k, ts[j]? = some k → Placed us (offset ts j) k) : ∀ f : Nat,
    CoversGood G P g₀ src ts (Finish.nodeTo P Ro f) := by
  intro f
  induction f with
  | zero => intro strict t a n a' j i _ _ _ _ h; cases h
  | succ f ih => intro strict t a n a' j i hk ha hp hj h; exact node_good ok ro (Nodes.nodeTo_spec ok ro f) ih hts t hk ha hp hj h

end walk
end Ranges

/-- spec 015 FR8: every Parse Node that the parser returns, those that others cover included, has the range of the source
text it matches, in code units (§5.2.2), and the terminals follow one another in the source. -/
theorem Parse.ranged {G : Prods} {P : Parser} {Ro : Roles} (ok : P.Ok G) (ro : Ro.Ok G) {nt : Name}
    {mask : Nat} {strict : Bool} {us : List Nat} (hus : ∀ u ∈ us, u ≤ 0xFFFF) {n : ParseNode}
    (h : P.parse Ro nt mask strict (decode 0 us) = .ok n) :
    Ranges.Ranged n ∧ Ranges.InOrder 0 (Ranges.terminals n) us.length := by
  unfold Parser.parse at h
  split at h
  · cases h
  · cases h
  · cases h
  · cases h
  · rename_i ts t hrun
    obtain ⟨hp, _⟩ := Parse.sound ok hrun
    have tree : Tree G P.L.U nt mask (decode 0 us) ts t := by cases hp <;> assumption
    obtain ⟨placed, stop⟩ := Ranges.isParse_placed hus hp
    unfold Parser.nodes at h
    split at h
    · rename_i n' a hn
      simp only [Except.ok.injEq] at h; subst h
      have hk := Nodes.KidAt.of_derives (fun nt p hG a ha => (ro.ids nt p hG a ha).1)
        (Nodes.tokens_reading G P.L.U _ (decode 0 us) ts) tree
      have good : Ranges.Good ts n' a 0 ts.length := by
        refine Ranges.nodeTo_good ok ro placed _ _ _ _ _ _ _ _ hk ⟨rfl, rfl, ?_⟩ rfl
          (Nat.zero_le _) hn
        exact ok.start nt
      refine ⟨good.1, good.2.1.widen (Nat.zero_le _) ?_⟩
      simp only [Ranges.offset, List.take_length]; exact stop
    · cases h

/-- spec 015 FR8: the code units in the range of a token of the source are its text, encoded in UTF-16. -/
theorem Parse.texts {G : Prods} {U : Unicode} {nt : Name} {mask : Nat} {us : List Nat}
    (hus : ∀ u ∈ us, u ≤ 0xFFFF) {ts : List Token} {t : Raw} (h : IsParse G U nt mask (decode 0 us) ts t)
    {j : Nat} {s : List Ch} {n : Nat} (hj : ts[j]? = some (.source s n)) :
    (us.drop (Token.source s n).start).take ((Token.source s n).stop - (Token.source s n).start) =
      (Token.source s n).text.flatMap Utf16.unitsOfCodePoint :=
  ((Ranges.isParse_placed hus h).1 j _ hj).text.2.2.2

end EcmaParse
