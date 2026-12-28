import EcmaParse.Syntax.Meaning
import EcmaParse.Syntax.Finish

/-!
# The Parse Nodes are derivations

`Shows` says what the Parse Nodes that the parser returns are: the parse tree of the source, and, at each
place where an early error rule says “must cover an |N|”, a parse tree of the same tokens with |N| as the
goal symbol (§5.1.4). `Parse.nodes_sound` proves it of what the parser returns, and `Parse.nodes_refused`
that there is no such Parse Node when it reports a syntax error.
-/

namespace EcmaParse
open Ecma Ecma.Notation

mutual
/-- `Shows G R Ro n t c j i`: the Parse Node `n` is the tree `t`, which the grammar derives from the tokens
`j` to `i`. When `c` is an |N| with its parameters, `n` covers an |N|, which the grammar derives from the
same tokens. -/
inductive Shows (G : Prods) (R : Reading) (Ro : Roles) :
    ParseNode → Raw → Option (Name × Nat) → Nat → Nat → Prop where
  /-- An optional symbol that is not there. -/
  | absent {j} : Shows G R Ro .absent .absent none j j
  /-- A token of fixed text. -/
  | fixed {s e c j} : Shows G R Ro (.term s e) (.leaf s e c) none j (j + 1)
  /-- A token of the lexical grammar, with its own tree. -/
  | token {strict pos id t j} :
      Shows G R Ro (Finish.lexNode strict pos t id).1 (Token.tokenTree t) none j (j + 1)
  /-- An instance of a nonterminal. -/
  | node {id alt args strict s e kids ks nt j i} : Derives G .tokens R nt args j i (.node alt args ks) →
      ShowsAll G R Ro kids ks ((Ro.find? alt).bind (·.cover)) 0 j i →
      Shows G R Ro (.node id alt args strict s e kids []) (.node alt args ks) none j i
  /-- One that covers another. -/
  | covers {id alt args strict s e kids m t t' N mask j i} :
      Shows G R Ro (.node id alt args strict s e kids []) t none j i →
      Derives G .tokens R N mask j i t' → Shows G R Ro m t' none j i →
      Shows G R Ro (.node id alt args strict s e kids [m]) t (some (N, mask)) j i
/-- `Shows` for the children from number `p` on, where `c` is the “must cover” rule of their parent. -/
inductive ShowsAll (G : Prods) (R : Reading) (Ro : Roles) :
    List ParseNode → List Raw → Option Cover → Nat → Nat → Nat → Prop where
  | nil {c p j} : ShowsAll G R Ro [] [] c p j j
  | cons {n ns k ks c p j m i} :
      Shows G R Ro n k ((Finish.need c p k).map fun x => (x.1.nt, x.2)) j m →
      ShowsAll G R Ro ns ks c (p + 1) m i → ShowsAll G R Ro (n :: ns) (k :: ks) c p j i
end

/-! ## What the roles have to be -/

/-- What the pass over a tree relies on: the alternatives' names, and that the alternatives a rule calls the
same have the same meaning. `Roles.check` checks it. -/
structure Roles.Ok (G : Prods) (Ro : Roles) : Prop where
  ids : ∀ nt p, G.find? nt = some p → ∀ a ∈ p.alternatives, a.id ≠ 0 ∧ Finish.lhs a.id = nt
  same : ∀ alt r c, Ro.find? alt = some r → r.cover = some c → ∀ s ∈ c.same, ∃ p q,
    G.find? c.child = some p ∧ G.find? c.nt = some q ∧ c.given = p.params ∧ c.params = p.params ∧
    q.params = p.params ∧ (∀ env, semiOf q.nt env = semiOf p.nt env) ∧
    Ro.find? s.1 = none ∧ Ro.find? s.2 = none ∧
    ∀ x ∈ p.alternatives, x.id = s.1 → ∃ y ∈ q.alternatives, y.id = s.2 ∧ y.guards = x.guards ∧
      y.symbols = x.symbols

namespace Roles

/-- Whether `p` holds of every name in the map with its value. -/
def every {α : Type} (p : Name → α → Bool) : NameMap α → Bool
  | .leaf => true
  | .node k v l r => p k v && every p l && every p r

theorem every_find? {α : Type} {p : Name → α → Bool} : ∀ {m : NameMap α}, every p m = true →
    ∀ {x : Name} {v : α}, m.find? x = some v → p x v = true
  | .leaf, _, x, v, h => by cases h
  | .node k w l r, hp, x, v, h => by
    simp only [every, Bool.and_eq_true] at hp
    simp only [NameMap.find?] at h
    split at h
    · rename_i hk
      cases h
      rw [Nat.eq_of_beq_eq_true hk]; exact hp.1.1
    · split at h
      · exact every_find? hp.1.2 h
      · exact every_find? hp.2 h

/-- Whether the semicolons of a production can always be inserted. -/
def freeSemi (nt : Name) : Bool :=
  !([n%"EmptyStatement", n%"ForStatement", n%"LexicalDeclaration", n%"DoWhileStatement"].any
    (Nat.beq nt))

theorem semiOf_free {nt : Name} (h : freeSemi nt = true) (env : Name → Bool) : semiOf nt env = .free := by
  simp only [freeSemi, List.any_cons, List.any_nil, Bool.or_false, Bool.not_eq_true',
    Bool.or_eq_false_iff] at h
  obtain ⟨h₁, h₂, h₃, h₄⟩ := h
  simp only [semiOf, h₁, h₂, h₃, h₄, Bool.or_self, Bool.false_and, Bool.false_eq_true, ite_false]

theorem sameSymbol_eq : ∀ {a b : Symbol}, sameSymbol a b = true → a = b
  | .terminal a, b, h => by
    cases b <;> simp only [sameSymbol, decide_eq_true_eq] at h <;> first | cases h; rfl | cases h
  | .nonterminal a xs, b, h => by
    cases b <;> simp only [sameSymbol, Bool.and_eq_true, decide_eq_true_eq] at h <;> try cases h
    rename_i h₁ h₂
    rw [Nat.eq_of_beq_eq_true h₁, h₂]
  | .opt a, b, h => by
    cases b <;> simp only [sameSymbol] at h <;> try cases h
    rw [sameSymbol_eq h]
  | .butNot .., b, h | .descriptive _, b, h | .noLineTerminator, b, h | .lookahead .., b, h
  | .lookaheadNonterminal .., b, h | .onlyIf _, b, h => by cases b <;> cases h

theorem sameSymbols_eq : ∀ {as bs : List Symbol}, sameSymbols as bs = true → as = bs
  | [], [], _ => rfl
  | [], _ :: _, h | _ :: _, [], h => by cases h
  | a :: as, b :: bs, h => by
    simp only [sameSymbols, Bool.and_eq_true] at h
    rw [sameSymbol_eq h.1, sameSymbols_eq h.2]

/-- Whether two alternatives that a cover calls the same have the same meaning. -/
def checkSame (G : Prods) (Ro : Roles) (c : Cover) (s : Name × Name) : Bool :=
  match G.find? c.child, G.find? c.nt with
  | some p, some q =>
    decide (c.given = p.params) && decide (c.params = p.params) && decide (q.params = p.params) &&
    freeSemi p.nt && freeSemi q.nt && (Ro.find? s.1).isNone && (Ro.find? s.2).isNone &&
    p.alternatives.all fun x => !Nat.beq x.id s.1 || q.alternatives.any fun y => Nat.beq y.id s.2 &&
      decide (y.guards = x.guards) && sameSymbols y.symbols x.symbols
  | _, _ => false

/-- Whether the roles are what the pass relies on. -/
def check (G : Prods) (Ro : Roles) : Bool :=
  every (fun nt p => p.alternatives.all fun a => !Nat.beq a.id 0 && Nat.beq (Finish.lhs a.id) nt) G &&
  every (fun _ r => match r.cover with
    | some c => c.same.all (checkSame G Ro c)
    | none => true) Ro

theorem Ok.of_check {G : Prods} {Ro : Roles} (h : check G Ro = true) : Ro.Ok G := by
  simp only [check, Bool.and_eq_true] at h
  refine ⟨fun nt p hp a ha => ?_, fun alt r c hr hc s hs => ?_⟩
  · have := List.all_eq_true.mp (every_find? h.1 hp) a ha
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at this
    refine ⟨fun e => ?_, Nat.eq_of_beq_eq_true this.2⟩
    rw [e] at this; cases this.1
  · have := every_find? h.2 hr
    simp only [hc] at this
    have := List.all_eq_true.mp this s hs
    simp only [checkSame] at this
    split at this
    · rename_i p q hp hq
      simp only [Bool.and_eq_true, decide_eq_true_eq, Option.isNone_iff_eq_none] at this
      obtain ⟨⟨⟨⟨⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩, h₅⟩, h₆⟩, h₇⟩, h₈⟩ := this
      refine ⟨p, q, hp, hq, h₁, h₂, h₃, fun env => by rw [semiOf_free h₄, semiOf_free h₅], h₆, h₇,
        fun x hx e => ?_⟩
      have := List.all_eq_true.mp h₈ x hx
      simp only [Bool.or_eq_true, Bool.not_eq_true'] at this
      rcases this with this | this
      · rw [e, Nat.beq_refl] at this; cases this
      · obtain ⟨y, hy, h⟩ := List.any_eq_true.mp this
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        exact ⟨y, hy, Nat.eq_of_beq_eq_true h.1.1, h.1.2, sameSymbols_eq h.2⟩
    · cases this

end Roles
end EcmaParse
