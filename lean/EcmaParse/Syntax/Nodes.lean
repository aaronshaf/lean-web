import EcmaParse.Syntax.Meaning
import EcmaParse.Syntax.Finish

/-!
# The Parse Nodes are derivations

`Shows` says what the Parse Nodes that the parser returns are: the parse tree of the source, with the strict
mode code marked (§11.2.2); at each place where an early error rule says “must cover an |N|”, a parse tree of
the same tokens with |N| as the goal symbol (§5.1.4); and a block around a function declaration that stands
where a statement belongs (§B.3.3). `Parse.nodes_sound` proves it of what the parser returns, and
`Parse.nodes_refused` that there is no such Parse Node when it reports a syntax error.
-/

namespace EcmaParse
open Ecma Ecma.Notation

/-- `m` is an instance of the first of the nonterminals `path`, with the parameters `mask`, and each of them has
the next one in it and nothing else, but braces where the grammar has them; the last one is `n`. The braces have
no text, so every node matches what `n` matches. -/
def Alone (G : Prods) (n : ParseNode) : (path : List Name) → (mask : Nat) → ParseNode → Prop
  | A :: B :: path, mask, m => ∃ p q a args id m',
      G.find? A = some p ∧ G.find? B = some q ∧ a ∈ p.alternatives ∧ a.guards = [] ∧
      Alone G n (B :: path) (argMask (isSet p.params mask) args q.params) m' ∧
      ((a.symbols = [.nonterminal B args] ∧ m = .node id a.id mask false n.start n.stop [m'] []) ∨
       (a.symbols = [.terminal [0x7B], .opt (.nonterminal B args), .terminal [0x7D]] ∧
        m = .node id a.id mask false n.start n.stop [.term n.start n.start, m', .term n.stop n.stop] []))
  | _, _, m => m = n

/-- The children `ms` are `ns` with each |FunctionDeclaration| “the sole |StatementListItem| of a
|BlockStatement| occupying that position” (§B.3.3), in a |Statement| with the parameters `mask`. -/
inductive InBlocks (G : Prods) (mask : Nat) : List ParseNode → List ParseNode → Prop where
  | nil : InBlocks G mask [] []
  | same {n ns ms} : n.isInstance n%"FunctionDeclaration" = false → InBlocks G mask ns ms →
      InBlocks G mask (n :: ns) (n :: ms)
  | block {n m ns ms} : n.isInstance n%"FunctionDeclaration" = true → Alone G n Roles.blockPath mask m →
      InBlocks G mask ns ms → InBlocks G mask (n :: ns) (m :: ms)

mutual
/-- `Shows G R Ro strict n t c j i`: the Parse Node `n` is the tree `t`, which the grammar derives from the
tokens `j` to `i`, where the code around it is strict mode code or not. When `c` is an |N| with its parameters,
`n` covers an |N|, which the grammar derives from the same tokens. -/
inductive Shows (G : Prods) (R : Reading) (Ro : Roles) :
    (strict : Bool) → ParseNode → Raw → Option (Name × Nat) → Nat → Nat → Prop where
  /-- An optional symbol that is not there. -/
  | absent {strict j} : Shows G R Ro strict .absent .absent none j j
  /-- A token of fixed text. -/
  | fixed {strict s e c j} : Shows G R Ro strict (.term s e) (.leaf s e c) none j (j + 1)
  /-- A token of the lexical grammar, with its own tree. -/
  | token {strict pos id t j} :
      Shows G R Ro strict (Finish.lexNode strict pos t id).1 (Token.tokenTree t) none j (j + 1)
  /-- An instance of a nonterminal. -/
  | node {strict id alt args s e kids ks nt j i} : Derives G .tokens R nt args j i (.node alt args ks) →
      (Ro.role alt).block = none →
      ShowsAll G R Ro (Finish.outer (Ro.role alt) strict) (Finish.inner (Ro.role alt) strict ks)
        (Ro.role alt).code kids ks (Ro.role alt).cover 0 j i →
      Shows G R Ro strict (.node id alt args (Finish.outer (Ro.role alt) strict) s e kids [])
        (.node alt args ks) none j i
  /-- An instance of an alternative of §B.3.3, which “only applies when parsing non-strict code”. -/
  | inBlocks {strict id alt args s e kids kids' ks nt b j i} :
      Derives G .tokens R nt args j i (.node alt args ks) →
      (Ro.role alt).block = some b → Finish.outer (Ro.role alt) strict = false →
      ShowsAll G R Ro (Finish.outer (Ro.role alt) strict) (Finish.inner (Ro.role alt) strict ks)
        (Ro.role alt).code kids ks (Ro.role alt).cover 0 j i →
      InBlocks G (b.pass.mask args) kids kids' →
      Shows G R Ro strict (.node id b.alt args false s e kids' []) (.node alt args ks) none j i
  /-- One that covers another. -/
  | covers {strict id alt args b s e kids m t t' N mask j i} :
      Shows G R Ro strict (.node id alt args b s e kids []) t none j i →
      Derives G .tokens R N mask j i t' → Shows G R Ro strict m t' none j i →
      Shows G R Ro strict (.node id alt args b s e kids [m]) t (some (N, mask)) j i
/-- `Shows` for the children from number `p` on, where `c` is the “must cover” rule of their parent, `code`
tells which of them are function code, and that is strict mode code or not as `inner` says, and other children
as `outer` says. -/
inductive ShowsAll (G : Prods) (R : Reading) (Ro : Roles) : (outer inner : Bool) → (code : List Bool) →
    List ParseNode → List Raw → Option Cover → Nat → Nat → Nat → Prop where
  | nil {outer inner code c p j} : ShowsAll G R Ro outer inner code [] [] c p j j
  | cons {outer inner code n ns k ks c p j m i} :
      Shows G R Ro (Finish.kidStrict outer inner code) n k
        ((Finish.need c p k).map fun x => (x.1.nt, x.2)) j m →
      ShowsAll G R Ro outer inner code.tail ns ks c (p + 1) m i →
      ShowsAll G R Ro outer inner code (n :: ns) (k :: ks) c p j i
end

/-! ## What the roles have to be -/

/-- The right-hand side `ts` has a |Statement| with the arguments `args` wherever `ss` has a
|FunctionDeclaration|, and is the same as `ss` otherwise. -/
def StatementFor (args : List Arg) : (ss ts : List Symbol) → Prop
  | [], [] => True
  | s :: ss, t :: ts =>
    (s = t ∨ (∃ args', s = .nonterminal n%"FunctionDeclaration" args') ∧ t = .nonterminal n%"Statement" args) ∧
      StatementFor args ss ts
  | _, _ => False

/-- What the pass over a tree relies on: the alternatives' names, that the alternatives a rule calls the
same have the same meaning, and that blocks are what the grammar says they are. `Roles.check` checks it. -/
structure Roles.Ok (G : Prods) (Ro : Roles) : Prop where
  ids : ∀ nt p, G.find? nt = some p → ∀ a ∈ p.alternatives, a.id ≠ 0 ∧ Finish.lhs a.id = nt
  same : ∀ alt r c, Ro.find? alt = some r → r.cover = some c → ∀ s ∈ c.same, ∃ p q,
    G.find? c.child = some p ∧ G.find? c.nt = some q ∧ c.given = p.params ∧ c.params = p.params ∧
    q.params = p.params ∧ (∀ env, semiOf q.nt env = semiOf p.nt env) ∧
    Ro.find? s.1 = none ∧ Ro.find? s.2 = none ∧
    ∀ x ∈ p.alternatives, x.id = s.1 → ∃ y ∈ q.alternatives, y.id = s.2 ∧ y.guards = x.guards ∧
      y.symbols = x.symbols
  /-- The alternative that another is processed as is the same with a |Statement| for each
  |FunctionDeclaration|, and … -/
  block : ∀ alt r b, Ro.find? alt = some r → r.block = some b → ∃ nt p a a' q args,
    G.find? nt = some p ∧ a ∈ p.alternatives ∧ a.id = alt ∧ a' ∈ p.alternatives ∧ a'.id = b.alt ∧
    a'.guards = a.guards ∧ StatementFor args a.symbols a'.symbols ∧ G.find? n%"Statement" = some q ∧
    b.pass = ⟨p.params, args, q.params⟩
  /-- … the nodes put around a |FunctionDeclaration| make it alone in a block. -/
  around : ∀ alt r b, Ro.find? alt = some r → r.block = some b → ∀ n mask id,
    Alone G n Roles.blockPath mask (Finish.wrap n b.around mask id).1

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

/-- Whether `StatementFor args ss ts`. -/
def statementFor (args : List Arg) : (ss ts : List Symbol) → Bool
  | [], [] => true
  | s :: ss, t :: ts =>
    (sameTerm s t || (match s, t with
      | .nonterminal A _, .nonterminal B bs =>
        Nat.beq A n%"FunctionDeclaration" && Nat.beq B n%"Statement" && decide (bs = args)
      | _, _ => false)) && statementFor args ss ts
  | _, _ => false
where
  /-- Whether two symbols are the same; `false` for restrictions with more than fixed texts in them. -/
  sameTerm : Symbol → Symbol → Bool
    | .lookahead b ss, .lookahead b' ss' => b == b' && sameLists ss ss'
    | s, t => sameSymbol s t
  sameLists : List (List Symbol) → List (List Symbol) → Bool
    | [], [] => true
    | a :: as, b :: bs => sameSymbols a b && sameLists as bs
    | _, _ => false

theorem sameLists_eq : ∀ {as bs : List (List Symbol)}, statementFor.sameLists as bs = true → as = bs
  | [], [], _ => rfl
  | [], _ :: _, h | _ :: _, [], h => by cases h
  | a :: as, b :: bs, h => by
    simp only [statementFor.sameLists, Bool.and_eq_true] at h
    rw [sameSymbols_eq h.1, sameLists_eq h.2]

theorem statementFor_spec {args : List Arg} : ∀ {ss ts : List Symbol}, statementFor args ss ts = true →
    StatementFor args ss ts
  | [], [], _ => trivial
  | [], _ :: _, h | _ :: _, [], h => by cases h
  | s :: ss, t :: ts, h => by
    simp only [statementFor, Bool.and_eq_true, Bool.or_eq_true] at h
    refine ⟨?_, statementFor_spec h.2⟩
    rcases h.1 with h | h
    · left
      unfold statementFor.sameTerm at h
      split at h
      · simp only [Bool.and_eq_true, beq_iff_eq] at h
        rw [h.1, sameLists_eq h.2]
      · exact sameSymbol_eq h
    · right
      split at h
      · simp only [Bool.and_eq_true, decide_eq_true_eq, Nat.beq_eq] at h
        obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
        exact ⟨⟨_, rfl⟩, rfl⟩
      · cases h

/-- Whether the nodes `as` go down the path of nonterminals. -/
def checkAround (G : Prods) : (path : List Name) → List Around → Bool
  | A :: B :: path, a :: as =>
    (match G.find? A, G.find? B with
    | some p, some q => p.alternatives.any fun x => Nat.beq x.id a.alt && x.guards.isEmpty &&
        decide (a.pass.given = p.params) && decide (a.pass.params = q.params) &&
        sameSymbols x.symbols (if a.braces then
          [.terminal [0x7B], .opt (.nonterminal B a.pass.args), .terminal [0x7D]]
        else [.nonterminal B a.pass.args])
    | _, _ => false) && checkAround G (B :: path) as
  | _ :: _ :: _, [] => false
  | _, as => as.isEmpty

theorem checkAround_spec {G : Prods} (n : ParseNode) : ∀ {path : List Name} {as : List Around},
    checkAround G path as = true → ∀ mask id, Alone G n path mask (Finish.wrap n as mask id).1
  | [], as, h, mask, id | [_], as, h, mask, id => by
    simp only [checkAround, List.isEmpty_iff] at h; subst h; exact rfl
  | A :: B :: path, [], h, mask, id => by simp [checkAround] at h
  | A :: B :: path, a :: as, h, mask, id => by
    simp only [checkAround, Bool.and_eq_true] at h
    obtain ⟨h, hs⟩ := h
    split at h
    · rename_i p q hp hq
      obtain ⟨x, hx, h⟩ := List.any_eq_true.mp h
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.isEmpty_iff, Nat.beq_eq] at h
      obtain ⟨⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩, h₅⟩ := h
      have h₅ := sameSymbols_eq h₅
      have ih := checkAround_spec n hs (argMask (isSet p.params mask) a.pass.args q.params) (id + 1)
      have hm : a.pass.mask mask = argMask (isSet p.params mask) a.pass.args q.params := by
        rw [Passing.mask, h₃, h₄]
      refine ⟨p, q, x, a.pass.args, id, _, hp, hq, hx, h₂, ih, ?_⟩
      simp only [Finish.wrap, hm]
      cases hb : a.braces with
      | true =>
        rw [hb] at h₅
        exact .inr ⟨h₅, by rw [h₁]; rfl⟩
      | false =>
        rw [hb] at h₅
        exact .inl ⟨h₅, by rw [h₁]; rfl⟩
    · cases h

/-- Whether a block is what the grammar says it is, for the alternative `alt`. -/
def checkBlock (G : Prods) (alt : Name) (b : Block) : Bool :=
  (match G.find? (Finish.lhs alt), G.find? n%"Statement" with
  | some p, some q => p.alternatives.any fun a => Nat.beq a.id alt && p.alternatives.any fun a' =>
      Nat.beq a'.id b.alt && decide (a'.guards = a.guards) &&
      statementFor b.pass.args a.symbols a'.symbols && decide (b.pass.given = p.params) &&
      decide (b.pass.params = q.params)
  | _, _ => false) && checkAround G blockPath b.around

/-- Whether the roles are what the pass relies on. -/
def check (G : Prods) (Ro : Roles) : Bool :=
  every (fun nt p => p.alternatives.all fun a => !Nat.beq a.id 0 && Nat.beq (Finish.lhs a.id) nt) G &&
  every (fun _ r => match r.cover with
    | some c => c.same.all (checkSame G Ro c)
    | none => true) Ro &&
  every (fun alt r => match r.block with
    | some b => checkBlock G alt b
    | none => true) Ro

theorem Ok.of_check {G : Prods} {Ro : Roles} (h : check G Ro = true) : Ro.Ok G := by
  simp only [check, Bool.and_eq_true] at h
  obtain ⟨⟨h₁, h₂⟩, h₃⟩ := h
  have block : ∀ {alt r b}, Ro.find? alt = some r → r.block = some b → checkBlock G alt b = true := by
    intro alt r b hr hb
    have := every_find? h₃ hr
    simp only [hb] at this; exact this
  refine ⟨fun nt p hp a ha => ?_, fun alt r c hr hc s hs => ?_, fun alt r b hr hb => ?_,
    fun alt r b hr hb n mask id => ?_⟩
  · have := List.all_eq_true.mp (every_find? h₁ hp) a ha
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at this
    refine ⟨fun e => ?_, Nat.eq_of_beq_eq_true this.2⟩
    rw [e] at this; cases this.1
  · have := every_find? h₂ hr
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
  · have h := (Bool.and_eq_true_iff.mp (block hr hb)).1
    split at h
    · rename_i p q hp hq
      obtain ⟨a, ha, h⟩ := List.any_eq_true.mp h
      obtain ⟨ha₁, h⟩ := Bool.and_eq_true_iff.mp h
      obtain ⟨a', ha', h⟩ := List.any_eq_true.mp h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩, h₅⟩ := h
      exact ⟨_, p, a, a', q, b.pass.args, hp, ha, Nat.eq_of_beq_eq_true ha₁, ha', Nat.eq_of_beq_eq_true h₁, h₂,
        statementFor_spec h₃, hq, by rw [← h₄, ← h₅]⟩
    · cases h
  · exact checkAround_spec n (Bool.and_eq_true_iff.mp (block hr hb)).2 mask id

end Roles
end EcmaParse
