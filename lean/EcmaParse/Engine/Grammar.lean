import EcmaParse.Engine.Tab

/-!
# Compiled grammars and derivations

A compiled grammar is a grammar of the standard with its shorthands gone: grammatical parameters
(5.1.5.4), optional symbols (5.1.5.3) and nonterminals that can match nothing are expanded into
separate productions, and every restriction is a check at one position. `Der` says what such a
grammar derives; it is the meaning the engine is proved against.
-/

namespace EcmaParse

/-- A parse tree as the engine builds it, before spans and node ids are filled in. -/
inductive Raw where
  /-- An optional symbol that is not there. -/
  | absent
  /-- A terminal: its span, and the code point it is when the input is characters. -/
  | leaf (start stop cp : Nat)
  /-- An instance of the alternative `alt` with grammatical parameters `args`. -/
  | node (alt args : Nat) (kids : List Raw)
deriving Repr, BEq, Inhabited

/-- One symbol of a compiled right-hand side. -/
inductive Sym where
  /-- A terminal. -/
  | t (a : Nat)
  /-- A nonterminal; it matches at least one input element. -/
  | n (A : Nat)
  /-- A check at this position: a lookahead restriction, `[no LineTerminator here]`, `but not`. -/
  | z (c : Nat)
  /-- A symbol of the standard's production that matches nothing here: its tree. -/
  | e (r : Raw)
deriving Repr, Inhabited

/-- A compiled production. -/
structure Prod where
  lhs  : Nat
  alt  : Nat
  args : Nat
  rhs  : List Sym
deriving Repr, Inhabited

/-- Is `n` in the set `m`? Sets of numbers are held as the bits of one number. This is `Nat.testBit`, said
with functions that the kernel computes itself (spec 011 FR14). -/
def hasBit (m n : Nat) : Bool := Nat.beq (Nat.land (Nat.shiftRight m n) 1) 1

theorem hasBit_eq (m n : Nat) : hasBit m n = m.testBit n := by
  have h : Nat.land (Nat.shiftRight m n) 1 = (m >>> n) % 2 := Nat.and_one_is_mod _
  rw [hasBit, h, Nat.testBit_eq_decide_div_mod_eq, Nat.shiftRight_eq_div_pow, Bool.eq_iff_iff]
  simp

/-- A compiled grammar: the productions by left-hand side, and tables computed from them. -/
structure CG where
  /-- The productions of each nonterminal. This alone is the grammar. -/
  prods  : Tab (List Prod)
  /-- For each nonterminal, the set of those that can start one of its instances, itself included. -/
  pre    : Tab Nat
  /-- For each nonterminal, the productions of `pre`'s set that need an item of their own. -/
  spec   : Tab (List Prod)
  /-- For each terminal, the productions that start with it. -/
  startT : Tab (List Prod)
  /-- For each nonterminal, the productions that start with it. -/
  startN : Tab (List Prod)
  /-- The nonterminals that can end with an instance of themselves, directly or through others: right recursion. Calls between them are
  tail calls (`Thread.isTail`). -/
  tail   : Nat
  /-- The numbers of the nonterminals are below this one. -/
  size   : Nat
  /-- An item takes at most as many steps (`CG.cost`), and no list in `spec` or `startN` is longer. -/
  most   : Nat
deriving Inhabited

namespace CG

/-- The productions of `A`. -/
def prodsOf (C : CG) (A : Nat) : List Prod := (C.prods.get? A).getD []

/-- Can `n A` followed by `rest` be a tail call? `Thread.isTail` says when it is one. -/
def mayTail (C : CG) (A : Nat) (rest : List Sym) : Bool := rest.isEmpty && C.tail.testBit A

end CG

/-- An input element as the engine gets it: terminals it is an instance of, with its trees. -/
structure Tok where
  terms : List (Nat × Raw)
deriving Repr, Inhabited

/-- What a grammar is matched against. `term j a t`: the input element after boundary `j` is an
instance of the terminal `a`, with the tree `t`. `zw i c ks`: the check `c` holds at boundary `i`,
given the children matched so far (latest first). -/
structure Input where
  term : Nat → Nat → Raw → Prop
  zw   : Nat → Nat → List Raw → Prop

/-- `Ders C I rhs j i ks ks'`: with children `ks` matched so far, `rhs` derives the input from
boundary `j` to boundary `i` and leaves the children `ks'`. Children are latest first. -/
inductive Ders (C : CG) (I : Input) : List Sym → Nat → Nat → List Raw → List Raw → Prop where
  | nil {i ks} : Ders C I [] i i ks ks
  | t {a r rest j i ks ks'} : I.term j a r → Ders C I rest (j + 1) i (r :: ks) ks' →
      Ders C I (.t a :: rest) j i ks ks'
  | n {A q rest j m i ks ks' ks₁} : q ∈ C.prodsOf A → Ders C I q.rhs j m [] ks₁ →
      Ders C I rest m i (.node q.alt q.args ks₁.reverse :: ks) ks' →
      Ders C I (.n A :: rest) j i ks ks'
  | z {c rest j i ks ks'} : I.zw j c ks → Ders C I rest j i ks ks' →
      Ders C I (.z c :: rest) j i ks ks'
  | e {r rest j i ks ks'} : Ders C I rest j i (r :: ks) ks' → Ders C I (.e r :: rest) j i ks ks'

/-- `Der C I A j i t`: `t` is a derivation of the nonterminal `A` over the input from `j` to `i`. -/
def Der (C : CG) (I : Input) (A j i : Nat) (t : Raw) : Prop :=
  ∃ q ∈ C.prodsOf A, ∃ ks, Ders C I q.rhs j i [] ks ∧ t = .node q.alt q.args ks.reverse

/-- `Open C I goals i q rest ks`: after the input up to boundary `i`, some way of parsing one of
`goals` from boundary 0 is inside an instance of the production `q`, with the children `ks` behind
it and `rest` still to match. "Allowed by some production of the grammar" (12.10.1) and "permitted in a
syntactic grammar context" (12) are statements about it. -/
inductive Open (C : CG) (I : Input) (goals : List Nat) :
    Nat → Prod → List Sym → List Raw → Prop where
  | goal {A q} : A ∈ goals → q ∈ C.prodsOf A → Open C I goals 0 q q.rhs []
  | pred {i q q' A rest ks} : Open C I goals i q (.n A :: rest) ks → q' ∈ C.prodsOf A →
      Open C I goals i q' q'.rhs []
  | t {i q a r rest ks} : Open C I goals i q (.t a :: rest) ks → I.term i a r →
      Open C I goals (i + 1) q rest (r :: ks)
  | n {j i q A rest ks t} : Open C I goals j q (.n A :: rest) ks → Der C I A j i t →
      Open C I goals i q rest (t :: ks)
  | z {i q c rest ks} : Open C I goals i q (.z c :: rest) ks → I.zw i c ks →
      Open C I goals i q rest ks
  | e {i q r rest ks} : Open C I goals i q (.e r :: rest) ks → Open C I goals i q rest (r :: ks)

/-- The terminal `a` may come next, after the input up to boundary `i`. -/
def Permits (C : CG) (I : Input) (goals : List Nat) (i a : Nat) : Prop :=
  ∃ q rest ks, Open C I goals i q (.t a :: rest) ks

end EcmaParse
