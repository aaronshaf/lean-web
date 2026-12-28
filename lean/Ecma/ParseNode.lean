import Ecma.Notation.Name

/-!
# Parse Nodes

The parse trees the parser (spec 015) returns and the machine (spec 011) reads (§5.1.4). Both sides
need this type, and it is plain data: a tree of numbers.
-/

namespace Ecma

/-- A Parse Node (§5.1.4), or what stands in its place among a node's children. Positions count UTF-16
code units of the source text: a node covers `start ≤ i < stop`. -/
inductive ParseNode where
  /-- An optional symbol of the right-hand side that is not there. -/
  | absent
  /-- A terminal. A semicolon inserted by §12.10 has `start = stop`. -/
  | term (start stop : Nat)
  /-- An instance of a nonterminal.
  * `id`: its number, different for every node of the tree; the root is 0.
  * `alt`: the alternative of the grammar it matches, as written (before `[opt]` is expanded).
  * `args`: the grammatical parameters it has (§5.1.5); bit `k` is the `k`-th parameter.
  * `strict`: whether it is contained in strict mode code (§11.2.2).
  * `kids`: one child per terminal or nonterminal of the right-hand side, in order.
  * `covers`: the nodes it covers, for a cover grammar ("the |N| that is covered by"). -/
  | node (id alt args : Nat) (strict : Bool) (start stop : Nat) (kids covers : List ParseNode)
deriving Inhabited

namespace ParseNode

mutual
/-- Whether two trees are the same data. -/
def beq : ParseNode → ParseNode → Bool
  | absent, absent => true
  | term a b, term a' b' => Nat.beq a a' && Nat.beq b b'
  | node i a p s x y ks cs, node i' a' p' s' x' y' ks' cs' =>
    Nat.beq i i' && Nat.beq a a' && Nat.beq p p' && s == s' && Nat.beq x x' && Nat.beq y y' &&
      beqList ks ks' && beqList cs cs'
  | _, _ => false
/-- `beq` for lists of trees. -/
def beqList : List ParseNode → List ParseNode → Bool
  | [], [] => true
  | a :: as, b :: bs => beq a b && beqList as bs
  | _, _ => false
end

mutual
theorem beq_iff : ∀ a b : ParseNode, beq a b = true ↔ a = b
  | absent, b => by cases b <;> simp [beq]
  | term .., b => by cases b <;> simp [beq]
  | node _ _ _ _ _ _ ks cs, b => by
    cases b <;> simp [beq, beqList_iff ks, beqList_iff cs, and_assoc]
theorem beqList_iff : ∀ as bs : List ParseNode, beqList as bs = true ↔ as = bs
  | [], bs => by cases bs <;> simp [beqList]
  | a :: as, bs => by cases bs <;> simp [beqList, beq_iff a, beqList_iff as]
end

instance : DecidableEq ParseNode := fun a b => decidable_of_iff _ (beq_iff a b)

/-- The number of a node in its tree. -/
def id : ParseNode → Nat
  | node i .. => i
  | _ => 0

/-- The alternative of the grammar a node matches. -/
def alt : ParseNode → Nat
  | node _ a .. => a
  | _ => 0

/-- The children of a node. -/
def kids : ParseNode → List ParseNode
  | node _ _ _ _ _ _ ks _ => ks
  | _ => []

/-- Whether the source text a node matches is strict mode code (§11.2.2). -/
def strict : ParseNode → Bool
  | node _ _ _ s .. => s
  | _ => false

/-- Where the text of a node starts. -/
def start : ParseNode → Nat
  | absent => 0
  | term a _ => a
  | node _ _ _ _ a .. => a

/-- Where the text of a node stops. -/
def stop : ParseNode → Nat
  | absent => 0
  | term _ b => b
  | node _ _ _ _ _ b .. => b

/-- Whether an optional symbol is there. -/
def present : ParseNode → Bool
  | absent => false
  | _ => true

/-- The left-hand side of an alternative's name: `IfStatement` for `IfStatement.1`. `fuel` bounds the
digits of the position. -/
def lhs : (fuel : Nat) → (alt : Name) → Name
  | 0, _ => 0
  | fuel + 1, a => match Nat.beq (Nat.mod a 256) 0x2E with
    | true => Nat.div a 256
    | false => lhs fuel (Nat.div a 256)

/-- The nonterminal a node is an instance of; 0 for a terminal. -/
def nonterminal : ParseNode → Name
  | node _ a .. => lhs 8 a
  | _ => 0

/-- Whether a node is an instance of the nonterminal `nt`. -/
def isInstance (nt : Name) (n : ParseNode) : Bool := Nat.beq n.nonterminal nt

mutual
/-- The outermost instances of `nt` in a tree, in source text order, in front of `rest`: "the |CaseClause|
items in |CaseClauses|". -/
def items (nt : Name) : ParseNode → (rest : List ParseNode) → List ParseNode
  | node i a p s x y ks cs, rest =>
    match Nat.beq (lhs 8 a) nt with
    | true => node i a p s x y ks cs :: rest
    | false => itemsList nt ks rest
  | _, rest => rest
/-- `items` for a list of trees. -/
def itemsList (nt : Name) : List ParseNode → (rest : List ParseNode) → List ParseNode
  | [], rest => rest
  | k :: ks, rest => items nt k (itemsList nt ks rest)
end

mutual
/-- The closest instance of `nt` around the node number `target`, where `best` is the closest one around
the tree itself; `none` when the node is not in the tree. -/
def enclosing? (nt : Name) (target : Nat) : (best : Option ParseNode) → ParseNode →
    Option (Option ParseNode)
  | best, node i a p s x y ks cs =>
    match Nat.beq i target with
    | true => some best
    | false =>
      let best := match Nat.beq (lhs 8 a) nt with
        | true => some (node i a p s x y ks cs)
        | false => best
      match enclosingList? nt target best ks with
      | some r => some r
      | none => enclosingList? nt target best cs
  | _, _ => none
/-- `enclosing?` for a list of trees. -/
def enclosingList? (nt : Name) (target : Nat) : (best : Option ParseNode) → List ParseNode →
    Option (Option ParseNode)
  | _, [] => none
  | best, k :: ks => match enclosing? nt target best k with
    | some r => some r
    | none => enclosingList? nt target best ks
end

mutual
/-- The nodes whose early error rules apply when a tree is the result of a parse, in document order: a
node, then its covers if it has any and otherwise its children. "All Early Error rules for |N| and its
derived productions also apply to the |N| that is covered by" a cover grammar's node (§13.2.9.1), and
the rules of what it was first parsed as do not. -/
def earlyErrorNodes : ParseNode → (rest : List ParseNode) → List ParseNode
  | node i a p s x y ks cs, rest =>
    node i a p s x y ks cs :: match cs with
      | [] => earlyErrorNodesList ks rest
      | c :: cs => earlyErrorNodes c (earlyErrorNodesList cs rest)
  | _, rest => rest
/-- `earlyErrorNodes` for a list of trees. -/
def earlyErrorNodesList : List ParseNode → (rest : List ParseNode) → List ParseNode
  | [], rest => rest
  | k :: ks, rest => earlyErrorNodes k (earlyErrorNodesList ks rest)
end

end ParseNode

/-- Why a source text has no Parse Node. -/
inductive ParseFailure where
  /-- The text does not match the grammar; `at` is the first code unit that cannot be parsed. -/
  | syntaxError («at» : Nat)
  /-- The text uses a construct the parser does not implement yet (spec 004 FR17). -/
  | unsupported (what : Name)
  /-- The parser reached its bound on work. -/
  | limit
deriving DecidableEq, Repr

/-- What the machine needs from a parser (spec 015). The parser is a parameter because `Ecma` imports
nothing. -/
structure ParserOps where
  /-- Parses `src`, given as UTF-16 code units, as an instance of the nonterminal `goal` with the
  grammatical parameters `args`, inside strict mode code or not. Early errors are not checked here:
  their rules are algorithms, which the machine runs. -/
  parse : (goal args : Nat) → (strict : Bool) → (src : List Nat) → Except ParseFailure ParseNode

end Ecma
