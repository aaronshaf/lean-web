import Ecma.ParseNode
import EcmaParse.Grammar.Meaning

/-!
# What an alternative says about the parts of its Parse Nodes

Three things about a Parse Node follow from the alternative it matches, not from the tokens alone:
which of its children must cover an instance of another nonterminal (§5.1.4), which of them are strict
mode code (§11.2.2), and which stand in a block that the text does not have (§B.3.3). `rolesOf` reads them
from the transcription: the early error rules say “must cover”, the names of nonterminals tell functions and
classes, and the annex says which alternatives are processed as others.
-/

namespace EcmaParse
open Ecma Ecma.Notation

/-- “_P_ must cover an |N|”, where _P_ is a child. -/
structure Cover where
  /-- _P_'s nonterminal, and the place of _P_ among the children. -/
  child : Name
  pos : Nat
  /-- When not empty: the rule is only for a _P_ that is an instance of one of these. -/
  only : List Name
  /-- |N|. -/
  nt : Name
  /-- The grammatical parameters of _P_'s nonterminal, and those of |N|. -/
  given : List Name
  params : List Name
  /-- Alternatives of _P_'s nonterminal, each with one of |N| that has the same right-hand side. -/
  same : List (Name × Name)
deriving Repr, Inhabited

/-- What a reference to a nonterminal passes on (§5.1.5.4): the parameters of the production it stands in, its
arguments, and the parameters of the nonterminal. -/
structure Passing where
  given : List Name
  args : List Arg
  params : List Name
deriving Repr, Inhabited

/-- The parameters of the nonterminal, where `mask` are those of the production; both as bits of a number. -/
def Passing.mask (p : Passing) (mask : Nat) : Nat := argMask (isSet p.given mask) p.args p.params

/-- A node with one nonterminal in it: the alternative, whether the nonterminal stands in braces, and what is
passed on to it. -/
structure Around where
  alt : Name
  braces : Bool
  pass : Passing
deriving Repr, Inhabited

/-- For an alternative with a |FunctionDeclaration| where a |Statement| belongs: “Source text matched by this
production is processed as if each matching occurrence of |FunctionDeclaration| … was the sole
|StatementListItem| of a |BlockStatement| occupying that position in the source text.” (§B.3.3) -/
structure Block where
  /-- The alternative that has a |Statement| in that position, and what it passes on to it. -/
  alt : Name
  pass : Passing
  /-- The nodes around the |FunctionDeclaration|, from the |Statement| down. -/
  around : List Around
deriving Repr, Inhabited

/-- What an alternative says about its children. -/
structure Role where
  /-- “All parts of a |ClassDeclaration| or a |ClassExpression| are strict mode code.” (§11.2.2) -/
  isClass : Bool := false
  /-- For a function: the place of its body among the children. -/
  body : Option Nat := none
  /-- For a function: whether each child is function code (§11.2). -/
  code : List Bool := []
  cover : Option Cover := none
  block : Option Block := none
deriving Repr, Inhabited

namespace Roles

/-- The nonterminals whose instances are functions with code of their own (§11.2). -/
def functions : List Name :=
  [n%"FunctionDeclaration", n%"FunctionExpression", n%"GeneratorDeclaration",
   n%"GeneratorExpression", n%"AsyncFunctionDeclaration", n%"AsyncFunctionExpression",
   n%"AsyncGeneratorDeclaration", n%"AsyncGeneratorExpression", n%"MethodDefinition",
   n%"GeneratorMethod", n%"AsyncMethod", n%"AsyncGeneratorMethod", n%"ArrowFunction",
   n%"AsyncArrowFunction"]

/-- The nonterminals that are the body of a function. -/
def bodies : List Name :=
  [n%"FunctionBody", n%"GeneratorBody", n%"AsyncFunctionBody", n%"AsyncGeneratorBody",
   n%"ConciseBody", n%"AsyncConciseBody"]

/-- The place of the first element that satisfies `p`. -/
def place {α : Type} (p : α → Bool) : List α → Option Nat
  | [] => none
  | a :: as => if p a then some 0 else (place p as).map (· + 1)

/-- The place of the `k`-th element, from 0, that satisfies `p`. -/
def placeOf {α : Type} (p : α → Bool) : Nat → List α → Option Nat
  | _, [] => none
  | 0, a :: as => if p a then some 0 else (placeOf p 0 as).map (· + 1)
  | k + 1, a :: as => (placeOf p (if p a then k else k + 1) as).map (· + 1)

/-- Two symbols are the same. -/
def sameSymbol : Symbol → Symbol → Bool
  | .terminal a, .terminal b => decide (a = b)
  | .nonterminal a xs, .nonterminal b ys => Nat.beq a b && decide (xs = ys)
  | .opt a, .opt b => sameSymbol a b
  | _, _ => false

/-- Two right-hand sides are the same. -/
def sameSymbols : List Symbol → List Symbol → Bool
  | [], [] => true
  | a :: as, b :: bs => sameSymbol a b && sameSymbols as bs
  | _, _ => false

/-- The alternatives of `p`, each with one of `q` that has the same right-hand side. -/
def sameAlternatives (p q : Production) : List (Name × Name) :=
  p.alternatives.filterMap fun a =>
    (q.alternatives.find? fun b => decide (p.params = q.params) && a.guards.isEmpty &&
      b.guards.isEmpty && sameSymbols a.symbols b.symbols).map fun b => (a.id, b.id)

/-- The child that a “must cover” rule is about: a nonterminal, the instance of it counted from 0,
the nonterminals it has to be an instance of for the rule to apply, and the nonterminal it must
cover. -/
abbrev Rule := Name × Nat × List Name × Name

/-- The names in a list of nonterminal types. -/
def nodeTypes : List Ty → Option (List Name)
  | [] => some []
  | .node nt :: ts => (nodeTypes ts).map (nt :: ·)
  | _ :: _ => none

/-- Is there a “must cover” in a rule? -/
def isCover : EarlyRule → Bool
  | .mustCover _ _ => true
  | .when _ r => isCover r
  | _ => false

/-- Read a “must cover” rule. `none` when it has a form that is not known. -/
def readRule : EarlyRule → Option Rule
  | .mustCover (.child p k) nt => some (p, k, [], nt)
  | .when (.isA (.child p k) (.either ts)) (.mustCover (.child p' k') nt) =>
    if Nat.beq p p' && Nat.beq k k' then (nodeTypes ts).map fun ts => (p, k, ts, nt) else none
  | _ => none

/-- “When processing an instance of the production |CallExpression| : |CoverCallExpressionAndAsyncArrowHead|
the interpretation of |CoverCallExpressionAndAsyncArrowHead| is refined using the following grammar”:
|CallMemberExpression| (§13.3). Here the standard has no “must cover” rule, because every instance
does. The draft after ES2026 says the same of |UnaryExpression| : |CoverAwaitExpressionAndAwaitUsingDeclarationHead| and
|AwaitExpression| (its §13.5). -/
def refined : List (Name × Rule) :=
  [(n%"CallExpression",
    (n%"CoverCallExpressionAndAsyncArrowHead", 0, [], n%"CallMemberExpression")),
   (n%"UnaryExpression",
    (n%"CoverAwaitExpressionAndAwaitUsingDeclarationHead", 0, [], n%"AwaitExpression"))]

/-- The “must cover” rules of an alternative of `nt`. `none` when one of them cannot be read. -/
def rulesOf (early : NameMap (List EarlyCase)) (nt : Name) (a : Alternative) : Option (List Rule) :=
  (allSome readRule ((((early.find? a.id).getD []).flatMap (·.rules)).filter isCover)).map
    (· ++ (refined.filter fun r => Nat.beq r.1 nt && a.nonterminals.contains r.2.1).map (·.2))

/-- The cover that a rule asks for in an alternative with the children `ss`. -/
def coverOf (G : Prods) (ss : List Symbol) : Rule → Option Cover
  | (child, k, only, nt) =>
    match placeOf (fun s => s.nonterminal? == some child) k ss, G.find? child, G.find? nt with
    | some pos, some p, some q =>
      some { child, pos, only, nt, given := p.params, params := q.params, same := sameAlternatives p q }
    | _, _, _ => none

/-- The nonterminals from a |Statement| down to a |FunctionDeclaration| that is “the sole
|StatementListItem| of a |BlockStatement|”. -/
def blockPath : List Name :=
  [n%"Statement", n%"BlockStatement", n%"Block", n%"StatementList", n%"StatementListItem", n%"Declaration",
   n%"HoistableDeclaration", n%"FunctionDeclaration"]

/-- When a right-hand side is the nonterminal `B` alone, or `B` in braces: whether it is in braces, and the
arguments. -/
def sole (B : Name) : List Symbol → Option (Bool × List Arg)
  | [.nonterminal nt args] => if Nat.beq nt B then some (false, args) else none
  | [.terminal l, .opt (.nonterminal nt args), .terminal r] =>
    if Nat.beq nt B && decide (l = [0x7B]) && decide (r = [0x7D]) then some (true, args) else none
  | _ => none

/-- The nodes along a path of nonterminals, each alone in the one before it. -/
def aroundOf (G : Prods) : (path : List Name) → Option (List Around)
  | A :: B :: path =>
    match G.find? A, G.find? B, aroundOf G (B :: path) with
    | some p, some q, some as =>
      (p.alternatives.findSome? fun a => if a.guards.isEmpty then
        (sole B a.symbols).map fun s => { alt := a.id, braces := s.1, pass := ⟨p.params, s.2, q.params⟩ }
      else none).map (· :: as)
    | _, _, _ => none
  | _ => some []

/-- The block that an alternative of `p` asks for, when `alt` is the alternative it is processed as. -/
def blockOf (G : Prods) (p : Production) (alt : Name) : Option Block :=
  match p.alternatives.find? fun a => Nat.beq a.id alt, G.find? n%"Statement", aroundOf G blockPath with
  | some a, some q, some around =>
    (a.symbols.findSome? fun
      | .nonterminal nt args => if Nat.beq nt n%"Statement" then some args else none
      | _ => none).map fun args => { alt, pass := ⟨p.params, args, q.params⟩, around }
  | _, _, _ => none

/-- The role of an alternative of the production `p`; the outer `none` when something cannot be read. An
alternative without a role has the inner `none`. `asBlocks` has the alternatives of Annex B.3.3, each with the
one it is processed as. -/
def roleOf (G : Prods) (early : NameMap (List EarlyCase)) (asBlocks : NameMap Name) (p : Production)
    (a : Alternative) : Option (Option Role) :=
  let ss := a.symbols.filter Symbol.hasChild
  let isBody (s : Symbol) : Bool := match s.nonterminal? with
    | some nt => bodies.contains nt
    | none => false
  let isClass := Nat.beq p.nt n%"ClassDeclaration" || Nat.beq p.nt n%"ClassExpression"
  let body := if functions.contains p.nt then place isBody ss else none
  -- a method's name is not function code
  let code := ss.map fun s => !(s.nonterminal? == some n%"ClassElementName")
  match asBlocks.find? a.id with
  | some alt => (blockOf G p alt).map fun b => some { block := some b }
  | none =>
    match rulesOf early p.nt a with
    | none => none
    | some [] =>
      if isClass || body.isSome then some (some { isClass, body, code }) else some none
    | some [r] => (coverOf G ss r).map fun c => some { isClass, body, code, cover := some c }
    | some _ => none

/-- The roles of the alternatives of a production that have one. -/
def rolesOfProduction (G : Prods) (early : NameMap (List EarlyCase)) (asBlocks : NameMap Name)
    (p : Production) : Option (List (Name × Role)) :=
  (allSome (fun a => (roleOf G early asBlocks p a).map fun r => (a.id, r)) p.alternatives).map
    (·.filterMap fun (id, r) => r.map (id, ·))

end Roles

/-- What the parser looks up for each alternative. -/
abbrev Roles := NameMap Role

/-- The role of an alternative; most have none. -/
def Roles.role (R : Roles) (alt : Name) : Role := (R.find? alt).getD {}

/-- Put an entry where it belongs in a list in increasing order of names. -/
def Roles.insert (e : Name × Role) : List (Name × Role) → List (Name × Role)
  | [] => [e]
  | x :: xs => if Nat.ble e.1 x.1 then e :: x :: xs else x :: Roles.insert e xs

/-- The roles of all alternatives, from the productions, the early error rules, and the alternatives that Annex
B.3.3 processes as others. `none` when a rule or a block has a form that is not known. -/
def rolesOf (G : Prods) (early : NameMap (List EarlyCase)) (asBlocks : NameMap Name := .leaf) : Option Roles :=
  (allSome (fun p => Roles.rolesOfProduction G early asBlocks p.2) G.toList).map fun rs =>
    NameMap.ofSorted (rs.flatten.foldr Roles.insert [])

end EcmaParse
