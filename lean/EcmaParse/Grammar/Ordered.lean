import Ecma.Lower.Table
import EcmaParse.Grammar.Meaning

/-!
# Alternatives in order

“These changes introduce ambiguities that are broken by the ordering of grammar productions … When parsing using
the following grammar, each alternative is considered only if previous production alternatives do not match.”
(§B.1.2)

`inOrder` says this with what grammars have. Every alternative but the first gets a restriction in front of it,
`[lookahead ∉ N]`, where |N| is a new nonterminal for the alternatives before it, with the same parameters.
|N| has the name of the alternative that asks for it: `n%"Term.5"` stands for the first four alternatives of
|Term|. They have their own restrictions there too.
-/

namespace EcmaParse
open Ecma Ecma.Notation

/-- The alternative, where none of those before it matches. -/
def afterOthers (a : Alternative) : Alternative :=
  { a with symbols := .lookaheadNonterminal false a.id :: a.symbols }

/-- A production whose alternatives are considered in order, and the nonterminals for the alternatives before the
second one, before the third, and so on. -/
def splitInOrder (p : Production) : List Production :=
  match p.alternatives with
  | [] => [p]
  | a :: as =>
    let all := a :: as.map afterOthers
    { p with alternatives := all } :: go all 1 as
where
  go (all : List Alternative) : Nat → List Alternative → List Production
    | _, [] => []
    | k, b :: bs => { p with nt := b.id, alternatives := all.take k } :: go all (k + 1) bs

/-- The nonterminals that those in `todo` lead to, in front of `seen`. -/
def reached (G : Prods) : (fuel : Nat) → (todo seen : List Name) → List Name
  | 0, _, seen => seen
  | _ + 1, [], seen => seen
  | f + 1, nt :: todo, seen =>
    if seen.any (Nat.beq nt) then reached G f todo seen else
    match G.find? nt with
    | none => reached G f todo seen
    | some p => reached G f (p.alternatives.flatMap (·.symbols.flatMap refers) ++ todo) (nt :: seen)
where
  /-- What a symbol refers to; `but not` and a restriction can refer to a nonterminal for its texts. -/
  refers : Symbol → List Name
    | .nonterminal nt _ | .lookaheadNonterminal _ nt => [nt]
    | .opt s => refers s
    | .butNot s excluded => refers s ++ excluded.filterMap Symbol.nonterminal?
    | _ => []

/-- The part of `G` that the nonterminal `goal` leads to, where the alternatives of the nonterminals `names` are
considered in order. -/
def inOrder (G : Prods) (names : List Name) (goal : Name) : Prods :=
  let keep := reached G (2 ^ 16) [goal] []
  .ofEntries (G.toList.flatMap fun (nt, p) =>
    if !keep.any (Nat.beq nt) then []
    else if names.any (Nat.beq nt) then (splitInOrder p).map fun q => (q.nt, q)
    else [(nt, p)])

end EcmaParse
