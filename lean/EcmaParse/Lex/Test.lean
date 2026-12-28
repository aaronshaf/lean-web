import EcmaParse.Grammar.Ordered
import EcmaParse.Meta.CompileGrammar
import Ecma.Utf16

/-!
# Cases for alternatives in order

A grammar that is ambiguous without an order: `ab` is one |Item|, or two.
-/

namespace EcmaParse.Lex.Test
open Ecma Ecma.Notation

/-- The text `s` as code points. -/
def t (s : Utf16) : Symbol := .terminal s.units

/-- A production without parameters: its alternatives' names and right-hand sides. -/
def rule (nt : Name) (alternatives : List (Name × List Symbol)) : Name × Production :=
  (nt, { nt, kind := .lexical, params := [],
         alternatives := alternatives.map fun (id, symbols) => { id, guards := [], symbols } })

/--
```
Pattern ::
  Item
  Pattern Item
Item ::
  `ab`
  `a`
  `b`
  `(` Pattern `)`
```
-/
def G : Prods := .ofEntries [
  rule n%"Pattern" [(n%"Pattern.1", [.nonterminal n%"Item" []]),
    (n%"Pattern.2", [.nonterminal n%"Pattern" [], .nonterminal n%"Item" []])],
  rule n%"Item" [(n%"Item.1", [t u%"ab"]), (n%"Item.2", [t u%"a"]), (n%"Item.3", [t u%"b"]),
    (n%"Item.4", [t u%"(", .nonterminal n%"Pattern" [], t u%")"])]]

/-- The same, with |Item|'s alternatives in order. -/
precompute ordered := inOrder G [n%"Item"] n%"Pattern"

compile_grammar plain := G, .codePoints, [(n%"Pattern", 0)]
compile_grammar inTurn := ordered, .codePoints, [(n%"Pattern", 0)]

/-- No terminal here is a set of code points. -/
def ascii : Unicode := ⟨fun _ => false, fun _ => false, fun _ => false, 0⟩

compile_lexer plainLexer := plain, ascii
compile_lexer lexer := inTurn, ascii
compile_patterns parser := lexer, ordered, [0]

/-- |Item|'s alternatives in a tree, in the order of the text. -/
def items : Raw → List Name
  | .node alt _ ks => (if Nat.beq (ParseNode.lhs 8 alt) n%"Item" then [alt] else []) ++ all ks
  | _ => []
where
  all : List Raw → List Name
    | [] => []
    | k :: ks => items k ++ all ks

/-- What the parser finds in a text: |Item|'s alternatives, `some []` when there is no tree, and `none` when it does
not say. -/
def found (s : Utf16) : Option (List Name) :=
  match parser.parse 0 (decode 0 s.units) with
  | some (.ok (some t)) => some (items t)
  | some (.ok none) => some []
  | _ => none

/-- spec 015 FR1, FR9: “each alternative is considered only if previous production alternatives do not match” (§B.1.2),
at every place of a text and at every depth; without that the grammar is ambiguous. -/
theorem order_cases :
    found u%"ab" = some [n%"Item.1"] ∧
    found u%"aab" = some [n%"Item.2", n%"Item.1"] ∧
    found u%"(ab)b(a)" = some [n%"Item.4", n%"Item.1", n%"Item.3", n%"Item.4", n%"Item.2"] ∧
    found u%"(ab" = some [] ∧ found u%"" = some [] ∧
    (plainLexer.whole n%"Pattern" 0 (decode 0 u%"ab".units) matches some .ambiguous) := by
  decide +kernel

/-- spec 015 FR9: so `PatternParser.sound` and `PatternParser.refuses` are about this parser. -/
example : parser.Ok (inOrder G [n%"Item"] n%"Pattern") := by
  rw [ordered_eq]
  exact .of_check (P := parser) (first := parser.first) (reach := parser.reach)
    (.of_tables inTurn.compiled lexer_eq (by decide +kernel)) (by decide +kernel)

end EcmaParse.Lex.Test
