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
    (.of_tables inTurn.compiled lexer_eq (by decide +kernel) (by decide +kernel)) (by decide +kernel)

/-! ## Restrictions about the value of digits -/

/-- `Value :: Digits` but only if the MV of |Digits| ≤ 0x11, and a |Pattern| that has `behind` after a |Value|. -/
def valued (behind : Symbol) : Prods := .ofEntries [
  rule n%"Pattern" [(n%"Pattern.1", [.nonterminal n%"Value" [], behind])],
  rule n%"Value" [(n%"Value.1", [.nonterminal n%"Digits" [], .onlyIf (.valueAtMost n%"Digits" 0x11)])],
  rule n%"Digits" [(n%"Digits.1", [t u%"1"]), (n%"Digits.2", [.nonterminal n%"Digits" [], t u%"1"])]]

precompute closed := valued (t u%"}")
precompute more := valued (t u%"1")
compile_grammar closedGrammar := closed, .codePoints, [(n%"Pattern", 0)]
compile_grammar moreGrammar := more, .codePoints, [(n%"Pattern", 0)]
compile_lexer closedLexer := closedGrammar, ascii
compile_lexer moreLexer := moreGrammar, ascii

/-- Whether a lexer finds a |Pattern| in a text. -/
def isPattern (L : Lexer) (s : Utf16) : Bool := L.whole n%"Pattern" 0 (decode 0 s.units) matches some (.ok (some _))

/-- spec 015 FR2, FR17: the lexer asks for the value of digits where they end. That is right for a grammar in which something ends them after
every |Value|, as the `}` does, and `Tables.checkDigits` says so. It is wrong where a digit follows a |Value|: `11` is a |Value| and a `1`, and
not found. That grammar is refused. -/
theorem digits_have_to_end :
    closedGrammar.tables.checkDigits closedGrammar.grammar = true ∧
    isPattern closedLexer u%"1}" ∧ isPattern closedLexer u%"11}" ∧ !isPattern closedLexer u%"111}" ∧
    moreGrammar.tables.checkDigits moreGrammar.grammar = false ∧ !isPattern moreLexer u%"11" := by
  decide +kernel

example : closedLexer.Ok closed := .of_tables closedGrammar.compiled closedLexer_eq (by decide +kernel) (by decide +kernel)

end EcmaParse.Lex.Test
