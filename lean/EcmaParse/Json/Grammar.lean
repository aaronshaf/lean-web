import Ecma.Gen.Ecma404.Productions
import Ecma.Lower.Table
import EcmaParse.Lex.Whole
import EcmaParse.Meta.CompileGrammar

/-!
# The grammar of JSON (ECMA-404), compiled

`JSON.parse` asks whether a String is “a valid JSON text as specified in ECMA-404” (§25.5.2.1). The productions are those of that
standard, but for one thing that it says in a sentence.
-/

namespace EcmaParse.Json
open Ecma Ecma.Notation

/-- “The six structural tokens”: `[`, `{`, `]`, `}`, `:` and `,` (ECMA-404, Table 1). -/
def isStructural : Symbol → Bool
  | .terminal [c] => [0x5B, 0x7B, 0x5D, 0x7D, 0x3A, 0x2C].any (Nat.beq c)
  | _ => false

/-- “… there is implicitly an optional |JSONWhiteSpace| in the right-hand side of each JSON grammar production after each non-final
structural token terminal symbol and before each non-initial structural token terminal symbol” (ECMA-404, §4). One stands between two
of them, as the standard's example `{` |JSONWhiteSpace|? `}` shows. -/
def withWhiteSpace : List Symbol → List Symbol
  | a :: b :: ss => match isStructural a || isStructural b with
    | true => a :: .opt (.nonterminal n%"JSONWhiteSpace" []) :: withWhiteSpace (b :: ss)
    | false => a :: withWhiteSpace (b :: ss)
  | ss => ss

/-- The productions of JSON with the white space that they imply. -/
precompute productions := (.ofEntries (Ecma.Gen.Ecma404.productions.toList.map fun (nt, p) =>
  (nt, { p with alternatives := p.alternatives.map fun a => { a with symbols := withWhiteSpace a.symbols } })) : Prods)

compile_grammar grammar := productions, .codePoints, [(n%"JSONText", 0)]

/-- JSON's grammar asks for no property of a code point. -/
def unicode : Unicode where
  idStart _ := false
  idContinue _ := false
  spaceSeparator _ := false

/-- The parser of JSON texts. -/
compile_lexer lexer := grammar, unicode

/-- spec 015 FR9: the theorems about parsers of texts hold for this one. -/
theorem ok : lexer.Ok productions := .of_tables grammar.compiled lexer_eq (by decide +kernel) (by decide +kernel)

/-- spec 015 FR9 (§25.5.2.1): when the parser answers, it takes a text exactly if the productions derive it from |JSONText|, and its
parse tree is the only one. -/
theorem valid_iff {cs : List Ch} {r : Option Raw} (h : lexer.whole n%"JSONText" 0 cs = some (.ok r)) (t : Raw) :
    r = some t ↔ Derives productions .codePoints (lexReading unicode cs) n%"JSONText" 0 0 cs.length t :=
  Lexer.whole_spec ok h t

end EcmaParse.Json
