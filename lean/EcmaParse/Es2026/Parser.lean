import Ecma.Gen.Es2026.Program
import EcmaEngine.Unicode.Identifiers
import EcmaParse.Es2026.Lexical
import EcmaParse.Es2026.Syntactic
import EcmaParse.Es2026.Text
import EcmaParse.Syntax.Correct
import EcmaParse.Syntax.NodesCorrect
import EcmaParse.Syntax.RangesCorrect
import EcmaParse.Syntax.Ops

/-!
# The parser of ES2026
-/

namespace EcmaParse.Es2026
open Ecma Ecma.Notation

/-- The code points that Unicode gives the properties the lexical grammar asks for. -/
def unicode : Unicode where
  idStart := EcmaEngine.Unicode.idStart
  idContinue := EcmaEngine.Unicode.idContinue
  spaceSeparator := EcmaEngine.Unicode.spaceSeparator

/-! The parser looks elements up in tables that follow from the compiled grammars. They are written out
too, so that a proof about a program does not compute them again. -/

/-- The single code points among the elements of the lexical grammar. -/
precompute lexerChars := Tab.file Elem.char? (number 0 lexical.tables.elems)
/-- The other elements of the lexical grammar. -/
precompute lexerClasses := (number 0 lexical.tables.elems).filter fun e => (Elem.char? e).isNone
/-- The elements that each code point below 128 is. -/
precompute lexerAscii := Lexer.asciiOf unicode lexerChars lexerClasses

/-- The lexer of source text. -/
def lexer : Lexer where
  X := lexical.tables
  C := lexical.grammar
  chars := lexerChars
  classes := lexerClasses
  ascii := lexerAscii
  U := unicode

theorem lexer_eq : lexer = .ofTables lexical.tables lexical.grammar unicode := by
  simp only [lexer, Lexer.ofTables, lexerChars_eq, lexerClasses_eq, lexerAscii_eq]

/-- The lexer's nonterminals that the parser asks for. -/
precompute lexIds from Parser.lexIds lexer
/-- The elements of the syntactic grammar that are tokens of the lexical one. -/
precompute tokElems from Parser.tokElems lexer (number 0 syntactic.tables.elems)
/-- The elements that are fixed texts. -/
precompute words := Tab.file Elem.word? (number 0 syntactic.tables.elems)
/-- The elements that are semicolons. -/
precompute semis := Parser.semiElems (number 0 syntactic.tables.elems)
/-- The elements that are |RegularExpressionLiteral|. -/
precompute regExpElems := Parser.elemsOf n%"RegularExpressionLiteral" (number 0 syntactic.tables.elems)
/-- The elements that are |TemplateMiddle| or |TemplateTail|. -/
precompute tailElems := Parser.elemsOf n%"TemplateMiddle" (number 0 syntactic.tables.elems) ++
  Parser.elemsOf n%"TemplateTail" (number 0 syntactic.tables.elems)
/-- The goal symbols of the lexical grammar, with what the lexer starts from. -/
precompute goals := Parser.goalsOf lexer lexIds tokElems regExpElems tailElems
/-- The restrictions. -/
precompute checks := number 0 syntactic.tables.checks

/-- The parser of source text. -/
def source : Parser where
  L := lexer
  X := syntactic.tables
  C := syntactic.grammar
  words := words
  semis := semis
  toks := tokElems
  ids := lexIds
  regExp := regExpElems
  tail := tailElems
  goals := goals
  checks := checks

theorem source_eq : Parser.ofTables lexer syntactic.tables syntactic.grammar = some source := by
  simp only [Parser.ofTables, lexIds_eq, tokElems_eq, words_eq, semis_eq, regExpElems_eq, tailElems_eq,
    goals_eq, checks_eq]
  rfl

/-- What the alternatives say about their children, from the early error rules. -/
precompute roles from rolesOf Ecma.Gen.Es2026.productions Ecma.Gen.Es2026.earlyErrors

/-- The single code points among the elements of the grammars of texts. -/
precompute textChars := Tab.file Elem.char? (number 0 text.tables.elems)
/-- The other elements of the grammars of texts. -/
precompute textClasses := (number 0 text.tables.elems).filter fun e => (Elem.char? e).isNone
/-- The elements of the grammars of texts that each code point below 128 is. -/
precompute textAscii := Lexer.asciiOf unicode textChars textClasses

/-- The parser of ES2026. -/
def edition : Edition where
  source := source
  roles := roles
  texts := {
    X := text.tables
    C := text.grammar
    chars := textChars
    classes := textClasses
    ascii := textAscii
    U := unicode }

/-- spec 015 FR2, FR3: the theorems about the parser hold for this one: `Parse.sound ok` says that a
tree it returns is the parse of the source by the transcribed grammar, and the only one, and
`Parse.refuses ok` that a program it refuses has none. -/
theorem ok : source.Ok Ecma.Gen.Es2026.productions := by
  refine .of_tables source_eq ⟨lexical.compiled, lexer_eq, ?_⟩ syntactic.compiled (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro e he c hc
  have := List.all_eq_true.mp
    (show ((number 0 lexical.tables.elems).all fun e => ((Elem.char? e).map Tab.fits).getD true) =
      true by decide +kernel) e he
  rw [hc] at this; exact this

/-- spec 015 FR4: so do the theorems about covers: `Parse.nodes_sound ok roles_ok` says that the Parse Nodes
are the parse tree and, wherever a node must cover an |N|, a parse of the same tokens as an |N|;
`Parse.nodes_refused ok roles_ok` that a syntax error means that there are no such Parse Nodes, and
`Parse.ranged ok roles_ok` that each has the range of the source text it matches (FR8). -/
theorem roles_ok : Roles.Ok Ecma.Gen.Es2026.productions roles := .of_check (by decide +kernel)

end EcmaParse.Es2026
