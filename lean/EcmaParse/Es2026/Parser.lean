import Ecma.Gen.Es2026.Program
import EcmaEngine.Unicode.Identifiers
import EcmaParse.Es2026.Lexical
import EcmaParse.Es2026.Patterns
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

/-- The lexer of source text. -/
compile_lexer lexer := lexical, unicode
/-- The parser of source text. -/
compile_parser source := lexer, syntactic
/-- The lexer of the texts that are not source text. -/
compile_lexer texts := text, unicode

/-- What the alternatives say about their children, from the early error rules. -/
precompute roles from rolesOf Ecma.Gen.Es2026.productions Ecma.Gen.Es2026.earlyErrors

/-- The lexer of patterns. -/
compile_lexer patternLexer := pattern, unicode
/-- The parser of patterns, with the parameters that ParsePattern sets: [UnicodeMode, UnicodeSetsMode,
NamedCaptureGroups]. -/
compile_patterns patternParser := patternLexer, patterns, [4, 5, 7]

/-- The parser of ES2026. -/
def edition : Edition where
  source := source
  roles := roles
  texts := texts
  patterns := patternParser

/-- spec 015 FR1, FR2, FR3, FR8: the theorems about the parser hold for this one: `Parse.sound ok` says that a
tree it returns is the parse of the source by the transcribed grammar, and the only one, and
`Parse.refuses ok` that a program it refuses has none. -/
theorem ok : source.Ok Ecma.Gen.Es2026.productions :=
  .of_tables source_eq (.of_tables lexical.compiled lexer_eq (by decide +kernel) (by decide +kernel)) syntactic.compiled
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- spec 015 FR2, FR4, FR8: so do the theorems about covers: `Parse.nodes_sound ok roles_ok` says that the Parse Nodes
are the parse tree and, wherever a node must cover an |N|, a parse of the same tokens as an |N|;
`Parse.nodes_refused ok roles_ok` that a syntax error means that there are no such Parse Nodes, and
`Parse.ranged ok roles_ok` that each has the range of the source text it matches (FR8). -/
theorem roles_ok : Roles.Ok Ecma.Gen.Es2026.productions roles := .of_check (by decide +kernel)

/-- spec 015 FR9: every parser of the edition follows the grammar of the program that it is for. Of patterns,
`PatternParser.sound` says that the tree it returns is a parse of the pattern, and `PatternParser.refuses` that a
pattern it refuses has none. -/
theorem edition_ok : edition.Ok Ecma.Gen.Es2026.program.productions where
  source := ok
  roles := roles_ok
  module := ⟨_, ok, roles_ok, by decide +kernel⟩
  texts := .of_tables text.compiled texts_eq (by decide +kernel) (by decide +kernel)
  patterns := ⟨_, by
    rw [show inOrder Ecma.Gen.Es2026.program.productions _ _ = patterns from patterns_eq]
    exact .of_check (P := patternParser) (first := patternParser.first) (reach := patternParser.reach)
      (.of_tables pattern.compiled patternLexer_eq (by decide +kernel) (by decide +kernel)) (by decide +kernel)⟩

end EcmaParse.Es2026
