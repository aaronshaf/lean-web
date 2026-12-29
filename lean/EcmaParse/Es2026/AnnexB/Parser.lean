import Ecma.Gen.Es2026.AnnexB.Program
import EcmaParse.Es2026.AnnexB.Lexical
import EcmaParse.Es2026.AnnexB.Patterns
import EcmaParse.Es2026.AnnexB.Syntactic
import EcmaParse.Es2026.AnnexB.Text
import EcmaParse.Es2026.Parser

/-!
# The parser of ES2026 with Annex B

Scripts, function bodies and the like may have HTML-like comments (§B.1.1), function declarations as the
clauses of an `if` statement (§B.3.3) and initializers in the head of a `for`-`in` statement (§B.3.5). Modules may
not: the first is “not allowed when parsing source text using the goal symbol |Module|”, and the others only
apply to non-strict code. So modules are parsed with the grammar of the main text.
-/

namespace EcmaParse.Es2026.AnnexB
open Ecma Ecma.Notation

/-- The lexer of source text, but for modules. -/
compile_lexer lexer := lexical, unicode
/-- The parser of source text, but for modules. -/
compile_parser source := lexer, syntactic
/-- The lexer of the texts that are not source text. -/
compile_lexer texts := text, unicode

/-- What the alternatives say about their children, from the early error rules, and the alternatives that have a
|FunctionDeclaration| where a |Statement| belongs. -/
precompute roles from rolesOf Ecma.Gen.Es2026.AnnexB.productions Ecma.Gen.Es2026.AnnexB.earlyErrors
  Ecma.Gen.Es2026.AnnexB.asBlocks

/-- The lexer of patterns. -/
compile_lexer patternLexer := pattern, unicode
/-- The parser of patterns, with the parameters that ParsePattern sets: [UnicodeMode, UnicodeSetsMode,
NamedCaptureGroups]. -/
compile_patterns patternParser := patternLexer, patterns, [0, 4, 5, 7]

/-- The parser of ES2026 with Annex B. -/
def edition : Edition where
  source := source
  roles := roles
  module := Es2026.source
  moduleRoles := Es2026.roles
  texts := texts
  patterns := patternParser

/-- spec 015 FR1, FR2, FR3, FR8: the theorems about the parser hold for this one too. -/
theorem ok : source.Ok Ecma.Gen.Es2026.AnnexB.productions :=
  .of_tables source_eq (.of_tables lexical.compiled lexer_eq (by decide +kernel) (by decide +kernel)) syntactic.compiled
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- spec 015 FR2, FR4, FR8: so do those about covers, and about the blocks of §B.3.3: `Parse.nodes_sound ok roles_ok`
says that a |FunctionDeclaration| that is a clause of an `if` statement is the only item of a block there, and
`Parse.nodes_refused ok roles_ok` that it is an error in strict mode code. -/
theorem roles_ok : Roles.Ok Ecma.Gen.Es2026.AnnexB.productions roles := .of_check (by decide +kernel)

/-- spec 015 FR9: every parser of the edition follows the grammar of the program that it is for. Of patterns,
`PatternParser.sound` says that the tree it returns is a parse of the pattern by the grammar of §B.1.2, whose
alternatives are considered in order, and `PatternParser.refuses` that a pattern it refuses has none. -/
theorem edition_ok : edition.Ok Ecma.Gen.Es2026.AnnexB.program.productions where
  source := ok
  roles := roles_ok
  module := ⟨_, Es2026.ok, Es2026.roles_ok, by decide +kernel⟩
  texts := .of_tables text.compiled texts_eq (by decide +kernel) (by decide +kernel)
  patterns := ⟨_, by
    rw [show inOrder Ecma.Gen.Es2026.AnnexB.program.productions _ _ = patterns from patterns_eq]
    exact .of_check (P := patternParser) (first := patternParser.first) (reach := patternParser.reach)
      (.of_tables pattern.compiled patternLexer_eq (by decide +kernel) (by decide +kernel)) (by decide +kernel)⟩

end EcmaParse.Es2026.AnnexB
