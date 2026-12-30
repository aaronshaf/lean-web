import Ecma.Gen.Es2026.AnnexB.Next.Later.Program
import EcmaParse.Es2026.AnnexB.Next.Later.Lexical
import EcmaParse.Es2026.AnnexB.Next.Later.Patterns
import EcmaParse.Es2026.AnnexB.Next.Later.Syntactic
import EcmaParse.Es2026.AnnexB.Next.Later.Text
import EcmaParse.Es2026.Next.Parser

/-!
# The parser of ES2026 with Annex B and the texts that came after it

These texts have a program and a parser of their own beside those of the edition (`EcmaParse.Es2026.AnnexB`), which are made without them
(spec 010 FR10, spec 003 FR14). Modules are parsed with the grammar of `EcmaParse.Es2026.Next`: Annex B does not apply to them, and Temporal
adds nothing to the syntax of source text.
-/

namespace EcmaParse.Es2026.AnnexB.Next.Later
open Ecma Ecma.Notation

/-- The lexer of source text, but for modules. -/
compile_lexer lexer := lexical, unicode
/-- The parser of source text, but for modules. -/
compile_parser source := lexer, syntactic
/-- The lexer of the texts that are not source text. -/
compile_lexer texts := text, unicode

/-- What the alternatives say about their children, from the early error rules, and the alternatives that have a
|FunctionDeclaration| where a |Statement| belongs. -/
precompute roles from rolesOf Ecma.Gen.Es2026.AnnexB.Next.Later.productions Ecma.Gen.Es2026.AnnexB.Next.Later.earlyErrors
  Ecma.Gen.Es2026.AnnexB.Next.Later.program.asBlocks

/-- The lexer of patterns. -/
compile_lexer patternLexer := pattern, unicode
/-- The parser of patterns, with the parameters that ParsePattern sets: [UnicodeMode, UnicodeSetsMode,
NamedCaptureGroups]. -/
compile_patterns patternParser := patternLexer, patterns, [0, 4, 5, 7]

/-- The parser of ES2026 with Annex B and the texts that came after it. -/
def edition : Edition where
  source := source
  roles := roles
  module := Es2026.Next.source
  moduleRoles := Es2026.Next.roles
  texts := texts
  patterns := patternParser

/-- spec 015 FR1, FR2, FR3, FR8: the theorems about the parser hold for this one too. -/
theorem ok : source.Ok Ecma.Gen.Es2026.AnnexB.Next.Later.productions :=
  .of_tables source_eq (.of_tables lexical.compiled lexer_eq (by decide +kernel) (by decide +kernel)) syntactic.compiled
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- spec 015 FR2, FR4, FR8: so do those about covers, and about the blocks of §B.3.3: `Parse.nodes_sound ok roles_ok`
says that a |FunctionDeclaration| that is a clause of an `if` statement is the only item of a block there, and
`Parse.nodes_refused ok roles_ok` that it is an error in strict mode code. -/
theorem roles_ok : Roles.Ok Ecma.Gen.Es2026.AnnexB.Next.Later.productions roles := .of_check (by decide +kernel)

/-- spec 015 FR9: every parser of the edition follows the grammar of the program that it is for. Of patterns,
`PatternParser.sound` says that the tree it returns is a parse of the pattern by the grammar of §B.1.2, whose
alternatives are considered in order, and `PatternParser.refuses` that a pattern it refuses has none. -/
theorem edition_ok : edition.Ok Ecma.Gen.Es2026.AnnexB.Next.Later.program.productions where
  source := ok
  roles := roles_ok
  module := ⟨_, Es2026.Next.ok, Es2026.Next.roles_ok, by decide +kernel⟩
  texts := .of_tables text.compiled texts_eq (by decide +kernel) (by decide +kernel)
  patterns := ⟨_, by
    rw [show inOrder Ecma.Gen.Es2026.AnnexB.Next.Later.program.productions _ _ = patterns from patterns_eq]
    exact .of_check (P := patternParser) (first := patternParser.first) (reach := patternParser.reach)
      (.of_tables pattern.compiled patternLexer_eq (by decide +kernel) (by decide +kernel)) (by decide +kernel)⟩

end EcmaParse.Es2026.AnnexB.Next.Later
