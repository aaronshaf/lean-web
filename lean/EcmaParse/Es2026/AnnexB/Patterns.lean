import Ecma.Gen.Es2026.AnnexB.Productions
import EcmaParse.Grammar.Ordered
import EcmaParse.Meta.CompileGrammar

/-!
# The grammar of ES2026's patterns with Annex B, compiled

For a pattern without the parameter [UnicodeMode], “the syntax of §22.2.1 is modified and extended … When parsing
using the following grammar, each alternative is considered only if previous production alternatives do not match”
(§B.1.2). With the parameter the annex changes nothing about what a pattern is, but its productions number the
alternatives in their own order, and its rules go by those numbers.
-/

namespace EcmaParse.Es2026.AnnexB
open Ecma

/-- The nonterminals of “the following grammar”, and the one whose alternatives are in order without the annex
too (`Es2026/Patterns.lean`). -/
def orderedNames : List Name :=
  [n%"Term", n%"Assertion", n%"QuantifiableAssertion", n%"ExtendedAtom", n%"InvalidBracedQuantifier",
   n%"ExtendedPatternCharacter", n%"AtomEscape", n%"CharacterEscape", n%"IdentityEscape",
   n%"SourceCharacterIdentityEscape", n%"ClassAtomNoDash", n%"ClassEscape", n%"ClassControlLetter",
   n%"RegExpUnicodeEscapeSequence"]

/-- The productions of patterns. -/
precompute patterns := inOrder Ecma.Gen.Es2026.AnnexB.productions orderedNames n%"Pattern"

set_option maxRecDepth 1000000 in
-- [UnicodeMode, UnicodeSetsMode, NamedCaptureGroups], as ParsePattern sets them (§B.1.2.9)
compile_grammar pattern := patterns, .codePoints,
  [(n%"Pattern", 0), (n%"Pattern", 4), (n%"Pattern", 5), (n%"Pattern", 7)]

end EcmaParse.Es2026.AnnexB
