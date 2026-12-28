import Ecma.Gen.Es2026.Productions
import EcmaParse.Grammar.Ordered
import EcmaParse.Meta.CompileGrammar

/-!
# The grammar of ES2026's patterns, compiled (§22.2.1)

It is ambiguous where a `\u` escape for a leading surrogate comes before one for a trailing surrogate: “Each
`\u` |HexTrailSurrogate| for which the choice of associated `u` |HexLeadSurrogate| is ambiguous shall be associated
with the nearest possible `u` |HexLeadSurrogate| that would otherwise have no corresponding `\u`
|HexTrailSurrogate|.” The first alternative of |RegExpUnicodeEscapeSequence| is the one with both. So the sentence
says that its alternatives are considered in order.
-/

namespace EcmaParse.Es2026
open Ecma

/-- The productions of patterns. -/
precompute patterns := inOrder Ecma.Gen.Es2026.productions [n%"RegExpUnicodeEscapeSequence"] n%"Pattern"

set_option maxRecDepth 1000000 in
-- [UnicodeMode, UnicodeSetsMode, NamedCaptureGroups], as ParsePattern sets them (§22.2.3.4)
compile_grammar pattern := patterns, .codePoints, [(n%"Pattern", 4), (n%"Pattern", 5), (n%"Pattern", 7)]

end EcmaParse.Es2026
