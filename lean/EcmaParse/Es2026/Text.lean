import Ecma.Gen.Es2026.Productions
import EcmaParse.Meta.CompileGrammar

/-!
# ES2026's grammars of texts, compiled

The goal symbols that algorithms parse a whole text with, outside of source text: numeric strings
(§7.1.4.1), time zone offsets (§21.4.1.33.1) and patterns (§22.2.1).
-/

namespace EcmaParse.Es2026
open Ecma.Notation

set_option maxRecDepth 1000000 in
compile_grammar text := Ecma.Gen.Es2026.productions, .codePoints,
  [(n%"StringNumericLiteral", 0), (n%"StringIntegerLiteral", 0), (n%"UTCOffset", 0),
   -- “_cp_ is matched by |IdentifierStartChar|” (§12.7.1.1)
   (n%"IdentifierStartChar", 0), (n%"IdentifierPartChar", 0),
   -- [UnicodeMode, UnicodeSetsMode, NamedCaptureGroups], as ParsePattern sets them (§22.2.3.4)
   (n%"Pattern", 4), (n%"Pattern", 5), (n%"Pattern", 7)]

end EcmaParse.Es2026
