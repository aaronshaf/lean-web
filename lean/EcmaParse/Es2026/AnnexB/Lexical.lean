import Ecma.Gen.Es2026.AnnexB.Productions
import EcmaParse.Es2026.Goals
import EcmaParse.Meta.CompileGrammar

/-! # The lexical grammar of ES2026 with Annex B, compiled: HTML-like comments (§B.1.1) -/

namespace EcmaParse.Es2026.AnnexB
open Ecma

set_option maxRecDepth 1000000 in
compile_grammar lexical := Ecma.Gen.Es2026.AnnexB.productions, .codePoints,
  (n%"HTMLCloseComment", 0) :: lexicalGoals

end EcmaParse.Es2026.AnnexB
