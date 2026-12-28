import Ecma.Gen.Es2026.AnnexB.Productions
import EcmaParse.Es2026.Goals
import EcmaParse.Meta.CompileGrammar

/-! # The syntactic grammar of ES2026 with Annex B, compiled: §B.3.3 and §B.3.5 -/

namespace EcmaParse.Es2026.AnnexB

set_option maxRecDepth 1000000 in
compile_grammar syntactic := Ecma.Gen.Es2026.AnnexB.productions, .tokens, sourceGoals

end EcmaParse.Es2026.AnnexB
