import Ecma.Gen.Es2026.AnnexB.Productions
import EcmaParse.Es2026.Goals
import EcmaParse.Meta.CompileGrammar

/-! # The same grammars of texts, of ES2026 with Annex B -/

namespace EcmaParse.Es2026.AnnexB

set_option maxRecDepth 1000000 in
compile_grammar text := Ecma.Gen.Es2026.AnnexB.productions, .codePoints, textGoals

end EcmaParse.Es2026.AnnexB
