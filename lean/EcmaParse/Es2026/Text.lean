import Ecma.Gen.Es2026.Productions
import EcmaParse.Es2026.Goals
import EcmaParse.Meta.CompileGrammar

/-! # ES2026's grammars of texts that are not source text, but for patterns, compiled -/

namespace EcmaParse.Es2026

set_option maxRecDepth 1000000 in
compile_grammar text := Ecma.Gen.Es2026.productions, .codePoints, textGoals

end EcmaParse.Es2026
