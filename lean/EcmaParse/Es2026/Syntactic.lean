import Ecma.Gen.Es2026.Productions
import EcmaParse.Es2026.Goals
import EcmaParse.Meta.CompileGrammar

/-! # ES2026's syntactic grammar, compiled -/

namespace EcmaParse.Es2026

set_option maxRecDepth 1000000 in
compile_grammar syntactic := Ecma.Gen.Es2026.productions, .tokens, sourceGoals

end EcmaParse.Es2026
