import Ecma.Gen.Es2026.AnnexB.Next.Later.Productions
import EcmaParse.Es2026.Goals
import EcmaParse.Meta.CompileGrammar

/-! # The syntactic grammar of the edition with Annex B and the texts that came after it, compiled -/

namespace EcmaParse.Es2026.AnnexB.Next.Later

set_option maxRecDepth 1000000 in
compile_grammar syntactic := Ecma.Gen.Es2026.AnnexB.Next.Later.productions, .tokens, laterSourceGoals

end EcmaParse.Es2026.AnnexB.Next.Later
