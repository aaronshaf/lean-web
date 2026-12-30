import Ecma.Gen.Es2026.AnnexB.Next.Later.Productions
import EcmaParse.Es2026.Goals
import EcmaParse.Meta.CompileGrammar

/-! # The lexical grammar of the edition with Annex B and the texts that came after it, compiled -/

namespace EcmaParse.Es2026.AnnexB.Next.Later
open Ecma

set_option maxRecDepth 1000000 in
compile_grammar lexical := Ecma.Gen.Es2026.AnnexB.Next.Later.productions, .codePoints,
  (n%"HTMLCloseComment", 0) :: lexicalGoals

end EcmaParse.Es2026.AnnexB.Next.Later
