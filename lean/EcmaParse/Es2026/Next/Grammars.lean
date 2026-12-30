import Ecma.Gen.Es2026.AnnexB.Next.ModuleGrammar
import EcmaParse.Es2026.Goals
import EcmaParse.Meta.CompileGrammar

/-! # The grammars of modules with the draft after ES2026, compiled: the main text's, without Annex B -/

namespace EcmaParse.Es2026.Next
open Ecma

set_option maxRecDepth 1000000 in
compile_grammar lexical := Ecma.Gen.Es2026.Next.productions, .codePoints, lexicalGoals

set_option maxRecDepth 1000000 in
compile_grammar syntactic := Ecma.Gen.Es2026.Next.productions, .tokens, laterSourceGoals

end EcmaParse.Es2026.Next
