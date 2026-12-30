import Ecma.Gen.Es2026.AnnexB.Next.Later.Productions
import EcmaParse.Es2026.AnnexB.Patterns

/-! # The grammar of patterns of the edition with Annex B and the texts that came after it, compiled -/

namespace EcmaParse.Es2026.AnnexB.Next.Later
open Ecma

/-- The productions of patterns. -/
precompute patterns := inOrder Ecma.Gen.Es2026.AnnexB.Next.Later.productions orderedNames n%"Pattern"

set_option maxRecDepth 1000000 in
-- [UnicodeMode, UnicodeSetsMode, NamedCaptureGroups], as ParsePattern sets them (§B.1.2.9)
compile_grammar pattern := patterns, .codePoints,
  [(n%"Pattern", 0), (n%"Pattern", 4), (n%"Pattern", 5), (n%"Pattern", 7)]

end EcmaParse.Es2026.AnnexB.Next.Later
