import Ecma.Gen.Es2026.AnnexB.Next.Later.Program
import EcmaParse.Es2026.Goals
import EcmaParse.Meta.CompileGrammar
import EcmaParse.Syntax.Goals

/-! # The grammars of texts of the edition, and of the texts that came after it: these parse others than the edition does -/

namespace EcmaParse.Es2026.AnnexB.Next.Later
open Ecma

/-- The goal symbols of the edition's texts, and those that only a later text parses with. Patterns have grammars of their own. -/
def allTextGoals : List (Name × Nat) :=
  let known := textGoals ++ lexicalGoals ++ laterSourceGoals
  textGoals ++ (Goals.others known Ecma.Gen.Es2026.AnnexB.Next.Later.program).filter (!Nat.beq ·.1 n%"Pattern")

set_option maxRecDepth 1000000 in
compile_grammar text := Ecma.Gen.Es2026.AnnexB.Next.Later.productions, .codePoints, allTextGoals

end EcmaParse.Es2026.AnnexB.Next.Later
