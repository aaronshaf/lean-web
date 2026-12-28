import EcmaParse.Es2026.AnnexB.Syntactic
import EcmaParse.Syntax.Edition

/-! # ES2026's grammar with Annex B has what the parser's definitions assume -/

namespace EcmaParse.Es2026.AnnexB
open Ecma.Notation

/-- spec 015 FR1 (§5.1.5.7): the goal symbol does not matter to a lookahead restriction. -/
theorem goals_agree : goalsAgree syntactic.tables.checks = true := by decide +kernel

/-- spec 015 FR4 (§12.10.1): no semicolon is inserted as an empty statement or in the header of a `for`
statement: the marks that forbid it are where they are without the annex. -/
theorem semicolons_never_inserted :
    forHeaderOnly Ecma.Gen.Es2026.AnnexB.productions = true ∧
    [n%"EmptyStatement", n%"ForStatement", n%"LexicalDeclaration"].all (fun nt =>
      decide (semicolonsOf Ecma.Gen.Es2026.AnnexB.productions nt =
        semicolonsOf Ecma.Gen.Es2026.productions nt)) = true := by
  decide +kernel

end EcmaParse.Es2026.AnnexB
