import EcmaParse.Es2026.AnnexB.Next.Later.Parser
import EcmaParse.Es2026.Checks
import EcmaParse.Syntax.Edition
import EcmaParse.Syntax.Goals

/-! # What the definitions of the parser assume, of the grammar and of the program with the texts that came after the edition -/

namespace EcmaParse.Es2026.AnnexB.Next.Later
open Ecma Ecma.Notation

/-- spec 015 FR1 (§5.1.5.7): the goal symbol does not matter to a lookahead restriction. -/
theorem goals_agree : goalsAgree syntactic.tables.checks = true := by decide +kernel

/-- spec 015 FR4, FR16 (§12.10.1): no semicolon is inserted as an empty statement or in the header of a `for`
statement: the marks that forbid it are where they are in the edition, and on the declarations with `using` that a header can start with. -/
theorem semicolons_never_inserted :
    forHeaderOnly Ecma.Gen.Es2026.AnnexB.Next.Later.productions = true ∧
    [n%"EmptyStatement", n%"ForStatement", n%"LexicalDeclaration"].all (fun nt =>
      decide (semicolonsOf Ecma.Gen.Es2026.AnnexB.Next.Later.productions nt =
        semicolonsOf Ecma.Gen.Es2026.productions nt)) = true ∧
    -- by the values of the parameters, `In` first
    semicolonsOf Ecma.Gen.Es2026.AnnexB.Next.Later.productions n%"UsingDeclaration" = [.never, .free, .never, .free, .never, .free, .never, .free] ∧
    semicolonsOf Ecma.Gen.Es2026.AnnexB.Next.Later.productions n%"AwaitUsingDeclaration" = [.never, .free, .never, .free] := by
  decide +kernel

/-- What can end or begin with an inserted semicolon, for `semicolons_ok`. -/
hint semicolons := Twice.of source

/-- spec 015 FR3, FR4, FR17 (§12.10.1): no semicolon is inserted twice at one place with the annex either. -/
theorem semicolons_ok : semicolons.For source := .of_check ok (by decide +kernel)

/-- spec 015 FR4, FR17 (§5.1.4): what is covered has fewer tokens, and is compiled, with the annex too. -/
theorem covers_ok : Nodes.CoversOk Ecma.Gen.Es2026.AnnexB.Next.Later.productions source roles := ⟨by decide +kernel, by decide +kernel⟩

/-- spec 015 FR9, FR17: with the annex too, the parser has an answer for every text of less than 2 ^ 62 code units. -/
theorem answered : Parse.Answered (fun goal args => edition.isGoal semicolons Es2026.Next.semicolons goal args = true) edition.parse :=
  Edition.answered edition_ok covers_ok semicolons_ok Es2026.Next.ok Es2026.Next.roles_ok Es2026.Next.covers_ok Es2026.Next.semicolons_ok

/-- spec 015 FR1, FR9, FR11: the goal symbols that the program parses with are among those of `answered`, so no run stops because one of
them is not compiled. -/
theorem goals_known : Goals.All (edition.isGoal semicolons Es2026.Next.semicolons) Ecma.Gen.Es2026.AnnexB.Next.Later.program :=
  .of_halves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end EcmaParse.Es2026.AnnexB.Next.Later
