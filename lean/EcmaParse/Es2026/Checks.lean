import EcmaParse.Es2026.Parser
import EcmaParse.Syntax.Edition
import EcmaParse.Syntax.Goals
import EcmaParse.Syntax.OpsEnd

/-!
# What the parser's definitions assume, of ES2026's grammar and of its program
-/

namespace EcmaParse.Es2026
open Ecma Ecma.Notation

/-- spec 015 FR1 (§5.1.5.7): the goal symbol does not matter to a lookahead restriction. -/
theorem goals_agree : goalsAgree syntactic.tables.checks = true := by decide +kernel

/-- spec 015 FR4 (§12.10.1): no semicolon is inserted as an empty statement or in the header of a `for`
statement. The marks that forbid it are on all of those semicolons: |EmptyStatement| has one, and the
header of a |ForStatement| has two, one of which may be that of a |LexicalDeclaration| without `In`,
an instance that is found only there. -/
theorem semicolons_never_inserted :
    semicolonsOf Ecma.Gen.Es2026.productions n%"EmptyStatement" = [.never] ∧
    forHeaderOnly Ecma.Gen.Es2026.productions = true ∧
    (semicolonsOf Ecma.Gen.Es2026.productions n%"ForStatement").all (decide <| · = .never) = true ∧
    -- by the values of [In, Yield, Await], `In` first
    semicolonsOf Ecma.Gen.Es2026.productions n%"LexicalDeclaration" =
      [.never, .free, .never, .free, .never, .free, .never, .free] := by
  decide +kernel

/-- What can end or begin with an inserted semicolon, for `semicolons_ok`. -/
hint semicolons := Twice.of source

/-- spec 015 FR3, FR4, FR17 (§12.10.1): where a semicolon may follow a semicolon that was inserted, a `}` may follow it too. So no second
one is inserted there, and the parser goes on. -/
theorem semicolons_ok : semicolons.For source := .of_check ok (by decide +kernel)

/-- spec 015 FR4, FR17 (§5.1.4): what is inside of a node that covers another has fewer tokens than it, so patterns and parameters end
wherever they are nested; and each |N| that a node covers is compiled, with every value of its parameters. -/
theorem covers_ok : Nodes.CoversOk Ecma.Gen.Es2026.productions source roles := ⟨by decide +kernel, by decide +kernel⟩

/-- spec 015 FR9, FR17: ES2026's parser has an answer for every text of less than 2 ^ 62 code units. -/
theorem answered : Parse.Answered (fun goal args => edition.isGoal semicolons semicolons goal args = true) edition.parse :=
  Edition.answered edition_ok covers_ok semicolons_ok ok roles_ok covers_ok semicolons_ok

/-- spec 015 FR1, FR9, FR11: the goal symbols that the program parses with are among those of `answered`, so no run stops because one of
them is not compiled. -/
theorem goals_known : Goals.All (edition.isGoal semicolons semicolons) Ecma.Gen.Es2026.program :=
  .of_halves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end EcmaParse.Es2026
