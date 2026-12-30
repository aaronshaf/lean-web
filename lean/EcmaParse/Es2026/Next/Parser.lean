import Ecma.Gen.Es2026.AnnexB.Next.Program
import EcmaParse.Es2026.Next.Grammars
import EcmaParse.Es2026.Parser
import EcmaParse.Syntax.Edition
import EcmaParse.Syntax.Goals
import EcmaParse.Syntax.OpsEnd

/-!
# The parser of modules, with the draft after ES2026

Annex B does not apply to modules, and a text that came later does: a module can have `using` declarations, and no HTML-like comments. So
their grammar is that of the main text with what the draft changes in it (`Ecma.Gen.Es2026.Next`).
-/

namespace EcmaParse.Es2026.Next
open Ecma Ecma.Notation

/-- The lexer of modules. -/
compile_lexer lexer := lexical, unicode
/-- The parser of modules. -/
compile_parser source := lexer, syntactic

/-- What the alternatives say about their children, from the early error rules: those that ask for a cover are the same with the annex. -/
precompute roles from rolesOf Ecma.Gen.Es2026.Next.productions Ecma.Gen.Es2026.AnnexB.Next.earlyErrors

/-- spec 015 FR1, FR2, FR3, FR8, FR16: the theorems about the parser hold for this one. -/
theorem ok : source.Ok Ecma.Gen.Es2026.Next.productions :=
  .of_tables source_eq (.of_tables lexical.compiled lexer_eq (by decide +kernel) (by decide +kernel)) syntactic.compiled
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- spec 015 FR2, FR4, FR8, FR16: so do those about covers, that of `await using` among them. -/
theorem roles_ok : Roles.Ok Ecma.Gen.Es2026.Next.productions roles := .of_check (by decide +kernel)

/-- spec 015 FR1 (§5.1.5.7): the goal symbol does not matter to a lookahead restriction. -/
theorem goals_agree : goalsAgree syntactic.tables.checks = true := by decide +kernel

/-- spec 015 FR4, FR16 (§12.10.1): no semicolon is inserted as an empty statement or in the header of a `for` statement, whichever declaration
it starts with. -/
theorem semicolons_never_inserted :
    forHeaderOnly Ecma.Gen.Es2026.Next.productions = true ∧
    semicolonsOf Ecma.Gen.Es2026.Next.productions n%"EmptyStatement" = [.never] ∧
    (semicolonsOf Ecma.Gen.Es2026.Next.productions n%"ForStatement").all (decide <| · = .never) = true ∧
    -- by the values of the parameters, `In` first
    semicolonsOf Ecma.Gen.Es2026.Next.productions n%"LexicalDeclaration" = [.never, .free, .never, .free, .never, .free, .never, .free] ∧
    semicolonsOf Ecma.Gen.Es2026.Next.productions n%"UsingDeclaration" = [.never, .free, .never, .free, .never, .free, .never, .free] ∧
    semicolonsOf Ecma.Gen.Es2026.Next.productions n%"AwaitUsingDeclaration" = [.never, .free, .never, .free] := by
  decide +kernel

/-- What can end or begin with an inserted semicolon, for `semicolons_ok`. -/
hint semicolons := Twice.of source

/-- spec 015 FR3, FR4, FR17 (§12.10.1): no semicolon is inserted twice at one place. -/
theorem semicolons_ok : semicolons.For source := .of_check ok (by decide +kernel)

/-- spec 015 FR4, FR17 (§5.1.4): what is covered has fewer tokens, and is compiled. -/
theorem covers_ok : Nodes.CoversOk Ecma.Gen.Es2026.Next.productions source roles := ⟨by decide +kernel, by decide +kernel⟩

end EcmaParse.Es2026.Next
