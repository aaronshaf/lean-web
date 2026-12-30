import Ecma.Gen.Es2026.AnnexB.Program
import EcmaParse.Es2026.AnnexB.Parser
import EcmaParse.Es2026.Parser

/-!
# Every "must cover" is one that the parser asks for

An early error rule says that a Parse Node "must cover an _N_" (§5.1.4). The parser looks up in `roles` what a node has to cover, and
`Parse.nodes_sound` and `Parse.nodes_refused` are about what is there. Here the kernel goes through the early error rules of ES2026 and finds each
one in `roles`.
-/

namespace EcmaParse.Es2026.CoverTest

open Ecma Ecma.Notation Roles

/-- The nonterminals that a rule asks a Parse Node to cover. -/
def covered : EarlyRule → List Name
  | .mustCover _ nt => [nt]
  | .when _ r => covered r
  | _ => []

/-- Every "must cover" in the early error rules of a program: the alternative that the rule is for, and the nonterminal. -/
def asked (P : Notation.Program) : List (Name × Name) :=
  P.earlyErrors.toList.flatMap fun (alt, cases) => (cases.flatMap (·.rules)).flatMap fun r => (covered r).map fun nt => (alt, nt)

/-- What `roles` has: the alternative, the child that covers, and the nonterminal that it covers. -/
def answered (R : Roles) : List (Name × Name × Name) :=
  R.toList.filterMap fun (alt, r) => r.cover.map fun c => (alt, c.child, c.nt)

/-- spec 015 FR4, spec 010 FR12 (§5.1.4): each of the eight rules that says that a node "must cover an _N_" is one that the parser asks for, for the same
alternative and the same |N|, with Annex B and without. The parser asks for one more, which the text says in words: "When processing an instance of
the production |CallExpression| : |CoverCallExpressionAndAsyncArrowHead| the interpretation of" that nonterminal "is refined" (§13.3). -/
theorem every_cover_is_asked_for : [(Ecma.Gen.Es2026.program, roles), (Ecma.Gen.Es2026.AnnexB.program, AnnexB.roles)].all (fun (P, R) =>
    (asked P).length == 8 && (asked P).all (fun (alt, nt) => (answered R).any fun (alt', _, nt') => Nat.beq alt alt' && Nat.beq nt nt') &&
      (answered R).length == 9 && ((answered R).filter fun (alt, _, nt) => !(asked P).contains (alt, nt)) ==
        [(n%"CallExpression.1", n%"CoverCallExpressionAndAsyncArrowHead", n%"CallMemberExpression")]) = true := by decide +kernel

end EcmaParse.Es2026.CoverTest
