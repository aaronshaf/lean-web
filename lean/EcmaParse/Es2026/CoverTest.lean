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

/-- What a "must cover" asks for: the child of the alternative, the nonterminals that this child has to be an instance of one of for the rule to apply (any,
when there is none), and the nonterminal that it must cover. -/
abbrev Asks := Name × List Name × Name

/-- Every "must cover" in a rule; `none` for one of a form that is not known. -/
def covered : EarlyRule → List (Option Asks)
  | .mustCover (.child p _) nt => [some (p, [], nt)]
  | .mustCover _ _ => [none]
  | .when (.isA (.child p _) (.either ts)) (.mustCover (.child p' _) nt) =>
    [if Nat.beq p p' then (nodeTypes ts).map fun only => (p, only, nt) else none]
  | .when _ r => (covered r).map fun _ => none
  | _ => []

/-- Every "must cover" in the early error rules of a program, with the alternative that the rule is for. -/
def asked (P : Notation.Program) : List (Name × Option Asks) :=
  P.earlyErrors.toList.flatMap fun (alt, cases) => (cases.flatMap (·.rules)).flatMap fun r => (covered r).map fun c => (alt, c)

/-- What `roles` has for the alternatives. -/
def answered (R : Roles) : List (Name × Option Asks) :=
  R.toList.filterMap fun (alt, r) => r.cover.map fun c => (alt, some (c.child, c.only, c.nt))

/-- spec 015 FR4, spec 010 FR12 (§5.1.4): each of the eight rules that says that a node "must cover an _N_" is one that the parser asks for: for the same
alternative, the same child of it, under the same condition and for the same |N|, with Annex B and without. That of `a = b` is only for an |ObjectLiteral| or an
|ArrayLiteral| (§13.15.1), which are the "certain circumstances" of §13.15.5. The parser asks for one more, which the text says in words: "When processing
an instance of the production |CallExpression| : |CoverCallExpressionAndAsyncArrowHead| the interpretation of" that nonterminal "is refined" (§13.3). -/
theorem every_cover_is_asked_for : [(Ecma.Gen.Es2026.program, roles), (Ecma.Gen.Es2026.AnnexB.program, AnnexB.roles)].all (fun (P, R) =>
    (asked P).length == 8 && (asked P).all (answered R).contains && (answered R).length == 9 &&
      (answered R).filter (fun a => !(asked P).contains a) ==
        [(n%"CallExpression.1", some (n%"CoverCallExpressionAndAsyncArrowHead", [], n%"CallMemberExpression"))]) = true := by decide +kernel

/-- spec 015 FR4, spec 005 FR13: a rule with another child or under another condition is not the same, and one of a form that is not known is seen. -/
theorem other_covers_are_others :
    let isOf (x : Name) : Cond := .isA (.child x 0) (.either [.node n%"B"])
    let covers : EarlyRule := .mustCover (.child n%"A" 0) n%"C"
    [(covers, [some (n%"A", [], n%"C")]), (.when (isOf n%"A") covers, [some (n%"A", [n%"B"], n%"C")]), (.when (isOf n%"B") covers, [none]),
      (.when (.is .thisNode .thisNode) covers, [none]), (.mustCover .thisNode n%"C", [none])].all (fun (r, asks) => covered r == asks) = true := by
  decide +kernel

end EcmaParse.Es2026.CoverTest
