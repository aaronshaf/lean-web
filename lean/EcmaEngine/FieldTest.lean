import Ecma.Gen.Es2026.AnnexB.Program

/-!
# Fields that no step changes

Of some fields the text says that they stay as they are: [[HasTLA]] "must not change after the module is parsed" (§16.2.1.6), the steps of a
Synthetic Module Record "must not modify [[ExportNames]]" (§16.2.1.8), and ResolveExport "must return the same result" each time (§16.2.1.5),
which it finds in the entries for the exports of modules. The kernel looks through every step of ES2026, those of its closures as well.
-/

namespace EcmaEngine.FieldTest

open Ecma Ecma.Notation

/-- The fields and slots that an expression names, from the last one on: `x.[[A]].[[B]]`, `x.[[A]][i]`. -/
def path : Expr → List Name
  | .field e f => f :: path e
  | .index e _ => path e
  | .returnIfAbrupt e | .mustBeNormal e => path e
  | _ => []

/-- The List, Data Block or Record among the arguments of an action that it changes: to append `a` to `b` changes `b`, and to remove the first
element of `a` changes `a`. For an action that is not among these it can be any of them. -/
def target (a : Action) (args : List Expr) : List Expr :=
  match a, args with
  | .append, [_, b] | .appendAll, [_, b] | .prepend, [_, b] | .remove, [_, b] | .replace, [_, b, _] | .insertAt, [_, b, _] => [b]
  | .removeFirst, [a] | .removeLast, [a] | .sortByKey, [a] | .zeroBytes, [a] => [a]
  | _, args => args

mutual
/-- What the closures in an expression change. -/
def expr : Expr → List Name
  | .closure _ _ _ body => steps body
  | .list es | .record _ _ es | .call _ es | .prim _ es => exprs es
  | .field e _ | .returnIfAbrupt e | .mustBeNormal e => expr e
  | .index e i => expr e ++ expr i
  | .method e _ es | .internalMethod e _ es | .apply e es | .sdo _ e es => expr e ++ exprs es
  | .find _ xs c => expr xs ++ cond c
  | .var _ | .lit _ | .thisValue | .newTarget | .thisNode | .child _ _ => []
def exprs : List Expr → List Name
  | [] => []
  | e :: es => expr e ++ exprs es
def cond : Cond → List Name
  | .is a b | .compare _ a b | .contains a b => expr a ++ expr b
  | .isOneOf a bs => expr a ++ exprs bs
  | .isA e _ | .isPresent e | .hasField e _ | .hasSlot e _ | .hasInternalMethod e _ | .isInstanceOf e _ => expr e
  | .not c => cond c
  | .and cs | .or cs => conds cs
  | .implies c d => cond c ++ cond d
  | .exists_ _ xs c | .forall_ _ xs c | .existsOne _ xs c => expr xs ++ cond c
  | .pred _ args => exprs args
def conds : List Cond → List Name
  | [] => []
  | c :: cs => cond c ++ conds cs
/-- The fields that a step sets, or whose List it changes, as "Append _key_ to _O_.[[RemainingKeys]]" does (§14.7.5.10.2.1). -/
def step : Step → List Name
  | .set _ to e => path to ++ expr to ++ expr e
  | .act _ a args => (target a args).flatMap path ++ exprs args
  | .let_ _ _ e | .lets _ _ e | .return_ _ e | .perform _ e => expr e
  | .if_ _ c yes no => cond c ++ steps yes ++ steps no
  | .while_ _ c body | .until_ _ c body => cond c ++ steps body
  | .repeat_ _ body => steps body
  | .forEach _ _ xs body => expr xs ++ steps body
  | .assert _ c => cond c
  | .throw_ _ _ | .break_ _ | .continue_ _ | .claim _ | .note _ => []
def steps : List Step → List Name
  | [] => []
  | s :: ss => step s ++ steps ss
end

/-- The fields that an algorithm changes. -/
def ofAlg (a : Alg) : List Name :=
  match a.body with
  | .steps ss | .hostDefault ss => steps ss
  | .hostDefined | .untranscribed => []

/-- The fields that the algorithms and the rules of a program change. -/
def changed (p : Notation.Program) : List Name :=
  p.algs.toList.flatMap (fun (_, a) => ofAlg a) ++
    p.sdos.toList.flatMap fun (_, op) =>
      op.rules.toList.flatMap (fun (_, cases) => cases.flatMap fun c => ofAlg c.alg) ++ (op.otherwise.map ofAlg).getD []

/-- Fields that have the value for good that their Record was made with: those of an agent that the implementation chooses (§9.6), whether a
module has an `await` at its top level, and what modules import and export. -/
def constant : List Name :=
  [n%"LittleEndian", n%"CanBlock", n%"Signifier", n%"IsLockFree1", n%"IsLockFree2", n%"IsLockFree8", n%"HasTLA", n%"ExportNames",
    n%"EvaluationSteps", n%"RequestedModules", n%"ImportEntries", n%"LocalExportEntries", n%"IndirectExportEntries", n%"StarExportEntries",
    n%"ExportName", n%"ModuleRequest", n%"ImportName", n%"LocalName", n%"Specifier", n%"Attributes", n%"BindingName"]

/-- spec 010 FR12 (§9.6, §16.2.1.5, §16.2.1.6, §16.2.1.8): no step sets one of them or changes the List in it, with Annex B or without. The
fields that steps do change are found: [[Status]] by "Set", and the Lists in [[AsyncParentModules]] and [[Visited]] by "Append". -/
theorem fields_that_no_step_sets :
    let programs := [changed Ecma.Gen.Es2026.program, changed Ecma.Gen.Es2026.AnnexB.program]
    programs.all (fun fs => !fs.any constant.contains) = true ∧
      programs.all (fun fs => [n%"Status", n%"AsyncParentModules", n%"Visited"].all fs.contains) = true := by decide +kernel

end EcmaEngine.FieldTest
