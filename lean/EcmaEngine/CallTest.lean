import Ecma.Gen.Es2026.AnnexB.Program
import EcmaEngine.Everywhere

/-!
# Every call finds its operation

A call of an operation that is not there, or with other arguments than it takes, would stop a run in the middle of it. The kernel looks through all
algorithms of the program: each has its steps, but for those that the text leaves to a host or an implementation, and each call in them finds its
operation and gives it as many arguments as it takes. What `missing.txt` lists of the text is not in the program at all, and nothing here speaks
of it.
-/

namespace EcmaEngine.CallTest

open Ecma Ecma.Notation Everywhere

/-! ## Every algorithm has steps -/

/-- What the text leaves to somebody else: the abstract operations that a host defines (Annex D), and three for the `debugger` statement (§14.16). -/
def left : List Name :=
  [n%"HostCallJobCallback", n%"HostCreateGlobalObject", n%"HostCreateGlobalThis", n%"HostDefineGlobalProperties",
    n%"HostEnqueueFinalizationRegistryCleanupJob", n%"HostEnqueueGenericJob", n%"HostEnqueuePromiseJob", n%"HostEnqueueTimeoutJob",
    n%"HostEnsureCanAddPrivateElement", n%"HostEnsureCanCompileStrings", n%"HostFinalizeImportMeta", n%"HostGetImportMetaProperties",
    n%"HostGetSupportedImportAttributes", n%"HostGrowSharedArrayBuffer", n%"HostHasSourceTextAvailable", n%"HostLoadImportedModule",
    n%"HostMakeJobCallback", n%"HostPromiseRejectionTracker", n%"HostReportCleanupError", n%"HostRequiresGlobalObject",
    n%"HostRequiresGlobalThis", n%"HostResizeArrayBuffer", n%"DebuggerCompletion", n%"DebuggerIsEnabled", n%"RunDebugger"]

/-- Whether an algorithm has steps, or is one of these. -/
def isThere (a : Alg) : Bool :=
  match a.body with
  | .steps _ => true
  | .hostDefined | .hostDefault _ => left.contains a.id
  | .untranscribed => false

/-! ## Every call finds what it calls -/

/-- An operation with the least and the most arguments that it takes; `none` for one that takes any number of them. -/
def takes (a : Alg) : Nat × Option Nat :=
  let isRest := a.params.any fun p => match p.mode with | .rest => true | _ => false
  let needed := a.params.countP fun p => match p.mode with | .required => true | _ => false
  (needed, if isRest then none else some a.params.length)

mutual
/-- Whether the calls in an expression give what `P` takes. -/
def expr (P : NameMap Alg) : Expr → Bool
  | .call f es => (match P.find? f with
      | some a => match takes a with
        | (least, some most) => Nat.ble least es.length && Nat.ble es.length most
        | (least, none) => Nat.ble least es.length
      | none => false) && exprs P es
  | .closure _ _ _ body => steps P body
  | .list es | .record _ _ es | .prim _ es => exprs P es
  | .field e _ | .returnIfAbrupt e | .mustBeNormal e => expr P e
  | .index e i => expr P e && expr P i
  | .method e _ es | .internalMethod e _ es | .apply e es | .sdo _ e es => expr P e && exprs P es
  | .find _ xs c => expr P xs && cond P c
  | .var _ | .lit _ | .thisValue | .newTarget | .thisNode | .child _ _ => true
def exprs (P : NameMap Alg) : List Expr → Bool
  | [] => true
  | e :: es => expr P e && exprs P es
def cond (P : NameMap Alg) : Cond → Bool
  | .is a b | .compare _ a b | .contains a b => expr P a && expr P b
  | .isOneOf a bs => expr P a && exprs P bs
  | .isA e _ | .isPresent e | .hasField e _ | .hasSlot e _ | .hasInternalMethod e _ | .isInstanceOf e _ => expr P e
  | .not c => cond P c
  | .and cs | .or cs => conds P cs
  | .implies c d => cond P c && cond P d
  | .exists_ _ xs c | .forall_ _ xs c | .existsOne _ xs c => expr P xs && cond P c
  | .pred _ args => exprs P args
def conds (P : NameMap Alg) : List Cond → Bool
  | [] => true
  | c :: cs => cond P c && conds P cs
def step (P : NameMap Alg) : Step → Bool
  | .set _ to e => expr P to && expr P e
  | .act _ _ args => exprs P args
  | .let_ _ _ e | .lets _ _ e | .return_ _ e | .perform _ e => expr P e
  | .if_ _ c yes no => cond P c && steps P yes && steps P no
  | .while_ _ c body | .until_ _ c body => cond P c && steps P body
  | .repeat_ _ body => steps P body
  | .forEach _ _ xs body => expr P xs && steps P body
  | .assert _ c => cond P c
  | .throw_ _ _ | .break_ _ | .continue_ _ | .claim _ | .note _ => true
def steps (P : NameMap Alg) : List Step → Bool
  | [] => true
  | s :: ss => step P s && steps P ss
end

/-- Whether an algorithm has its steps, and what they call. -/
def isWhole (P : NameMap Alg) (a : Alg) : Bool :=
  isThere a && match a.body with
    | .steps ss | .hostDefault ss => steps P ss
    | .hostDefined | .untranscribed => true

/-- ES2026 is. -/
theorem es2026 : ∀ a ∈ algs Ecma.Gen.Es2026.program, isWhole Ecma.Gen.Es2026.program.algs a = true := by
  refine forall_algs (of_parts _ 3 _ (by decide +kernel) ?_) (by decide +kernel)
  refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> · change all _ _ = true; decide +kernel

/-- And so is ES2026 with Annex B. -/
theorem annexB : ∀ a ∈ algs Ecma.Gen.Es2026.AnnexB.program, isWhole Ecma.Gen.Es2026.AnnexB.program.algs a = true := by
  refine forall_algs (of_parts _ 3 _ (by decide +kernel) ?_) (by decide +kernel)
  refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> · change all _ _ = true; decide +kernel

/-- spec 010 FR1, FR13 (§5.2.2): every algorithm of the program has its steps, but for those that the text leaves to a host or an implementation, and
every call in them names an operation that is there and gives it as many arguments as it takes, with Annex B or without. -/
theorem calls_find_their_operations : (∀ a ∈ algs Ecma.Gen.Es2026.program, isWhole Ecma.Gen.Es2026.program.algs a = true) ∧
    ∀ a ∈ algs Ecma.Gen.Es2026.AnnexB.program, isWhole Ecma.Gen.Es2026.AnnexB.program.algs a = true :=
  ⟨es2026, annexB⟩

/-- An operation with these steps, or none, that takes _x_ and maybe _y_. -/
def alg (id : Name) (body : Body) : Alg := { id, clause := n%"test", params := [{ name := n%"x" }, { name := n%"y", mode := .optional }], body }

/-- spec 010 FR1, spec 005 FR13: a call of something that is not there is refused, one with too few or too many arguments, and an operation without steps that
the text does not leave to anybody. -/
theorem wrong_calls_are_refused :
    let P : NameMap Alg := .ofSorted [(n%"F", alg n%"F" (.steps []))]
    let calls (f : Name) (args : List Expr) := isWhole P (alg n%"G" (.steps [.if_ 1 (.is (.call f args) .thisValue) [] []]))
    let x : Expr := .thisValue
    [calls n%"F" [x], calls n%"F" [x, x], isWhole P (alg n%"HostResizeArrayBuffer" .hostDefined)].all (· == true) = true ∧
      [calls n%"E" [x], calls n%"F" [], calls n%"F" [x, x, x], isWhole P (alg n%"G" .hostDefined), isWhole P (alg n%"G" .untranscribed)].all
        (· == false) = true := by decide +kernel

end EcmaEngine.CallTest
