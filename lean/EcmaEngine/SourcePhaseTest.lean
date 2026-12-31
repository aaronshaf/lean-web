import Ecma.Gen.Es2026.AnnexB.Next.Program
import EcmaEngine.FieldOfTest
import EcmaEngine.RealmEntriesTest
import EcmaEngine.UsesOfTest

/-!
# What Source Phase Imports says of modules, their sources and %AbstractModuleSource%

The proposal of TC39 that a module can be imported for its source, before it is linked: `import source s from "m"` and `import.source("m")` (spec 010 FR10). ECMA-262 itself has no kind of
module with a source, so the kernel looks at the steps of the program that has all proposals: what each of them does with the phase ~source~ and with the field [[ModuleSource]].
-/

namespace EcmaEngine.SourcePhaseTest

open Ecma Ecma.Notation Everywhere RealmTest

/-- The program with the draft's features and the proposals. -/
def program : Notation.Program := Ecma.Gen.Es2026.AnnexB.Next.program

/-! ## The source of a module -/

/-- What a Record gets in a field: an enum, or `none` for something else. -/
def valueOf (f : Name) : List Name → List Expr → List (Option Name)
  | x :: fields, e :: values => (if Nat.beq x f then [match e with | .lit (.enum v) => some v | _ => none] else []) ++ valueOf f fields values
  | _, _ => []

/-- What a step puts into the field [[ModuleSource]] of a Record: of one that it makes, or of one that is there. -/
def sources (a : Alg) : List (Option Name) := found {
  expr := fun | .record _ fields values => valueOf n%"ModuleSource" fields values | _ => []
  step := fun | .set _ (.field _ n%"ModuleSource") _ => [none] | _ => [] } a

/-- spec 010 FR10 (`sec-abstract-module-records` of Source Phase Imports): [[ModuleSource]] is "the Module Source Object corresponding to this source Module Record's source phase …, or ~empty~ if it
is not available for this module kind". It is not for the two kinds of ECMA-262: a module that is parsed gets ~empty~, and one with a default export, which JSON becomes, too. No step changes it. -/
theorem modules_have_no_source :
    ((algs program).flatMap fun a => (sources a).map fun x => (a.id, x)) =
      [(n%"ParseModule", some n%"empty"), (n%"CreateDefaultExportSyntheticModule", some n%"empty")] :=
  flatMap_eq (·.1) (by by_parts) (by decide +kernel)

theorem askers : ∀ a ∈ algs program,
    ((UsesTest.usesOf a).contains (UsesTest.use .callsMethod n%"GetModuleSourceKind") == [n%"%get AbstractModuleSource.prototype [ Symbol.toStringTag ]%"].contains a.id &&
      (UsesTest.usesOf a).contains (UsesTest.use .calls n%"HostGetModuleSourceModuleRecord") == [n%"%get AbstractModuleSource.prototype [ Symbol.toStringTag ]%"].contains a.id) = true := by by_parts

/-- spec 010 FR10 (`sec-abstract-module-records`, `sec-get-%abstractmodulesource%.prototype-%symbol.tostringtag%`): what GetModuleSourceKind returns is "to be used as the return value of the
%Symbol.toStringTag% getter on %AbstractModuleSource%": that function alone calls the method, and it alone asks the host whose source an object is. So "for Module Records that do not have a source
representation …, GetModuleSourceKind() is never called": a host has none of them for any object. -/
theorem kind_of_a_source :
    ((algs program).filter fun a => (UsesTest.usesOf a).contains (UsesTest.use .callsMethod n%"GetModuleSourceKind")).map (·.id) =
      [n%"%get AbstractModuleSource.prototype [ Symbol.toStringTag ]%"] ∧
    ((algs program).filter fun a => (UsesTest.usesOf a).contains (UsesTest.use .calls n%"HostGetModuleSourceModuleRecord")).map (·.id) =
      [n%"%get AbstractModuleSource.prototype [ Symbol.toStringTag ]%"] :=
  ⟨ids_eq (fun a ha => (Bool.and_eq_true _ _ ▸ askers a ha).1) (by decide +kernel), ids_eq (fun a ha => (Bool.and_eq_true _ _ ▸ askers a ha).2) (by decide +kernel)⟩

/-- What an operation of the host answers where the host has no steps of its own: a value that its default steps begin with, or `none`. -/
def answerByDefault (P : Notation.Program) (x : Name) : Option Name := match (P.algs.find? x).map (·.body) with
  | some (Body.hostDefault [.return_ _ (.lit (.enum v))]) => some v
  | _ => none

/-- spec 010 FR10, spec 014 FR1 (`sec-module-semantics`, `sec-hostgetmodulesourcemodulerecord`): "The default implementation of HostGetModuleSourceModuleRecord is to return ~not-a-source~", so a host
without modules that have a source needs no steps for it. -/
theorem no_object_is_a_source_by_default : answerByDefault program n%"HostGetModuleSourceModuleRecord" = some n%"not-a-source" := by decide +kernel

/-! ## The phase ~source~ -/

/-- Whether a condition asks if a request is for the phase ~source~. -/
def isForSource (request : Name) : Cond → Bool
  | .is (.field (.var r) n%"Phase") (.lit (.enum n%"source")) => Nat.beq r request
  | .not (.not c) => isForSource request c
  | _ => false

/-- What an algorithm does with the modules that a module asks for: for each loop over [[RequestedModules]], whether it goes on to the next one at once when this one is asked for its source. -/
def leavesSourcesOut (a : Alg) : List Bool := found { step := fun
  | .forEach _ request (.field _ n%"RequestedModules") body => [match body with
      | .if_ _ c [.continue_ _] [] :: _ => isForSource request c
      | _ => false]
  | _ => [] } a

/-- spec 010 FR10 (`sec-module-source-objects`): "Module Source Objects represent modules in their source import phase, which are not linked, instantiated or executed". Five algorithms go through what a
module asks for, and the four that link, evaluate, or look for what has to be evaluated first leave out each module that is asked for its source. The fifth is InnerModuleLoading, for that one has to be
loaded, too. -/
theorem sources_are_not_linked :
    ((algs program).flatMap fun a => (leavesSourcesOut a).map fun x => (a.id, x)) =
      [(n%"InnerModuleLinking", true), (n%"InnerModuleLoading", false), (n%"InnerModuleEvaluation", true), (n%"ReadyForSyncExecution", true),
        (n%"GatherAsynchronousTransitiveDependencies", true)] :=
  flatMap_eq (·.1) (by by_parts) (by decide +kernel)

/-- With what each algorithm calls InnerModuleLoading, in place of _loadType_: an enum, or an alias. -/
def loadsWith (a : Alg) : List Name := found { expr := fun
  | .call n%"InnerModuleLoading" [_, _, .lit (.enum x)] => [x]
  | .call n%"InnerModuleLoading" [_, _, .var x] => [x]
  | .call n%"InnerModuleLoading" _ => [n%""]
  | _ => [] } a

/-- What an alias is by the phase of a request: the enum that it gets for ~source~, and the one for each other phase. -/
def byPhase (alias : Name) (a : Alg) : List (Name × Name) := found { step := fun
  | .if_ _ (.is (.field _ n%"Phase") (.lit (.enum n%"source"))) [.let_ _ x (.lit (.enum v))] [.let_ _ y (.lit (.enum w))] => if Nat.beq x alias && Nat.beq y alias then [(v, w)] else []
  | .if_ _ (.is (.var n%"phase") (.lit (.enum n%"source"))) [.let_ _ x (.lit (.enum v))] [.let_ _ y (.lit (.enum w))] => if Nat.beq x alias && Nat.beq y alias then [(v, w)] else []
  | _ => [] } a

/-- spec 010 FR10 (`sec-InnerModuleLoading`): a module that is asked for its source is loaded without what it asks for itself: InnerModuleLoading gets ~single~ for it wherever it is called with a request,
and ~recursive-load~ for each other phase. A module that a host has loaded for its own use is loaded with all of them. -/
theorem sources_are_loaded_alone :
    ((algs program).flatMap fun a => (loadsWith a).map fun x => (a.id, x)) =
      [(n%"InnerModuleLoading", n%"innerLoadType"), (n%"ContinueModuleLoading", n%"loadType"), (n%"Cyclic Module Record.LoadRequestedModules", n%"recursive-load")] ∧
    (program.algs.find? n%"InnerModuleLoading").map (byPhase n%"innerLoadType") = some [(n%"single", n%"recursive-load")] ∧
    (program.algs.find? n%"ContinueModuleLoading").map (byPhase n%"loadType") = some [(n%"single", n%"recursive-load")] :=
  ⟨flatMap_eq (·.1) (by by_parts) (by decide +kernel), by decide +kernel, by decide +kernel⟩

/-- The [[ImportName]] that an ImportEntry Record gets where it is no name of the source text. -/
def importNames (a : Alg) : List Name := found { expr := fun
  | .record n%"ImportEntry Record" fields values => (valueOf n%"ImportName" fields values).filterMap id
  | _ => [] } a

/-- spec 010 FR10 (`sec-module-semantics`, `sec-static-semantics-importentries`): of an ImportEntry Record "the value ~source~ represents an import at the source phase": `import source` gives it, and
nothing else does. -/
theorem entries_for_a_source :
    ((algs program).flatMap fun a => (importNames a).map fun x => (a.id, x)).filter (fun (_, x) => Nat.beq x n%"source") = [(n%"ImportEntries@ImportDeclaration.3", n%"source")] := by
  rw [List.filter_flatMap]
  exact flatMap_eq (·.1) (by by_parts) (by decide +kernel)

/-! ## %AbstractModuleSource% -/

/-- Whether a property has this intrinsic object as its value. -/
def isThat (x : Name) : PropertyDef → Bool
  | .data _ (.lit (.intrinsic y)) .. | .only _ _ (.data _ (.lit (.intrinsic y)) ..) => Nat.beq x y
  | _ => false

/-- What of a realm is said of %AbstractModuleSource%, as `abstract_module_source` asks for it. -/
def isAbstractClass (P : Notation.Program) (globals : List PropertyDef := P.globals) : Bool :=
  let x := n%"AbstractModuleSource"
  let its := n%"AbstractModuleSource.prototype"
  (P.intrinsics.find? x).any (fun i => isConstructor i && i.properties.any fun
    | .data k (.lit (.intrinsic y)) false false false => k == .string u%"prototype" && Nat.beq y its
    | _ => false) &&
  (P.intrinsics.find? its).any (fun i => !isFunction i && i.properties.any (fun
    | .data k (.lit (.intrinsic y)) true false true => k == .string u%"constructor" && Nat.beq y x
    | _ => false) && i.properties.any fun
    | .accessor k (some _) none false true => k == .symbol n%"Symbol.toStringTag"
    | _ => false) &&
  !globals.any (isThat x)

/-- spec 010 FR10 (`sec-%abstractmodulesource%-constructor`): %AbstractModuleSource% "along with its corresponding prototype object, provides common properties that are inherited by Module Source
constructors and their instances": it is a constructor with that object as its *"prototype"*, which has *"constructor"* and an accessor for %Symbol.toStringTag% "whose set accessor function is
*undefined*". It "does not have a global name or appear as a property of the global object". And an implementation without the proposal has none. -/
theorem abstract_module_source : isAbstractClass program = true ∧ isAbstractClass Ecma.Gen.Es2026.AnnexB.program = false := by decide +kernel

/-! ## Wrong data -/

/-- An algorithm with one step. -/
def one (s : Step) : Alg := { id := n%"A", clause := n%"test", body := .steps [s] }

/-- spec 005 FR13: a step that gives a module a source is found, and so are a loop that leaves nothing out, one that asks about another request, and one that leaves out all but the sources. -/
theorem other_steps_are_found :
    sources (one (.set 1 (.field (.var n%"module") n%"ModuleSource") (.lit .undefined))) = [none] ∧
    sources (one (.return_ 1 (.record n%"Module Record" [n%"Realm", n%"ModuleSource"] [.lit .null, .lit .null]))) = [none] ∧
    (let loop (body : List Step) := leavesSourcesOut (one (.forEach 1 n%"r" (.field (.var n%"module") n%"RequestedModules") body))
     let asks (r : Name) : Cond := .is (.field (.var r) n%"Phase") (.lit (.enum n%"source"))
     loop [] = [false] ∧ loop [.if_ 1 (asks n%"q") [.continue_ 2] []] = [false] ∧ loop [.if_ 1 (.not (asks n%"r")) [.continue_ 2] []] = [false] ∧
      loop [.if_ 1 (asks n%"r") [.continue_ 2] []] = [true]) := by
  decide +kernel

/-- spec 005 FR13: a realm whose global object has the constructor is found. -/
theorem other_realms_are_found :
    isAbstractClass program (program.globals ++ [.data (.string u%"AbstractModuleSource") (.lit (.intrinsic n%"AbstractModuleSource")) true false true]) = false := by decide +kernel

end EcmaEngine.SourcePhaseTest
