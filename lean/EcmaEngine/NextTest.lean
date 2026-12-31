import Ecma.Gen.Es2026.AnnexB.Next.Corrections
import Ecma.Gen.Es2026.AnnexB.Next.Later.Program
import EcmaEngine.FunctionsTest
import EcmaEngine.RealmTest
import EcmaEngine.SchemaTest
import EcmaEngine.StepsTest
import EcmaEngine.UsesTest

/-!
# What the draft after ES2026 says of its objects

The finished features that engines ship and ES2026 does not have (spec 010 FR10): `using`, `DisposableStack`, `SuppressedError` and the newest functions of
iterators, from the draft of Dec 23 2026. The kernel looks at the program with them, and at the one that has Temporal, too, as `RealmTest` and the
modules beside it do for ES2026.
-/

namespace EcmaEngine.NextTest

open Ecma Ecma.Notation Everywhere RealmTest FunctionsTest

/-- The program with the draft's features, and the one with the texts that come after it as well. -/
def program : Notation.Program := Ecma.Gen.Es2026.AnnexB.Next.program
def nextPrograms : List Notation.Program := [program, Ecma.Gen.Es2026.AnnexB.Next.Later.program]

/-! ## The objects of a realm -/

/-- The intrinsic objects that the draft has and ES2026 has not. -/
def newObjects : List Name := [n%"SuppressedError", n%"SuppressedError.prototype", n%"DisposableStack", n%"DisposableStack.prototype", n%"AsyncDisposableStack",
  n%"AsyncDisposableStack.prototype", n%"DisposableStack.prototype.dispose", n%"AsyncDisposableStack.prototype.disposeAsync"]

/-- An intrinsic object of the draft's program. -/
def entry (x : Name) : Option Intrinsic := program.intrinsics.find? x

/-- spec 010 FR10, FR12 (the draft's §20.5.8.1, §27.3.1, §27.4.1): "is the initial value of the *"DisposableStack"* property of the global object", and so for the other two: not enumerable. The
two stacks inherit from %Function.prototype%, "is not intended to be called as a function and will throw an exception when called in that manner" by their first
step, and SuppressedError inherits from %Error% and does the same with `new` and without it. -/
theorem constructors : nextPrograms.all (fun P =>
    [(n%"SuppressedError", u%"SuppressedError", n%"Error"), (n%"DisposableStack", u%"DisposableStack", n%"Function.prototype"),
      (n%"AsyncDisposableStack", u%"AsyncDisposableStack", n%"Function.prototype")].all fun (x, key, parent) =>
      P.globals.any (fun | .data (.string k) (.lit (.intrinsic y)) true false true => k == key && Nat.beq y x | _ => false) &&
      (P.intrinsics.find? x).any fun i => isConstructor i && i.prototype == some parent) = true ∧
    nextPrograms.all (fun P => [n%"%DisposableStack%", n%"%AsyncDisposableStack%"].all (fun f => (P.algs.find? f).any throwsWithoutNew) &&
      (P.algs.find? n%"%SuppressedError%").any sameWithoutNew) = true := by
  decide +kernel

/-- spec 010 FR10, FR12 (the draft's §20.5.8.3, §27.3.3, §27.4.3): "is not an Error instance or a SuppressedError instance and does not have an [[ErrorData]] internal slot", "does not have a
[[DisposableState]] internal slot or any of the other internal slots of DisposableStack instances", and so for AsyncDisposableStack: the prototypes are ordinary objects
without slots of their own, that inherit from %Error.prototype% and %Object.prototype%. -/
theorem prototypes_are_no_instances :
    [(n%"SuppressedError.prototype", n%"Error.prototype"), (n%"DisposableStack.prototype", n%"Object.prototype"),
      (n%"AsyncDisposableStack.prototype", n%"Object.prototype")].all (fun (x, parent) =>
      (entry x).any fun i => !isFunction i && i.slots.isEmpty && i.prototype == some parent) = true := by
  decide +kernel

/-- spec 010 FR10, FR12 (the draft's §27.3.3.5, §27.4.3.5): "`DisposableStack.prototype.disposed` is an accessor property whose set accessor function is *undefined*", and so
for AsyncDisposableStack: these are all accessor properties of the new objects. -/
theorem accessors_without_a_setter :
    newObjects.flatMap (fun x => ((entry x).map (·.properties)).getD [] |>.filterMap fun | .accessor k g s false true => some (x, k, g.isSome, s.isSome) | _ => none) =
      [(n%"DisposableStack.prototype", .string u%"disposed", true, false), (n%"AsyncDisposableStack.prototype", .string u%"disposed", true, false)] := by
  decide +kernel

/-- spec 010 FR10, spec 012 FR8: what V8 does not have yet are the six functions of iterators, and the other profiles with Annex B have all of the draft that is here. -/
theorem profiles_have_what_their_engines_ship :
    Profile.all.filter (fun x => x.2.corrections.contains n%"iterators-of-the-draft") = [("v8", .v8)] ∧
    (program.intrinsics.toList.flatMap fun (x, i) => i.properties.filterMap fun
      | .only n%"iterators-of-the-draft" false (.data (.string k) ..) => some (x, k)
      | _ => none) =
      [(n%"Iterator", u%"zip"), (n%"Iterator", u%"zipKeyed"), (n%"Iterator.prototype", u%"chunks"), (n%"Iterator.prototype", u%"includes"),
        (n%"Iterator.prototype", u%"join"), (n%"Iterator.prototype", u%"windows")] := by
  decide +kernel

/-! ## Records and errors -/

/-- spec 010 FR10, FR12 (the draft's §7.5.1): "DisposableResource Records have the fields listed in" its table, and all Records that its steps make have those of theirs. -/
theorem records_have_their_fields : ∀ a ∈ algs program, SchemaTest.makesWhole program a = true := by
  refine forall_algs (of_parts _ 3 _ (by decide +kernel) ?_) (by decide +kernel)
  refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> · change all _ _ = true; decide +kernel

/-- spec 010 FR10, FR12 (the draft's §9.1.1.1): "Every Declarative Environment Record also has a [[DisposableResourceStack]] field, which contains a List of DisposableResource Records": the three
operations that make one set it to an empty List, and all fields that a table lists; and AddDisposableResource, which gets that List, is the only one that puts something into
such a List, a DisposableResource Record each time. -/
theorem environments_have_a_stack :
    [n%"NewDeclarativeEnvironment", n%"NewFunctionEnvironment", n%"NewModuleEnvironment"].all (fun id => (program.algs.find? id).any fun a =>
      (inSteps { step := fun | .set _ (.field _ n%"DisposableResourceStack") (.list []) => [()] | _ => [] } (stepsOf a)).length == 1) = true ∧
    SchemaTest.madeEmpty.all (fun (id, ks) => (program.algs.find? id).any fun a => SchemaTest.emptyOnes a == ks && (SchemaTest.fieldsSet a).contains n%"OuterEnv" &&
      ks.all fun k => (SchemaTest.fieldsOf program k).all fun m => (SchemaTest.fieldsSet a).contains m.name || Nat.beq m.name n%"ThisValue") = true ∧
    ((algs program).filter fun a => (found { expr := fun | .record n%"DisposableResource Record" .. => [()] | _ => [] } a).length != 0).map (·.id) =
      [n%"AddDisposableResource"] := by
  decide +kernel

/-- spec 010 FR10, FR12 (the draft's §20.5, §20.5.5): "it throws a new instance of one of the _NativeError_ objects …, of the AggregateError object …, or of the SuppressedError object": no step
throws or creates an error of another kind, and only DisposeResources makes a SuppressedError. -/
theorem errors_are_known :
    (algs program).all (fun a => (found UsesTest.errors a).all fun x => UsesTest.isThrown x || Nat.beq x n%"SuppressedError" && Nat.beq a.id n%"DisposeResources") = true ∧
    ((program.algs.find? n%"DisposeResources").map (found UsesTest.errors)) = some [n%"SuppressedError"] := by
  decide +kernel

/-- spec 010 FR10, FR12 (the draft's §20.5.4, §20.5.8.4): "The only specified use of [[ErrorData]] is to identify Error, AggregateError, SuppressedError, and _NativeError_ instances as Error objects
within `Object.prototype.toString` and `Error.isError`", and the proposal Error Stack Accessor puts there: "as well as for the Error.prototype.stack accessor", whose getter asks for the slot: no
other step asks for it, reads it or sets it. -/
theorem error_data_only_identifies : (algs program).all (fun a =>
    let used := (UsesTest.usesOf a).filter fun u => [UsesTest.use .asks n%"ErrorData", UsesTest.use .reads n%"ErrorData", UsesTest.use .sets n%"ErrorData"].contains u
    used.isEmpty || used.all (Nat.beq (UsesTest.use .asks n%"ErrorData")) && [n%"%Object.prototype.toString%", n%"%Error.isError%", n%"%get Error.prototype.stack%"].contains a.id) = true := by
  decide +kernel

/-! ## Wrong data -/

/-- spec 005 FR13: what the theorems above refuse: a function that does not throw without `new`, and a Record without one of its fields. -/
theorem other_steps_are_refused :
    ((program.algs.find? n%"%SuppressedError%").any throwsWithoutNew) = false ∧
    SchemaTest.hasItsFields program (.record n%"DisposableResource Record" [n%"ResourceValue", n%"Kind"] [.lit .undefined, .lit (.enum n%"sync-dispose")]) = [false] := by
  decide +kernel

end EcmaEngine.NextTest
