import Ecma.Gen.Es2026.AnnexB.Next.Corrections
import Ecma.Gen.Es2026.AnnexB.Next.Later.Program
import EcmaEngine.FunctionsTest
import EcmaEngine.RealmEntriesTest
import EcmaEngine.SchemaOfTest

/-!
# What the draft after ES2026 says of its objects

The finished features that engines ship and ES2026 does not have (spec 010 FR10): `using`, `DisposableStack`, `SuppressedError` and the newest functions of
iterators, from the draft of Dec 23 2026. The kernel looks at the program with them, and at the one that has Temporal, too, as `RealmTest` and the
modules beside it do for ES2026. What the draft says of Records and of errors is in `NextRecordsTest` and `NextErrorsTest`.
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

/-! ## Wrong data -/

/-- spec 005 FR13: what the theorems above refuse: a function that does not throw without `new`, and a Record without one of its fields. -/
theorem other_steps_are_refused :
    ((program.algs.find? n%"%SuppressedError%").any throwsWithoutNew) = false ∧
    SchemaTest.hasItsFields program (.record n%"DisposableResource Record" [n%"ResourceValue", n%"Kind"] [.lit .undefined, .lit (.enum n%"sync-dispose")]) = [false] := by
  decide +kernel

end EcmaEngine.NextTest
