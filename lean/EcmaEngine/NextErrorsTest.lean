import Ecma.Gen.Es2026.AnnexB.Next.Program
import EcmaEngine.UsesOfTest

/-!
# The errors of the draft after ES2026

Which errors its steps throw, and what the slot [[ErrorData]] is for. What the draft says of its objects is in `NextTest`. -/

namespace EcmaEngine.NextTest

open Ecma Ecma.Notation Everywhere
open Ecma.Gen.Es2026.AnnexB.Next (program)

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

end EcmaEngine.NextTest
