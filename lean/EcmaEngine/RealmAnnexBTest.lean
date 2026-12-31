import EcmaEngine.RealmEntriesTest

/-!
# The objects of a new realm with Annex B

Each is what its entry says, in the profile of V8 (`RealmTest`). -/

namespace EcmaEngine.RealmTest

open Ecma Ecma.Notation Ecma.Machine

/-- With Annex B, in the profile of V8. -/
theorem annexB0 : inRealm (model .v8) Ecma.Gen.Es2026.AnnexB.program (fun R => (part 0 Ecma.Gen.Es2026.AnnexB.program).all (isEntry R)) = true := by decide +kernel
theorem annexB1 : inRealm (model .v8) Ecma.Gen.Es2026.AnnexB.program (fun R => (part 1 Ecma.Gen.Es2026.AnnexB.program).all (isEntry R)) = true := by decide +kernel
theorem annexB2 : inRealm (model .v8) Ecma.Gen.Es2026.AnnexB.program (fun R => (part 2 Ecma.Gen.Es2026.AnnexB.program).all (isEntry R)) = true := by decide +kernel
theorem annexB3 : inRealm (model .v8) Ecma.Gen.Es2026.AnnexB.program (fun R => (part 3 Ecma.Gen.Es2026.AnnexB.program).all (isEntry R)) = true := by decide +kernel
theorem annexB4 : inRealm (model .v8) Ecma.Gen.Es2026.AnnexB.program (fun R => (part 4 Ecma.Gen.Es2026.AnnexB.program).all (isEntry R)) = true := by decide +kernel
theorem annexB : isAsItsData (model .v8) Ecma.Gen.Es2026.AnnexB.program = true :=
  of_parts (by decide +kernel) (by decide +kernel) annexB0 annexB1 annexB2 annexB3 annexB4 (by decide +kernel)

end EcmaEngine.RealmTest
