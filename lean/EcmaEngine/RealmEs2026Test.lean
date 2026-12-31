import EcmaEngine.RealmEntriesTest

/-!
# The objects of a new realm without Annex B

Each is what its entry says, in the profile of the text (`RealmTest`). -/

namespace EcmaEngine.RealmTest

open Ecma Ecma.Notation Ecma.Machine

/-- Without it, in that of the text. -/
theorem es2026_0 : inRealm (model .strictSpec) Ecma.Gen.Es2026.program (fun R => (part 0 Ecma.Gen.Es2026.program).all (isEntry R)) = true := by decide +kernel
theorem es2026_1 : inRealm (model .strictSpec) Ecma.Gen.Es2026.program (fun R => (part 1 Ecma.Gen.Es2026.program).all (isEntry R)) = true := by decide +kernel
theorem es2026_2 : inRealm (model .strictSpec) Ecma.Gen.Es2026.program (fun R => (part 2 Ecma.Gen.Es2026.program).all (isEntry R)) = true := by decide +kernel
theorem es2026_3 : inRealm (model .strictSpec) Ecma.Gen.Es2026.program (fun R => (part 3 Ecma.Gen.Es2026.program).all (isEntry R)) = true := by decide +kernel
theorem es2026_4 : inRealm (model .strictSpec) Ecma.Gen.Es2026.program (fun R => (part 4 Ecma.Gen.Es2026.program).all (isEntry R)) = true := by decide +kernel
theorem es2026 : isAsItsData (model .strictSpec) Ecma.Gen.Es2026.program = true :=
  of_parts (by decide +kernel) (by decide +kernel) es2026_0 es2026_1 es2026_2 es2026_3 es2026_4 (by decide +kernel)

end EcmaEngine.RealmTest
