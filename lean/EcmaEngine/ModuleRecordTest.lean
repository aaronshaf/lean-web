import Ecma.Gen.Es2026.Program

/-!
# Tests of the schemas of Module Records

"Module Records that are not subclasses of the Cyclic Module Record type must not participate in dependency cycles with Source Text Module
Records" (§16.2.1.6). What a module depends on are the modules in its own fields: GetImportedModule, which gives the module of a request,
looks at the [[LoadedModules]] of a Cyclic Module Record. The kernel looks through the fields that the text gives to each schema of Module
Records.

The realm of a module has [[LoadedModules]] as well (§9.3), so a chain of fields leads from every module to others. These are what the
code of the realm imported that is in no module, and nothing that the module depends on.
-/

namespace EcmaEngine.ModuleRecordTest

open Ecma Ecma.Notation

/-- The schemas and the fields that the text defines, and nothing else of ES2026. -/
def schemas : NameMap Schema := Ecma.Gen.Es2026.schemas
def members : NameMap (List Member) := Ecma.Gen.Es2026.members

/-- A schema with those that it is a subclass of, the closest first; `fuel` bounds how many. -/
def above : (fuel : Nat) → Name → List Name
  | 0, _ => []
  | fuel + 1, k => k :: match (schemas.find? k).bind (·.parent) with
    | some p => above fuel p
    | none => []

/-- The names of the schemas of Records in a type. -/
def recordsIn : Ty → List Name
  | .record k => [k]
  | .listOf t | .nonEmptyListOf t | .completion _ t => recordsIn t
  | .butNot t _ => recordsIn t
  | .either ts => all ts
  | .recordWith _ ts => all ts
  | _ => []
where
  all : List Ty → List Name
    | [] => []
    | t :: ts => recordsIn t ++ all ts

/-- The schemas of Records in the fields of a schema, its own and those of the ones above it. -/
def held (k : Name) : List Name := (above 8 k).flatMap fun k => ((members.find? k).getD []).flatMap fun m => recordsIn m.type

/-- Whether a schema is one of Module Records. -/
def isModule (k : Name) : Bool := (above 8 k).contains n%"Module Record"

/-- The concrete schemas of Module Records: those that no other one is a subclass of. -/
def modules : List Name := (schemas.toList.map (·.1)).filter fun k =>
  isModule k && !(schemas.toList.any fun (_, s) => s.parent == some k)

/-- Whether a schema has a field with modules in it, or with Records that have one. Those of its realm and its environment are not its own. -/
def holdsModules (k : Name) : Bool := (held k).any fun r =>
  isModule r || !(r == n%"Realm Record" || (above 8 r).contains n%"Environment Record") && (held r).any isModule

/-- spec 010 FR12, FR13 (§16.2.1.5, §16.2.1.6, §16.2.1.7): there are two kinds of Module Records with steps. A Source Text Module Record is
a Cyclic Module Record and holds the modules that it requests. A Synthetic Module Record is none, and holds no module, so it is in no cycle. -/
theorem only_cyclic_modules_hold_modules :
    modules.length = 2 ∧ (modules.all fun k => holdsModules k == (above 8 k).contains n%"Cyclic Module Record") = true ∧
    holdsModules n%"Source Text Module Record" = true ∧ holdsModules n%"Synthetic Module Record" = false := by decide +kernel

end EcmaEngine.ModuleRecordTest
